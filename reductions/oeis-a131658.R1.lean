import OMAStatements.S_oeis_a131658
import Mathlib

/-! The integral exponential scales form an additive subgroup of the rationals.
Consequently admissible positive root exponents are closed under divisors and lcm.
The linear coefficient bounds them by divisors of the integer n! (H_n - 1).
This reduces the missing optimality test to prime extensions of the proposed root.
Krattenthaler and Rivoal proved the integrality theorem and gave conditional
optimality (https://arxiv.org/abs/0709.1432). Credit: @bdharris26. -/

namespace MirrorPrimeExtensions
open PowerSeries OMA.S_oeis_a131658

private noncomputable def base (n : ℕ) : ℚ⟦X⟧ := B n * (A n).invOfUnit 1

private theorem base_zero (n : ℕ) : (base n).constantCoeff = 0 := by
  have hb : (B n).constantCoeff = 0 := by
    rw [←coeff_zero_eq_constantCoeff_apply]
    simp [B]
  simp [base,hb]

private noncomputable def series (n : ℕ) (t : ℚ) : ℚ⟦X⟧ :=
  subst (base n) (rescale t (exp ℚ))

private theorem coeff_series (n m : ℕ) (t : ℚ) :
    coeff m (series n t) =
      ∑ j ∈ Finset.range (m+1), t^j * coeff m (base n ^ j) / (j.factorial : ℚ) := by
  rw [series,coeff_subst' (.of_constantCoeff_zero' (base_zero n)),finsum_eq_sum_of_support_subset
    (s := Finset.range (m+1)) _ ?_]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [coeff_rescale,coeff_exp,Algebra.algebraMap_self,RingHom.id_apply,smul_eq_mul]
    ring
  · intro j hj
    by_contra hout
    have lt : m < j := by simpa using (show ¬ j < m+1 from fun h => hout (Finset.mem_range.mpr h))
    have hz := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (base_zero n)) j) m lt
    exact hj (by simp [hz])

private theorem coeff_reciprocal (n u m : ℕ) :
    coeff m (series n (u : ℚ)⁻¹) = expCoeff n u m := by
  rw [coeff_series,expCoeff]
  apply Finset.sum_congr rfl
  intro j _
  simp [quotient,base,mul_pow,←map_pow,coeff_C_mul]

private theorem series_zero (n : ℕ) : series n 0 = 1 := by
  simp only [series,rescale_zero_apply,constantCoeff_exp,map_one]
  rw [←coe_substAlgHom (.of_constantCoeff_zero' (base_zero n)),map_one]

private theorem series_add (n : ℕ) (s t : ℚ) :
    series n (s+t) = series n s * series n t := by
  simp only [series,←exp_mul_exp_eq_exp_add,subst_mul (.of_constantCoeff_zero' (base_zero n))]

private theorem series_constant (n : ℕ) (t : ℚ) : (series n t).constantCoeff = 1 := by
  rw [←coeff_zero_eq_constantCoeff_apply,coeff_series]
  simp

private noncomputable def integerMap : ℤ⟦X⟧ →+* ℚ⟦X⟧ := PowerSeries.map (Int.castRingHom ℚ)

private noncomputable def scales (n : ℕ) : AddSubgroup ℚ where
  carrier := {t | series n t ∈ integerMap.range}
  zero_mem' := by
    change series n 0 ∈ integerMap.range
    rw [series_zero]
    exact integerMap.range.one_mem
  add_mem' := by
    intro s t hs ht
    change series n (s+t) ∈ integerMap.range
    rw [series_add]
    exact integerMap.range.mul_mem hs ht
  neg_mem' := by
    intro t ht
    obtain ⟨f,hf⟩ := ht
    have hc : f.constantCoeff = 1 := by
      apply Int.cast_injective (α := ℚ)
      have e := congrArg (coeff 0) hf
      simpa [integerMap,coeff_map,coeff_zero_eq_constantCoeff_apply,series_constant] using e
    refine ⟨f.invOfUnit 1, ?_⟩
    have hleft : integerMap f * integerMap (f.invOfUnit 1) = 1 := by
      rw [←map_mul, mul_invOfUnit f 1 (by simpa using hc),map_one]
    have hright : series n t * series n (-t) = 1 := by
      rw [←series_add,add_neg_cancel,series_zero]
    calc
      integerMap (f.invOfUnit 1) = integerMap (f.invOfUnit 1) * (series n t * series n (-t)) := by rw [hright,mul_one]
      _ = series n (-t) := by rw [←mul_assoc,←hf,mul_comm _ (integerMap f),hleft,one_mul]

private theorem integral_iff (n u : ℕ) :
    integralCoefficients n u ↔ (u : ℚ)⁻¹ ∈ scales n := by
  change (∀ m, ∃ z : ℤ, expCoeff n u m = z) ↔ ∃ f, integerMap f = series n (u : ℚ)⁻¹
  constructor
  · intro h
    choose c hc using h
    refine ⟨PowerSeries.mk c, ?_⟩
    ext m
    simpa [integerMap,coeff_map,coeff_reciprocal] using (hc m).symm
  · rintro ⟨f,hf⟩ m
    refine ⟨coeff m f, ?_⟩
    have h := congrArg (coeff m) hf
    simpa [integerMap,coeff_map,coeff_reciprocal] using h.symm

theorem admissible_divisor (n a b : ℕ) (ha : 0<a) (hb : 0<b) (hd : a ∣ b)
    (h : integralCoefficients n b) : integralCoefficients n a := by
  obtain ⟨k,rfl⟩ := hd
  have hk : k ≠ 0 := by intro e; simp [e] at hb
  have e : (a : ℚ)⁻¹ = k • ((a*k : ℕ) : ℚ)⁻¹ := by
    rw [nsmul_eq_mul,Nat.cast_mul]
    field_simp
  exact (integral_iff n a).2 (e ▸ (scales n).nsmul_mem ((integral_iff _ _).1 h) k)

theorem admissible_lcm (n a b : ℕ) (ha : 0<a) (hb : 0<b)
    (h₁ : integralCoefficients n a) (h₂ : integralCoefficients n b) :
    integralCoefficients n (a.lcm b) := by
  have hl : 0 < a.lcm b := Nat.lcm_pos ha hb
  have hab : (a.gcd b : ℚ) = (a:ℚ) * (Nat.gcdA a b : ℤ) + (b:ℚ) * (Nat.gcdB a b : ℤ) := by
    exact_mod_cast Nat.gcd_eq_gcd_ab a b
  have hlcm : (a.gcd b : ℚ) * (a.lcm b : ℚ) = (a:ℚ) * (b:ℚ) := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  have e : (a.lcm b : ℚ)⁻¹ =
      Nat.gcdA a b • (b : ℚ)⁻¹ + Nat.gcdB a b • (a : ℚ)⁻¹ := by
    simp only [zsmul_eq_mul]
    field_simp
    nlinarith only [hlcm,congrArg (fun x : ℚ => x * (a.lcm b : ℚ)) hab]
  rw [integral_iff,e]
  exact (scales n).add_mem ((scales n).zsmul_mem ((integral_iff _ _).1 h₂) _)
    ((scales n).zsmul_mem ((integral_iff _ _).1 h₁) _)

/-- For n at least one this is the integer n! (H_n - 1). -/
private def mass : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k+2 => (k+2)*mass (k+1)+(k+1).factorial

private theorem mass_eq (k : ℕ) :
    (mass (k+1) : ℚ) = ((k+1).factorial : ℚ) * (harmonic (k+1) - 1) := by
  induction k with
  | zero => norm_num [mass,harmonic_succ]
  | succ k ih =>
    change (((k+2)*mass (k+1)+(k+1).factorial : ℕ) : ℚ) = _
    rw [Nat.cast_add,Nat.cast_mul,ih,Nat.factorial_succ (k+1),Nat.cast_mul,harmonic_succ (k+1)]
    push_cast
    field_simp
    ring

private theorem first_coefficient (n u : ℕ) :
    expCoeff n u 1 = (u : ℚ)⁻¹ * ((n.factorial : ℚ) * (harmonic n-1)) := by
  have hb : (B n).constantCoeff = 0 := by
    rw [←coeff_zero_eq_constantCoeff_apply]
    simp [B]
  have h1 : coeff 1 (B n) = (n.factorial : ℚ) * (harmonic n - 1) := by
    simp [B,factorialRatio,harmonic]
  simp [expCoeff,Finset.sum_range_succ,quotient,coeff_C_mul,coeff_one_mul,
        constantCoeff_invOfUnit,hb,h1]

private theorem admissible_dvd (n b : ℕ) (hn : 2≤n) (hb : 0<b)
    (h : integralCoefficients n b) : b ∣ mass n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨z,hz⟩ := h 1
  rw [first_coefficient,←mass_eq] at hz
  have eq : (mass (k+1) : ℚ) = (b : ℚ)*z := by
    calc
      _ = (b : ℚ)*((b : ℚ)⁻¹*(mass (k+1) : ℚ)) := by field_simp
      _ = _ := by rw [hz]
  have ez : (mass (k+1) : ℤ) = (b : ℤ)*z := by exact_mod_cast eq
  have hnz : 0 ≤ z := by
    by_contra! hneg
    have bad := mul_neg_of_pos_of_neg (show (0:ℤ)<b by exact_mod_cast hb) hneg
    omega
  refine ⟨z.toNat, ?_⟩
  exact_mod_cast (ez.trans (by rw [Int.toNat_of_nonneg hnz] : (b:ℤ)*z = (b:ℤ)*(z.toNat:ℤ)))

end MirrorPrimeExtensions

namespace OMA.R_oeis_a131658_R1
open OMA.S_oeis_a131658 MirrorPrimeExtensions

/-- Integrality of the proposed root, the unconditional direction of Theorem 4. -/
def H1 : Prop :=
  ∀ n : ℕ, 2≤n → ∃ u : ℕ, 0<u ∧
    (u : ℚ) = (n.factorial : ℚ)*omegaFactor n ∧ integralCoefficients n u

/-- At each possible prime extension, a single nonintegral coefficient suffices.
Only primes dividing n! (H_n - 1) / u can enter, since H_n > 1 for n at least two. -/
def H2 : Prop :=
  ∀ n u : ℕ, 2≤n → 0<u → (u : ℚ) = (n.factorial : ℚ)*omegaFactor n →
    ∀ p : ℕ, p.Prime →
      (∃ d : ℕ, (n.factorial : ℚ)*(harmonic n-1) = ((u*p*d : ℕ) : ℚ)) →
        ∃ j : ℕ, 2≤j ∧ ∀ z : ℤ, expCoeff n (u*p) j ≠ (z : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131658.main := by
  intro integrality obstruction n hn
  obtain ⟨u,hu,formula,hi⟩ := integrality n hn
  refine ⟨u,formula,⟨hu,hi⟩,?_⟩
  rintro b ⟨hb,bi⟩
  by_contra! greater
  have li := admissible_lcm n u b hu hb hi bi
  have lp := Nat.lcm_pos hu hb
  have lb := Nat.le_of_dvd lp (Nat.dvd_lcm_right u b)
  obtain ⟨k,hk⟩ := Nat.dvd_lcm_left u b
  have hk1 : k ≠ 1 := by
    intro e
    rw [hk,e,mul_one] at lb
    omega
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd hk1
  have hd : u*p ∣ u.lcm b := by
    rw [hk]
    exact Nat.mul_dvd_mul_left u hpk
  have smaller := admissible_divisor n (u*p) (u.lcm b) (Nat.mul_pos hu hp.pos) lp hd li
  obtain ⟨d,dd⟩ := hd.trans (admissible_dvd n (u.lcm b) hn lp li)
  have bound : (n.factorial : ℚ)*(harmonic n-1) = ((u*p*d : ℕ) : ℚ) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [←mass_eq]
    exact_mod_cast dd
  obtain ⟨j,_,nonint⟩ := obstruction n u hn hu formula p hp ⟨d,bound⟩
  obtain ⟨z,hz⟩ := smaller j
  exact nonint z hz

end OMA.R_oeis_a131658_R1
