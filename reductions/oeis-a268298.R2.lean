import OMAStatements.S_oeis_a268298
import Mathlib

/-! An effective signed-binomial bound for the bilateral series A268298.
For N = 3^k M with 3 not dividing M, a large power of three forces the
last divisor term to dominate. The divisor formula is the cancellation
identity of @perturbedmuffin (desk note #495690) and @RoaringRagnar (#105075).
The earlier 3-adic limiting argument is in note #830752. Credit: @bdharris26. -/

namespace OMA.R_oeis_a268298_R2
open OMA.S_oeis_a268298

/-- The coefficient identity already proved as residual_formula in PR #105075.
Its statement here uses only the merged sequence and Mathlib, so its proof
can be supplied directly when that submission is available upstream. -/
def H1 : Prop :=
  ∀ N : ℕ, 0<N → a N = ∑ b ∈ N.divisorsAntidiagonal.filter (fun b => ¬ 3 ∣ b.2),
    ((-1 : ℤ)^(b.2-1)*((3*b.1).choose (b.2-1) : ℤ) +
      (-1 : ℤ)^b.1*(b.2.choose (3*b.1-1) : ℤ))

end OMA.R_oeis_a268298_R2

namespace BilateralDominance
open Finset OMA.S_oeis_a268298

private def term (k M d : ℕ) : ℤ :=
  (-1 : ℤ)^(d-1) * ((3^(k+1)*(M/d)).choose (d-1) : ℤ) +
    (-1 : ℤ)^(3^k*(M/d)) * (d.choose (3^(k+1)*(M/d)-1) : ℤ)

private theorem sum_formula (h : OMA.R_oeis_a268298_R2.H1) (k M : ℕ)
    (hM : 0<M) (h3 : ¬3 ∣ M) : a (3^k*M) = ∑ d ∈ M.divisors, term k M d := by
  have hn : 0 < 3^k*M := by positivity
  rw [h _ hn]
  have right_dvd {d e : ℕ} (prod : d*e = 3^k*M) (not_three : ¬3 ∣ e) : e ∣ M := by
    have hc : Nat.Coprime e (3^k) := ((Nat.prime_three.coprime_iff_not_dvd.mpr not_three).symm).pow_right k
    exact hc.dvd_of_dvd_mul_left ⟨d,by rw [←prod,mul_comm]⟩
  apply sum_bij' (fun (b : ℕ×ℕ) _ => b.2) (fun d _ => (3^k*(M/d),d))
  · rintro ⟨d,e⟩ hb
    rcases mem_filter.mp hb with ⟨hm,hnd⟩
    exact Nat.mem_divisors.mpr ⟨right_dvd (Nat.mem_divisorsAntidiagonal.mp hm).1 hnd,hM.ne'⟩
  · intro e he
    have hd := (Nat.mem_divisors.mp he).1
    exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by
      simp only [mul_assoc,Nat.div_mul_cancel hd],hn.ne'⟩,fun hb => h3 (hb.trans hd)⟩
  · rintro ⟨d,e⟩ hb
    rcases mem_filter.mp hb with ⟨hm,hnd⟩
    have prod := (Nat.mem_divisorsAntidiagonal.mp hm).1
    have hd := right_dvd prod hnd
    have ep : 0 < e := Nat.pos_of_dvd_of_pos hd hM
    change (3^k*(M/e),e) = (d,e)
    rw [Prod.mk.injEq]
    refine ⟨?_,rfl⟩
    apply Nat.eq_of_mul_eq_mul_right ep
    exact (show 3^k*(M/e)*e = 3^k*M by rw [mul_assoc,Nat.div_mul_cancel hd]).trans prod.symm
  · intro _ _; rfl
  · rintro ⟨d,e⟩ hb
    rcases mem_filter.mp hb with ⟨hm,hnd⟩
    have prod := (Nat.mem_divisorsAntidiagonal.mp hm).1
    have hd := right_dvd prod hnd
    have ep : 0 < e := Nat.pos_of_dvd_of_pos hd hM
    have eq : d=3^k*(M/e) := Nat.eq_of_mul_eq_mul_right ep
      (prod.trans (by rw [mul_assoc,Nat.div_mul_cancel hd]))
    change (-1 : ℤ)^(e-1)*((3*d).choose (e-1) : ℤ) + (-1 : ℤ)^d*(e.choose (3*d-1) : ℤ) = _
    rw [eq]
    simp [term,pow_succ,mul_comm,mul_left_comm]

private theorem term_unit (k M : ℕ) (hm : 0<M) : term k M 1 = 1 := by
  have bound : 1 < 3^(k+1)*M-1 := by
    have h := Nat.le_mul_of_pos_right (3^(k+1)) hm
    have hk : 1 ≤ 3^k := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ] at h ⊢
    omega
  simp [term,Nat.choose_eq_zero_of_lt bound]

private theorem prime_nonone (k p : ℕ) (hp : p.Prime) (hp3 : p≠3) :
    (∑ d ∈ p.divisors, term k p d) ≠ 1 := by
  have tkOdd : Odd (3^k) := Odd.pow (by decide : Odd 3)
  have tOdd : Odd (3^(k+1)) := Odd.pow (by decide : Odd 3)
  have tpos : 1 < 3^(k+1) := one_lt_pow₀ (by decide) (by omega)
  rw [hp.divisors,Finset.sum_pair (ne_of_lt hp.one_lt),term_unit k p hp.pos]
  suffices nonzero : term k p p ≠ 0 by omega
  rw [term,Nat.div_self hp.pos,mul_one,mul_one,tkOdd.neg_one_pow]
  by_cases p2 : p = 2
  · subst p
    simp only [Nat.reduceSubDiff, pow_one, Nat.choose_one_right, neg_one_mul]
    have : (0:ℤ)<(3:ℕ)^(k+1) := by positivity
    omega
  · have oddP := hp.odd_of_ne_two p2
    have he : Even (p-1) := by rcases oddP with ⟨b,hb⟩; exact ⟨b,by omega⟩
    have dne : 3^(k+1) ≠ p := by
      intro eq
      have hd : 3 ∣ p := eq ▸ dvd_pow_self 3 (by omega : k+1≠0)
      rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
    rw [he.neg_one_pow,one_mul,neg_one_mul]
    rcases lt_or_gt_of_ne dne with hl|hl
    · have gap : 3^(k+1)<p-1 := by obtain ⟨u,hu⟩ := tOdd; obtain ⟨v,hv⟩ := oddP; omega
      rw [Nat.choose_eq_zero_of_lt gap]
      have hn := Nat.choose_pos (by omega : 3^(k+1)-1≤p)
      omega
    · have gap : p<3^(k+1)-1 := by obtain ⟨u,hu⟩ := tOdd; obtain ⟨v,hv⟩ := oddP; omega
      rw [Nat.choose_eq_zero_of_lt gap]
      have hn := Nat.choose_pos (by omega : p-1≤3^(k+1))
      omega

/-- Each factor in the binomial product is at least q if q*r ≤ n and q ≥ 1. -/
private theorem lower_choose {q : ℚ} (hq : 1 ≤ q) (r n : ℕ) (hr : r ≤ n)
    (fit : q*r ≤ n) : q^r ≤ (n.choose r : ℚ) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    push_cast at fit
    have prev := ih n (by omega) (by linarith)
    have mul_id : ((n:ℚ)+1)*(n.choose r : ℚ) = ((n+1).choose (r+1) : ℚ)*((r:ℚ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n r
    apply le_of_mul_le_mul_right (a := (r:ℚ)+1) _ (by positivity)
    calc
      q^(r+1)*((r:ℚ)+1) = q^r*(q*((r:ℚ)+1)) := by ring
      _ ≤ (n.choose r : ℚ)*((n:ℚ)+1) := mul_le_mul prev fit (by positivity) (by positivity)
      _ = _ := by rw [mul_comm,mul_id]

/-- At M=2j+2 this binomial exceeds M times a uniform bound for each
proper-divisor contribution. -/
private theorem large_binomial (j t M : ℕ) (shape : M = 2*j+2) (ht : M^3 ≤ t) :
    M*(t*M)^j < t.choose (M-1) := by
  have hm : (1:ℚ) < M := by exact_mod_cast (by omega : 1<M)
  have htq : (M:ℚ)^3 ≤ t := by exact_mod_cast ht
  let q : ℚ := t/M
  have hqM : q*M=t := by dsimp [q]; field_simp
  have hq : (M:ℚ) < q := by
    have aux : (M:ℚ)^2 < (M:ℚ)^3 := by nlinarith [sq_pos_of_pos (by linarith : 0 < (M:ℚ)-1)]
    apply (lt_div_iff₀ (by linarith : (0:ℚ)<M)).2
    nlinarith
  have hq2 : (t:ℚ)*M ≤ q^2 := by
    have ratio : (M:ℚ)^2 ≤ q := (le_div_iff₀ (by linarith : (0:ℚ)<M)).2 (by nlinarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr ratio) (show 0≤q by linarith),congrArg (fun x : ℚ => x*M) hqM]
  have hmt : M ≤ t := by
    have : (M:ℚ) ≤ t := by nlinarith [mul_nonneg (show 0 ≤ q-1 by linarith) (show (0:ℚ) ≤ M by positivity)]
    exact_mod_cast this
  have shape' : M-1 = 2*j+1 := by omega
  have bound := lower_choose (q := q) (by linarith) (M-1) t (by omega) (by
    rw [←hqM]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact_mod_cast Nat.sub_le M 1)
  have positive : (0:ℚ) < ((t:ℚ)*M)^j := by
    have : (0:ℚ) < t := by exact_mod_cast (by omega : 0<t)
    positivity
  have result : (M:ℚ)*((t:ℚ)*M)^j < (t.choose (M-1) : ℚ) := calc
    (M:ℚ)*((t:ℚ)*M)^j < q*((t:ℚ)*M)^j := mul_lt_mul_of_pos_right hq positive
    _ ≤ q*(q^2)^j := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hq2 _) (by linarith)
    _ = q^(M-1) := by rw [shape',pow_add,pow_mul]; ring
    _ ≤ _ := bound
  exact_mod_cast result

private theorem term_large {k M d : ℕ} (hd : d∈M.divisors) (ht : M+1<3^(k+1)) :
    term k M d = (-1 : ℤ)^(d-1) * ((3^(k+1)*(M/d)).choose (d-1) : ℤ) := by
  have dm := Nat.divisor_le hd
  have hq := Nat.div_pos dm (Nat.pos_of_mem_divisors hd)
  have grow : 3^(k+1) ≤ 3^(k+1)*(M/d) := Nat.le_mul_of_pos_right _ hq
  simp [term,Nat.choose_eq_zero_of_lt (by omega : d < 3^(k+1)*(M/d)-1)]

private theorem odd_large (k M : ℕ) (hm : 1<M) (oddM : Odd M) (ht : M+1<3^(k+1)) :
    1 < ∑ d ∈ M.divisors, term k M d := by
  have one : 1 ∈ M.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
  have self : M ∈ M.divisors.erase 1 := mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩⟩
  have term_eq (d : ℕ) (hd : d∈M.divisors) :
      term k M d = ((3^(k+1)*(M/d)).choose (d-1) : ℤ) := by
    rw [term_large hd ht]
    have ho := oddM.of_dvd_nat (Nat.mem_divisors.mp hd).1
    have he : Even (d-1) := by rcases ho with ⟨a,ha⟩; exact ⟨a,by omega⟩
    rw [he.neg_one_pow,one_mul]
  have positive : 0 < term k M M := by
    rw [term_eq M (mem_of_mem_erase self),Nat.div_self (by omega),mul_one]
    exact_mod_cast Nat.choose_pos (by omega : M-1≤3^(k+1))
  have lower := single_le_sum (f := term k M) (fun d (hd : d∈M.divisors.erase 1) => by
    rw [term_eq d (mem_of_mem_erase hd)]; positivity) self
  rw [←sum_erase_add _ _ one,term_eq 1 one]
  simpa using (show 0 < ∑ d ∈ M.divisors.erase 1, term k M d from positive.trans_le lower)

private theorem even_large (k M : ℕ) (hm : 1<M) (evenM : Even M) (ht : M^3≤3^(k+1)) :
    (∑ d ∈ M.divisors, term k M d) < 0 := by
  obtain ⟨v,hv⟩ := evenM
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v≠0)
  have shape : M=2*j+2 := by omega
  let t := 3^(k+1)
  have big : M+1<t := by
    have h1 : M*M ≥ 2*M := Nat.mul_le_mul_right _ (by omega)
    have h2 := Nat.mul_le_mul_right M h1
    change M+1<3^(k+1)
    nlinarith [sq_nonneg (M-2 : ℤ)]
  have self : M ∈ M.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  have top : term k M M = -(t.choose (M-1) : ℤ) := by
    rw [term_large self big,Nat.div_self (by omega),mul_one]
    have ho : Odd (M-1) := ⟨j,by omega⟩
    simp [ho.neg_one_pow,t]
  have single (d : ℕ) (hd : d ∈ M.divisors.erase M) :
      term k M d ≤ ((t*M)^j : ℕ) := by
    have hd' := mem_of_mem_erase hd
    obtain ⟨b,hb⟩ := (Nat.mem_divisors.mp hd').1
    have dm := ne_of_mem_erase hd
    have hb2 : 2 ≤ b := by
      by_contra! h
      interval_cases b <;> simp_all
    have le := Nat.mul_le_mul_left d hb2
    have e : d-1≤j := by omega
    have fit : (t*(M/d)).choose (d-1) ≤ (t*M)^j := calc
      _ ≤ (t*(M/d))^(d-1) := Nat.choose_le_pow _ _
      _ ≤ (t*M)^(d-1) := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)) _
      _ ≤ _ := Nat.pow_le_pow_right (by dsimp [t];positivity) e
    rw [term_large hd' big]
    have sign : (-1:ℤ)^(d-1) ≤ 1 := by
      rcases Nat.even_or_odd (d-1) with he|ho
      · rw [he.neg_one_pow]
      · rw [ho.neg_one_pow]; decide
    calc
      _ ≤ 1*((t*(M/d)).choose (d-1) : ℤ) := mul_le_mul_of_nonneg_right sign (by positivity)
      _ ≤ _ := by simpa only [one_mul] using (show ((t*(M/d)).choose (d-1) : ℤ) ≤ ((t*M)^j : ℕ) by exact_mod_cast fit)
  have card : (M.divisors.erase M).card ≤ M := by
    suffices M.divisors.erase M ⊆ range M from (card_le_card this).trans_eq (card_range _)
    intro d hd
    have le := Nat.divisor_le (mem_of_mem_erase hd)
    have ne := ne_of_mem_erase hd
    exact mem_range.mpr (by omega)
  have cap : (∑ d ∈ M.divisors.erase M, term k M d) ≤ (M*((t*M)^j) : ℕ) := calc
    _ ≤ ∑ _ ∈ M.divisors.erase M, (((t*M)^j : ℕ) : ℤ) := sum_le_sum single
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,Nat.cast_mul]
      gcongr
  have dominant : (M*((t*M)^j) : ℤ) < (t.choose (M-1) : ℤ) := by exact_mod_cast large_binomial j t M shape ht
  rw [←sum_erase_add _ _ self,top]
  push_cast at cap
  omega

end BilateralDominance

namespace OMA.R_oeis_a268298_R2
open OMA.S_oeis_a268298 BilateralDominance

/-- The remaining even cases have only finitely many exponents for each composite cofactor. -/
def H2 : Prop :=
  ∀ k M : ℕ, 1<M → ¬3 ∣ M → ¬ M.Prime → Even M → 3^(k+1)<M^3 → a (3^k*M)≠1

/-- In the odd case the remaining range is linear in the composite cofactor. -/
def H3 : Prop :=
  ∀ k M : ℕ, 1<M → ¬3 ∣ M → ¬ M.Prime → Odd M → 3^(k+1)≤M+1 → a (3^k*M)≠1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a268298.main := by
  intro form evenSmall oddSmall N hN
  constructor
  · intro equal
    let k := N.factorization 3
    let M := N / 3^k
    have eq : 3^k*M=N := Nat.ordProj_mul_ordCompl_eq_self N 3
    have positive : 0<M := Nat.ordCompl_pos 3 hN.ne'
    have not3 : ¬3 ∣ M := Nat.not_dvd_ordCompl Nat.prime_three hN.ne'
    by_cases unit : M=1
    · exact ⟨k,by simpa [unit] using eq.symm⟩
    have greater : 1<M := by omega
    have val : a (3^k*M)=1 := eq ▸ equal
    have sumOne := (sum_formula form k M positive not3).symm.trans val
    exfalso
    by_cases prime : M.Prime
    · exact prime_nonone k M prime (fun e => not3 (e.symm ▸ dvd_refl 3)) sumOne
    rcases Nat.even_or_odd M with parity|parity
    · by_cases small : 3^(k+1)<M^3
      · exact evenSmall k M greater not3 prime parity small val
      · have sign := even_large k M greater parity (le_of_not_gt small)
        omega
    · by_cases small : 3^(k+1)≤M+1
      · exact oddSmall k M greater not3 prime parity small val
      · have sign := odd_large k M greater parity (lt_of_not_ge small)
        omega
  · rintro ⟨k,rfl⟩
    simpa [term_unit] using sum_formula form k 1 (by decide) (by decide)

end OMA.R_oeis_a268298_R2
