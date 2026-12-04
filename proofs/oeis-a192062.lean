import OMAStatements.S_oeis_a192062

/-!
# Prime-indexed factors of OEIS A192062

The doubling identity follows from the paired row recurrences. For positive
columns the higher factors are homogeneous cyclotomic polynomials in powers
of two quadratic roots. Each value is an algebraic integer. Its ratio formula
makes it rational by induction, so it is an ordinary integer. The zero
column has a separate explicit formula.
-/

namespace ArrayDoubling
open OMA.S_oeis_a192062

private def e (j m : ℕ) := T (2*m) j
private def o (j m : ℕ) := T (2*m+1) j
private def a (j m : ℕ) := A (2*m) j
private def b (j m : ℕ) := A (2*m+1) j

private theorem es (j m : ℕ) : e j (m+1) = e j m + o j m := by
  unfold e o
  rw [Nat.mul_succ, T]
  simp

private theorem os (j m : ℕ) : o j (m+1) = o j m + j * (e j m + o j m) := by
  change T ((2*m+1)+2) j = _
  rw [T]
  simp only [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.reduceMod, Nat.one_ne_zero,
    if_false]
  change o j m + j * e j (m+1) = _
  rw [es]

private theorem as' (j m : ℕ) : a j (m+1) = a j m + j * b j m := by
  unfold a b
  rw [Nat.mul_succ, A]
  simp

private theorem bs (j m : ℕ) : b j (m+1) = b j m + (a j m + j * b j m) := by
  change A ((2*m+1)+2) j = _
  rw [A]
  simp only [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.reduceMod, Nat.one_ne_zero,
    if_false, one_mul]
  change b j m + a j (m+1) = _
  rw [as']

private theorem paired (j m : ℕ) :
    a j m = 2*o j m - j*e j m ∧ b j m = 2*e j m + o j m ∧
    e j (2*m) = e j m * (2*o j m-j*e j m) ∧
    o j (2*m) = (o j m)^2 + j * (e j m)^2 := by
  induction m with
  | zero => norm_num [a, b, e, o, T, A]
  | succ m ih =>
    rcases ih with ⟨ha, hb, he, ho⟩
    rw [show 2*(m+1) = (2*m+1)+1 by omega]
    simp only [as', bs, es, os, ha, hb, he, ho]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring

/-- The prime 2 transition holds in every row and column, including index zero. -/
theorem doubling (n j : ℕ) : T (2*n) j = T n j * A n j := by
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
  · subst n
    change e j (2*m) = e j m * a j m
    rw [(paired j m).2.2.1, (paired j m).1]
  · subst n
    change e j (2*m+1) = o j m * b j m
    rw [es, (paired j m).2.2.1, (paired j m).2.2.2, (paired j m).2.1]
    ring

end ArrayDoubling

namespace ArrayCyclotomic
open Polynomial

noncomputable def primeAt (k : ℕ) := Nat.nth Nat.Prime k

noncomputable def modulus : ℕ → ℕ
  | 0 => 1
  | k+1 => modulus k * primeAt k

private theorem newPrime (k : ℕ) : ¬ primeAt k ∣ modulus k := by
  have aux (m : ℕ) : ∀ k ≥ m, ¬ primeAt k ∣ modulus m := by
    induction m with
    | zero =>
      intro k _
      exact (Nat.prime_nth_prime k).not_dvd_one
    | succ m ih =>
      intro k hk hd
      rcases (Nat.prime_nth_prime k).dvd_mul.mp hd with h | h
      · exact ih k (by omega) h
      · have hlt : primeAt m < primeAt k := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
        exact (not_le.mpr hlt) (Nat.le_of_dvd (Nat.prime_nth_prime m).pos h)
  exact aux k k le_rfl

noncomputable def factor (u v : ℝ) (k n : ℕ) : ℝ :=
  (v^n)^(modulus k).totient *
    (cyclotomic (modulus k) ℝ).eval ((u/v)^n)

theorem factor_step (u v : ℝ) (k n : ℕ) :
    factor u v k (primeAt k*n) = factor u v k n * factor u v (k+1) n := by
  let p := primeAt k
  have hp : p.Prime := Nat.prime_nth_prime k
  have hc := cyclotomic_expand_eq_cyclotomic_mul hp (newPrime k) ℝ
  have hev := congrArg (Polynomial.eval ((u/v)^n)) hc
  rw [expand_eval, Polynomial.eval_mul] at hev
  have hdeg : p * (modulus k).totient = (modulus k).totient + (modulus k * p).totient := by
    rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr (newPrime k)).symm, Nat.totient_prime hp]
    have := hp.pos
    calc
      p * (modulus k).totient = (1+(p-1)) * (modulus k).totient := by congr 1 <;> omega
      _ = _ := by ring
  unfold factor
  change (v^(p*n))^(modulus k).totient * (cyclotomic (modulus k) ℝ).eval ((u/v)^(p*n)) = _
  rw [Nat.mul_comm p n, pow_mul, pow_mul, ← pow_mul, hdeg, pow_add, hev]
  simp only [modulus]
  dsimp [p]
  ring

theorem factor_one {u v : ℝ} (hv : v ≠ 0) (n : ℕ) : factor u v 1 n = u^n+v^n := by
  have hm : modulus 1 = 2 := by simp [modulus, primeAt, Nat.nth_prime_zero_eq_two]
  simp only [factor, hm, Nat.totient_prime Nat.prime_two, Nat.reduceSub, pow_one,
    cyclotomic_two, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, div_pow]
  field_simp

theorem eval_integral {x : ℝ} (hx : IsIntegral ℤ x) (P : ℤ[X]) :
    IsIntegral ℤ (P.eval₂ (Int.castRingHom ℝ) x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa using hp.add hq
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial]
    exact (show IsIntegral ℤ (c : ℝ) from isIntegral_algebraMap).mul (hx.pow _)

theorem factor_integral {u v : ℝ} (hv : IsIntegral ℤ v) (hq : IsIntegral ℤ (u/v)) (k n : ℕ) :
    IsIntegral ℤ (factor u v k n) := by
  have hh := eval_integral (hq.pow n) (cyclotomic (modulus k) ℤ)
  rw [← Polynomial.eval_map, Polynomial.map_cyclotomic] at hh
  exact ((hv.pow n).pow _).mul hh

theorem int_of_quotient {x : ℝ} (hx : IsIntegral ℤ x) {a b : ℤ} (hb : 0 < b)
    (h : (a : ℝ) = b*x) : ∃ z : ℤ, (z : ℝ) = x := by
  let q : ℚ := a / (b : ℚ)
  have hq : (q : ℝ) = x := by
    dsimp [q]
    push_cast
    exact (div_eq_iff (by exact_mod_cast hb.ne' : (b:ℝ) ≠ 0)).2 (by linarith)
  rw [← hq] at hx
  have hrat : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℝ) Rat.cast_injective).mp hx
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
  exact ⟨z, by rw [← hq, ← hz]; norm_cast⟩

end ArrayCyclotomic

namespace ArrayRoots
open OMA.S_oeis_a192062 Polynomial

theorem A_pos (n j : ℕ) : 0 < A n j := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [A]
  | one => norm_num [A]
  | more n h0 h1 =>
    rw [A]
    split <;> positivity

noncomputable def scale (s : ℝ) (n : ℕ) := if n % 2 = 0 then 1 else s

theorem trace_eq {j : ℕ} {s u v : ℝ} (hs : s^2 = j) (hsum : u+v=s)
    (hu : u^2 = s*u+1) (hv : v^2=s*v+1) (n : ℕ) :
    u^n+v^n = scale s n * (A n j : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [scale, A]
  | one => simpa [scale, A] using hsum
  | more n h0 h1 =>
    have step : u^(n+2)+v^(n+2) = s*(u^(n+1)+v^(n+1))+(u^n+v^n) := by
      rw [pow_add u n 2, pow_add v n 2, hu, hv, pow_succ u n, pow_succ v n]
      ring
    rw [step, h0, h1, A]
    by_cases he : n%2=0
    · have ho : (n+1)%2 ≠ 0 := by omega
      have he' : (n+2)%2 = 0 := by omega
      simp [scale, he, ho, he']
      rw [← hs]
      ring
    · have he' : (n+1)%2 = 0 := by omega
      have ho : (n+2)%2 ≠ 0 := by omega
      simp [scale, he, he']
      ring

private theorem integral_root {j : ℕ} {s x : ℝ} (hs : s^2=j) (hx : x^2=s*x+1) :
    IsIntegral ℤ x := by
  let P : ℤ[X] := X^4 + (-C ((j:ℤ)+2)*X^2 + 1)
  have hm : P.Monic := by
    apply monic_X_pow_add
    compute_degree <;> norm_num
  refine ⟨P, hm, ?_⟩
  change aeval x P = 0
  simp only [P, map_add, map_pow, aeval_X, map_mul, map_neg, aeval_C, map_one]
  push_cast
  change x^4 + (-((j:ℝ)+2)*x^2+1) = 0
  have h2 : (x^2-1)^2=(j:ℝ)*x^2 := by
    rw [show x^2-1 = s*x by linarith, mul_pow, hs]
  nlinarith only [h2]

theorem roots (j : ℕ) (hj : 0 < j) :
    ∃ s u v : ℝ, 0 < s ∧ s^2 = j ∧ u+v=s ∧ u^2=s*u+1 ∧ v^2=s*v+1 ∧
      v ≠ 0 ∧ IsIntegral ℤ v ∧ IsIntegral ℤ (u/v) := by
  let s := Real.sqrt j
  let d := Real.sqrt ((j:ℝ)+4)
  let u := (s+d)/2
  let v := (s-d)/2
  have hs : s^2 = j := Real.sq_sqrt (Nat.cast_nonneg j)
  have hd : d^2 = (j:ℝ)+4 := Real.sq_sqrt (by positivity)
  have hu : u^2=s*u+1 := by dsimp [u]; nlinarith only [hs,hd]
  have hv : v^2=s*v+1 := by dsimp [v]; nlinarith only [hs,hd]
  have huv : u*v = -1 := by dsimp [u,v]; nlinarith only [hs,hd]
  have hn : v ≠ 0 := by intro h; rw [h, mul_zero] at huv; norm_num at huv
  have hq : u/v = -(u^2) := (div_eq_iff hn).2 (by
    calc
      u = -u * (u*v) := by rw [huv]; ring
      _ = _ := by ring)
  refine ⟨s,u,v,Real.sqrt_pos.2 (by exact_mod_cast hj),hs,?_,hu,hv,hn,integral_root hs hv,?_⟩
  · dsimp [u,v]; ring
  · rw [hq]
    exact ((integral_root hs hu).pow 2).neg

end ArrayRoots

namespace ArrayTower
open OMA.S_oeis_a192062 ArrayCyclotomic ArrayRoots

private noncomputable def layer (j : ℕ) (u v : ℝ) : ℕ → ℕ → ℝ
  | 0, n => A n j
  | k+1, n => factor u v (k+2) n

private theorem positiveColumn (j : ℕ) (hj : 0 < j) :
    ∃ L : ℕ → ℕ → ℤ, (∀ n, L 0 n = A n j) ∧
      ∀ k n, L k (primeAt (k+1)*n) = L k n * L (k+1) n := by
  obtain ⟨s,u,v,hs,hsq,hsum,hu,hv,hv0,hvi,hqi⟩ := roots j hj
  have tr := trace_eq hsq hsum hu hv
  have step (k n : ℕ) :
      layer j u v k (primeAt (k+1)*n) = layer j u v k n * layer j u v (k+1) n := by
    cases k with
    | zero =>
      have e := factor_step u v 1 n
      rw [show primeAt 1 = 3 from Nat.nth_prime_one_eq_three, factor_one hv0, factor_one hv0,
        tr, tr] at e
      have hs' : scale s (3*n) = scale s n := by
        unfold scale
        rw [show (3*n)%2 = n%2 by omega]
      have hn : 0 < scale s n := by unfold scale; split <;> positivity
      rw [hs'] at e
      change (A (primeAt 1*n) j : ℝ) = (A n j : ℝ) * factor u v 2 n
      rw [show primeAt 1 = 3 from Nat.nth_prime_one_eq_three]
      apply (mul_left_cancel₀ (ne_of_gt hn))
      simpa only [mul_assoc] using e
    | succ k => exact factor_step u v (k+2) n
  have cert : ∀ k n, ∃ z : ℤ, (z : ℝ) = layer j u v k n ∧ 0 < z := by
    intro k
    induction k with
    | zero => intro n; exact ⟨A n j, rfl, A_pos n j⟩
    | succ k ih =>
      intro n
      obtain ⟨a, ha, hpa⟩ := ih (primeAt (k+1)*n)
      obtain ⟨b, hb, hpb⟩ := ih n
      have eq : (a:ℝ) = b * layer j u v (k+1) n := by rw [ha, hb, step]
      obtain ⟨z,hz⟩ := int_of_quotient (factor_integral hvi hqi (k+2) n) hpb eq
      refine ⟨z,hz,?_⟩
      change (z:ℝ) = layer j u v (k+1) n at hz
      rw [← hz] at eq
      have haz : (0:ℝ) < a := by exact_mod_cast hpa
      have hbz : (0:ℝ) < b := by exact_mod_cast hpb
      rw [eq] at haz
      have hz' : (0:ℝ) < z := (mul_pos_iff_of_pos_left hbz).mp haz
      exact_mod_cast hz'
  choose L hL hp using cert
  refine ⟨L,?_,?_⟩
  · intro n
    have h : (L 0 n : ℝ) = (A n j : ℝ) := hL 0 n
    exact_mod_cast h
  · intro k n
    have e := step k n
    rw [← hL, ← hL, ← hL] at e
    exact_mod_cast e

private theorem A_zero (m : ℕ) : A (2*m) 0 = 2 ∧ A (2*m+1) 0 = (2*m+1:ℕ) := by
  induction m with
  | zero => norm_num [A]
  | succ m ih =>
    have ha : A (2*m+2) 0 = 2 := by rw [A]; simp [ih.1]
    constructor
    · exact ha
    · change A ((2*m+1)+2) 0 = _
      rw [A]
      simp [ih.2, ha]
      omega

private def zeroLayer : ℕ → ℕ → ℤ
  | 0, n => A n 0
  | 1, n => if n % 2 = 0 then 1 else 3
  | _+2, _ => 1

private theorem zeroColumn :
    ∃ L : ℕ → ℕ → ℤ, (∀ n, L 0 n = A n 0) ∧
      ∀ k n, L k (primeAt (k+1)*n) = L k n * L (k+1) n := by
  refine ⟨zeroLayer, fun _ => rfl, ?_⟩
  intro k n
  match k with
  | 0 =>
    change A (primeAt 1*n) 0 = A n 0 * (if n%2=0 then 1 else 3)
    rw [show primeAt 1=3 from Nat.nth_prime_one_eq_three]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [show 3*(2*m) = 2*(3*m) by omega, (A_zero _).1, (A_zero _).1]
      simp
    · rw [show 3*(2*m+1) = 2*(3*m+1)+1 by omega, (A_zero _).2, (A_zero _).2]
      simp
      ring
  | 1 =>
    have hlt : 2 < primeAt 2 := calc
      2 = primeAt 0 := Nat.nth_prime_zero_eq_two.symm
      _ < primeAt 2 := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0<2 by decide)
    have ho := (Nat.prime_nth_prime 2).odd_of_ne_two (ne_of_gt hlt)
    have hm : (primeAt 2*n)%2=n%2 := by
      rw [Nat.mul_mod, show primeAt 2 % 2=1 from Nat.odd_iff.mp ho]
      simp
    simp [zeroLayer, hm]
  | k+2 => simp [zeroLayer]

theorem tower :
    ∃ F : ℕ → ℕ → ℕ → ℤ, F 0 = T ∧ F 1 = A ∧
      ∀ k n j : ℕ, F k (Nat.nth Nat.Prime k * n) j = F k n j * F (k + 1) n j := by
  have cols (j : ℕ) : ∃ L : ℕ → ℕ → ℤ, (∀ n, L 0 n = A n j) ∧
      ∀ k n, L k (primeAt (k+1)*n) = L k n * L (k+1) n := by
    cases j with
    | zero => exact zeroColumn
    | succ j => exact positiveColumn _ (Nat.succ_pos _)
  choose L h0 hs using cols
  let F : ℕ → ℕ → ℕ → ℤ
    | 0 => T
    | k+1 => fun n j => L j k n
  refine ⟨F, rfl, funext fun n => funext fun j => h0 j n, ?_⟩
  intro k n j
  cases k with
  | zero =>
    change T (Nat.nth Nat.Prime 0*n) j = T n j * L j 0 n
    rw [Nat.nth_prime_zero_eq_two, h0, ArrayDoubling.doubling]
  | succ k => exact hs j k n

end ArrayTower

theorem OMA.solution : type_of% @OMA.S_oeis_a192062.main := ArrayTower.tower
