import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1
import Mathlib

/-! An index-one factor-pair completion yields a squarefree prime set with reciprocal mass exactly one plus the inverse product. Korselt excludes divisibility between a member and a predecessor. Even after rounding each reciprocal contribution upward, a set with factor three needs at least 300 members, and the other case needs at least 114. Credit: @bdharris26. -/

/-! A finite reciprocal sieve for pairwise compatible prime factors.
The correction to a common reciprocal tail generalizes the argument in
Vigants' proof of the nine-prime bound, commit 317e80fd92ef11d974cad0082303935f7d2bbf32.
Integer upper bounds keep every finite certificate in natural arithmetic. -/

namespace GiugaReciprocalSieve

open Finset
open scoped BigOperators

private abbrev D : ℕ := 10000

private def guardPrime (present : Bool) (r p : ℕ) : Bool :=
  if present then decide (¬r ∣ p-1) else decide (p ≠ r)

private def trialDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

private def passesTrial (p : ℕ) : Bool :=
  trialDivisors.all (fun r => p == r || !(p % r == 0))

private theorem prime_passes {p : ℕ} (hp : p.Prime) : passesTrial p = true := by
  apply List.all_eq_true.mpr
  intro r hr
  have hrpos : 1 < r := of_decide_eq_true (List.all_eq_true.mp
    (by decide : trialDivisors.all (fun d => decide (1 < d)) = true) r hr)
  by_cases he : p = r
  · simp [he]
  · have hrem : p % r ≠ 0 := by
      intro hz
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with h | h
      · omega
      · exact he h.symm
    simp [hrem]

private def allowed (a b c : Bool) (p : ℕ) : Bool :=
  passesTrial p && decide (2 < p) && guardPrime a 3 p && guardPrime b 5 p &&
    (a || guardPrime c 7 p)

private def cutoff (a : Bool) : ℕ := if a then 3500 else 809
private def minimum (a : Bool) : ℕ := if a then 300 else 114
private def weight (B p : ℕ) : ℕ := D * (B-p) / p + 1

private def correction (a b c : Bool) : ℕ :=
  ∑ p ∈ (range (cutoff a)).filter (fun p => allowed a b c p), weight (cutoff a) p

private def sumTo (a b c : Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumTo a b c i + if allowed a b c i then weight (cutoff a) i else 0

private theorem correction_eq (a b c : Bool) : correction a b c = sumTo a b c (cutoff a) := by
  have h (m : ℕ) : (∑ p ∈ range m, if allowed a b c p then weight (cutoff a) p else 0) =
      sumTo a b c m := by
    induction m with
    | zero => simp [sumTo]
    | succ i ih => rw [sum_range_succ, ih, sumTo]
  rw [correction, sum_filter]
  exact h _

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem certificate (a b c : Bool) :
    (minimum a - 1)*D + correction a b c < D*cutoff a := by
  rw [correction_eq]
  cases a <;> cases b <;> cases c <;> decide +kernel

private theorem guard_mem {s : Finset ℕ} {p : ℕ} (hp : p ∈ s)
    (normal : ∀ r ∈ s, ∀ t ∈ s, ¬r ∣ t-1) (r : ℕ) :
    guardPrime (decide (r ∈ s)) r p = true := by
  by_cases hr : r ∈ s
  · simp [guardPrime, hr, normal r hr p hp]
  · have hne : p ≠ r := fun e => hr (e ▸ hp)
    simp [guardPrime, hr, hne]

private theorem rounded_bound (B p : ℕ) (hp : 0 < p) (hlt : p < B) :
    D*B ≤ (D + weight B p)*p := by
  let A := D*(B-p)
  have hmod := Nat.mod_add_div A p
  have hrem := Nat.mod_lt A hp
  rw [Nat.mul_comm p] at hmod
  have hceil : A ≤ (A/p+1)*p := by
    rw [Nat.add_mul, one_mul]
    omega
  have eq : D*B = D*p + A := by
    dsimp only [A]
    rw [← Nat.mul_add, Nat.add_sub_of_le hlt.le]
  rw [eq, Nat.add_mul]
  exact Nat.add_le_add_left hceil _

theorem lower_bound (s : Finset ℕ) (hprime : ∀ p ∈ s, p.Prime)
    (hodd : 2 ∉ s) (normal : ∀ r ∈ s, ∀ t ∈ s, ¬r ∣ t-1)
    (hmass : 1 < ∑ p ∈ s, (1 : ℚ)/p) :
    (if 3 ∈ s then 300 else 114) ≤ s.card := by
  let a := decide (3 ∈ s)
  let b := decide (5 ∈ s)
  let c := decide (7 ∈ s)
  let B := cutoff a
  let small := (range B).filter (fun p => allowed a b c p)
  have hB : 0 < B := by dsimp only [B, cutoff]; split <;> decide
  have hallow (p : ℕ) (hp : p ∈ s) : allowed a b c p = true := by
    have h2 := (hprime p hp).two_le
    have hne : p ≠ 2 := fun e => hodd (e ▸ hp)
    have hgt : 2 < p := by omega
    simp only [allowed, prime_passes (hprime p hp), hgt, decide_true, a, b, c, guard_mem hp normal,
      Bool.true_and, Bool.or_true]
  have hcap (p : ℕ) (hp : p ∈ s) :
      D*B ≤ (D + if p ∈ small then weight B p else 0)*p := by
    by_cases hlt : p < B
    · have hmem : p ∈ small := mem_filter.mpr ⟨mem_range.mpr hlt, hallow p hp⟩
      rw [if_pos hmem]
      exact rounded_bound B p (hprime p hp).pos hlt
    · have hout : p ∉ small := fun h => hlt (mem_range.mp (mem_filter.mp h).1)
      rw [if_neg hout, add_zero]
      exact Nat.mul_le_mul_left _ (Nat.le_of_not_gt hlt)
  have sumle : ((D*B : ℕ) : ℚ)*(∑ p ∈ s, (1 : ℚ)/p) ≤
      ((∑ p ∈ s, (D + if p ∈ small then weight B p else 0) : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    apply sum_le_sum
    intro p hp
    have hgt : 0 < (p : ℚ) := by exact_mod_cast (hprime p hp).pos
    rw [mul_one_div, div_le_iff₀ hgt]
    exact_mod_cast hcap p hp
  have corrle :
      (∑ p ∈ s, (D + if p ∈ small then weight B p else 0)) ≤ s.card*D + correction a b c := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter]
    apply Nat.add_le_add_left
    exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
      (fun _ _ _ => Nat.zero_le _)
  have hmin : minimum a ≤ s.card := by
    by_contra! h
    have nbound : s.card * D + correction a b c < D * B :=
      lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right D (by omega : s.card ≤ minimum a - 1)) _)
        (certificate a b c)
    have last : ((∑ p ∈ s, (D + if p ∈ small then weight B p else 0) : ℕ) : ℚ) < ((D*B : ℕ) : ℚ) := by
      exact_mod_cast corrle.trans_lt nbound
    have hpos : (0 : ℚ) < ((D*B : ℕ) : ℚ) := by positivity
    linarith [mul_lt_mul_of_pos_left hmass hpos]
  simpa [minimum, a] using hmin

end GiugaReciprocalSieve

namespace GiugaIndexOne

open Finset
open scoped BigOperators

private lemma factor_mass (h : ℕ) (hh : 0 < h) :
    (∑ r ∈ h.primeFactors, (1 : ℚ)/r) = (↑(∑ r ∈ h.primeFactors, h/r) : ℚ)/h := by
  apply (eq_div_iff (by exact_mod_cast hh.ne' : (h : ℚ) ≠ 0)).mpr
  rw [Finset.sum_mul, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrpos := (Nat.prime_of_mem_primeFactors hr).pos
  rw [Nat.cast_div (Nat.dvd_of_mem_primeFactors hr) (by exact_mod_cast hrpos.ne' : (r : ℚ) ≠ 0)]
  ring

theorem normal_of_predecessors (s : Finset ℕ) (hprime : ∀ p ∈ s, p.Prime)
    (hprod : 0 < ∏ p ∈ s, p) (hk : ∀ p ∈ s, p-1 ∣ (∏ r ∈ s, r)-1) :
    ∀ r ∈ s, ∀ t ∈ s, ¬r ∣ t-1 := by
  intro r hr t ht hrt
  have hdiv := dvd_trans hrt (hk t ht)
  have hrdiv := Finset.dvd_prod_of_mem (fun j : ℕ => j) hr
  have h1 : r ∣ 1 := by
    simpa only [Nat.sub_sub_self (by omega : 1 ≤ ∏ j ∈ s, j)] using Nat.dvd_sub hrdiv hdiv
  exact (hprime r hr).not_dvd_one h1

theorem reconstruct (h x y : ℕ) (hh : 1 < h) (hodd : Odd h) (hsf : Squarefree h)
    (L A p q : ℕ) (hL : L = ∑ r ∈ h.primeFactors, h/r) (hA : A + L = h)
    (hApos : 0 < A) (hpA : A*p=x+h) (hqA : A*q=y+h) (hxy : x<y)
    (hfact : x*y+A=h^2) (hp : p.Prime) (hq : q.Prime)
    (hmax : ∀ r ∈ h.primeFactors, r<p)
    (hpy : p-1 ∣ y) (hqx : q-1 ∣ x)
    (hold : h.primeFactors.lcm (fun r => r-1) ∣ h*p*q-1) :
    ∃ s : Finset ℕ, (∀ r ∈ s, r.Prime) ∧ 2 ∉ s ∧
      (∀ r ∈ s, r-1 ∣ (∏ t ∈ s, t)-1) ∧
      (∑ r ∈ s, (1 : ℚ)/r) = 1 + 1/(↑(∏ t ∈ s, t) : ℚ) := by
  have hpq : p<q := by
    by_contra! hle
    have := Nat.mul_le_mul_left A hle
    omega
  have he : A*p*q+1 = h*p+h*q := by
    apply Nat.eq_of_mul_eq_mul_left hApos
    calc A*(A*p*q+1) = (A*p)*(A*q)+A := by ring
         _ = h*(A*p+A*q) := by rw [hpA, hqA]; nlinarith only [hfact]
         _ = A*(h*p+h*q) := by ring
  have eqx : q*x+1 = h*p := by
    nlinarith only [he, congrArg (· * q) hpA]
  have eqy : p*y+1 = h*q := by
    nlinarith only [he, congrArg (p * ·) hqA]
  have dp : p-1 ∣ h*p*q-1 := by
    have eq : h*p*q-1 = p^2*y+(p-1) := by
      have : h*p*q = p^2*y+p := by nlinarith only [congrArg (p * ·) eqy]
      rw [this, Nat.add_sub_assoc hp.one_le]
    rw [eq]
    exact dvd_add (dvd_mul_of_dvd_right hpy _) (dvd_refl _)
  have dq : q-1 ∣ h*p*q-1 := by
    have eq : h*p*q-1 = q^2*x+(q-1) := by
      have : h*p*q = q^2*x+q := by nlinarith only [congrArg (q * ·) eqx]
      rw [this, Nat.add_sub_assoc hq.one_le]
    rw [eq]
    exact dvd_add (dvd_mul_of_dvd_right hqx _) (dvd_refl _)
  let s := insert p (insert q h.primeFactors)
  have hqout : q ∉ h.primeFactors := fun hq' => (hmax _ hq').not_ge hpq.le
  have hpout : p ∉ insert q h.primeFactors := by
    intro hm
    rcases Finset.mem_insert.mp hm with hp' | hph
    · exact hpq.ne hp'
    · exact (hmax p hph).false
  have hprod : (∏ t ∈ s, t) = h*p*q := by
    dsimp only [s]
    rw [prod_insert hpout, prod_insert hqout, Nat.prod_primeFactors_of_squarefree hsf]
    ring
  have hmf := Nat.minFac_prime (by omega : h ≠ 1)
  have hmfm : h.minFac ∈ h.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hmf, Nat.minFac_dvd h, by omega⟩
  have h2p : 2 < p := lt_of_le_of_lt hmf.two_le (hmax _ hmfm)
  have h2h : 2 ∉ h.primeFactors := fun h2 => hodd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h2)
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hp
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hq
    · exact Nat.prime_of_mem_primeFactors hr
  · simp [s, h2p.ne, (h2p.trans hpq).ne, h2h]
  · intro r hr
    rw [hprod]
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact dp
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact dq
    · exact dvd_trans (Finset.dvd_lcm (f := fun t : ℕ => t-1) hr) hold
  · rw [hprod]
    change (∑ r ∈ insert p (insert q h.primeFactors), (1 : ℚ)/r) = _
    rw [sum_insert hpout, sum_insert hqout, factor_mass h (by omega), ← hL]
    have haQ : (A:ℚ)+L=h := by exact_mod_cast hA
    have heQ : (A:ℚ)*p*q+1=(h:ℚ)*p+(h:ℚ)*q := by exact_mod_cast he
    push_cast
    field_simp [show (p:ℚ) ≠ 0 by exact_mod_cast hp.ne_zero,
      show (q:ℚ) ≠ 0 by exact_mod_cast hq.ne_zero,
      show (h:ℚ) ≠ 0 by exact_mod_cast (by omega : h ≠0)]
    linear_combination -heQ + (p:ℚ)*q*haQ

end GiugaIndexOne

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H1_R2

open Finset
open scoped BigOperators

/-- An index-one prime set containing three must clear the 300-factor sieve. -/
def H1 : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → 2 ∉ s → 3 ∈ s → 300 ≤ s.card →
    (∀ p ∈ s, p-1 ∣ (∏ r ∈ s, r)-1) →
    (∑ p ∈ s, (1 : ℚ)/p) ≠ 1 + 1/(↑(∏ r ∈ s, r) : ℚ)

/-- For the other prime sets the exact sieve excludes the first 113 sizes. -/
def H2 : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → 2 ∉ s → 3 ∉ s → 114 ≤ s.card →
    (∀ p ∈ s, p-1 ∣ (∏ r ∈ s, r)-1) →
    (∑ p ∈ s, (1 : ℚ)/p) ≠ 1 + 1/(↑(∏ r ∈ s, r) : ℚ)

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1.H1 := by
  intro withThree withoutThree h x y hh hodd hsf
  let L := ∑ r ∈ h.primeFactors, h/r
  let A := h-L%h
  let p := (x+h)/A
  let q := (y+h)/A
  change L < h → 0 < x → x < y → x < h → x*y+A=h^2 → h<2*A^3 →
    A ∣ x+h → A ∣ y+h → p.Prime → q.Prime → (∀ r ∈ h.primeFactors, r<p) →
    p-1 ∣ y → q-1 ∣ x → ¬(h.primeFactors.lcm (fun r => r-1) ∣ h*p*q-1)
  intro hL _ hxy _ hpair _ hpd hqd hp hq hmax hpy hqx hold
  have hA : A+L=h := by dsimp only [A]; rw [Nat.mod_eq_of_lt hL]; omega
  have hpA : A*p=x+h := Nat.mul_div_cancel' hpd
  have hqA : A*q=y+h := Nat.mul_div_cancel' hqd
  obtain ⟨s, hprime, hoddS, hk, hrec⟩ :=
    GiugaIndexOne.reconstruct h x y hh hodd hsf L A p q rfl hA (by omega) hpA hqA
      hxy hpair hp hq hmax hpy hqx hold
  have hpos : 0 < ∏ r ∈ s, r := prod_pos (fun r hr => (hprime r hr).pos)
  have hmass : 1 < ∑ r ∈ s, (1 : ℚ)/r := by
    rw [hrec]
    have : (0 : ℚ) < ↑(∏ r ∈ s, r) := by exact_mod_cast hpos
    linarith [one_div_pos.mpr this]
  have hbound := GiugaReciprocalSieve.lower_bound s hprime hoddS
    (GiugaIndexOne.normal_of_predecessors s hprime hpos hk) hmass
  by_cases h3 : 3 ∈ s
  · exact (withThree s hprime hoddS h3 (by simpa [h3] using hbound) hk) hrec
  · exact (withoutThree s hprime hoddS h3 (by simpa [h3] using hbound) hk) hrec

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H1_R2
