import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1
import Mathlib.NumberTheory.Multiplicity

/-!
# Odd powers in the six-integer windows of Erdős problem 891

For `M = 2^a * 3^b`, `a,b` odd, all three windows of the parent hypothesis contain
`M-3`, `M-2`, and `M-1`. A common divisor of the exponents of `M/2` or `M/3`
gives a new prime in the corresponding power minus one. A composite common divisor
of `a` and `b` lets the construction be applied twice to `M-1`.

Credit: @bdharris26. The parent reduction to smooth windows is due to @LordMike.
The factor-count argument on positive shifts in the neighboring branch, by
@rickmanelius and subsequent contributors, is a related approach. Here we apply
the lifting-the-exponent lemma to differences of powers at the three negative shifts.
-/

namespace OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1

open Finset Filter
open scoped ArithmeticFunction.omega

private lemma growth {u d : ℕ} (hu : 2 ≤ u) (hd : 2 ≤ d) :
    d * (u - 1) < u ^ d - 1 := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [pow_two]
    have h := Nat.mul_le_mul_right u hu
    omega
  | succ d hd ih =>
    rw [pow_succ, Nat.succ_mul]
    have hpow : u ≤ u ^ d := Nat.le_self_pow (by omega) u
    have hh := Nat.mul_le_mul_left (u ^ d) hu
    omega

/-- Raising an even base to a nontrivial power brings in at least one new
prime divisor of the base minus one. -/
theorem fresh {u d : ℕ} (hu : 2 ≤ u) (heu : Even u) (hd : 2 ≤ d) :
    ∃ q : ℕ, q.Prime ∧ q ∣ u ^ d - 1 ∧ ¬ q ∣ u - 1 := by
  have hb : 0 < u - 1 := by omega
  have hg := growth hu hd
  by_contra! old
  have bound : u ^ d - 1 ∣ d * (u - 1) := by
    apply (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mp
    intro p
    by_cases hp : p.Prime
    · by_cases dvd : p ∣ u ^ d - 1
      · have hbdiv := old p hp dvd
        have hpu : ¬p ∣ u := by
          intro h
          have hh := Nat.dvd_sub h hbdiv
          have heq : u - (u - 1) = 1 := by omega
          exact hp.not_dvd_one (heq ▸ hh)
        have : Fact p.Prime := ⟨hp⟩
        have odd : Odd p := hp.odd_of_ne_two (fun e => hpu (e ▸ even_iff_two_dvd.mp heu))
        rw [Nat.factorization_mul (by omega : d ≠ 0) hb.ne', Finsupp.add_apply]
        simp only [Nat.factorization_def _ hp]
        have h := padicValNat.pow_sub_pow (x := u) (y := 1) odd (by omega) hbdiv hpu (by omega : d ≠ 0)
        rw [one_pow] at h
        omega
      · simp [Nat.factorization_eq_zero_of_not_dvd dvd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact (not_lt_of_ge (Nat.le_of_dvd (by positivity) bound)) hg

private lemma countThree {m p q r : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (dp : p ∣ m) (dq : q ∣ m) (dr : r ∣ m) : 3 ≤ ω m := by
  have sub : ({p, q, r} : Finset ℕ) ⊆ m.primeFactors := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, dp, hm⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, dq, hm⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr, dr, hm⟩
  have h := Finset.card_le_card sub
  rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset] at *
  simpa [hpq, hpr, hqr] using h

private lemma sharedBase {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (da : d ∣ a) (db : d ∣ b) :
    ∃ u : ℕ, 0 < u ∧ 6 ∣ u ∧ 2^a * 3^b = u^d := by
  obtain ⟨A, rfl⟩ := da
  obtain ⟨B, rfl⟩ := db
  obtain _ | A := A
  · simp at ha
  obtain _ | B := B
  · simp at hb
  refine ⟨2^(A+1) * 3^(B+1), by positivity, ⟨2^A * 3^B, ?_⟩, ?_⟩
  · rw [pow_succ, pow_succ 3]; ring
  · rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm d (A+1), Nat.mul_comm d (B+1)]

private lemma shifted {c u d : ℕ} (hc : c.Prime) (dc : c ∣ 6) (hu : 0 < u) (du : 6 ∣ u)
    (hd : 2 ≤ d) : 3 ≤ ω (c * (u^d - 1)) := by
  have big := Nat.le_of_dvd hu du
  have even : Even u := even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans du)
  obtain ⟨p, hp, pd⟩ := Nat.exists_prime_and_dvd (show u - 1 ≠ 1 by omega)
  obtain ⟨q, hq, qd, newq⟩ := fresh (by omega) even hd
  have pd' := pd.trans (Nat.sub_one_dvd_pow_sub_one u d)
  have hpow := Nat.le_self_pow (by omega : d ≠ 0) u
  have no : ¬c ∣ u^d - 1 := by
    intro h
    have v := Nat.dvd_sub ((dc.trans du).trans (dvd_pow_self u (by omega : d ≠ 0))) h
    have e : u^d - (u^d - 1) = 1 := by omega
    exact hc.not_dvd_one (e ▸ v)
  exact countThree (Nat.mul_ne_zero hc.ne_zero (by omega)) hc hp hq (fun e => no (e ▸ pd'))
    (fun e => no (e ▸ qd)) (fun e => newq (e ▸ pd)) (dvd_mul_right _ _)
    (dvd_mul_of_dvd_right pd' _) (dvd_mul_of_dvd_right qd _)

private lemma nested {u d e : ℕ} (hu : 0 < u) (du : 6 ∣ u) (hd : 2 ≤ d) (he : 2 ≤ e) :
    3 ≤ ω ((u ^ d) ^ e - 1) := by
  have big := Nat.le_of_dvd hu du
  have even : Even u := even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans du)
  have g := Nat.le_self_pow (by omega : d ≠ 0) u
  have g' := Nat.le_self_pow (by omega : e ≠ 0) (u^d)
  obtain ⟨p, hp, pd⟩ := Nat.exists_prime_and_dvd (show u - 1 ≠ 1 by omega)
  have pd' := pd.trans (Nat.sub_one_dvd_pow_sub_one u d)
  obtain ⟨q, hq, qd, nq⟩ := fresh (by omega) even hd
  have ed : Even (u^d) := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp even).trans
    (dvd_pow_self u (by omega : d ≠ 0)))
  obtain ⟨r, hr, rd, nr⟩ := fresh (by omega : 2 ≤ u ^ d) ed he
  have div := Nat.sub_one_dvd_pow_sub_one (u^d) e
  exact countThree (by omega) hp hq hr (fun h => nq (h ▸ pd)) (fun h => nr (h ▸ pd'))
    (fun h => nr (h ▸ qd)) (pd'.trans div) (qd.trans div) rd

private lemma commonOffset {M c : ℕ} (hM : 5 ≤ M) (hc : 1 ≤ c) (small : c ≤ 3)
    (h : 3 ≤ ω (M-c)) : ∀ i : ℕ, 3 ≤ i → i ≤ 5 →
      ∃ m ∈ Ico (M - i) (M - i + 6), 3 ≤ ω m := by
  intro i hi hj
  exact ⟨M-c, mem_Ico.mpr ⟨by omega, by omega⟩, h⟩

/-- On the two boundary rays `M = 2 · 3^b` and `M = 3 · 2^a`, just one exponent varies. -/
def H1 : Prop := ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b →
  M = 2^a * 3^b → Odd a → Odd b → (a = 1 ∨ b = 1) → ∀ i : ℕ, 3 ≤ i → i ≤ 5 →
  ∃ m ∈ Ico (M - i) (M - i + 6), 3 ≤ ω m

/-- For interior exponent pairs, only the pairs without a common divisor at either
adjacent exponent pair and without a composite common divisor at `(a,b)` remain. -/
def H2 : Prop := ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 1 < a → 1 < b →
  M = 2^a * 3^b → Odd a → Odd b → (a-1).Coprime b → a.Coprime (b-1) →
  (¬ ∃ d e : ℕ, 2 ≤ d ∧ 2 ≤ e ∧ d*e ∣ a ∧ d*e ∣ b) → ∀ i : ℕ, 3 ≤ i → i ≤ 5 →
  ∃ m ∈ Ico (M - i) (M - i + 6), 3 ≤ ω m

theorem main : H1 → H2 → OMA.R_Erdos891_erdos_891_variants_case_k_2_R1.H2 := by
  intro rays remaining
  filter_upwards [rays, remaining, eventually_ge_atTop 5] with M hr hs hM
  intro a b ha hb h abodd bbodd
  by_cases edge : a = 1 ∨ b = 1
  · exact hr a b ha hb h abodd bbodd edge
  have ha' : 1 < a := by omega
  have hb' : 1 < b := by omega
  by_cases left : (a-1).Coprime b
  · by_cases right : a.Coprime (b-1)
    · by_cases common : ∃ d e : ℕ, 2 ≤ d ∧ 2 ≤ e ∧ d*e ∣ a ∧ d*e ∣ b
      · obtain ⟨d, e, hd, he, da, db⟩ := common
        obtain ⟨u, hu, du, hpow⟩ := sharedBase ha hb da db
        have hm : M = (u^d)^e := by rw [h, hpow, pow_mul]
        apply commonOffset (c := 1) hM (by decide) (by decide)
        rw [hm]
        exact nested hu du hd he
      · exact hs a b ha' hb' h abodd bbodd left right common
    · let d := a.gcd (b-1)
      have hpos : 0 < d := Nat.gcd_pos_of_pos_left _ ha
      have hd : 2 ≤ d := by
        change ¬d = 1 at right
        omega
      obtain ⟨u, hu, du, huPow⟩ := sharedBase ha (by omega : 0 < b-1)
        (Nat.gcd_dvd_left a (b-1)) (Nat.gcd_dvd_right a (b-1))
      have hm : M = 3 * u^d := by
        calc M = 2^a * 3^((b-1)+1) := by rw [h, Nat.sub_add_cancel (by omega : 1 ≤ b)]
             _ = 3 * (2^a * 3^(b-1)) := by rw [pow_succ]; ring
             _ = _ := by rw [huPow]
      apply commonOffset (c := 3) hM (by decide) (by decide)
      rw [hm, show 3 * u^d - 3 = 3 * (u^d-1) by omega]
      exact shifted Nat.prime_three (by decide) hu du hd
  · let d := (a-1).gcd b
    have hpos : 0 < d := Nat.gcd_pos_of_pos_right _ hb
    have hd : 2 ≤ d := by
      change ¬d = 1 at left
      omega
    obtain ⟨u, hu, du, huPow⟩ := sharedBase (by omega : 0 < a-1) hb
      (Nat.gcd_dvd_left (a-1) b) (Nat.gcd_dvd_right (a-1) b)
    have hm : M = 2 * u^d := by
      calc M = 2^((a-1)+1) * 3^b := by rw [h, Nat.sub_add_cancel (by omega : 1 ≤ a)]
           _ = 2 * (2^(a-1) * 3^b) := by rw [pow_succ]; ring
           _ = _ := by rw [huPow]
    apply commonOffset (c := 2) hM (by decide) (by decide)
    rw [hm, show 2 * u^d - 2 = 2 * (u^d-1) by omega]
    exact shifted Nat.prime_two (by decide) hu du hd

end OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1
