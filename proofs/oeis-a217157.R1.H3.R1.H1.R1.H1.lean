import OMAReductions.R_oeis_a217157_R1_H3_R1_H1_R1

/-!
For n = 545 + 1000u the five possible residues of n modulo 16384
specify five possibilities for u modulo 2048. Each has fifty lifts modulo
102400. For every lift, a certificate gives an exponent k and adjacent digit
positions i, i+1. Writing n=5m gains k powers of five when passing the
congruence on m to a congruence on n^k.

The digit lemmas come from the merged ancestor `oeis-a217157.R1.H3.R1`.
The factored congruence argument adapts @aniket-yamle's sibling reduction
`oeis-a217157.R1.H3.R1.H2.R1`. The covering below completes the five
classes left by PR #183097. The original conjecture is OEIS A217157.
-/

namespace A217157FiveClasses

open OMA.S_oeis_a217157 (HasRepeatedDigit)
open OMA.R_oeis_a217157_R1_H3_R1 (digit_eq low_digit)

private def checkPair (a code : ℕ) : Bool :=
  let k := code / 16
  let i := code % 16
  let z := (5 * a) ^ k
  decide (1 ≤ k ∧ k ≤ 15 ∧ 10 ^ (i+2) ∣ 5 ^ k * 20480000 ∧
    10 ^ (i+1) ≤ z ∧ z / 10^i % 10 = z / 10^(i+1) % 10)

private theorem pair_sound {a m code : ℕ} (checked : checkPair a code = true)
    (hm : m ≡ a [MOD 20480000]) (ha : a ≤ m) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k) := by
  let k := code / 16
  let i := code % 16
  change decide (_ ∧ _ ∧ _ ∧ _ ∧ _) = true at checked
  obtain ⟨h1,h15,hdiv,hlen,heq⟩ := of_decide_eq_true checked
  have cong : (5*m)^k ≡ (5*a)^k [MOD 10^(i+2)] := by
    rw [mul_pow, mul_pow]
    exact ((hm.pow k).mul_left' (5^k)).of_dvd hdiv
  have hlen' : i+1 < (Nat.digits 10 ((5*m)^k)).length := by
    rw [Nat.lt_digits_length_iff (by decide)]
    exact hlen.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ha) _)
  refine ⟨k,h1,h15,i,hlen',?_⟩
  rw [digit_eq _ _ (by omega), digit_eq _ _ hlen',
    low_digit _ _ (i+2) i cong (by omega), low_digit _ _ (i+2) (i+1) cong (by omega)]
  exact heq

-- The quotient and remainder of each code on division by 16 are k and i.
private def codes : ℕ → List ℕ
  | 44 => [19, 35, 188, 19, 53, 137, 35, 70, 87, 103,
      137, 35, 121, 53, 103, 104, 35, 188, 87, 36,
      53, 35, 19, 87, 103, 19, 35, 188, 19, 53,
      137, 35, 70, 87, 103, 137, 35, 121, 53, 103,
      104, 35, 188, 87, 36, 53, 35, 19, 87, 103]
  | 108 => [87, 36, 53, 35, 19, 87, 103, 19, 35, 120,
      19, 53, 137, 35, 70, 87, 103, 137, 35, 120,
      53, 103, 104, 35, 120, 87, 36, 53, 35, 19,
      87, 103, 19, 35, 120, 19, 53, 137, 35, 70,
      87, 103, 137, 35, 120, 53, 103, 104, 35, 120]
  | 620 => [120, 53, 103, 104, 35, 120, 87, 36, 53, 35,
      19, 87, 103, 19, 35, 120, 19, 53, 137, 35,
      70, 87, 103, 137, 35, 120, 53, 103, 104, 35,
      120, 87, 36, 53, 35, 19, 87, 103, 19, 35,
      120, 19, 53, 137, 35, 70, 87, 103, 137, 35]
  | 1068 => [53, 103, 104, 35, 189, 87, 36, 53, 35, 19,
      87, 103, 19, 35, 205, 19, 53, 137, 35, 70,
      87, 103, 137, 35, 121, 53, 103, 104, 35, 205,
      87, 36, 53, 35, 19, 87, 103, 19, 35, 205,
      19, 53, 137, 35, 70, 87, 103, 137, 35, 121]
  | 1132 => [35, 70, 87, 103, 137, 35, 120, 53, 103, 104,
      35, 120, 87, 36, 53, 35, 19, 87, 103, 19,
      35, 120, 19, 53, 137, 35, 70, 87, 103, 137,
      35, 120, 53, 103, 104, 35, 120, 87, 36, 53,
      35, 19, 87, 103, 19, 35, 120, 19, 53, 137]
  | _ => []

private def checkedRow (b : ℕ) : Prop := ∀ t : Fin 50,
  checkPair (109 + 200*b + 409600*t.val) ((codes b).getD t.val 0) = true

set_option maxRecDepth 8192 in
private theorem rows (b : ℕ) (h : b ∈ ([44,108,620,1068,1132] : List ℕ)) : checkedRow b := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> unfold checkedRow <;> decide +kernel

set_option maxRecDepth 16384 in
private theorem residues : ∀ u : Fin 2048,
    (545+1000*u.val) % 16384 ∈ ([2049,10241,14337,3585,11777] : List ℕ) →
    u.val ∈ ([44,108,620,1068,1132] : List ℕ) := by decide +kernel

theorem solve (n : ℕ) (h545 : n % 1000 = 545)
    (hres : n % 16384 ∈ ([2049,10241,14337,3585,11777] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  let b : Fin 2048 := ⟨n / 1000 % 2048, Nat.mod_lt _ (by decide)⟩
  let t : Fin 50 := ⟨n / 1000 / 2048 % 50, Nat.mod_lt _ (by decide)⟩
  let a := 109 + 200*b.val + 409600*t.val
  let extra := n / 1000 / 2048 / 50
  have small : n = (545 + 1000*b.val) + 16384*(125*(n/1000/2048)) := by
    dsimp [b]; omega
  have same : n % 16384 = (545 + 1000*b.val) % 16384 := by
    conv_lhs => rw [small]
    simp
  have hrow := rows b.val (residues b (same ▸ hres)) t
  have hn : n = 5*(a+20480000*extra) := by dsimp [a,b,t,extra]; omega
  rw [hn]
  exact pair_sound hrow (by change (a+20480000*extra)%20480000 = a%20480000; simp) (by omega)

end A217157FiveClasses

theorem OMA.solution : OMA.R_oeis_a217157_R1_H3_R1_H1_R1.H1 := by
  intro n _ h545 hres
  exact A217157FiveClasses.solve n h545 hres
