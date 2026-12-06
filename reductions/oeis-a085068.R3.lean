import OMAStatements.S_oeis_a085068

/-!
# Two progression tests for A085068

Write F(x) = ceil(4x/3). If an orbit has no multiple of three, consecutive
residues can only be 1 and 2. The patterns 211 and 122 put the middle value
in the classes 7 and 26 modulo 36, respectively. Avoiding both patterns
therefore forces a constant tail or a permanently alternating tail.

A constant tail makes x+2 or x+1 scale by 4/3. For an alternating tail,
7x+11 or 7x+10 scales by 16/9 every two steps. Neither can happen
indefinitely for a positive integer, by coprime divisibility.

The conversion from the rational recurrence to the integer map below is
from @Maticfu's reduction #172151, reproduced to keep the two routes independent.
Source: https://oeis.org/A085068 and https://arxiv.org/abs/math/0309389.
-/

namespace OMA.R_oeis_a085068_R3

open OMA.S_oeis_a085068

private lemma no_scaling {a b : ℕ} {z : ℕ → ℕ} (ha : 2 ≤ a) (hc : a.Coprime b)
    (hz : 0 < z 0) (h : ∀ i, a * z (i+1) = b * z i) : False := by
  have scaled (k : ℕ) : a^k*z k = b^k*z 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        a^(k+1)*z (k+1) = a^k * (a*z (k+1)) := by rw [pow_succ, Nat.mul_assoc]
        _ = a^k * (b*z k) := by rw [h]
        _ = b * (a^k*z k) := by ring
        _ = b^(k+1)*z 0 := by rw [ih, pow_succ]; ring
  have dvd (k : ℕ) : a^k ∣ z 0 := by
    apply ((hc.pow_left k).pow_right k).dvd_of_dvd_mul_left
    exact ⟨z k, (scaled k).symm⟩
  have bound := Nat.le_of_dvd hz (dvd (z 0))
  exact (Nat.lt_of_lt_of_le (show z 0 < 2^(z 0) from Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left ha (z 0))).not_ge bound

private lemma not_constant (x r : ℕ) (hr : r = 1 ∨ r = 2)
    (hc : ∀ j : ℕ, (fun x : ℕ => (4*x+2)/3)^[j] x % 3 = r) : False := by
  rcases hr with rfl | rfl
  · apply no_scaling (z := fun j => (fun x : ℕ => (4*x+2)/3)^[j] x + 2) (a := 3) (b := 4) (by decide) (by decide) (by simp)
    intro j
    rw [Function.iterate_succ_apply']
    have := hc j
    try dsimp only
    omega
  · apply no_scaling (z := fun j => (fun x : ℕ => (4*x+2)/3)^[j] x + 1) (a := 3) (b := 4) (by decide) (by decide) (by simp)
    intro j
    rw [Function.iterate_succ_apply']
    have := hc j
    try dsimp only
    omega

private lemma switch_again (x : ℕ) (h0 : x%3 ≠ 0) (h1 : (fun x : ℕ => (4*x+2)/3) x%3 ≠ 0)
    (h2 : (fun x : ℕ => (4*x+2)/3) ((fun x : ℕ => (4*x+2)/3) x)%3 ≠ 0) (hs : x%3 ≠ (fun x : ℕ => (4*x+2)/3) x%3)
    (h7 : (fun x : ℕ => (4*x+2)/3) x%36 ≠ 7) (h26 : (fun x : ℕ => (4*x+2)/3) x%36 ≠ 26) : (fun x : ℕ => (4*x+2)/3) x%3 ≠ (fun x : ℕ => (4*x+2)/3) ((fun x : ℕ => (4*x+2)/3) x)%3 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 27 ∧ x = 27*q+r :=
    ⟨x/27, x%27, Nat.mod_lt _ (by decide), (Nat.div_add_mod x 27).symm⟩
  try dsimp only at *
  interval_cases r <;> omega

private lemma no_alternation (a : ℕ → ℕ) (hs : ∀ i, a (i+1) = (fun x : ℕ => (4*x+2)/3) (a i))
    (hn : ∀ i, a i % 3 ≠ 0) (hd : ∀ i, a i % 3 ≠ a (i+1) % 3) : False := by
  have period (i : ℕ) : a (i+2)%3 = a i%3 := by
    have := hn i
    have := hn (i+1)
    have := hn (i+2)
    have := hd i
    have : a (i+1)%3 ≠ a (i+2)%3 := hd (i+1)
    omega
  have even (k : ℕ) : a (2*k)%3 = a 0%3 := by
    induction k with
    | zero => simp
    | succ k ih => simpa only [Nat.mul_succ] using (period (2*k)).trans ih
  have pair (k : ℕ) : 9*a (2*k+2) = 16*a (2*k) + (if a 0%3=1 then 11 else 10) := by
    have h0 := hn (2*k)
    have h1 := hn (2*k+1)
    have hne := hd (2*k)
    have e := even k
    have s0 := hs (2*k)
    have s1 : a (2*k+2) = (fun x : ℕ => (4*x+2)/3) (a (2*k+1)) := hs (2*k+1)
    try dsimp only at s0 s1
    split <;> omega
  let c := if a 0%3=1 then 11 else 10
  apply no_scaling (z := fun k => 7*a (2*k)+c) (a := 9) (b := 16) (by decide) (by decide)
  · dsimp only [c]
    split <;> omega
  · intro k
    rw [Nat.mul_succ]
    have h : 9*a (2*k+2) = 16*a (2*k)+c := pair k
    omega

private lemma hit_or_switch_class (n : ℕ) :
    ∃ j : ℕ, ((fun x : ℕ => (4*x+2)/3)^[j] n)%3=0 ∨ ((fun x : ℕ => (4*x+2)/3)^[j] n)%36=7 ∨ ((fun x : ℕ => (4*x+2)/3)^[j] n)%36=26 := by
  by_contra! bad
  let a (i : ℕ) := (fun x : ℕ => (4*x+2)/3)^[i] n
  have hs (i : ℕ) : a (i+1) = (fun x : ℕ => (4*x+2)/3) (a i) := Function.iterate_succ_apply' (fun x : ℕ => (4*x+2)/3) i n
  have first : ∃ i : ℕ, a i%3 ≠ a (i+1)%3 := by
    by_contra! same
    have fixed (i : ℕ) : a i%3 = a 0%3 := by
      induction i with
      | zero => rfl
      | succ i hi => exact (same i).symm.trans hi
    apply not_constant n (a 0%3) _ fixed
    have h : a 0%3 ≠ 0 := (bad 0).1
    omega
  obtain ⟨j, hj⟩ := first
  have changed (i : ℕ) : a (j+i)%3 ≠ a (j+i+1)%3 := by
    induction i with
    | zero => simpa using hj
    | succ i hi =>
      have b0 := bad (j+i)
      have b1 := bad (j+i+1)
      have b2 := bad (j+i+2)
      have step0 := hs (j+i)
      have step1 := hs (j+i+1)
      have go := switch_again (a (j+i)) b0.1 (step0 ▸ b1.1) (step0 ▸ step1 ▸ b2.1)
        (step0 ▸ hi) (step0 ▸ b1.2.1) (step0 ▸ b1.2.2)
      change a (j+i+1)%3 ≠ a ((j+i+1)+1)%3
      rw [step1, step0]
      exact go
  apply no_alternation (fun i => a (j+i))
  · intro i; exact hs (j+i)
  · intro i; exact (bad (j+i)).1
  · exact changed

private lemma step_natCast (n : ℕ) :
    step (n : ℚ) = (4 / 3 : ℚ) * (n : ℚ) := by
  unfold step
  have hceil : ⌈(n : ℚ)⌉ = (n : ℤ) := by
    rw [Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [hceil, Int.cast_natCast]

private lemma ceil_four_thirds_nat (x : ℕ) :
    ⌈(4 / 3 : ℚ) * (x : ℚ)⌉ = (((4 * x + 2) / 3 : ℕ) : ℤ) := by
  rw [Int.ceil_eq_iff]
  have hlo : 3 * ((4 * x + 2) / 3) < 4 * x + 3 := by omega
  have hhi : 4 * x ≤ 3 * ((4 * x + 2) / 3) := by omega
  have hlo_q : (3 : ℚ) * (((4 * x + 2) / 3 : ℕ) : ℚ) < 4 * (x : ℚ) + 3 := by
    exact_mod_cast hlo
  have hhi_q : (4 : ℚ) * (x : ℚ) ≤ 3 * (((4 * x + 2) / 3 : ℕ) : ℚ) := by
    exact_mod_cast hhi
  constructor
  · rw [Int.cast_natCast]
    linarith
  · rw [Int.cast_natCast]
    linarith

private lemma step_iterate_succ (n j : ℕ) :
    (step^[j + 1]) (n : ℚ) =
      (4 / 3 : ℚ) * (((fun x : ℕ => (4 * x + 2) / 3)^[j] n : ℕ) : ℚ) := by
  induction j with
  | zero =>
    change step (n : ℚ) = (4 / 3 : ℚ) * (n : ℚ)
    exact step_natCast n
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    unfold step
    rw [ceil_four_thirds_nat, Int.cast_natCast]

private lemma step_iterate_succ_mem_int_iff (n j : ℕ) :
    (∃ m : ℤ, (step^[j + 1]) (n : ℚ) = (m : ℚ)) ↔
      3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] n := by
  rw [step_iterate_succ]
  set c : ℕ := (fun x : ℕ => (4 * x + 2) / 3)^[j] n
  constructor
  · rintro ⟨m, hm⟩
    have hq : ((4 * (c : ℤ) : ℤ) : ℚ) = ((3 * m : ℤ) : ℚ) := by
      push_cast
      linarith
    have hz : (4 : ℤ) * (c : ℤ) = 3 * m := Int.cast_injective hq
    exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  · rintro ⟨q, hq⟩
    refine ⟨4 * (q : ℤ), ?_⟩
    rw [hq]
    push_cast
    ring

private lemma exists_step_mem_int_iff (n : ℕ) :
    (∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (step^[k]) (n : ℚ) = (m : ℚ)) ↔
      ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] n := by
  constructor
  · rintro ⟨k, hk, hm⟩
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
    exact ⟨j, (step_iterate_succ_mem_int_iff n j).mp hm⟩
  · rintro ⟨j, hj⟩
    exact ⟨j + 1, by omega, (step_iterate_succ_mem_int_iff n j).mpr hj⟩

private lemma from_later {n j : ℕ}
    (h : ∃ k, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[k] ((fun x : ℕ => (4*x+2)/3)^[j] n)) :
    ∃ k, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[k] n := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k+j, by simpa only [Function.iterate_add_apply] using hk⟩

/-- Middle values of the residue pattern 2, 1, 1. -/
def H1 : Prop := ∀ t : ℕ, ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*t+7)

/-- Middle values of the residue pattern 1, 2, 2. -/
def H2 : Prop := ∀ t : ℕ, ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*t+26)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085068.main := by
  intro h7 h26 n _
  apply (exists_step_mem_int_iff n).mpr
  obtain ⟨j, h0 | h7' | h26'⟩ := hit_or_switch_class n
  · exact ⟨j, Nat.dvd_iff_mod_eq_zero.mpr h0⟩
  · apply from_later (j := j)
    let y := (fun x : ℕ => (4*x+2)/3)^[j] n
    change y % 36 = 7 at h7'
    change ∃ k, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[k] y
    have eq : 36*(y/36)+7 = y := by omega
    simpa only [eq] using h7 (y/36)
  · apply from_later (j := j)
    let y := (fun x : ℕ => (4*x+2)/3)^[j] n
    change y % 36 = 26 at h26'
    change ∃ k, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[k] y
    have eq : 36*(y/36)+26 = y := by omega
    simpa only [eq] using h26 (y/36)

end OMA.R_oeis_a085068_R3
