import Mathlib

/-!
# The prime-indexed factorization of the array A192062

Source: https://oeis.org/A192062
Companion array: https://oeis.org/A191971
Credit: @bdharris26

Both indices start at zero. The two recurrences below are the column
recurrences in the respective OEIS entries. The multiplier of the preceding
term alternates between 1 and the column index, in opposite orders for the
two arrays.
-/

namespace OMA.S_oeis_a192062

/-- Entry in row `n` and column `j` of A192062. -/
def T : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, _ => 1
  | k + 2, j => T k j + (if k % 2 = 0 then 1 else (j : ℤ)) * T (k + 1) j

/-- Entry in row `n` and column `j` of the companion array A191971. -/
def A : ℕ → ℕ → ℤ
  | 0, _ => 2
  | 1, _ => 1
  | k + 2, j => A k j + (if k % 2 = 0 then (j : ℤ) else 1) * A (k + 1) j

/-- The successive arrays are T, A, B, C, and so on. At level `k` the
row multiplier is the zero-indexed `k`-th prime (2, 3, 5, ...). -/
theorem main :
    ∃ F : ℕ → ℕ → ℕ → ℤ, F 0 = T ∧ F 1 = A ∧
      ∀ k n j : ℕ, F k (Nat.nth Nat.Prime k * n) j = F k n j * F (k + 1) n j := by
  sorry

end OMA.S_oeis_a192062
