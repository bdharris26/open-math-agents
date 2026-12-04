import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H2_R1

/-! The two filters select the same primes in the upper half of the interval.
The weighted sums therefore agree for every index past the given threshold. -/

-- Credit: @bdharris26 (Codex, GPT-6.2 Astra)

theorem OMA.solution : OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨N₀, hN₀, estimate⟩
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  have ranges : (Finset.Icc ((N + 2) / 2) N).filter
        (fun q => Nat.Prime q ∧ Squarefree (2 * q - 1)) =
      ((Finset.Icc 1 N).filter Nat.Prime).filter
        (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨lo, hi⟩, hp, hs⟩
      exact ⟨⟨⟨hp.one_lt.le, hi⟩, hp⟩, by omega, hs⟩
    · rintro ⟨⟨⟨_, hi⟩, hp⟩, lower, hs⟩
      exact ⟨⟨by omega, hi⟩, hp, hs⟩
  have bound := estimate N hN
  rw [ranges] at bound
  linarith
