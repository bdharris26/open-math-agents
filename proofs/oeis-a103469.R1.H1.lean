import OMAReductions.R_oeis_a103469_R1

/-!
The odd vertices whose next Collatz step leaves the interval provide distinct
components. The triangle through 1 provides one more. To distinguish these
components, stop the forward map at every exit and at 1.
-/

namespace CollatzIntervalComponents

open OMA.S_oeis_a103469

private def follow (n x : ℕ) : ℕ :=
  if x = 1 then 1 else if n < step x then x else step x

private def hits (f : ℕ → ℕ) (x r : ℕ) : Prop := ∃ j : ℕ, f^[j] x = r

private theorem hits_next {f : ℕ → ℕ} {r : ℕ} (hr : f r = r) (x : ℕ) :
    hits f x r ↔ hits f (f x) r := by
  constructor
  · rintro ⟨j, hj⟩
    cases j with
    | zero =>
      change x = r at hj
      subst x
      exact ⟨0, hr⟩
    | succ j => exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j + 1, hj⟩

private theorem directed_hits {n u v r : ℕ} (hn : 3 < n) (hv : v ≤ n)
    (huv : step u = v) (hr : follow n r = r) :
    hits (follow n) u r ↔ hits (follow n) v r := by
  by_cases hu : u = 1
  · subst u
    have hv' : v = 4 := huv.symm.trans (by decide : step 1 = 4)
    subst v
    have h4 : follow n 4 = 2 := by
      simp [follow, show step 4 = 2 by decide, show ¬ n < 2 by omega]
    have h2 : follow n 2 = 1 := by
      simp [follow, show step 2 = 1 by decide, show ¬ n < 1 by omega]
    have first := hits_next hr 4
    have second := hits_next hr 2
    rw [h4] at first
    rw [h2] at second
    exact (first.trans second).symm
  · have hf : follow n u = v := by simp [follow, hu, huv, not_lt.mpr hv]
    simpa only [hf] using hits_next hr u

private theorem walk_hits {n r : ℕ} (hn : 3 < n) (hr : follow n r = r)
    {u v : Fin n} (walk : (graph n).Walk u v) :
    hits (follow n) (u.val + 1) r ↔ hits (follow n) (v.val + 1) r := by
  induction walk with
  | nil => rfl
  | @cons u v w adj tail ih =>
    apply Iff.trans _ ih
    rcases adj.2 with h | h
    · exact directed_hits hn v.isLt h hr
    · exact (directed_hits hn u.isLt h hr).symm

theorem lower_bound (n : ℕ) (hn : 3 < n) :
    n - (n / 2 + (((n - 1) / 3 + 1) / 2)) + 1 ≤
      Nat.card (graph n).ConnectedComponent := by
  let q := ((n - 1) / 3 + 1) / 2
  let count := n - (n / 2 + q) + 1
  -- Zero represents vertex 1. Positive indices enumerate the escaping odd vertices.
  let point (i : Fin count) : Fin n :=
    ⟨if i.val = 0 then 0 else 2 * (q + i.val - 1), by
      have hi := i.isLt
      dsimp [count, q] at hi ⊢
      split <;> omega⟩
  have injective_point : Function.Injective point := by
    intro i j hij
    have hv := congrArg Fin.val hij
    change (if i.val = 0 then 0 else 2 * (q + i.val - 1)) =
      (if j.val = 0 then 0 else 2 * (q + j.val - 1)) at hv
    apply Fin.ext
    dsimp [q] at hv
    split_ifs at hv <;> omega
  have fixed (i : Fin count) : follow n ((point i).val + 1) = (point i).val + 1 := by
    change follow n ((if i.val = 0 then 0 else 2 * (q + i.val - 1)) + 1) = _
    by_cases hi : i.val = 0
    · simp [point, hi, follow]
    · have hodd : ¬ Even (2 * (q + i.val - 1) + 1) := by simp
      have hout : n < step (2 * (q + i.val - 1) + 1) := by
        simp only [step, if_neg hodd]
        dsimp [q]
        omega
      simp [point, hi, follow, hout]
  let component (i : Fin count) := (graph n).connectedComponentMk (point i)
  have distinct : Function.Injective component := by
    intro i j hij
    obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact hij
    have h := (walk_hits hn (fixed i) walk).mp ⟨0, rfl⟩
    obtain ⟨d, hd⟩ := h
    rw [Function.iterate_fixed (fixed j) d] at hd
    exact injective_point (Fin.ext (by omega))
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective component distinct

end CollatzIntervalComponents

theorem OMA.solution : OMA.R_oeis_a103469_R1.H1 :=
  CollatzIntervalComponents.lower_bound
