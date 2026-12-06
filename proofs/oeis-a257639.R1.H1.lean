import OMAReductions.R_oeis_a257639_R1

-- Credit: @bdharris26. The incidence bounds were also recorded by
-- @seionwon in desk note #1537276.

namespace DistinctPartMoves

open Finset OMA.S_oeis_a257639

private def partitions (n k : ℕ) :=
  (Icc 1 n).powerset.filter fun s => s.card = k ∧ ∑ a ∈ s, a = n

private theorem mem_partitions {n k : ℕ} {s : Finset ℕ} :
    s ∈ partitions n k ↔ s ⊆ Icc 1 n ∧ s.card = k ∧ ∑ a ∈ s, a = n := by
  simp [partitions]

private def increasing (s : Finset ℕ) :=
  s.offDiag.filter fun p => p.1 < p.2

private theorem increasing_twice (s : Finset ℕ) :
    2 * (increasing s).card = s.offDiag.card := by
  have equal : (increasing s).card =
      (s.offDiag.filter (fun p => ¬ p.1 < p.2)).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ h
      simp only [increasing, mem_filter, mem_offDiag] at h
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨h.1.2.1,h.1.1,h.1.2.2.symm⟩, by
        change ¬ b < a
        omega⟩
    · rintro ⟨a,b⟩ h
      simp only [mem_filter, mem_offDiag] at h
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨h.1.2.1,h.1.1,h.1.2.2.symm⟩, by
        change b < a
        omega⟩
    · intros; rfl
    · intros; rfl
  have total := card_filter_add_card_filter_not (s := s.offDiag) (fun p => p.1 < p.2)
  change (increasing s).card + _ = _ at total
  omega

private def merges (s : Finset ℕ) :=
  s.offDiag.filter fun p => p.1 + p.2 ∉ s

private def cuts (s : Finset ℕ) := s.sigma fun c => Ico 1 c

private def splits (s : Finset ℕ) :=
  (cuts s).filter fun p => p.2 ∉ s

private theorem merge_bound {s : Finset ℕ} (hpos : ∀ a ∈ s, 0 < a) :
    s.offDiag.card ≤ 2 * (merges s).card := by
  have bound : (s.offDiag.filter (fun p => p.1 + p.2 ∈ s)).card ≤ (increasing s).card := by
    apply card_le_card_of_injOn (fun p => (p.1,p.1+p.2))
    · rintro ⟨a,b⟩ h
      obtain ⟨⟨ha,hb,hab⟩,hs⟩ := (show (a ∈ s ∧ b ∈ s ∧ a ≠ b) ∧ a+b ∈ s by
        simpa [mem_offDiag] using h)
      have hlt : a < a+b := by have := hpos b hb; omega
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hs,hlt.ne⟩,hlt⟩
    · rintro ⟨a,b⟩ ha ⟨c,d⟩ hb h
      obtain ⟨e,f⟩ := Prod.mk.inj h
      apply Prod.ext <;> dsimp at * <;> omega
  have total := card_filter_add_card_filter_not (s := s.offDiag) (fun p => p.1+p.2 ∈ s)
  have twice := increasing_twice s
  change _ + (merges s).card = _ at total
  omega

private theorem split_bound {s : Finset ℕ} (hpos : ∀ a ∈ s, 1 ≤ a) :
    2 * (splits s).card + s.card * (s.card + 1) ≤ 2 * ∑ a ∈ s, a := by
  have excluded : (increasing s).card ≤ ((cuts s).filter (fun p => p.2 ∈ s)).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => (⟨p.2,p.1⟩ : Σ _ : ℕ, ℕ))
    · rintro ⟨a,c⟩ h
      obtain ⟨⟨ha,hc,_⟩,hac⟩ := (show (a ∈ s ∧ c ∈ s ∧ a ≠ c) ∧ a<c by
        simpa [increasing,mem_offDiag] using h)
      exact mem_filter.mpr ⟨mem_sigma.mpr ⟨hc,mem_Ico.mpr ⟨hpos a ha,hac⟩⟩,ha⟩
    · rintro ⟨a,c⟩ ha ⟨b,d⟩ hb h
      exact Prod.ext (congrArg Sigma.snd h) (congrArg Sigma.fst h)
  have cut_total : (cuts s).card + s.card = ∑ a ∈ s, a := by
    simp only [cuts,card_sigma,Nat.card_Ico]
    rw [sum_tsub_distrib s hpos]
    simp
    have le : s.card ≤ ∑ a ∈ s, a := calc
      _ = ∑ _ ∈ s, 1 := by simp
      _ ≤ _ := sum_le_sum hpos
    omega
  have total := card_filter_add_card_filter_not (s := cuts s) (fun p => p.2 ∈ s)
  change _ + (splits s).card = _ at total
  have twice := increasing_twice s
  rw [offDiag_card] at twice
  rw [Nat.mul_succ]
  omega

private def merged (s : Finset ℕ) (a b : ℕ) :=
  insert (a+b) ((s.erase b).erase a)

private def mergeMap (x : Σ _ : Finset ℕ, ℕ × ℕ) : Σ _ : Finset ℕ, Σ _ : ℕ, ℕ :=
  ⟨merged x.1 x.2.1 x.2.2, x.2.1+x.2.2, x.2.1⟩

private def unmerge (y : Σ _ : Finset ℕ, Σ _ : ℕ, ℕ) : Σ _ : Finset ℕ, ℕ × ℕ :=
  ⟨insert (y.2.1-y.2.2) (insert y.2.2 (y.1.erase y.2.1)), y.2.2, y.2.1-y.2.2⟩

private theorem incidence_bound (n k : ℕ) :
    ((partitions n (k+1)).sigma merges).card ≤ ((partitions n k).sigma splits).card := by
  apply card_le_card_of_injOn mergeMap
  · rintro ⟨s,a,b⟩ hx
    obtain ⟨hs,ha,hb,hab,habs⟩ :
        s ∈ partitions n (k+1) ∧ a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ a+b ∉ s := by
      simpa [merges,mem_offDiag,and_assoc] using hx
    obtain ⟨hsub,hcard,hsum⟩ := mem_partitions.mp hs
    have ha' := (mem_Icc.mp (hsub ha)).1
    have hb' := (mem_Icc.mp (hsub hb)).1
    have hea : a ∈ s.erase b := mem_erase.mpr ⟨hab,ha⟩
    have hf : a+b ∉ (s.erase b).erase a := fun h => habs (mem_of_mem_erase (mem_of_mem_erase h))
    have hsb := add_sum_erase s (fun i => i) hb
    have hsa := add_sum_erase (s.erase b) (fun i => i) hea
    apply mem_sigma.mpr
    constructor
    · apply mem_partitions.mpr
      change insert (a+b) ((s.erase b).erase a) ⊆ Icc 1 n ∧ _ ∧ _
      refine ⟨insert_subset (mem_Icc.mpr ⟨by omega, by omega⟩)
        ((erase_subset ..).trans ((erase_subset ..).trans hsub)), ?_, ?_⟩
      · change (insert (a+b) ((s.erase b).erase a)).card = k
        rw [card_insert_of_notMem hf,card_erase_of_mem hea,card_erase_of_mem hb,hcard]
        have := card_pos.mpr ⟨a,hea⟩
        rw [card_erase_of_mem hb,hcard] at this
        omega
      · change ∑ i ∈ insert (a+b) ((s.erase b).erase a), i = n
        rw [sum_insert hf]
        omega
    · change (⟨a+b,a⟩ : Σ _ : ℕ, ℕ) ∈ splits (merged s a b)
      simp [splits,cuts,merged,ha',show a < a+b by omega,show b ≠ 0 by omega]
  · have inverse (x) (hx : x ∈ (partitions n (k+1)).sigma merges) : unmerge (mergeMap x) = x := by
      obtain ⟨s,a,b⟩ := x
      obtain ⟨_,ha,hb,hab,hs⟩ :
          s ∈ partitions n (k+1) ∧ a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ a+b ∉ s := by
        simpa [merges,mem_offDiag,and_assoc] using hx
      have hea := mem_erase.mpr ⟨hab,ha⟩
      have hf : a+b ∉ (s.erase b).erase a := fun h => hs (mem_of_mem_erase (mem_of_mem_erase h))
      simp [unmerge,mergeMap,merged,erase_insert hf,insert_erase hea,insert_erase hb]
    intro x hx y hy h
    rw [← inverse x hx, ← inverse y hy, h]

private theorem descent (n k : ℕ) (hn : n < k*(k+1)) (hp : 0 < Q n (k+1)) :
    Q n (k+1) < Q n k := by
  classical
  have lower : (k*(k+1)) * (partitions n (k+1)).card ≤
      2 * ((partitions n (k+1)).sigma merges).card := by
    rw [card_sigma,mul_sum]
    calc
      _ = ∑ _ ∈ partitions n (k+1), k*(k+1) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun s hs => by
        obtain ⟨hsub,hc,_⟩ := mem_partitions.mp hs
        have bound := merge_bound (s := s) fun a ha => (mem_Icc.mp (hsub ha)).1
        rw [offDiag_card,hc,Nat.succ_mul] at bound
        omega
  have upper : 2 * ((partitions n k).sigma splits).card ≤
      (2*n-k*(k+1)) * (partitions n k).card := by
    rw [card_sigma,mul_sum]
    calc
      _ ≤ ∑ _ ∈ partitions n k, (2*n-k*(k+1)) := sum_le_sum fun s hs => by
        obtain ⟨hsub,hc,hsum⟩ := mem_partitions.mp hs
        have bound := split_bound (s := s) fun a ha => (mem_Icc.mp (hsub ha)).1
        rw [hc,hsum] at bound
        omega
      _ = _ := by simp [Nat.mul_comm]
  have h := lower.trans ((Nat.mul_le_mul_left 2 (incidence_bound n k)).trans upper)
  change (k*(k+1)) * Q n (k+1) ≤ (2*n-k*(k+1)) * Q n k at h
  by_contra! hc
  have hcoef : 2*n-k*(k+1) < k*(k+1) := by omega
  exact (Nat.mul_lt_mul_of_pos_right hcoef hp).not_ge
    (h.trans (Nat.mul_le_mul_left _ hc))

end DistinctPartMoves

theorem OMA.solution : OMA.R_oeis_a257639_R1.H1 := by
  intro n k hn h hp
  apply DistinctPartMoves.descent n k _ hp
  nlinarith [Nat.zero_le k]
