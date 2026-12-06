import OMAStatements.S_oeis_a371823

-- Credit: @bdharris26. The breadth characterization is due to Bevan,
-- Homberger and Tenner, Theorem 2.22 (arXiv:1608.06931). Its application to
-- this greedy sequence was previously suggested in @blakestone-x's note #579278.

namespace OMA.R_oeis_a371823_R1

open OMA.S_oeis_a371823 Finset

private theorem candidate_perm {n : ℕ} {prev σ : List ℕ} (h : σ ∈ candidates n prev) :
    σ.Perm (n :: prev) := by
  simp only [candidates,List.mem_flatMap,List.mem_map] at h
  obtain ⟨i, _, r, _, rfl⟩ := h
  let s := insertAt i n prev
  have hrot : (s.drop r ++ s.take r).Perm s := by
    simpa only [List.take_append_drop] using
      (List.perm_append_comm : (s.drop r ++ s.take r).Perm (s.take r ++ s.drop r))
  apply hrot.trans
  change (prev.take i ++ n :: prev.drop i).Perm (n :: prev)
  simpa using (List.perm_middle (a := n) (l₁ := prev.take i) (l₂ := prev.drop i))

private theorem next_mem (n : ℕ) (prev : List ℕ) :
    nextRow n prev ∈ candidates n prev := by
  classical
  let C := (candidates n prev).toFinset
  have hc : C.Nonempty := by
    refine ⟨n :: prev, List.mem_toFinset.mpr ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨0, by simp, List.mem_map.mpr ⟨0, ?_, ?_⟩⟩
    · simp [insertAt]
    · simp [insertAt]
  obtain ⟨u, hu, hmax⟩ := exists_max_image C patternDensity hc
  let B := C.filter fun s => patternDensity s = patternDensity u
  have hb : B.Nonempty := ⟨u, mem_filter.mpr ⟨hu,rfl⟩⟩
  let best := B.min' hb
  have best_mem : best ∈ B := min'_mem _ _
  obtain ⟨hC, hval⟩ := mem_filter.mp best_mem
  have optimal : ∀ t ∈ candidates n prev,
      patternDensity t < patternDensity best ∨
      patternDensity t = patternDensity best ∧ ¬ List.Lex (· < ·) t best := by
    intro t ht
    have htC : t ∈ C := List.mem_toFinset.mpr ht
    have le := (hmax t htC).trans_eq hval.symm
    rcases lt_or_eq_of_le le with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have htB : t ∈ B := mem_filter.mpr ⟨htC,h.trans hval⟩
      have hmin : best ≤ t := min'_le _ t htB
      exact fun lex => (not_lt_of_ge hmin) ((List.lt_iff_lex_lt _ _).mpr lex)
  exact (Classical.epsilon_spec (p := fun σ : List ℕ =>
    σ ∈ candidates n prev ∧ ∀ τ ∈ candidates n prev,
      patternDensity τ < patternDensity σ ∨
      patternDensity τ = patternDensity σ ∧ ¬ List.Lex (· < ·) τ σ)
    ⟨best,List.mem_toFinset.mp hC,optimal⟩).1

private theorem next_perm (n : ℕ) {prev : List ℕ} (hp : IsPermOf n prev) :
    IsPermOf (n+1) (nextRow (n+1) prev) := by
  have hh := candidate_perm (next_mem (n+1) prev)
  obtain ⟨hlen, hnodup, hrange⟩ := hp
  have fresh : n+1 ∉ prev := fun h => (by have := (hrange _ h).2; omega)
  refine ⟨by simpa [hlen] using hh.length_eq, hh.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh,hnodup⟩), ?_⟩
  intro x hx
  rcases List.mem_cons.mp (hh.mem_iff.mp hx) with rfl | hx
  · omega
  · have := hrange x hx; omega

private theorem row_perm : ∀ n : ℕ, IsPermOf n (row n)
  | 0 => by simp [row,IsPermOf]
  | 1 => by simp [row,IsPermOf]
  | n+2 => next_perm (n+1) (row_perm (n+1))

private theorem maximal_iff {σ : List ℕ} (hσ : σ.Nodup) (k : ℕ) :
    numPatterns k σ = σ.length.choose k ↔
      ∀ xs ∈ σ.sublistsLen k, ∀ ys ∈ σ.sublistsLen k, SamePattern xs ys → xs = ys := by
  classical
  let rankAt (xs : List ℕ) (i : Fin xs.length) : ℕ :=
    (univ.filter fun j : Fin xs.length => xs.get j < xs.get i).card + 1

  let standard (xs : List ℕ) : List ℕ := List.ofFn (rankAt xs)

  have rank_lt {xs : List ℕ} {i j : Fin xs.length} (h : xs.get i < xs.get j) :
      rankAt xs i < rankAt xs j := by
    apply Nat.add_lt_add_right
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.trans h⟩
    intro he
    have hi : i ∈ univ.filter (fun t : Fin xs.length => xs.get t < xs.get j) :=
      mem_filter.mpr ⟨mem_univ _,h⟩
    rw [← he] at hi
    simp at hi

  have rank_lt_iff {xs : List ℕ} {i j : Fin xs.length} :
      rankAt xs i < rankAt xs j ↔ xs.get i < xs.get j := by
    refine ⟨fun h => ?_,rank_lt⟩
    rcases lt_trichotomy (xs.get i) (xs.get j) with hi | he | hi
    · exact hi
    · exact (h.ne (by unfold rankAt; rw [he])).elim
    · exact (asymm h (rank_lt hi)).elim

  have rank_le {xs : List ℕ} (i : Fin xs.length) : rankAt xs i ≤ xs.length := by
    have h : (univ.filter (fun j : Fin xs.length => xs.get j < xs.get i)) ⊂ univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, ?_⟩
      intro he
      have hi : i ∈ (univ : Finset (Fin xs.length)) := mem_univ _
      rw [← he] at hi
      simp at hi
    simpa [rankAt,Nat.add_one_le_iff] using card_lt_card h

  have standard_perm {xs : List ℕ} (hn : xs.Nodup) :
      IsPermOf xs.length (standard xs) := by
    refine ⟨by simp [standard], ?_, ?_⟩
    · change (List.ofFn (rankAt xs)).Nodup
      rw [List.nodup_ofFn]
      intro i j he
      exact hn.injective_get (le_antisymm
        (le_of_not_gt (fun h => (rank_lt h).ne he.symm))
        (le_of_not_gt (fun h => (rank_lt h).ne he)))
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨by simp [rankAt],rank_le i⟩

  have same_standard (xs : List ℕ) : SamePattern xs (standard xs) := by
    refine ⟨by simp [standard], ?_⟩
    intro i j hi hj
    simpa [standard] using (rank_lt_iff (xs := xs) (i := ⟨i,hi⟩) (j := ⟨j,hj⟩)).symm

  have rank_perm {k : ℕ} {π : List ℕ} (hp : IsPermOf k π) (i : Fin π.length) :
      rankAt π i = π.get i := by
    obtain ⟨hlen, hnodup, hrange⟩ := hp
    have range_eq : π.toFinset = Icc 1 k := by
      apply eq_of_subset_of_card_le
      · intro x hx
        exact mem_Icc.mpr (hrange _ (List.mem_toFinset.mp hx))
      · simp [List.toFinset_card_of_nodup hnodup,hlen]
    let L := univ.filter (fun t : Fin π.length => π.get t < π.get i)
    have hi := hrange _ (List.get_mem π i)
    have himage : L.image π.get = Ico 1 (π.get i) := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        exact mem_Ico.mpr ⟨(hrange _ (List.get_mem π j)).1,(mem_filter.mp hj).2⟩
      · intro hx
        obtain ⟨hx1,hx2⟩ := mem_Ico.mp hx
        have hr : x ∈ π.toFinset := range_eq ▸ mem_Icc.mpr ⟨hx1,hx2.le.trans hi.2⟩
        obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hr)
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hx2⟩,rfl⟩
    have hh := congrArg Finset.card himage
    rw [card_image_of_injective _ hnodup.injective_get,Nat.card_Ico] at hh
    change L.card + 1 = _
    omega

  have rank_map {xs ys : List ℕ} (h : SamePattern xs ys) (i : Fin xs.length) :
      rankAt xs i = rankAt ys (i.cast h.choose) := by
    obtain ⟨hl,ho⟩ := h
    let e := finCongr hl
    let A := univ.filter (fun j : Fin xs.length => xs.get j < xs.get i)
    let B := univ.filter (fun j : Fin ys.length => ys.get j < ys.get (e i))
    have heq : A.image e = B := by
      ext j
      constructor
      · intro hj
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
        exact mem_filter.mpr ⟨mem_univ _,(ho a i a.isLt i.isLt).mp (mem_filter.mp ha).2⟩
      · intro hj
        let a := e.symm j
        have h' : e a = j := e.apply_symm_apply _
        have hb : ys.get (e a) < ys.get (e i) := h' ▸ (mem_filter.mp hj).2
        exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(ho a i a.isLt i.isLt).mpr hb⟩,h'⟩
    have hh := congrArg Finset.card heq
    rw [card_image_of_injective _ e.injective] at hh
    exact congrArg (· + 1) hh

  have standard_eq_of_same {xs ys : List ℕ} (h : SamePattern xs ys) :
      standard xs = standard ys := by
    apply List.ext_getElem (by simpa [standard] using h.choose)
    intro i hi hj
    have hxi : i < xs.length := by simpa [standard] using hi
    simpa [standard] using rank_map h ⟨i,hxi⟩

  have standard_fixed {k : ℕ} {π : List ℕ} (hp : IsPermOf k π) : standard π = π := by
    apply List.ext_getElem (by simp [standard])
    intro i hi hj
    simpa [standard] using rank_perm hp ⟨i,hj⟩

  have same_of_standard_eq {xs ys : List ℕ} (he : standard xs = standard ys) :
      SamePattern xs ys := by
    have hl : xs.length = ys.length := by simpa [standard] using congrArg List.length he
    refine ⟨hl, fun i j hi hj => ?_⟩
    have atIndex (a : Fin xs.length) : rankAt xs a = rankAt ys (a.cast hl) := by
      have ax : a.val < (standard xs).length := by simpa [standard] using a.isLt
      have ay : a.val < (standard ys).length := by simpa [standard,← hl] using a.isLt
      have helem : (standard xs)[a.val] = (standard ys)[a.val] := by simp only [he]
      have hc : a.cast hl = ⟨a.val,hl ▸ a.isLt⟩ := Fin.ext (by simp)
      rw [hc]
      simpa [standard] using helem
    let a : Fin xs.length := ⟨i,hi⟩
    let b : Fin xs.length := ⟨j,hj⟩
    change xs.get a < xs.get b ↔ ys.get (a.cast hl) < ys.get (b.cast hl)
    rw [← rank_lt_iff,← rank_lt_iff,atIndex a,atIndex b]

  have pattern_count {σ : List ℕ} (hσ : σ.Nodup) (k : ℕ) :
      numPatterns k σ = ((σ.sublistsLen k).toFinset.image standard).card := by
    classical
    let parts := (σ.sublistsLen k).toFinset
    have heq : {π : List ℕ | IsPermOf k π ∧ ∃ xs, xs.Sublist σ ∧ SamePattern xs π} =
        (↑(parts.image standard) : Set (List ℕ)) := by
      ext π
      constructor
      · rintro ⟨hp,xs,hsub,hpat⟩
        apply mem_image.mpr
        have hx : xs.length = k := hpat.choose.trans hp.1
        exact ⟨xs, List.mem_toFinset.mpr (List.mem_sublistsLen.mpr ⟨hsub,hx⟩),
          (standard_eq_of_same hpat).trans (standard_fixed hp)⟩
      · intro h
        obtain ⟨xs,hxs,rfl⟩ := mem_image.mp h
        obtain ⟨hsub,hlen⟩ := List.mem_sublistsLen.mp (List.mem_toFinset.mp hxs)
        exact ⟨hlen ▸ standard_perm (hσ.sublist hsub), xs, hsub, same_standard xs⟩
    unfold numPatterns
    rw [heq,Set.ncard_coe_finset]

  let S := (σ.sublistsLen k).toFinset
  have hcard : S.card = σ.length.choose k := by
    rw [List.toFinset_card_of_nodup (List.nodup_sublistsLen k hσ),List.length_sublistsLen]
  rw [pattern_count hσ,← hcard,card_image_iff]
  constructor
  · intro hin xs hx ys hy hxy
    exact hin (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy) (standard_eq_of_same hxy)
  · intro hyp xs hx ys hy hxy
    exact hyp xs (List.mem_toFinset.mp hx) ys (List.mem_toFinset.mp hy) (same_of_standard_eq hxy)

-- Sort two order-isomorphic lists by their common ranks. The permutation r
-- sends lookup indices to rank indices in both increasing embeddings.
private theorem sorted_coordinates {k : ℕ} (u v : Fin k → Fin (k+2))
    (hu : Function.Injective u) (same : ∀ i j, u i < u j ↔ v i < v j) :
    ∃ (s t : Fin k ↪o Fin (k+2)) (r : Equiv.Perm (Fin k)),
      (∀ i, s (r i) = u i) ∧ (∀ i, t (r i) = v i) := by
  classical
  let A := univ.image u
  have ha : A.card = k := by simp [A,card_image_of_injective _ hu]
  let e := A.orderIsoOfFin ha
  let q (i : Fin k) : A := ⟨u i, mem_image_of_mem _ (mem_univ _)⟩
  have hq : Function.Bijective q := by
    constructor
    · exact fun i j h => hu (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,hi⟩ := mem_image.mp hx
      exact ⟨i,Subtype.ext hi⟩
  let r := (Equiv.ofBijective q hq).trans e.symm.toEquiv
  let s := A.orderEmbOfFin ha
  have hs (i : Fin k) : s (r i) = u i := by
    change (e (e.symm (q i))).val = (q i).val
    rw [e.apply_symm_apply]
  have hsv (i : Fin k) : u (r.symm i) = s i := by
    rw [← hs,r.apply_symm_apply]
  let t := OrderEmbedding.ofStrictMono (fun i => v (r.symm i)) (by
    intro i j hij
    apply (same _ _).mp
    rw [hsv,hsv]
    exact s.strictMono hij)
  refine ⟨s,t,r,hs,?_⟩
  intro i
  change v (r.symm (r i)) = v i
  rw [r.symm_apply_apply]

private theorem aligned_embeddings {k : ℕ} (p : Fin (k+2) → Fin (k+2))
    (hp : Function.Injective p) (hd : ∀ i j : Fin (k+2), i ≠ j →
      4 ≤ Nat.dist i.val j.val + Nat.dist (p i).val (p j).val) (f g : Fin k ↪o Fin (k+2))
    (same : ∀ i j, p (f i)<p (f j) ↔ p (g i)<p (g j)) : f = g := by
  classical
  -- A survivor of rank i lies between the old positions i and i+2. Its offset
  -- from i is nondecreasing along the list of survivors.
  let extend {k : ℕ} (f : Fin k ↪o Fin (k+2)) (t : ℕ) : ℕ :=
    if ht : t < k then f ⟨t,ht⟩ else k + 2 + (t-k)

  have extend_strict {k : ℕ} (f : Fin k ↪o Fin (k+2)) : StrictMono (extend f) := by
    apply strictMono_nat_of_lt_succ
    intro t
    by_cases hs : t+1 < k
    · have ht : t < k := by omega
      have hf := f.strictMono (show (⟨t,ht⟩ : Fin k) < ⟨t+1,hs⟩ from by simp)
      simpa [extend,hs,ht] using hf
    · by_cases ht : t < k
      · have hf := (f ⟨t,ht⟩).isLt
        simp only [extend,dif_pos ht,dif_neg hs]
        omega
      · simp only [extend,dif_neg ht,dif_neg hs]
        omega

  let offset {k : ℕ} (f : Fin k ↪o Fin (k+2)) (i : Fin k) :=
    (f i).val - i.val

  have offset_facts {k : ℕ} (f : Fin k ↪o Fin (k+2)) :
      (∀ i : Fin k, (f i).val = i.val + offset f i ∧ offset f i ≤ 2) ∧ Monotone (offset f) := by
    have hsm := extend_strict f
    have eval (i : Fin k) : extend f i.val = (f i).val := by
      unfold extend
      rw [dif_pos i.isLt]
    have eval_top : extend f k = k+2 := by simp [extend]
    have hlo (i : Fin k) : i.val ≤ (f i).val := by
      rw [← eval]
      exact hsm.id_le i.val
    constructor
    · intro i
      have h := hsm.add_le_nat (k-i.val) i.val
      have he : k-i.val+i.val = k := Nat.sub_add_cancel i.isLt.le
      rw [he,eval_top,eval] at h
      have := hlo i
      have := i.isLt
      dsimp [offset]
      omega
    · intro i j hij
      have h := hsm.add_le_nat (j.val-i.val) i.val
      rw [Nat.sub_add_cancel (show i.val ≤ j.val from hij),eval,eval] at h
      have := hlo i
      have := hlo j
      dsimp [offset]
      omega

  have displacement_le {k : ℕ} (f g : Fin k ↪o Fin (k+2)) (i : Fin k) :
      Nat.dist (f i).val (g i).val ≤ 2 := by
    obtain ⟨hf,hf'⟩ := (offset_facts f).1 i
    obtain ⟨hg,hg'⟩ := (offset_facts g).1 i
    unfold Nat.dist
    omega

  -- If two embeddings differ without ever differing by one, neither can have
  -- offset one. Each must therefore skip two consecutive entries.
  have missing_pair {k : ℕ} (f g : Fin k ↪o Fin (k+2))
      (hne : f ≠ g) (hgap : ∀ i, Nat.dist (f i).val (g i).val ≠ 1) :
      ∃ c : ℕ, c ≤ k ∧ ∀ x : Fin (k+2), x ∉ Set.range f ↔ x.val = c ∨ x.val = c+1 := by
    classical
    obtain ⟨hf,mf⟩ := offset_facts f
    obtain ⟨hg,mg⟩ := offset_facts g
    have witness : ∃ j, (f j).val ≠ (g j).val := by
      by_contra! h
      exact hne (RelEmbedding.ext (fun j => Fin.ext (h j)))
    obtain ⟨j,hj⟩ := witness
    have no_one (i : Fin k) : offset f i ≠ 1 := by
      intro hi
      have yi := hf i
      have zi := hg i
      have yj := hf j
      have zj := hg j
      have di := hgap i
      have dj := hgap j
      unfold Nat.dist at di dj
      rcases le_total i j with ij | ji
      · have := mf ij
        have := mg ij
        omega
      · have := mf ji
        have := mg ji
        omega
    let P (t : ℕ) := t=k ∨ ∃ i : Fin k, i.val=t ∧ offset f i=2
    have ex : ∃ t, P t := ⟨k, Or.inl rfl⟩
    let c := Nat.find ex
    have hc : c ≤ k := Nat.find_min' ex (Or.inl rfl)
    have shape (i : Fin k) : (f i).val = if i.val<c then i.val else i.val+2 := by
      obtain ⟨v,hv⟩ := hf i
      have hno := no_one i
      split_ifs with h
      · have h2 : offset f i ≠ 2 := fun e =>
          (Nat.not_le.mpr h) (Nat.find_min' ex (Or.inr ⟨i,rfl,e⟩))
        omega
      · rcases (Nat.find_spec ex : P c) with hc' | ⟨s,hs,hs'⟩
        · have := i.isLt
          omega
        · have hsi : s ≤ i := by change s.val ≤ i.val; omega
          have := mf hsi
          omega
    refine ⟨c,hc,fun x => ?_⟩
    constructor
    · intro h
      by_contra! hbad
      apply h
      by_cases hxc : x.val < c
      · let i : Fin k := ⟨x.val,by omega⟩
        refine ⟨i, Fin.ext ?_⟩
        simpa only [i, if_pos hxc] using shape i
      · have hxt : x.val-2 < k := by have := x.isLt; omega
        let i : Fin k := ⟨x.val-2,hxt⟩
        have hcut : ¬ i.val < c := by dsimp [i]; omega
        refine ⟨i, Fin.ext ?_⟩
        calc
          (f i).val = i.val+2 := (shape i).trans (if_neg hcut)
          _ = x.val := by change x.val-2+2=x.val; omega
    · rintro hx ⟨i,rfl⟩
      have hi := shape i
      split_ifs at hi <;> omega

  by_contra hfg
  obtain ⟨s,t,r,hs,ht⟩ := sorted_coordinates (fun i => p (f i)) (fun i => p (g i))
    (hp.comp f.injective) same
  have hst : s ≠ t := by
    intro he
    apply hfg
    exact RelEmbedding.ext fun i => hp ((hs i).symm.trans (he ▸ ht i))
  have dist_pos (i : Fin k) := displacement_le f g i
  have dist_val (i : Fin k) := displacement_le s t (r i)
  have no_one (i : Fin k) :
      Nat.dist (f i).val (g i).val ≠ 1 ∧ Nat.dist (s (r i)).val (t (r i)).val ≠ 1 := by
    by_cases he : f i = g i
    · have hv : s (r i) = t (r i) := (hs i).trans ((congrArg p he).trans (ht i).symm)
      simp [he,hv]
    · have main := hd (f i) (g i) he
      have val := dist_val i
      have pos := dist_pos i
      rw [← hs i, ← ht i] at main
      omega
  obtain ⟨a,ha,hA⟩ := missing_pair f g hfg fun i => (no_one i).1
  obtain ⟨b,hb,hB⟩ := missing_pair s t hst fun j => by
    simpa using (no_one (r.symm j)).2
  let x : Fin (k+2) := ⟨a,by omega⟩
  let y : Fin (k+2) := ⟨a+1,by omega⟩
  have hx : x ∉ Set.range f := (hA x).mpr (Or.inl rfl)
  have hy : y ∉ Set.range f := (hA y).mpr (Or.inr rfl)
  have map_missing (z : Fin (k+2)) (hz : z ∉ Set.range f) : p z ∉ Set.range s := by
    rintro ⟨j,hj⟩
    have hi := hs (r.symm j)
    rw [r.apply_symm_apply] at hi
    exact hz ⟨r.symm j,hp (hi.symm.trans hj)⟩
  have hxv := (hB (p x)).mp (map_missing x hx)
  have hyv := (hB (p y)).mp (map_missing y hy)
  have hxy : x ≠ y := by intro e; have := congrArg Fin.val e; dsimp [x,y] at this; omega
  have trouble := hd x y hxy
  change 4 ≤ Nat.dist a (a+1) + Nat.dist (p x).val (p y).val at trouble
  unfold Nat.dist at trouble
  omega

private theorem entry_bounds {N : ℕ} {σ : List ℕ} (hσ : IsPermOf N σ) (i : Fin N) :
    1 ≤ σ.getD i 0 ∧ σ.getD i 0 ≤ N := by
  have hi : i.val < σ.length := hσ.1.symm ▸ i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  exact hσ.2.2 _ (List.getElem_mem ..)

/-- For two deletions the breadth-four criterion follows from the offset
argument above, with a shared reordering of the survivor values. -/
theorem two_deletion_count {k : ℕ} {σ : List ℕ} (hσ : IsPermOf (k+2) σ)
    (hd : ∀ i j : Fin (k+2), i ≠ j →
      4 ≤ Nat.dist i.val j.val + Nat.dist (σ.getD i 0) (σ.getD j 0)) : numPatterns k σ = (k+2).choose k := by
  let entry {N : ℕ} {σ : List ℕ} (hσ : IsPermOf N σ) (i : Fin N) : Fin N :=
    ⟨σ.getD i 0 - 1, by have := entry_bounds hσ i; omega⟩

  have entry_succ {N : ℕ} {σ : List ℕ} (hσ : IsPermOf N σ) (i : Fin N) :
      (entry hσ i).val + 1 = σ.getD i 0 := Nat.sub_add_cancel (entry_bounds hσ i).1

  have entry_injective {N : ℕ} {σ : List ℕ} (hσ : IsPermOf N σ) :
      Function.Injective (entry hσ) := by
    intro i j h
    have hi := entry_succ hσ i
    have hj := entry_succ hσ j
    rw [h] at hi
    have lookup (a : Fin N) : σ.getD a 0 = σ.get (a.cast hσ.1.symm) := by
      simpa only [Fin.val_cast] using List.getD_eq_get σ 0 (a.cast hσ.1.symm)
    have hv : σ.get (i.cast hσ.1.symm) = σ.get (j.cast hσ.1.symm) := by
      exact (lookup i).symm.trans ((hi.symm.trans hj).trans (lookup j))
    exact Fin.ext (by simpa using congrArg Fin.val (hσ.2.1.injective_get hv))

  have entry_dist {N : ℕ} {σ : List ℕ} (hσ : IsPermOf N σ) (i j : Fin N) :
      Nat.dist (entry hσ i).val (entry hσ j).val = Nat.dist (σ.getD i 0) (σ.getD j 0) := by
    have := entry_succ hσ i
    have := entry_succ hσ j
    unfold Nat.dist
    omega

  have sublist_places {k : ℕ} {σ xs : List ℕ} (hσ : IsPermOf (k+2) σ)
      (hx : xs.Sublist σ) (hl : xs.length = k) :
      ∃ f : Fin k ↪o Fin (k+2), ∀ i : Fin k,
        (entry hσ (f i)).val+1 = xs.get (i.cast hl.symm) := by
    obtain ⟨a,ha⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hx
    let f := ((Fin.castOrderIso hl.symm).toOrderEmbedding.trans a).trans
      (Fin.castOrderIso hσ.1).toOrderEmbedding
    refine ⟨f,fun i => ?_⟩
    rw [entry_succ hσ,ha]
    let j := a (i.cast hl.symm)
    change σ.getD j.val 0 = σ.get j
    exact List.getD_eq_get σ 0 j

  rw [← hσ.1]
  apply (maximal_iff hσ.2.1 k).mpr
  intro xs hx ys hy same
  obtain ⟨xsub,xlen⟩ := List.mem_sublistsLen.mp hx
  obtain ⟨ysub,ylen⟩ := List.mem_sublistsLen.mp hy
  obtain ⟨f,hf⟩ := sublist_places hσ xsub xlen
  obtain ⟨g,hg⟩ := sublist_places hσ ysub ylen
  have same_val (i j : Fin k) : entry hσ (f i)<entry hσ (f j) ↔
      entry hσ (g i)<entry hσ (g j) := by
    have ord := same.choose_spec i j (xlen.symm ▸ i.isLt) (xlen.symm ▸ j.isLt)
    change xs.get (i.cast xlen.symm) < xs.get (j.cast xlen.symm) ↔
      ys.get (i.cast ylen.symm) < ys.get (j.cast ylen.symm) at ord
    rw [← hf,← hf,← hg,← hg] at ord
    change (entry hσ (f i)).val < (entry hσ (f j)).val ↔
      (entry hσ (g i)).val < (entry hσ (g j)).val
    simpa only [Nat.add_lt_add_iff_right] using ord
  have he := aligned_embeddings _ (entry_injective hσ) (fun i j hij => by
    rw [entry_dist hσ]
    exact hd i j hij) f g same_val
  apply List.ext_getElem (xlen.trans ylen.symm)
  intro i hi hj
  let a : Fin k := ⟨i,xlen ▸ hi⟩
  have h := (hf a).symm.trans (he ▸ hg a)
  exact h

/-- Adjacent positions in every selected row beyond size six have values
separated by at least three. -/
def H1 : Prop := ∀ n : ℕ, 6 < n → ∀ i : ℕ, i+1<n →
  3 ≤ Nat.dist ((row n).getD i 0) ((row n).getD (i+1) 0)

/-- Positions two apart in every such row do not have consecutive values. -/
def H2 : Prop := ∀ n : ℕ, 6 < n → ∀ i : ℕ, i+2<n →
  2 ≤ Nat.dist ((row n).getD i 0) ((row n).getD (i+2) 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a371823.main := by
  intro h₁ h₂ n hn
  let k := n-2
  have hN : k+2 = n := by dsimp [k]; omega
  have hσ : IsPermOf (k+2) (row n) := hN ▸ row_perm n
  have ordered (i j : Fin (k+2)) (hij : i<j) :
      4 ≤ Nat.dist i.val j.val + Nat.dist ((row n).getD i 0) ((row n).getD j 0) := by
    have hpositive : 0 < Nat.dist ((row n).getD i 0) ((row n).getD j 0) := by
      have lookup (a : Fin (k+2)) : (row n).getD a 0 = (row n).get (a.cast hσ.1.symm) := by
        simpa only [Fin.val_cast] using List.getD_eq_get (row n) 0 (a.cast hσ.1.symm)
      have hne : (row n).getD i 0 ≠ (row n).getD j 0 := by
        rw [lookup,lookup]
        intro he
        exact hij.ne (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (hσ.2.1.injective_get he)))
      unfold Nat.dist
      omega
    have jrange := j.isLt
    have ilt : i.val < j.val := hij
    rw [Nat.dist_eq_sub_of_le ilt.le]
    by_cases h1 : i.val+1 = j.val
    · have h := h₁ n hn i (by omega)
      rw [h1] at h
      omega
    by_cases h2 : i.val+2 = j.val
    · have h := h₂ n hn i (by omega)
      rw [h2] at h
      omega
    omega
  have hd : ∀ i j : Fin (k+2), i ≠ j →
      4 ≤ Nat.dist i.val j.val + Nat.dist ((row n).getD i 0) ((row n).getD j 0) := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ordered i j hij
    · rw [Nat.dist_comm i.val j.val,Nat.dist_comm ((row n).getD i 0) ((row n).getD j 0)]
      exact ordered j i hji
  change numPatterns k (row n) = n*(n-1)/2
  calc
    _ = (k+2).choose k := two_deletion_count hσ hd
    _ = n.choose 2 := by
      simpa only [Nat.add_sub_cancel,hN] using (Nat.choose_symm (n := k+2) (k := 2) (by omega))
    _ = _ := Nat.choose_two_right n

end OMA.R_oeis_a371823_R1
