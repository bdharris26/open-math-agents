import OMAStatements.S_oeis_a286430

/-!
# The minimum volume around a largest island (A286430)

Craig Knecht's number squares, https://oeis.org/A286430
The formula and generating function are due to Colin Barker.
The range error in the published recurrence was identified in review #163858.
We derive the sequence from the terrain, including attainment and the equality case.
-/

namespace IslandVolume

open OMA.S_oeis_a286430 Finset
open scoped Pointwise

noncomputable section

/-- Removing the outer boundary and the one-cell moat leaves this square. -/
def core (n : ℕ) := square 2 ((n : ℤ) - 2)

def moat (n : ℕ) := inside n \ core n

theorem mem_square {x y a b : ℤ} :
    (x, y) ∈ square a b ↔ (a ≤ x ∧ x ≤ b) ∧ a ≤ y ∧ y ≤ b := by
  simp [square]

theorem core_inside (n : ℕ) : core n ⊆ inside n := by
  rintro ⟨x,y⟩ hp
  simp only [core, inside, mem_square] at hp ⊢
  omega

theorem inside_board (n : ℕ) : inside n ⊆ board n := by
  rintro ⟨x,y⟩ hp
  simp only [inside, board, mem_square] at hp ⊢
  omega

/-- Every cell of the enlarged island belongs to the interior, even at the corners. -/
theorem land_bound {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (hi : Island n H h I W) : I ⊆ core n := by
  have hh : halo I ⊆ inside n := by
    intro p hp
    by_cases hI : p ∈ I
    · exact hi.landInterior hI
    · exact hi.waterInterior (hi.surround (mem_sdiff.mpr ⟨hp, hI⟩))
  rintro ⟨x,y⟩ hp
  have move (t : ℤ) (ht : -1 ≤ t ∧ t ≤ 1) : (x+t,y+t) ∈ inside n :=
    hh (Finset.mem_add.mpr ⟨(x,y), hp, (t,t), mem_square.mpr ⟨ht,ht⟩, rfl⟩)
  have hlo := move (-1) (by decide)
  have hhi := move 1 (by decide)
  simp only [inside, core, mem_square] at hlo hhi ⊢
  omega

theorem room {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (hi : Island n H h I W) : 4 ≤ n := by
  obtain ⟨⟨x,y⟩,hp⟩ := hi.land
  have hx := land_bound hi hp
  simp only [core, mem_square] at hx
  omega

theorem small {n : ℕ} (hn : n < 4) : leastWater n = 0 := by
  have hempty : volumes n = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro v ⟨h,H,I,W,_,hi,_,_⟩
    exact (Nat.not_le_of_lt hn) (room hi)
  rw [leastWater, hempty, Nat.sInf_empty]

/-- Each point of the interior is within one king move of the central square. -/
theorem halo_core {n : ℕ} (hn : 4 ≤ n) : halo (core n) = inside n := by
  ext ⟨x,y⟩
  simp only [halo, Finset.mem_add]
  constructor
  · rintro ⟨⟨a,b⟩, ha, ⟨u,v⟩, hu, he⟩
    simp only [core, inside, mem_square, Prod.mk_add_mk, Prod.mk.injEq] at ha hu he ⊢
    omega
  · intro hp
    let cut (z : ℤ) := max 2 (min z ((n : ℤ) - 2))
    refine ⟨(cut x, cut y), ?_, (x - cut x, y - cut y), ?_, ?_⟩
    · simp only [core, mem_square, cut]
      omega
    · simp only [inside, mem_square, cut] at hp ⊢
      omega
    · simp

theorem board_size (n : ℕ) : (board n).card = (n+1)^2 := by
  simp [board, square, Int.card_Icc, sq]

theorem core_size (n : ℕ) : (core n).card = (n-3)^2 := by
  rw [core, square, card_product, Int.card_Icc, sq]
  congr 1 <;> omega

theorem moat_size {n : ℕ} (hn : 4 ≤ n) : (moat n).card = 4*n - 8 := by
  have ha : (inside n).card = (n-1)^2 := by
    rw [inside, square, card_product, Int.card_Icc, sq]
    congr 1 <;> omega
  have h := card_sdiff_add_card_eq_card (core_inside n)
  rw [core_size, ha] at h
  change (moat n).card + (n-3)^2 = (n-1)^2 at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 4 + k - 3 = k + 1 by omega, show 4 + k - 1 = k + 3 by omega] at h
  rw [show 4 * (4 + k) - 8 = 4*k + 8 by omega]
  nlinarith

/-- Constancy along a row or column, given equality on adjacent cells. -/
theorem along {S : Finset Cell} {f : Cell → Bool}
    (hf : ∀ p ∈ S, ∀ q ∈ S, Rook p q → f p = f q)
    (p : ℤ → Cell) (step : ∀ t, Rook (p t) (p (t+1)))
    {a b : ℤ} (hab : a ≤ b) (hp : ∀ t, a ≤ t → t ≤ b → p t ∈ S) :
    f (p a) = f (p b) := by
  induction b, hab using Int.leInduction with
  | base => rfl
  | succ b hb ih =>
    exact (ih (fun t ht h => hp t ht (by omega))).trans
      (hf _ (hp b hb (by omega)) _ (hp _ (by omega) le_rfl) (step b))

theorem linked_at {S : Finset Cell} {R : Cell → Cell → Prop} (base : Cell)
    (walk : ∀ f : Cell → Bool, (∀ p ∈ S, ∀ q ∈ S, R p q → f p = f q) →
      ∀ p ∈ S, f base = f p) : Linked R S := by
  intro f hf p hp q hq
  exact (walk f hf p hp).symm.trans (walk f hf q hq)

theorem core_connected (n : ℕ) : Linked Near (core n) := by
  apply linked_at (2,2)
  rintro f hf ⟨x,y⟩ hp
  have adj : ∀ p ∈ core n, ∀ q ∈ core n, Rook p q → f p = f q := by
    intro p h1 q h2 h
    apply hf p h1 q h2
    unfold Rook at h
    unfold Near
    omega
  simp only [core, mem_square] at hp
  apply Eq.trans (b := f (x,2))
  · exact along adj (fun t => (t,2)) (fun _ => Or.inr ⟨rfl, Or.inl rfl⟩)
      hp.1.1 (fun t ht h => mem_square.mpr ⟨⟨ht, h.trans hp.1.2⟩, by omega⟩)
  · exact along adj (fun t => (x,t)) (fun _ => Or.inl ⟨rfl, Or.inl rfl⟩)
      hp.2.1 (fun t ht h => mem_square.mpr ⟨hp.1, ht, h.trans hp.2.2⟩)

theorem mem_moat {n : ℕ} {x y : ℤ} : (x,y) ∈ moat n ↔
    (1 ≤ x ∧ x ≤ (n : ℤ)-1) ∧ (1 ≤ y ∧ y ≤ (n : ℤ)-1) ∧
    (x = 1 ∨ x = (n : ℤ)-1 ∨ y = 1 ∨ y = (n : ℤ)-1) := by
  simp only [moat, inside, core, mem_sdiff, mem_square]
  omega

theorem moat_connected (n : ℕ) : Linked Rook (moat n) := by
  apply linked_at (1,1)
  rintro f hf ⟨x,y⟩ hp
  obtain ⟨hx,hy,side⟩ := mem_moat.mp hp
  let b := (n : ℤ) - 1
  have row (y : ℤ) (h : y = 1 ∨ y = b) (x : ℤ) (h' : 1 ≤ x ∧ x ≤ b) :
      f (1,y) = f (x,y) := by
    apply along hf (fun t => (t,y)) (fun _ => Or.inr ⟨rfl, Or.inl rfl⟩) h'.1
    intro t h1 h2
    apply mem_moat.mpr
    dsimp [b] at *
    omega
  have col (x : ℤ) (h : x = 1 ∨ x = b) (y : ℤ) (h' : 1 ≤ y ∧ y ≤ b) :
      f (x,1) = f (x,y) := by
    apply along hf (fun t => (x,t)) (fun _ => Or.inl ⟨rfl, Or.inl rfl⟩) h'.1
    intro t h1 h2
    apply mem_moat.mpr
    dsimp [b] at *
    omega
  by_cases h : x = 1 ∨ x = b
  · exact (row 1 (.inl rfl) x hx).trans (col x h y hy)
  · have h' : y = 1 ∨ y = b := by unfold b at *; omega
    exact (col 1 (.inl rfl) y hy).trans (row y h' x hx)

/-- Any enumeration suffices. Its zero-based indices are used only on S. -/
def index (S : Finset Cell) (p : Cell) : ℕ :=
  if hp : p ∈ S then (S.equivFin ⟨p,hp⟩).val else 0

theorem index_lt {S : Finset Cell} {p : Cell} (hp : p ∈ S) : index S p < S.card := by
  rw [index, dif_pos hp]
  exact Fin.isLt _

theorem index_inj {S : Finset Cell} {p q : Cell} (hp : p ∈ S) (hq : q ∈ S)
    (e : index S p = index S q) : p = q := by
  rw [index, dif_pos hp, index, dif_pos hq] at e
  exact congrArg Subtype.val (S.equivFin.injective (Fin.ext e))

def drain : Cell := (0,1)
def rest (n : ℕ) := (board n \ moat n).erase drain
def level (n : ℕ) := (moat n).card + 1

/-- Put all the lowest heights in the moat. The next one is on the outside edge. -/
def terrain (n : ℕ) (p : Cell) : ℕ :=
  if p ∈ moat n then index (moat n) p + 1
  else if p = drain then level n else level n + 1 + index (rest n) p

theorem drain_out (n : ℕ) : drain ∉ inside n := by
  simp [drain, inside, mem_square]

theorem drain_board {n : ℕ} (hn : 4 ≤ n) : drain ∈ board n := by
  rw [drain, board, mem_square]
  omega

theorem drain_height (n : ℕ) : terrain n drain = level n := by
  have h : drain ∉ moat n := fun hp => drain_out n (sdiff_subset hp)
  simp [terrain, h]

theorem water_low {n : ℕ} {p : Cell} (hp : p ∈ moat n) :
    0 < terrain n p ∧ terrain n p < level n := by
  rw [terrain, if_pos hp, level]
  have := index_lt hp
  omega

theorem bank_high {n : ℕ} {p : Cell} (hp : p ∉ moat n) :
    level n ≤ terrain n p := by
  rw [terrain, if_neg hp]
  split <;> omega

theorem rest_size {n : ℕ} (hn : 4 ≤ n) :
    level n + (rest n).card = (n+1)^2 := by
  have hh : moat n ⊆ board n := sdiff_subset.trans (inside_board n)
  have hd : drain ∈ board n \ moat n := mem_sdiff.mpr
    ⟨drain_board hn, fun h => drain_out n (sdiff_subset h)⟩
  have he := card_sdiff_add_card_eq_card hh
  have hp := card_pos.mpr (show (board n \ moat n).Nonempty from ⟨_, hd⟩)
  rw [board_size] at he
  rw [level, rest, card_erase_of_mem hd]
  omega

theorem terrain_spec {n : ℕ} (hn : 4 ≤ n) : Terrain n (terrain n) := by
  constructor
  · intro p hp
    have size := rest_size hn
    by_cases h : p ∈ moat n
    · obtain ⟨h1,h2⟩ := water_low h
      omega
    by_cases e : p = drain
    · rw [e, drain_height]
      unfold level at *
      omega
    have hr : p ∈ rest n := mem_erase.mpr ⟨e, mem_sdiff.mpr ⟨hp,h⟩⟩
    rw [terrain, if_neg h, if_neg e]
    have := index_lt hr
    omega
  · intro p hp q hq he
    change p ∈ board n at hp
    change q ∈ board n at hq
    by_cases a : p ∈ moat n
    · by_cases b : q ∈ moat n
      · rw [terrain, if_pos a, terrain, if_pos b] at he
        exact index_inj a b (by omega)
      · have := (water_low a).2
        have := bank_high b
        omega
    by_cases b : q ∈ moat n
    · have := bank_high a
      have := (water_low b).2
      omega
    rw [terrain, if_neg a, terrain, if_neg b] at he
    by_cases u : p = drain <;> by_cases v : q = drain
    · exact u.trans v.symm
    · rw [if_pos u, if_neg v] at he
      omega
    · rw [if_neg u, if_pos v] at he
      omega
    · rw [if_neg u, if_neg v] at he
      have pr : p ∈ rest n := mem_erase.mpr ⟨u, mem_sdiff.mpr ⟨hp,a⟩⟩
      have qr : q ∈ rest n := mem_erase.mpr ⟨v, mem_sdiff.mpr ⟨hq,b⟩⟩
      exact index_inj pr qr (by omega)

/-- A largest island is attainable with all the specified physical constraints. -/
theorem build {n : ℕ} (hn : 4 ≤ n) :
    Island n (level n) (terrain n) (core n) (moat n) := by
  refine ⟨⟨(2,2), mem_square.mpr (by omega)⟩, core_inside n, sdiff_subset,
    core_connected n, moat_connected n, ?_, fun _ hp => (water_low hp).2, ?_,
    fun _ _ _ _ _ hq => bank_high hq, ?_⟩
  · intro p hp
    have h : p ∉ moat n := fun h => (mem_sdiff.mp h).2 hp
    have e : p ≠ drain := fun e => drain_out n (e ▸ core_inside n hp)
    rw [terrain, if_neg h, if_neg e]
    omega
  · rw [halo_core hn]
    exact Subset.rfl
  · refine ⟨(1,1), mem_moat.mpr (by omega), drain, drain_board hn,
      Or.inr ⟨rfl, Or.inr rfl⟩, drain_height n, drain, ?_, Relation.ReflTransGen.refl⟩
    exact mem_sdiff.mpr ⟨drain_board hn, drain_out n⟩

theorem largest_eq {n : ℕ} (hn : 4 ≤ n) : largest n = (core n).card := by
  apply IsGreatest.csSup_eq
  refine ⟨Or.inr ⟨_,_,_,_,terrain_spec hn, build hn,rfl⟩, ?_⟩
  rintro v (rfl | ⟨h,H,I,W,_,hi,rfl⟩)
  · exact Nat.zero_le _
  · exact card_le_card (land_bound hi)

/-- Maximizing area determines both the dry and the wet cells uniquely. -/
theorem forced_shape {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (hi : Island n H h I W) (hmax : I.card = largest n) :
    I = core n ∧ W = moat n := by
  have hn := room hi
  have eq : I = core n :=
    eq_of_subset_of_card_le (land_bound hi) (by rw [hmax, largest_eq hn])
  subst I
  refine ⟨rfl, Subset.antisymm ?_ ?_⟩
  · intro p hp
    exact mem_sdiff.mpr ⟨hi.waterInterior hp,
      fun hI => (hi.wet p hp).asymm (hi.dry p hI)⟩
  · have hs := hi.surround
    rw [halo_core hn] at hs
    exact hs

def tri (m : ℕ) := ∑ i ∈ Icc 1 m, i

theorem twice_tri (m : ℕ) : 2 * tri m = m * (m+1) := by
  have h := sum_range_id_mul_two (m+1)
  have e : range (m+1) = insert 0 (Icc 1 m) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [e, sum_insert (by simp), zero_add, Nat.add_sub_cancel] at h
  rw [mul_comm, tri, h, mul_comm]

/-- Replacing a missing depth in 1,...,m by anything outside costs at least one. -/
theorem distinct_positive {s : Finset ℕ} (pos : ∀ x ∈ s, 0 < x) :
    tri s.card + (s \ Icc 1 s.card).card ≤ ∑ x ∈ s, x := by
  let r := Icc 1 s.card
  have card : r.card = s.card := by simp [r]
  have small := sum_le_card_nsmul (r \ s) (fun x => x) s.card
    (fun _ hx => (mem_Icc.mp (mem_sdiff.mp hx).1).2)
  have big := card_nsmul_le_sum (s \ r) (fun x => x) (s.card+1) (by
    intro x hx
    obtain ⟨hs,hr⟩ := mem_sdiff.mp hx
    have := pos x hs
    simp only [r, mem_Icc] at hr
    omega)
  rw [smul_eq_mul, card_sdiff_comm card] at small
  rw [smul_eq_mul, mul_add, mul_one] at big
  have hr := sum_sdiff (f := fun x : ℕ => x) (show s ∩ r ⊆ r from inter_subset_right)
  have hs := sum_sdiff (f := fun x : ℕ => x) (show s ∩ r ⊆ s from inter_subset_left)
  rw [show r \ (s ∩ r) = r \ s by ext; simp] at hr
  rw [show s \ (s ∩ r) = s \ r by ext; simp] at hs
  change (∑ x ∈ r, x) + (s \ r).card ≤ ∑ x ∈ s, x
  omega

def depths (h : Cell → ℕ) (H : ℕ) (W : Finset Cell) := W.image (fun p => H - h p)

theorem depth_data {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (ht : Terrain n h) (hi : Island n H h I W) :
    (depths h H W).card = W.card ∧
    (∀ d ∈ depths h H W, 0 < d) ∧
    (∑ d ∈ depths h H W, d) = volume h H W := by
  have inj : Set.InjOn (fun p => H - h p) (W : Set Cell) := by
    intro p hp q hq he
    apply ht.inj (inside_board n (hi.waterInterior hp)) (inside_board n (hi.waterInterior hq))
    have hp' := hi.wet p hp
    have hq' := hi.wet q hq
    dsimp at he
    omega
  refine ⟨card_image_of_injOn inj, ?_, sum_image inj⟩
  intro d hd
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  exact Nat.sub_pos_of_lt (hi.wet p hp)

/-- The lower bound works for any island. Equality characterizes its depth set. -/
theorem volume_bound {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (ht : Terrain n h) (hi : Island n H h I W) :
    tri W.card ≤ volume h H W ∧
      (volume h H W = tri W.card ↔ depths h H W = Icc 1 W.card) := by
  obtain ⟨hc,hp,hs⟩ := depth_data ht hi
  have hle := distinct_positive hp
  rw [hc, hs] at hle
  refine ⟨by omega, ?_, ?_⟩
  · intro eq
    have hem : (depths h H W \ Icc 1 W.card).card = 0 := by omega
    exact eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hem))
      (by simp [hc])
  · intro eq
    rw [← hs, eq]
    rfl

theorem build_volume {n : ℕ} (hn : 4 ≤ n) :
    volume (terrain n) (level n) (moat n) = tri (moat n).card := by
  apply (volume_bound (terrain_spec hn) (build hn)).2.mpr
  apply eq_of_subset_of_card_le
  · intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    obtain ⟨ha,hb⟩ := water_low hp
    apply mem_Icc.mpr
    unfold level at *
    omega
  · rw [(depth_data (terrain_spec hn) (build hn)).1]
    simp

theorem optimum {n : ℕ} (hn : 4 ≤ n) :
    IsLeast (volumes n) (tri (moat n).card) := by
  refine ⟨⟨_,_,_,_,terrain_spec hn, build hn, (largest_eq hn).symm,
    (build_volume hn).symm⟩, ?_⟩
  rintro v ⟨h,H,I,W,ht,hi,hm,rfl⟩
  rw [← (forced_shape hi hm).2]
  exact (volume_bound ht hi).1

/-- The complete equality case, for any admissible terrain and island. -/
theorem optimal_iff {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (ht : Terrain n h) (hi : Island n H h I W) :
    (I.card = largest n ∧ volume h H W = leastWater n) ↔
      (I = core n ∧ W = moat n ∧ depths h H W = Icc 1 (4*n-8)) := by
  have hn := room hi
  constructor
  · rintro ⟨hm,hv⟩
    obtain ⟨hI,hW⟩ := forced_shape hi hm
    subst W
    rw [leastWater, (optimum hn).csInf_eq] at hv
    exact ⟨hI,rfl, by rw [← moat_size hn]; exact (volume_bound ht hi).2.mp hv⟩
  · rintro ⟨rfl,rfl,hd⟩
    refine ⟨(largest_eq hn).symm, ?_⟩
    rw [leastWater, (optimum hn).csInf_eq]
    exact (volume_bound ht hi).2.mpr (by rw [moat_size hn]; exact hd)

theorem formula (n : ℕ) (hn : 4 ≤ n) :
    (leastWater n : ℤ) = 8*(n:ℤ)^2 - 30*n + 28 := by
  have e := twice_tri (moat n).card
  rw [← (optimum hn).csInf_eq, moat_size hn] at e
  have eq := congrArg (fun x : ℕ => (x : ℤ)) e
  push_cast [Nat.cast_sub (show 8 ≤ 4*n by omega)] at eq
  unfold leastWater
  linarith

/-- The three nonzero third differences also identify every exceptional index. -/
theorem differences (n : ℕ) :
    (leastWater n : ℤ) - 3 * leastWater (n-1) + 3 * leastWater (n-2) - leastWater (n-3) =
    (if n = 4 then 36 else 0) - (if n = 5 then 30 else 0) + (if n = 6 then 10 else 0) := by
  by_cases hn : 7 ≤ n
  · rw [formula n (by omega), formula (n-1) (by omega), formula (n-2) (by omega),
      formula (n-3) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n)]
    ring
  · have h0 := small (n := 0) (by decide)
    have h1 := small (n := 1) (by decide)
    have h2 := small (n := 2) (by decide)
    have h3 := small (n := 3) (by decide)
    have h4 := formula 4 (by decide)
    have h5 := formula 5 (by decide)
    have h6 := formula 6 (by decide)
    have h : n ≤ 6 := by omega
    interval_cases n <;> norm_num [h0,h1,h2,h3,h4,h5,h6]

theorem recurrence (n : ℕ) (hn : 6 < n) :
    (leastWater n : ℤ) = 3 * (leastWater (n-1) : ℤ) - 3 * (leastWater (n-2) : ℤ) +
      leastWater (n-3) := by
  have h := differences n
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h
  linarith

open PowerSeries

theorem generating_function :
    series leastWater * (1-X)^3 = 2*X^4*(18-15*X+5*X^2) := by
  let A := series leastWater
  have den : A * (1-X)^3 =
      A - C (3:ℤ) * (A * X^1) + C (3:ℤ) * (A * X^2) - A * X^3 := by
    simp only [map_ofNat]
    ring
  have num : (2*X^4*(18-15*X+5*X^2) : Series) =
      C (36:ℤ) * X^4 - C (30:ℤ) * X^5 + C (10:ℤ) * X^6 := by
    simp only [map_ofNat]
    ring
  change A * (1-X)^3 = _
  rw [den, num]
  ext n
  simp only [map_add, map_sub, coeff_C_mul]
  simp only [coeff_mul_X_pow', coeff_X_pow, A, series, coeff_mk]
  have offset (k : ℕ) :
      (if k ≤ n then (leastWater (n-k) : ℤ) else 0) = (leastWater (n-k) : ℤ) := by
    split
    · rfl
    · rw [show n - k = 0 by omega, small (n := 0) (by decide), Nat.cast_zero]
  simp only [offset, mul_ite, mul_one, mul_zero]
  exact differences n

/-- All three claims with the corrected starting index, proved from the grid rules. -/
theorem corrected :
    (∀ n : ℕ, 4 ≤ n → (leastWater n : ℤ) = 8*(n:ℤ)^2-30*n+28) ∧
    (∀ n : ℕ, 6 < n → (leastWater n:ℤ) =
      3*(leastWater (n-1):ℤ)-3*(leastWater (n-2):ℤ)+leastWater (n-3)) ∧
    (series leastWater*(1-X)^3 = 2*X^4*(18-15*X+5*X^2)) :=
  ⟨formula, recurrence, generating_function⟩

end
end IslandVolume

open OMA.S_oeis_a286430 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286430.main) := by
  intro h
  have f := IslandVolume.corrected.1 4 (by decide)
  have r := h.2.1 4 (by decide)
  norm_num [IslandVolume.small (n := 3) (by decide),
    IslandVolume.small (n := 2) (by decide), IslandVolume.small (n := 1) (by decide)] at f r
  omega
