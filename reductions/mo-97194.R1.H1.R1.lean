import OMAReductions.R_mo_97194_R1

/-!
# Residue directions in circulant tournament decompositions

A step coprime to the order gives a Hamilton cycle by translation. It is therefore
enough to decompose a chosen subset of directions containing all nonunits. Distinct
successors at each vertex and the size of the connection set give the required
number of disjoint factors.

For orders 27, 33, 35 and 49, take the unit 1 and one sign for each pair of nonunit
directions. The tables below give cyclic vertex orders and their inverse position
tables. Each entry occupies six bits, least significant first. The kernel checks
both inverse identities, every edge direction, and distinct successors at each
vertex. Reversing all residues gives the negative-unit cases. The remaining unit
directions can be chosen independently. The numbers of table families before
reflection are 16, 64, 32 and 8, respectively.

For general composite orders the remaining inputs ask for cyclic orderings on a
nonunit-containing set, first for primary moduli and then for a product of two
coprime factors. The latter uses the Chinese remainder equivalence. The prime case
uses the empty subset and adds all unit steps directly.

Source: https://mathoverflow.net/questions/97194
Kelly's conjecture for sufficiently large orders: D. Kühn and D. Osthus,
Advances in Mathematics 237 (2013), 62–146.
Credit: @bdharris26.
-/

namespace OMA.R_mo_97194_R1_H1_R1

open Finset


private theorem translationCycle {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (d : ZMod n) (hd : IsUnit d) :
    (Equiv.addRight d).IsCycle ∧ ∀ x, Equiv.addRight d x ≠ x := by
  have : Fact (1 < n) := ⟨hn⟩
  obtain ⟨u, rfl⟩ := hd
  have hx (x : ZMod n) : Equiv.addRight (u : ZMod n) x ≠ x := by
    simp
  refine ⟨⟨0, hx 0, ?_⟩, hx⟩
  intro x _
  let m := (x * (↑(u⁻¹) : ZMod n)).val
  refine ⟨(m : ℤ), ?_⟩
  change ((Equiv.addRight (u : ZMod n)) ^ m) 0 = x
  have pow_apply (s : ℕ) : ((Equiv.addRight (u : ZMod n)) ^ s) 0 = (s : ZMod n) * ↑u := by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [add_mul]
  rw [pow_apply]
  simp [m, mul_assoc]

private theorem extendPacket {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (D S : Finset (ZMod n)) (hDS : D ⊆ S) (hunits : ∀ d ∈ S, d ∉ D → IsUnit d)
    (hp : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) D) : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) S := by
  classical
  obtain ⟨q,hq,hD,hinj⟩ := hp
  let f (i : S) : Equiv.Perm (ZMod n) :=
    if h : i.val ∈ D then q ⟨i.val,h⟩ else Equiv.addRight i.val
  refine ⟨f,?_,?_,?_⟩
  · intro i
    dsimp [f]
    split
    · exact hq _
    · exact translationCycle hn _ (hunits i i.property ‹_›)
  · intro i x
    dsimp [f]
    split
    · exact hDS (hD _ _)
    · simp
  · intro x i j hij
    by_cases hi : i.val ∈ D <;> by_cases hj : j.val ∈ D
    · simp [f,hi,hj] at hij
      have h := hinj x hij
      exact Subtype.ext (congrArg (fun t : D => (t : ZMod n)) h)
    · simp [f,hi,hj] at hij
      exact False.elim (hj (by simpa [hij] using hD ⟨i.val,hi⟩ x))
    · simp [f,hi,hj] at hij
      exact False.elim (hi (by simpa [← hij] using hD ⟨j.val,hj⟩ x))
    · apply Subtype.ext
      have he : (Equiv.addRight i.val) x = (Equiv.addRight j.val) x := by
        simpa only [f, dif_neg hi, dif_neg hj] using hij
      exact add_left_cancel he

private theorem emptyPacket {n : ℕ} [NeZero n] : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) (∅ : Finset (ZMod n)) := by
  refine ⟨fun i => False.elim (Finset.notMem_empty _ i.property), ?_, ?_, ?_⟩
  · simp
  · simp
  · intro x i
    exact False.elim (Finset.notMem_empty _ i.property)

private theorem reflectPacket {n : ℕ} [NeZero n] {D E : Finset (ZMod n)}
    (hE : ∀ d, d ∈ E ↔ -d ∈ D) (h : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) D) : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) E := by
  obtain ⟨q,hcy,hstep,hapart⟩ := h
  let t (i : E) : D := ⟨-i.val, (hE _).mp i.property⟩
  let e : Equiv.Perm (ZMod n) := Equiv.neg _
  let f (i : E) := e * q (t i) * e⁻¹
  have act (i : E) (x : ZMod n) : f i x = -(q (t i) (-x)) := rfl
  refine ⟨f,?_,?_,?_⟩
  · intro i
    refine ⟨(hcy (t i)).1.conj,?_⟩
    intro x he
    apply (hcy (t i)).2 (-x)
    rw [act] at he
    simpa using congrArg Neg.neg he
  · intro i x
    apply (hE _).mpr
    rw [act]
    simpa [sub_eq_add_neg,add_comm] using hstep (t i) (-x)
  · intro x i j he
    change f i x = f j x at he
    rw [act,act] at he
    have eq := hapart (-x) (neg_injective he)
    apply Subtype.ext
    exact neg_injective (congrArg (fun z : D => (z : ZMod n)) eq)

private theorem spanningOfOrdering {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (e : Fin n ≃ ZMod n) :
    Equiv.Perm.IsCycle (e.symm.trans ((finRotate n).trans e)) ∧
      ∀ x, (e.symm.trans ((finRotate n).trans e)) x ≠ x := by
  cases n with
  | zero => omega
  | succ n =>
    let r : Equiv.Perm (Fin (n+1)) := e
    have hneq (x : Fin (n+1)) : finRotate (n+1) x ≠ x := by
      apply Equiv.Perm.mem_support.mp
      rw [support_finRotate_of_le hn]
      exact Finset.mem_univ _
    refine ⟨?_,?_⟩
    · change (r * finRotate (n+1) * r⁻¹).IsCycle
      exact (isCycle_finRotate_of_le hn).conj
    · intro x h
      apply hneq (e.symm x)
      exact e.injective (by simpa using h)

private theorem packetOfTables {n m : ℕ} [NeZero n] (hn : 2 ≤ n)
    (D : Finset (ZMod n)) (hc : D.card = m)
    (row : Fin m → Fin n → ZMod n) (pos : Fin m → ZMod n → Fin n)
    (hpos : ∀ i x, row i (pos i x) = x) (hrow : ∀ i j, pos i (row i j) = j)
    (hstep : ∀ i x, row i (finRotate n (pos i x)) - x ∈ D)
    (hdist : ∀ x i j, row i (finRotate n (pos i x)) = row j (finRotate n (pos j x)) → i=j) :
    (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) D := by
  classical
  let b : D ≃ Fin m := Fintype.equivFinOfCardEq (by simpa using hc)
  let e (i : Fin m) : Fin n ≃ ZMod n := ⟨row i,pos i,hrow i,hpos i⟩
  refine ⟨fun i => (e (b i)).symm.trans ((finRotate n).trans (e (b i))),?_,?_,?_⟩
  · exact fun i => spanningOfOrdering hn (e (b i))
  · exact fun i => hstep (b i)
  · intro x i j h
    exact b.injective (hdist x _ _ h)

private theorem coverFromSigns {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (R : Finset (ZMod n)) (hR : ∀ r ∈ R, r ≠ 0)
    (hnum : ∀ d : ZMod n, d = 0 ∨ d.val.Coprime n ∨ ∃ r ∈ R, d = r ∨ d = -r)
    (hc : ∀ c : ZMod n → ZMod n, (∀ r, c r = r ∨ c r = -r) → (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) (R.image c))
    (S : Finset (ZMod n)) (h0 : 0 ∉ S) (hS : ∀ d ≠ 0, d ∈ S ↔ -d ∉ S) : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) S := by
  classical
  let c (d : ZMod n) := if d ∈ S then d else -d
  have hs (r : ZMod n) (hr : r ≠ 0) :
      c r ∈ S ∧ ∀ d ∈ S, (d = r ∨ d = -r) → d = c r := by
    have hh := hS r hr
    by_cases hm : r ∈ S
    · simp only [c, if_pos hm]
      exact ⟨hm, fun d hd h => h.resolve_right (fun he => (hh.mp hm) (he ▸ hd))⟩
    · simp only [c, if_neg hm]
      exact ⟨by tauto, fun d hd h => h.resolve_left (fun he => hm (he ▸ hd))⟩
  apply extendPacket hn (R.image c) S
  · intro d h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    exact (hs r (hR r hr)).1
  · intro d hd hmiss
    rcases hnum d with rfl | cop | ⟨r,hr,hor⟩
    · exact (h0 hd).elim
    · simpa using (ZMod.isUnit_iff_coprime d.val n).mpr cop
    · have eq := (hs r (hR r hr)).2 d hd hor
      exact (hmiss (Finset.mem_image.mpr ⟨r,hr,eq.symm⟩)).elim
  · apply hc c
    intro r
    dsimp [c]
    split <;> simp


private theorem relabelCycle {A B : Type*} (e : A ≃ B) (p : Equiv.Perm A)
    (hp : p.IsCycle) : (e.permCongr p).IsCycle := by
  obtain ⟨a,ha,hall⟩ := hp
  refine ⟨e a,by simpa using ha,?_⟩
  intro y hy
  have hny : p (e.symm y) ≠ e.symm y := by
    intro h
    apply hy
    simp [Equiv.permCongr_apply,h]
  obtain ⟨m,hm⟩ := hall hny
  refine ⟨m,?_⟩
  change (e.permCongrHom p ^ m) (e a) = y
  rw [← map_zpow]
  change e ((p ^ m) (e.symm (e a))) = y
  simpa using congrArg e hm

private theorem packetOfOrderings {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (D : Finset (ZMod n)) (w : D → (Fin n ≃ ZMod n))
    (hstep : ∀ d j, w d (finRotate n j) - w d j ∈ D)
    (hdist : ∀ x, Function.Injective (fun d => w d (finRotate n ((w d).symm x)))) : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) D := by
  refine ⟨fun d => (w d).permCongr (finRotate n),?_,?_,hdist⟩
  · exact fun d => spanningOfOrdering hn (w d)
  · intro d x
    simpa using hstep d ((w d).symm x)

private theorem primeDirections {n : ℕ} [NeZero n] (hn : n.Prime)
    (S : Finset (ZMod n)) (h0 : 0 ∉ S) : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) S := by
  have : Fact n.Prime := ⟨hn⟩
  refine extendPacket hn.two_le ∅ S (Finset.empty_subset _) ?_ emptyPacket
  intro d hd _
  exact isUnit_iff_ne_zero.mpr (fun h => h0 (h ▸ hd))

private theorem circulantReduction {k : ℕ} (T : Fin (2*k+1) → Fin (2*k+1) → Prop)
    (hir : ∀ x, ¬ T x x) (hasym : ∀ x y, T x y → ¬ T y x)
    (htour : ∀ x y, x ≠ y → T x y ∨ T y x)
    (hout : ∀ x, {y | T x y}.ncard = k)
    (e : Fin (2*k+1) ≃ ZMod (2*k+1)) (S : Set (ZMod (2*k+1)))
    (hcoord : ∀ x y, T x y ↔ e y - e x ∈ S)
    (hc : ∀ S' : Finset (ZMod (2*k+1)), 0 ∉ S' →
      (∀ d ≠ 0, d ∈ S' ↔ -d ∉ S') → (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) S') :
    ∃ p : Fin k → Equiv.Perm (Fin (2*k+1)),
      (∀ i x, T x (p i x)) ∧ (∀ i j x, i≠j → p i x ≠ p j x) ∧
      ∀ i, (p i).IsCycle ∧ (p i).support = Finset.univ := by
  classical
  let D := S.toFinset
  let o := e.symm 0
  have ho : e o = 0 := e.apply_symm_apply _
  have hf (d : ZMod (2*k+1)) : T o (e.symm d) ↔ d ∈ D := by
    simpa [ho,D] using hcoord o (e.symm d)
  have hb (d : ZMod (2*k+1)) : T (e.symm d) o ↔ -d ∈ D := by
    simpa [ho,D] using hcoord (e.symm d) o
  have h0 : 0 ∉ D := fun h => hir o ((hf 0).mpr h)
  have hskew (d : ZMod (2*k+1)) (hd : d ≠ 0) : d ∈ D ↔ -d ∉ D := by
    refine ⟨fun h hh => hasym _ _ ((hf d).mpr h) ((hb d).mpr hh),?_⟩
    intro hh
    have hne : o ≠ e.symm d := fun he => hd (by simpa [ho] using (congrArg e he).symm)
    exact (hf d).mp ((htour _ _ hne).resolve_right (fun h => hh ((hb d).mp h)))
  have himg : e '' {y | T o y} = S := by
    ext d
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [ho] using (hcoord _ _).mp hy
    · intro hd
      exact ⟨e.symm d,(hf d).mpr (by simpa [D] using hd),e.apply_symm_apply _⟩
  have cardD : Fintype.card D = k := by
    have hg := Set.ncard_image_of_injective {y | T o y} e.injective
    rw [himg,hout] at hg
    rw [Fintype.card_coe]
    exact (Set.ncard_eq_toFinset_card' S).symm.trans hg
  let b : Fin k ≃ D := (Fintype.equivFinOfCardEq cardD).symm
  obtain ⟨q,hcy,hdi,hsep⟩ := hc D h0 hskew
  refine ⟨fun i => e.symm.permCongr (q (b i)),?_,?_,?_⟩
  · intro i x
    apply (hcoord _ _).mpr
    simpa [D] using hdi (b i) (e x)
  · intro i j x hij heq
    apply hij
    apply b.injective
    apply hsep (e x)
    exact e.symm.injective heq
  · intro i
    refine ⟨relabelCycle e.symm _ (hcy _).1,?_⟩
    apply Finset.eq_univ_of_forall
    intro x
    apply Equiv.Perm.mem_support.mpr
    intro h
    apply (hcy (b i)).2 (e x)
    simpa using congrArg e h

private theorem coprimeParts {n : ℕ} (hn : 2 ≤ n) (h : ¬ IsPrimePow n) :
    ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a.Coprime b ∧ a*b = n := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hz : n ≠ 0 := by omega
  have he : n.factorization p ≠ 0 := Nat.factorization_minFac_ne_zero hn
  have hpos := Nat.ordCompl_pos p hz
  have hnot : ordCompl[p] n ≠ 1 := fun heq =>
    h ((exists_ordCompl_eq_one_iff_isPrimePow (by omega)).mpr ⟨p,hp,heq⟩)
  exact ⟨ordProj[p] n,ordCompl[p] n,one_lt_pow₀ hp.one_lt he,by omega,
    (Nat.coprime_ordCompl hp hz).pow_left _, Nat.ordProj_mul_ordCompl_eq_self _ _⟩

private theorem pullCertificate {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {B : Type} [CommRing B] [Fintype B] [DecidableEq B]
    (e : ZMod n ≃+* B) (S : Finset (ZMod n))
    (D : Finset B) (hD : D ⊆ S.image e)
    (units : ∀ d ∈ S.image e, d ∉ D → IsUnit d)
    (w : D → (Fin n ≃ B)) (step : ∀ i j, w i (finRotate n j) - w i j ∈ D)
    (apart : ∀ x, Function.Injective (fun i => w i (finRotate n ((w i).symm x)))) : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) S := by
  classical
  let A := S.filter (fun s => e s ∈ D)
  let t (i : A) : D := ⟨e i.val,(Finset.mem_filter.mp i.property).2⟩
  let v (i : A) : Fin n ≃ ZMod n := (w (t i)).trans e.symm.toEquiv
  have mem (x : ZMod n) : e x ∈ S.image e ↔ x ∈ S := by
    constructor
    · intro h
      obtain ⟨y,hy,hxy⟩ := Finset.mem_image.mp h
      exact e.injective hxy ▸ hy
    · exact fun hx => Finset.mem_image.mpr ⟨x,hx,rfl⟩
  apply extendPacket hn A S (Finset.filter_subset _ _)
  · intro d hd hA
    have hu := units (e d) (mem d |>.mpr hd)
      (fun h => hA (Finset.mem_filter.mpr ⟨hd,h⟩))
    simpa using hu.map e.symm.toMonoidHom
  · apply packetOfOrderings hn A v
    · intro i j
      apply Finset.mem_filter.mpr
      have hd : e (v i (finRotate n j) - v i j) ∈ D := by
        simpa [v] using step (t i) j
      exact ⟨(mem _).mp (hD hd),hd⟩
    · intro x i j he
      have eq : t i = t j := apart (e x) (by simpa [v] using congrArg e he)
      apply Subtype.ext
      exact e.injective (congrArg (fun d : D => (d : B)) eq)


private theorem packet27_PPPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, 9, 12} : Finset (ZMod 27)) := by
  let words : Fin 5 → ℕ := ![0xf30918309a5d438b2076585524451164d034a040, 0x123c961738d3065542c244815a6532870564040c0, 0x1830b69421744e1420501d62993444d224354f180, 0x1a44b15759530348660f3880944cd1c405940a240, 0x1524868e0972ca11958d0531c61544503c3612300]
  let inverses : Fin 5 → ℕ := ![0x1434c4c62d214a2446910d940260f397207595040, 0xa25758445021a3436555133c760c1922c204e140, 0x1729a50c0d61c64ce09225960b1553414481103c0, 0x1a10f59550a25164338d21360204c1d05c648b140, 0x1740350f6883021c61563814d26582ca251115340]
  let row (i : Fin 5) (j : Fin 27) : ZMod 27 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 5) (x : ZMod 27) : Fin 27 := Fin.ofNat 27 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 5) (by decide) row pos <;> decide +kernel


private theorem packet27_PPPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, 9, (-12)} : Finset (ZMod 27)) := by
  let words : Fin 5 → ℕ := ![0x1a5d41446582464912ca5953ce2074d034c0c2040, 0x183c95542d720508e69140a1c40563594d23060c0, 0x120d854c24851109a2c55ce34705959328440f180, 0x1518544869438b0975901d92814cd1033cc612240, 0xc2c80944c45871985d138569940134a2435523c0]
  let inverses : Fin 5 → ℕ := ![0x1a55464d3181d14062ca1443ce4c92125d60c2040, 0xf19a5085d614438d6501c354c6132c248a051240, 0x102183475d319a48308c2d63c5554281384651240, 0x1530340f6942425ce15320448b056359607191280, 0xb2903d30d654238904d1da646158491314117200]
  let row (i : Fin 5) (j : Fin 27) : ZMod 27 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 5) (x : ZMod 27) : Fin 27 := Fin.ofNat 27 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 5) (by decide) row pos <;> decide +kernel


private theorem packet27_PPPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, (-9), 12} : Finset (ZMod 27)) := by
  let words : Fin 5 → ℕ := ![0x1831548f24615439744b20710309a65640a4cd040, 0xf3096175022da20538d59349140404a6471950c0, 0x948c2d421168e0971444d064d28705654f0d8180, 0x155130503475846584863ce2024456972ca243300, 0x1a51138b1420594c740f6152485d628434c183480]
  let inverses : Fin 5 → ℕ := ![0x81da4066120d73c559109938454d3144cb289040, 0x1215758d09530b28968f3994c66111034080541c0, 0x132c240615635950c1122985c96952013ce0d11c0, 0x745019369960f25634c5411440cb50e21208a5c0, 0x1a48d24831944160f3971445872ca4035460944c0]
  let row (i : Fin 5) (j : Fin 27) : ZMod 27 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 5) (x : ZMod 27) : Fin 27 := Fin.ofNat 27 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 5) (by decide) row pos <;> decide +kernel


private theorem packet27_PPPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, (-9), (-12)} : Finset (ZMod 27)) := by
  let words : Fin 5 → ℕ := ![0x1a64a2553d848c2d744e2144d03561c61440c2040, 0x92022d445a5c538d6564c404a1d03cc6151920c0, 0x185d438b1426884502846533470565523c90cc180, 0xc55415a2c81c434a4d24423975900596091833c0, 0x150d818f39a5025c81512ca5844191d304d309480]
  let inverses : Fin 5 → ℕ := ![0x1a65440858c2d33ca54e2524585cd1c61440c2040, 0x143c54ce1163425481d14065ca69924348c0582c0, 0x1335a6481d83064501572c258f11228154e0d4240, 0x161852896583ce34804b45a5501144c35d208c1c0, 0x1421844b69318138959510334c0901d73ca652140]
  let row (i : Fin 5) (j : Fin 27) : ZMod 27 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 5) (x : ZMod 27) : Fin 27 := Fin.ofNat 27 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 5) (by decide) row pos <;> decide +kernel


private theorem packet27_PPMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), 9, 12} : Finset (ZMod 27)) := by
  let words : Fin 5 → ℕ := ![0x1855469958a40f30b45738d4d22481c61440c2040, 0xf5526170912052da3944ca1c405941634c2460c0, 0x1244e14221a5d42ca0501cd1164d960f195303240, 0x1a1572c83825114042993414c759524f0d2198300, 0x63123ce2c26911542175811d911340d289603540]
  let inverses : Fin 5 → ℕ := ![0x1759a3956582ca3d348d3114142481c61440c2040, 0x1021758664e35850768f14444c0d32c248a055240, 0x142074ca11225a64e1983034500553455cb0963c0, 0x1a3826092132c44911953415cf1d6283650154300, 0x1328338d0502184875d619954510f2da449094300]
  let row (i : Fin 5) (j : Fin 27) : ZMod 27 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 5) (x : ZMod 27) : Fin 27 := Fin.ofNat 27 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 5) (by decide) row pos <;> decide +kernel


private theorem packet27_PPMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), 9, (-12)} : Finset (ZMod 27)) := by
  let words : Fin 5 → ℕ := ![0xc0cf19261739a2ca2481cd4d9110595505442040, 0x1244e14250b21a5d64ca1c404d6503d53182460c0, 0x180d548f38b09a44815751340d10a05958718c240, 0x1a14b5c851140764a5814c40c238d3122551983c0, 0x614458d2900474d20c93cc2d15c220e51a658540]
  let inverses : Fin 5 → ℕ := ![0x122955071852d60c861331a4503ce357109642040, 0x122444501953da6481d828550e0d33425cc0562c0, 0x1219a38560d31744b5952825080501033c96531c0, 0x1a4425cf11534651304920761015648364c2ca380, 0x40c225704545029434658c2d538749a6583c84c0]
  let row (i : Fin 5) (j : Fin 27) : ZMod 27 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 5) (x : ZMod 27) : Fin 27 := Fin.ofNat 27 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 5) (by decide) row pos <;> decide +kernel


private theorem packet27_PPMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), (-9), 12} : Finset (ZMod 27)) := by
  let words : Fin 5 → ℕ := ![0x185cb20718331244511341958a24f55409a38d040, 0x1a20508b2934863ce5115d60591d010d3152580c0, 0x919548f0c220e5d46852d1416101287353658300, 0x630b5085c538245a64d59304710a40f6150c9480, 0xf30921138b69708140d2991034981855131d6540]
  let inverses : Fin 5 → ℕ := ![0x431a64b1c639244d20309360a25759540f505040, 0x1a28234c10f5133884501855950d92526070572c0, 0xf0c244a61011730b592141347693199389554200, 0x103c554d11730144719339960809629a5090d22c0, 0x1330848204510958f69539950d6170c718b291400]
  let row (i : Fin 5) (j : Fin 27) : ZMod 27 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 5) (x : ZMod 27) : Fin 27 := Fin.ofNat 27 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 5) (by decide) row pos <;> decide +kernel


private theorem packet27_PPMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), (-9), (-12)} : Finset (ZMod 27)) := by
  let words : Fin 5 → ℕ := ![0x1a14440f38d4d92895540881c64980cc2d15d6040, 0x185d444e6881422ca1d34191013565523cc2460c0, 0xc49140d65854614e5c268b2144c12961c40c93c0, 0x63150cf60920e2d469715108164741610d293480, 0x948308e5052d721169959310a4011cd31818f540]
  let inverses : Fin 5 → ℕ := ![0x1a4880c23ce4c911759550615140c2ca6581cd040, 0x1531a6481d83865cd1562444500d43c24cb052280, 0xd5543c64ca25961705059a30708b1524440ce200, 0xf25538661008130759211944351321a3455cb280, 0xf38448d0553194090961854ca6911c350b617200]
  let row (i : Fin 5) (j : Fin 27) : ZMod 27 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 5) (x : ZMod 27) : Fin 27 := Fin.ofNat 27 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 5) (by decide) row pos <;> decide +kernel


private theorem packet27_PMPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, 9, 12} : Finset (ZMod 27)) := by
  let words : Fin 5 → ℕ := ![0x1a4501072994d224361758d30654f3855082c2040, 0xf25848c0d55173880912c56993415902844c7180, 0x349560c2ce09744521a51358a3470446503c6240, 0x121855da3912076583c30942ca0504cd116549300, 0x1530f49150e3501d66414ca2485cb6821440c6600]
  let inverses : Fin 5 → ℕ := ![0x1a50f38d2454d265820730b0d544458a197402040, 0xb2984875130d738669125634565008130454f200, 0xe15748b60d3194440d425654a04f2024066931c0, 0x164505c40cc1da5083d51812ca09349960538d240, 0x73c12506953575926144d920c2ca4421440c6380]
  let row (i : Fin 5) (j : Fin 27) : ZMod 27 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 5) (x : ZMod 27) : Fin 27 := Fin.ofNat 27 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 5) (by decide) row pos <;> decide +kernel


private theorem packet27_PMPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, 9, (-12)} : Finset (ZMod 27)) := by
  let words : Fin 5 → ℕ := ![0xc2d769439140a58d65349560f2481c61440c2040, 0x124542c56996090d53ce2025d64132841c134c180, 0x1a44b08e1572144cd1194072815953033c6612240, 0x151920d85d109414868b38d4014c458764a24c3c0, 0x31895545ce68215120b28d1d359904440f48c600]
  let inverses : Fin 5 → ℕ := ![0x173cb61131638d51329541a6522481c61440c2040, 0x155132ca41821a6493ce0c25c748d14158644c100, 0x1a38350921244264d15640760b05330454f197280, 0xf15654769225850b04d3023840d01994485d3280, 0x132015495d628340511430238d60f2d94466921c0]
  let row (i : Fin 5) (j : Fin 27) : ZMod 27 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 5) (x : ZMod 27) : Fin 27 := Fin.ofNat 27 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 5) (by decide) row pos <;> decide +kernel


private theorem packet27_PMPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, (-9), 12} : Finset (ZMod 27)) := by
  let words : Fin 5 → ℕ := ![0x330f4952481ca4cd59011960614e44b517682040, 0x153d85d664d1c111348c2c569438809140a243180, 0x96121955130503c308521168e5cb2991d610d300, 0x1a2174455022ce3412841d06535950d83063c9480, 0xf3825c51034915082da64158a3504c7189315600]
  let inverses : Fin 5 → ℕ := ![0x330b10f5854571ce6084191925544ca24d682040, 0xb5585d668a40f18564950e3440c84c1311087480, 0xb19924459551831244a08120768d15738340f4c0, 0x1a2c66092152815cc0d24454cf09934458e1d4400, 0xe3415cb0911d34886992433ca110185595518300]
  let row (i : Fin 5) (j : Fin 27) : ZMod 27 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 5) (x : ZMod 27) : Fin 27 := Fin.ofNat 27 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 5) (by decide) row pos <;> decide +kernel


private theorem packet27_PMPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, (-9), (-12)} : Finset (ZMod 27)) := by
  let words : Fin 5 → ℕ := ![0x1a20728954f60614434c2ce4545d64194d20c2040, 0x150d825230f38809744b15a513350284641587180, 0xc6124422d721414e69928d1c11104d65462433c0, 0x931561714845a2d408e35664740129310318f480, 0x330649550e5da0854503c920b2961074c1359600]
  let inverses : Fin 5 → ℕ := ![0x1a19324854a1442c750c3ce3575996124500c2040, 0xc15840368b2963c85132553875d2081346651100, 0xf3995061521d85c805031a54d0d32c4449096280, 0x122d758c6101814c908e35944769428354510f200, 0x120814c85951573ce3540d928930b198407691100]
  let row (i : Fin 5) (j : Fin 27) : ZMod 27 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 5) (x : ZMod 27) : Fin 27 := Fin.ofNat 27 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 5) (by decide) row pos <;> decide +kernel


private theorem packet27_PMMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), 9, 12} : Finset (ZMod 27)) := by
  let words : Fin 5 → ℕ := ![0x1a4501d93532893c61445953034985ce5082c2040, 0x660c2ce1481ca0534915d63440c251a6503d5240, 0x125583c318920e0915176852ca4135990441cd300, 0xf3912172da08551364428d41604718c489603540, 0x324c3d219550b4455c221a38d0501131d6299600]
  let inverses : Fin 5 → ℕ := ![0x1a5881cd30550965844654b0d34845d03ce282040, 0x615934c08740f3840d62d85d20544da54a248440, 0xd19838764f21a4095d20812ca5130d5304591140, 0x143c358a05140560b69930654d11720748e093240, 0xc0813c45131964485cb29848364d15540768e240]
  let row (i : Fin 5) (j : Fin 27) : ZMod 27 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 5) (x : ZMod 27) : Fin 27 := Fin.ofNat 27 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 5) (by decide) row pos <;> decide +kernel


private theorem packet27_PMMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), 9, (-12)} : Finset (ZMod 27)) := by
  let words : Fin 5 → ℕ := ![0xc60f4955132892071855d635910308e68b450040, 0x1245720e51a1442961d36580d530b0813503c6240, 0x1a44221414b5ce34440764a05359519824c4833c0, 0x64985c250b38544869941311604728d30324f540, 0x318c3ce4545da08520b2905990441cd4d2255600]
  let inverses : Fin 5 → ℕ := ![0x529934c5955170c26062da11349140f389207040, 0x1434c61029539a6440d61492110573c24d22c7180, 0x1a3464c921628364f05244450c1573875500982c0, 0xf3985ca05531944d0931855070d021a48b116240, 0x122814cb09414454c5d619838d0cf1d9408691240]
  let row (i : Fin 5) (j : Fin 27) : ZMod 27 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 5) (x : ZMod 27) : Fin 27 := Fin.ofNat 27 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 5) (by decide) row pos <;> decide +kernel


private theorem packet27_PMMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), (-9), 12} : Finset (ZMod 27)) := by
  let words : Fin 5 → ℕ := ![0x34956063ce5c214428930b50845a64d4131d6040, 0xf0c614e5022d15da2074044d904a356549498300, 0x1a39151359910d3150c20471896171482ca40f480, 0x63124455172da08838d4c141610729960324f540, 0x921758a4d219551a14b38245064734110330f600]
  let inverses : Fin 5 → ℕ := ![0x81d74c260b11924555418d30f38a0d6450692040, 0x102824461552c348d6961c14c810f3985cc654240, 0x1a50921541758160309949114428630b1d33ce340, 0x1218550a0553585cb08f3994c70d021a589111300, 0x102416174915542ca08d1c33966992133c510c180]
  let row (i : Fin 5) (j : Fin 27) : ZMod 27 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 5) (x : ZMod 27) : Fin 27 := Fin.ofNat 27 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 5) (by decide) row pos <;> decide +kernel


private theorem packet27_PMMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), (-9), (-12)} : Finset (ZMod 27)) := by
  let words : Fin 5 → ℕ := ![0x930f49560318545708839a2d44c44161ca359040, 0xc55414b5da21108e35304a5841d06581894833c0, 0x1a1440cc2ce4540813503d85c81d3599289546480, 0x308b2934914011c631824f39714851a644356540, 0x63d50c920b45a0853945d60442904d91cd312600]
  let inverses : Fin 5 → ℕ := ![0xc09540658a25744760d0d92c468e15348850f040, 0x141c654b6583834880503da58c1132455ca091340, 0x1a18c2c70d22014ce3543d654510a2426585d1400, 0x614e28204759551330b0cf617348450244699480, 0x1218134c60e1c24c864f10350959515a40a5d12c0]
  let row (i : Fin 5) (j : Fin 27) : ZMod 27 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 5) (x : ZMod 27) : Fin 27 := Fin.ofNat 27 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 5) (by decide) row pos <;> decide +kernel


private theorem packet27_MPPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, 9, 12} : Finset (ZMod 27)) :=
  reflectPacket (D := {1, (-3), (-6), (-9), (-12)}) (by decide +kernel) packet27_PMMMM


private theorem packet27_MPPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, 9, (-12)} : Finset (ZMod 27)) :=
  reflectPacket (D := {1, (-3), (-6), (-9), 12}) (by decide +kernel) packet27_PMMMP


private theorem packet27_MPPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, (-9), 12} : Finset (ZMod 27)) :=
  reflectPacket (D := {1, (-3), (-6), 9, (-12)}) (by decide +kernel) packet27_PMMPM


private theorem packet27_MPPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, (-9), (-12)} : Finset (ZMod 27)) :=
  reflectPacket (D := {1, (-3), (-6), 9, 12}) (by decide +kernel) packet27_PMMPP


private theorem packet27_MPMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), 9, 12} : Finset (ZMod 27)) :=
  reflectPacket (D := {1, (-3), 6, (-9), (-12)}) (by decide +kernel) packet27_PMPMM


private theorem packet27_MPMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), 9, (-12)} : Finset (ZMod 27)) :=
  reflectPacket (D := {1, (-3), 6, (-9), 12}) (by decide +kernel) packet27_PMPMP


private theorem packet27_MPMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), (-9), 12} : Finset (ZMod 27)) :=
  reflectPacket (D := {1, (-3), 6, 9, (-12)}) (by decide +kernel) packet27_PMPPM


private theorem packet27_MPMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), (-9), (-12)} : Finset (ZMod 27)) :=
  reflectPacket (D := {1, (-3), 6, 9, 12}) (by decide +kernel) packet27_PMPPP


private theorem packet27_MMPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, 9, 12} : Finset (ZMod 27)) :=
  reflectPacket (D := {1, 3, (-6), (-9), (-12)}) (by decide +kernel) packet27_PPMMM


private theorem packet27_MMPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, 9, (-12)} : Finset (ZMod 27)) :=
  reflectPacket (D := {1, 3, (-6), (-9), 12}) (by decide +kernel) packet27_PPMMP


private theorem packet27_MMPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, (-9), 12} : Finset (ZMod 27)) :=
  reflectPacket (D := {1, 3, (-6), 9, (-12)}) (by decide +kernel) packet27_PPMPM


private theorem packet27_MMPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, (-9), (-12)} : Finset (ZMod 27)) :=
  reflectPacket (D := {1, 3, (-6), 9, 12}) (by decide +kernel) packet27_PPMPP


private theorem packet27_MMMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), 9, 12} : Finset (ZMod 27)) :=
  reflectPacket (D := {1, 3, 6, (-9), (-12)}) (by decide +kernel) packet27_PPPMM


private theorem packet27_MMMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), 9, (-12)} : Finset (ZMod 27)) :=
  reflectPacket (D := {1, 3, 6, (-9), 12}) (by decide +kernel) packet27_PPPMP


private theorem packet27_MMMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), (-9), 12} : Finset (ZMod 27)) :=
  reflectPacket (D := {1, 3, 6, 9, (-12)}) (by decide +kernel) packet27_PPPPM


private theorem packet27_MMMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), (-9), (-12)} : Finset (ZMod 27)) :=
  reflectPacket (D := {1, 3, 6, 9, 12}) (by decide +kernel) packet27_PPPPP


set_option maxHeartbeats 2000000 in
private theorem allDirections27 (S : Finset (ZMod 27)) (h0 : 0 ∉ S)
    (hskew : ∀ d ≠ 0, d ∈ S ↔ -d ∉ S) : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) S := by
  apply coverFromSigns (by decide) ({1, 3, 6, 9, 12} : Finset (ZMod 27)) (by decide) (by decide) ?_ S h0 hskew
  intro c h
  rcases h 1 with h1|h1 <;> rcases h 3 with h3|h3 <;> rcases h 6 with h6|h6 <;> rcases h 9 with h9|h9 <;> rcases h 12 with h12|h12
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {1, 3, 6, 9, 12} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_PPPPP
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {1, 3, 6, 9, (-12)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_PPPPM
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {1, 3, 6, (-9), 12} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_PPPMP
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {1, 3, 6, (-9), (-12)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_PPPMM
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {1, 3, (-6), 9, 12} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_PPMPP
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {1, 3, (-6), 9, (-12)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_PPMPM
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {1, 3, (-6), (-9), 12} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_PPMMP
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {1, 3, (-6), (-9), (-12)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_PPMMM
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {1, (-3), 6, 9, 12} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_PMPPP
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {1, (-3), 6, 9, (-12)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_PMPPM
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {1, (-3), 6, (-9), 12} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_PMPMP
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {1, (-3), 6, (-9), (-12)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_PMPMM
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {1, (-3), (-6), 9, 12} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_PMMPP
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {1, (-3), (-6), 9, (-12)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_PMMPM
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {1, (-3), (-6), (-9), 12} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_PMMMP
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {1, (-3), (-6), (-9), (-12)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_PMMMM
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {(-1), 3, 6, 9, 12} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_MPPPP
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {(-1), 3, 6, 9, (-12)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_MPPPM
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {(-1), 3, 6, (-9), 12} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_MPPMP
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {(-1), 3, 6, (-9), (-12)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_MPPMM
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {(-1), 3, (-6), 9, 12} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_MPMPP
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {(-1), 3, (-6), 9, (-12)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_MPMPM
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {(-1), 3, (-6), (-9), 12} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_MPMMP
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {(-1), 3, (-6), (-9), (-12)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_MPMMM
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {(-1), (-3), 6, 9, 12} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_MMPPP
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {(-1), (-3), 6, 9, (-12)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_MMPPM
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {(-1), (-3), 6, (-9), 12} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_MMPMP
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {(-1), (-3), 6, (-9), (-12)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_MMPMM
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {(-1), (-3), (-6), 9, 12} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_MMMPP
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {(-1), (-3), (-6), 9, (-12)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_MMMPM
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {(-1), (-3), (-6), (-9), 12} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_MMMMP
  · have he : ({1, 3, 6, 9, 12} : Finset (ZMod 27)).image c = {(-1), (-3), (-6), (-9), (-12)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h12]
    rw [he]
    exact packet27_MMMMM


private theorem packet33_PPPPPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x2075444e2ca1dc6d52436564c47d015720268f31e48660d040, 0x1b49115a2dd70d3067934015952a05d42481df64e0983c40c0, 0x1e54f25f51328171960c0db69738d0a04501162c815d487180, 0x185d11856cf0de74e81530b09421a64d11c40a7d61c14d2240, 0x162846941607de6d85520c205730919c4cd1d940f3887512c0, 0x123c60d550b81a38509d5d640d7d31c405929c44879825b300, 0x1519b40775a4425cb14465322050e0d848c05f71634a25e3c0]
  let inverses : Fin 7 → ℕ := ![0x203c67d85c94c331259e44574e21c0876da54b64435050a040, 0xe21569981c1c435140c51f7930c66176cf2ca256742045480, 0xc7201174915954087db6832ca78f3941d97460811494cd600, 0x151d85ca6ce3607c65100c278969631348804f15d70b651100, 0x1a6580cc5dd21642055c2d408718528f05f38424d6de4d2440, 0x193c55080982844d271b3a01d17d74016890c635e58c7552c0, 0x102026c779a4cc5c680f48b65d04e14a5840d171f554358240]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPPPPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, 9, 11, 12, (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0xf0d941f5085cc2c275c58469180e15b5496121c679334a040, 0x183de55438b6881c47195903415c509119b25f4ca81d48c0c0, 0x150c25ce2207d63477112c57544d225e31b68f10140a658180, 0x2054c18349139d6972c815409835c4044c164758a7de6cf240, 0x1b4056993447dc28919548f3837983015931dd5d12028142c0, 0x1e48671340705f64e3426942487511605d62ca1036d854f300, 0x1654a1df34c24361751140f1851194c879d2e068e08171b480]
  let inverses : Fin 7 → ℕ := ![0xf7055543117896532db10841d80e0d85c229a1c63527d6040, 0x521e1152995203d375c1c33127db4426862585cb39604d400, 0x1a64c4552890c27588103ce50521c5cb4c435b5814877de180, 0x2014460e0d72505877d22db68d0993de54605421d4cc711280, 0x364f21881d70e1cb50229319f4916cd05758525579a404300, 0xc6203dd1535c42ca0d271f39b09654124845069e347194640, 0x870b2830873975a07d53415134866da25e64c75140f605100]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPPPPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, 9, 11, (-12), 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1b54a58b75a6440de60920281f71348f38d306157511407040, 0x1e6c649175c1d335f28440508e6942c881758165854f3090c0, 0x1640a1d94df78954c2c20573857520db60d11c44852068f180, 0x1231e75709a2c54466033db4017193a05544c81c47d634a240, 0xc60f1017d929c58718355279340d09d5096da5d13881602c0, 0x2044261730365070d1dd21a15b4897d438b2814c459519e3c0, 0x184877d03c919c6cc04d6564ca81d3830941446912d721e540]
  let inverses : Fin 7 → ℕ := ![0x114166cf81a65519d7c538d10330b28971e5130881d85d2040, 0xb5a06da7cf1c628914e61d7131105c335508c65e494051200, 0x46993c830370b4a05c56ce1df09129655e6067414093544c0, 0xc15e74f49a3957042ca2605d14cd0df6420481d660651b400, 0x26d131824869f1d74cb41218f7853a00592845950dd50d700, 0x2034251741265d70510c1cf7d804b59b28939354344669e200, 0xf7423985c74e011204a45f19c6cd51615068379924830b540]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPPPPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, 9, 11, (-12), (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x161101df52039d2c814260d2890d23de54c6da5d119c653040, 0x2055408165028471b25f34759321e60f39a15d4912d73060c0, 0x1848c05c2877485ce3444df79b54365640550b09181a3c9180, 0x1e75c45034c60654f1036d21d32815d62c581f64e202694240, 0xf6c678c0c238511a45d5d44d070705f2963596154892202c0, 0x1b60379334275438b69911f7160503cc2552a05c54481c6480, 0xc2ca64710135c4d27896170a075a21444e0cf1856d07d6540]
  let inverses : Fin 7 → ℕ := ![0x1a70c6042480d31e02db08e19e35948a5d141674555f3d4040, 0x2050e21758a6cd1117de40719a30b4c315954f48225805d700, 0x549165c4043605cc3c94df18b0d655e21b098681294387740, 0x92207de4c31d934c5c241275c5866da2cf045458295504380, 0x231d50f7d62074ca19244555081925c04b10339e6176da340, 0x849d65181551f1d029870114e3576cc5892c40c219379a3c0, 0x100d53d814e75348204c5d62c420a6607de50d70719b251680]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPPPMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, 9, (-11), 12, 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1e75171b5543a07d96123da5d64d034c2ca2481c61440c2040, 0x2075c58710164d29f41b69138b20509751379548c1983c90c0, 0x1b4912d63477de3cc0d80a068e21d5055c171311940a549180, 0x1518379b60c5cb16051120275a6562847dc40f38d0531d2240, 0x1825e4866cf0ce09a50b7572204454077192817d3344595300, 0x120db15d3994ca1c130950868b81744235f59011c19e6153c0, 0xb0947c96cc7884d274764356029c3585ce15a10f191401580]
  let inverses : Fin 7 → ℕ := ![0x185e07dd7125954506da3d478e4d934c2ca2481c61440c2040, 0x205897de51364431d20b2874950d160641708f70539b04d680, 0x126583898111942dc0cd21f7855d06d674408f681307553280, 0x162dd44a7103db64e81510250920719a60d0530df5cc792140, 0x101de4cb6d62a048309519d3cd6981415097d131c384657200, 0xf28470679168338909366034805b2d54185125c57477cc580, 0x1075954e6c84cc2c145e5d610318a35a80f71850524749f080]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPPPMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, 9, (-11), 12, (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1e31b15a3991c654f2542c87575907cd60280a103491713040, 0xb29f59335c6d856074748919e20550e0813174503da1190c0, 0x1b69934c2d62814044d23c37955027511607c96173881dc180, 0x2051138b09705f65034470a1d654361218575a21379b3cc240, 0xf79819122039d5131c165634a24309a5cb1447dc41b552300, 0x1525e74b69181750808d05c5843ce1501df4ca6583060db480, 0x183c66c921714244b81a51f79275c65340a54c0ce347101580]
  let inverses : Fin 7 → ℕ := ![0x936044379c68b40f5d408510e59b31f4c855265874718a040, 0x1679055a64409821d5cd7131c614c6c981f48f51138304b280, 0xa25134281f78719a40f5543174c575c6d92040c12d648e600, 0x206052531085cd6903df18c7960dd54271204744b29439b640, 0x1a1df60610c4de2d20d75827058194412903db55d24838d500, 0x1929e75209b1c661181724168c3ce5057087d62c43500d54c0, 0x154913ce7543606812533105cb7c614858a71b11e6431d8080]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPPPMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, 9, (-11), (-12), 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x202840d548f39a1501c645c65634c2d721379d51f25b602040, 0xb0a06843c67982481d274e15140d29c6d53175137d60590c0, 0x184836da2dd1df2955205d13881423594c405c5903cc789180, 0x1279b3066033da65005f7074cd11656044850575708e2ca240, 0x1b1830943a075c35f7886912c51102961d961705348c2553c0, 0x1e3c90ce34711c1855d64d06d244275a50b2207d9281318540, 0xc0de54648951174809a5ce6447d071328704d60f6c580b580]
  let inverses : Fin 7 → ℕ := ![0x2018921211844331070729b4d66993ce35f14b5545de742040, 0x1e1594cc2dd09820428719440f6d238980d5d655a45c05f0c0, 0x1460368875c3204c75952df4861513446d70906413ca78e240, 0xc51f1d37985db18e3494602d664441d0c204a49c20f685540, 0x1a59565881328920c09c18548e05b5c444d0d42df40f79d1c0, 0x81e035844c18255404b4d03d27dc6c328578969759974e100, 0x33de5cd1544474c175931b60e19222008b69629c1107d5240]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPPPMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, 9, (-11), (-12), (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x180c234c25445c2964df64441b6881c648f79580e15d2d7040, 0xf6d848955408e21378c19175a5c580b2871017dc5903590c0, 0x1b49d50b20280a65304d10f31744e68541c1df5950de258180, 0x206991d27885133583ce75709140a54c2d605c1836c511f240, 0x1e7485d634704c6c90ce65809a44b15481f28471340f195480, 0xb0814074d23185ce34a24615122075c6561033da51f79b540, 0xc0d24605d438b6844ca05941f35c6c679854f248142747580]
  let inverses : Fin 7 → ℕ := ![0x750911840f4e009621a54b65128675c0d76ce34c1527de040, 0xd1d54467d009e3c56da59d4848180d430b717293389059200, 0x1920478a80d5c240719d59f3cb48e5117180db24131315a540, 0x2009b4c815f79648a35961c40f5545cc2ce05a747103191240, 0xb2a07c75d04d275c08c1813c51146d838959e683348551640, 0xe10334c0862d85ca0456da41d1d65598144cf71244921f780, 0x1c40b0ce35748a6c125a55e7512193e06141c608c1567c44c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPPMPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, (-9), 11, 12, 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1244b5055c875a0a07d02890d854671b31e3c45931d938d040, 0x2044e09d5cc05320740435655425e1856da2ca7dc65848f0c0, 0x1579b60d30b2025e075114468e0d904a1dc5903c97d44d2180, 0x1b54920508159f4c464a7103477520de60c18f3a05116972c0, 0x161c17111982526c354a11f64d08b74e5d421e4d016068f300, 0x1e75c1017c71830985d62c569438845065334a81548c25b3c0, 0x919b4015d109474538b80869958a4dc35f7921c40cc54f600]
  let inverses : Fin 7 → ℕ := ![0x1654a64d3181106c73dd1a07d424308b79349a14e708457040, 0x201ce7062ca1446d24506037d509e4da2483d758d31405d640, 0x1615f54a79139d5c98040c25081d071b68c1992c14d23d8340, 0x660c3d380354b0997c55ce11220744a05479d40971635b680, 0x448835d5c345a2e054a1d870608c4013946497db15358f780, 0x76e07de0912d655419028534c04f2444c80ce69949d617700, 0x132895cc7914016cf0d834869d0952c450e8121df586159700]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPPMPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, (-9), 11, 12, (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x960615a09d49180e2d421731528711f79b40f0d935c593040, 0x205022da5d654f7983017cd2844c771064e21d4456c94860c0, 0x1640465334129f1dd71b5492026175112c581a3837923cc180, 0xf2466d834245a21e7453978154870507d44dc2995840cc2c0, 0x1b3ce75745034719c11a50979320508158b2a07d96150d2300, 0x157863c434c6da6417113825c551d2e020759f4d02890d8480, 0x1e3097dc6474051015cb21119550e35629349b0c281d68f600]
  let inverses : Fin 7 → ℕ := ![0x1730b68429c19f48341409960921615154f81339e74d1db040, 0x204d720d15c2d66da65f3c31cc60a49575110938219005e500, 0x960559550874f3a04cd70431f0c76c22d94915c129e190680, 0x112d654875819c48540a24f64c8136c20477d739e5040da340, 0x81d175681418570b1134026da7de64128948f6173950cd300, 0xc21f3956585c244980f1c15067536da34510b29e41c0d2580, 0x576011c2036c154c40f28949908e35f50b7936916171c6580]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPPMPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, (-9), 11, (-12), 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x207d939a2ca2523db0d578614459334c61751141c1dd202040, 0x1e4c47c74015e020544b50e34275230919c6da64a5953d80c0, 0x1640d1c17dc64468f24852045d38b15709854a4d20de6cc180, 0x1b40538365320719849168281d5cc55425f78f10134a7162c0, 0x127896d83567d44d064128710330b75c44239721a1605463c0, 0xc79d6975814dc35f28440f3a02c844648765824309415b540, 0x95526c60cf3017043595874df40a81a51d1422d744e21e600]
  let inverses : Fin 7 → ℕ := ![0x207d310659c78b28f5093982075dd34c6da643152450542040, 0x187603ca2481c26451137ce55b0d244d50631770b59e050680, 0x126c441a0d764a3202531c645f58f78238855474135814b700, 0x112894038136d63c234c69551f21d14e0442d9617787712180, 0x465f34c74655c21a0d85e02d60496cf39378748215140a500, 0x1059f79809d24871b04464b3534915e03d51ce28c0d4185680, 0xd40229774c5011937cb45e14f6845591ce80349c2566c8600]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPPMPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, (-9), 11, (-12), (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0xc2c84607d938d0980d21c468550918f6d579d5d641c293040, 0x1e25854f30671b41f35604a8081d34912c539750275a6440c0, 0x202ca6537d439a5c24503d848c6c920510134775c5950de180, 0xf25f79321445d49b0d905c1c654a58440d3185c581a08e2c0, 0x1b6060cf11335c45a51d14205f28741958b5e038878c255480, 0x90cc05744649e60d2847dc6475934056da3ce74808b520540, 0x167c705028948f79b18544e0c281d2da217315513704359600]
  let inverses : Fin 7 → ℕ := ![0x1c6c92042d16961c628f0947453196207c339e4cd412557040, 0x115a01596040de21474738d31770955b2d27d03da2820464c0, 0x206c21c63d87525c511a7115544d92507de38d20130b0d6280, 0x579d6125845081cd3da71764b80228904e7db45018c5434c0, 0x840551881631f24b0956815cd70764428f0c639e4db752440, 0x24d81d22ca45770f0433996cd24859e11580641a3147c5740, 0xf7d738558c0812a02071994dc6120c935b68b795504450740]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPPMMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, (-9), (-11), 12, 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x126da5c81503567c919170465378f0d830b29550e0a0747040, 0xb75780a70614e2023414d06d82547c711654f31e4916990c0, 0x1525b0de21d16068e2d44425d64c770d7d06412843d848c180, 0x979d44e81f7193585c158a4d23da50508b2074040d519b300, 0x1e6158084c47d92890c251d38d31745005c6c568b5874863c0, 0x2044b15751334719809d71029f79b3c921a101315483399580, 0x1b55e18330949d68205f4dc5903ce5cb81421114434a1d9600]
  let inverses : Fin 7 → ℕ := ![0x45cf0d37de44c75820742051a38664b28959c0956d2345040, 0x1d3467db44309078a24e4c511221854781c3d731a64b056500, 0x182dc68d7972444508143c34ca1563025477db381646752200, 0x1b69f79908e61655310d4507473dc5c129280920330614b500, 0x1d66048a24761f3857936c334c05140f19759c10221a5542c0, 0x2040f51338a09670119b6857d234364779130b617749115200, 0xb51e6128170813517ca4d92103ce15b3046890dd1c6716540]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPPMMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, (-9), (-11), 12, (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1551d7060d24506da09758a64d60c25e20510f38b81f4c7040, 0x202871850912da38875751f70465340d05655e61231b3c90c0, 0xf79d68844e5e05022ca10d1dc59305f2585526c54190cc180, 0xb51371b56021745a65809d14e35641f1c404a25218f0de300, 0x91917190503cc54338281d2d611334a7de6d85c5694207480, 0x1b0d819524808d70a4de48f69704c2c551180e7474047d9580, 0x1e19b2543991d67cd3172c84d27511606840c205c40a54f600]
  let inverses : Fin 7 → ℕ := ![0x510c79d5d644f51381f0da65820740e19234b09c2896d5040, 0x204885511183c750a25338668d0d730565f09679d71005b2c0, 0x1831f7901dd10a64f2573886c581a4825542dc4411930d6340, 0x1a30249d71655460e6df7865cd1103c18081d92c544a0d3240, 0x132ca49d2457081d05c438179a65535844c80309f18f5946c0, 0x90d41d781109e40170b55328548860e3566da19d3047d93c0, 0xc5e03c678b6815180dc45038509b5954c475265f34a2481c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPPMMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, (-9), (-11), (-12), 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1245d5e02964d07066096c538b51f6437881c434c54f682040, 0x2021a14239759f78951335928405c6cc2dd1c64503d85520c0, 0xb29c59034704c60251d1572116843db5607c90ce65349e180, 0xc18581171911f1d06d80d550e35604a25275a5c22c84de3c0, 0x1e6da2c544e20235848f2460cc5d481d7076417d0293116540, 0x1b19230955e74850540134a1d37dc1033ce69961744280b580, 0x92051106561d26c309d3a069444b5c14dc35f29518f31e600]
  let inverses : Fin 7 → ℕ := ![0x1c38b7974c335575a14f6607d81111c641b50a256488302040, 0x2061728e35e4846990d55021c615b4cc2d159f24875005c3c0, 0xa24251e30f15749d2d510341c3466d881f2116814ce1d6640, 0x1d60225b5486941ce4910ca7160503e014c2c45df7994c6340, 0xd1e030b7de2563c204e1156c651a5d07454d9292703458200, 0x33da64e8092071816d741e1552ca4dd09271845f58d304500, 0x1220250a5d16c135a1902d83dc11324338781f64579d595300]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPPMMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, 6, (-9), (-11), (-12), (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x2075c65611f1c644e34a2481506da08b51348f798543317040, 0xf6c95607de21439745a14274748c2d64dc2840503596060c0, 0xc5547dc5813580ce75a20710f2526c580b5c24502994de180, 0x919579d2c510d59f29304c6d80a021751170740f39a643480, 0x1e6c33cc2585e069408d1c17d911341c19274538844b296540, 0xb20204a54f68441f24378c6124603991d335c6c6154757580, 0x1b5527895202875906417040c238b6971517484df34c18f600]
  let inverses : Fin 7 → ℕ := ![0x206877de3ce74609c14b2895d02165433144d265845b10d040, 0x1c6da44a7d410358c7582cf54681714e3497994024c80521c0, 0xb74255c35411825b7de0ce1c64166602853d34813115c8680, 0xe59d7094440d031778b5012871856126d580d21f69908f4c0, 0x1846024c7d741a64205638a14d74751c1036c64cb20f795480, 0xe5930c81d93110816c42903d768d25281c55f2c615851e740, 0x1a19d25380d5413177db1de29608f1443997086032d2450500]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPMPPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), 9, 11, 12, 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1e48364d4c710a7d03ce50919855b30b21d6910a015759c040, 0x204500572dd09a3c63121cd7d365629c6d825e55420e1440c0, 0x615b3c35524488173017dc34465058775468e2c261e4ca240, 0x1654a40719b6a07515c878f11c64e0c205349834c25f5052c0, 0x122481dc4467836d014250b2a07d64c469774e3416583d5300, 0x1831e75c40d0975132056992811df1162d13a05460c96d23c0, 0x1524f30361738221a2e051115d48671340405634a1d97de6c0]
  let inverses : Fin 7 → ℕ := ![0x65e02823897501033d36df21655470d31848b691159787040, 0x2044868c2d83ca70e1c64147de5c44956cd2454d60c2059740, 0x174c42d27893c558d6ca0da64e7484551c20583207d0706500, 0x181135d06993c85607c328959d48e1c605e15471b09134c2c0, 0x103d925c5cb14428e0933606d60c81c14917de75a54c614180, 0x839e75c0d34a060c1d758229b04969f2d11153c650d159400, 0x140c240d05611b68881330f48b7991dd5467d714e44a718240]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPMPPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), 9, 11, 12, (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1e74b81f70a1c66da65855245730308815424f38d4d0584040, 0x183de54c6d01cd2897d469738b44881d0816567134861440c0, 0x67017cd09758a8150d940f1132077542da44e15b49878c240, 0xf30140d71118325e4ca65f11a20e7521d655b6175028052c0, 0x1529f4c711934158b09181421775c40568e0db3c6792258300, 0x205c575a3d551141f59364e0983442811dc6c918c2c8783480, 0x1634c48f0d81952487511426a03944c15cb29011c6477de6c0]
  let inverses : Fin 7 → ℕ := ![0x1d7207db5d65544034ca15244420718f79a24c6582c238d040, 0xd55e3076d32604887541853da7d161c41758e6440c204b280, 0x1774335f18a50469958c4052534887022d804f3a01d155b780, 0x349635b2104c718a24554c69d80e71f0545cf2d9091604780, 0x137853ce20b68241781274450d1ca64159f0d170631b255600, 0x2058374a25c4d07d56995016176d23c614d2042c778e091300, 0x100c254605115a2e060e35d50870f7de2895d61194c76d2300]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPMPPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), 9, 11, (-12), 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x127956cc24838b5dd70718545058d4ca81f51a6583c40c2040, 0x1855414468b08881731e2467197d61cd2814d03db49174e0c0, 0x1e4d91015c85113852ca59c35f4077426a054c48f1836d8240, 0x164c81df29005938d11c45709481d6856c661e0d54893cc2c0, 0x63183423a02dd48365071b6912055d42552874c45817de3c0, 0x204464876562c879d5137c429c04d30325b4050985ce68f540, 0xc0471103592897dc4d26033ce50b44280574869759519e6c0]
  let inverses : Fin 7 → ℕ := ![0xb29f5957481c65cf78936045015939c60c6da5134840c2040, 0x173d40d119b42058e7de2451081c231568b4d835275c059280, 0xa4203520cb7826d32597c760f19744855405a38559d10c700, 0xf7083942cd6094a01907c54da0d758205b11e74a3151d1640, 0x1a0c261349155e34528c1d741405b75f6492cf22038659c100, 0x204d75902836c615a05551d7c908438d6512d871e2123073c0, 0xb5c225604769318510f55435c4506e039960878329d48c7c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPMPPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), 9, 11, (-12), (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0xc60f55b40d08879d2ca2460d939469715181f11c4d21d6040, 0x1e2552a038b6991df71b19245d50261758d4c81440503cc0c0, 0xf11304d65f2962c839a15d49e6d80c281751141c1c654c240, 0x678325f59551328711014245739d70165834c48f6da2202c0, 0x2074268f38d71941610a05731b25818550b4481d37de543480, 0x164d01cd2991033c67113856d261e30b0817d42485dd6a0540, 0x1855224f79365670a41f34469118c04774852014b5c23836c0]
  let inverses : Fin 7 → ℕ := ![0x921758670d41f30274e14429b78f6a05544d80d22c7459040, 0x1c5a041551960d30b78f2524440db28269d7c85d31c604e140, 0xb6904863d46ce2980c97912078157025d90561444df34c740, 0x271f38d1442ca41b69960745418f2480577435a04d5792300, 0x201447d941d60e4960cb18125771b6912943c81cd31509e4c0, 0x224e11544368f1600487d051e5d370d31b1c675649960b280, 0x851b2d70516601587c969e4157034ce19674a30f1d2084340]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPMPMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), 9, (-11), 12, 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0xb81751f11655218575140f3826990d825b31e20770d4ca040, 0x158050944d03585dd38b28921a1015874917197de6cf18c0c0, 0x678354c5c87542c28111501c464a7d671b60f68e3414d2240, 0x207dc40165855b68b74234428719120e5055d64de48324f300, 0x1260c2d15ce65634a41b15a81d7060c20477c97955084c43c0, 0x1878f0ce80a5466d275a5c17d011c4c764d30951108814b580, 0x1e74735f4d941629c04c48f5491980972c88146913851036c0]
  let inverses : Fin 7 → ℕ := ![0x1f70854528f38c79a65d0d85134911098022c719759b350040, 0x1f1c65891502185cd81c6cb29a11564251349130378f05d380, 0x1535f64b2873c96cc7580c251220615c5ce05a4604d0796100, 0x207c655e6176da24864b1c539d08c4c15910cd40f292114700, 0x1124740f51265f6d81850e071505a5de75620428e4c234c2c0, 0x1b45f54e5d42e04c164735619079c28909a2043180cf745480, 0x97207d604768e3184486d31994857542d740a78f10308d540]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPMPMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), 9, (-11), 12, (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x631b25409a2173852d180a41f71365610f0d879549d1cd040, 0xb59524880575a6477066d83ce08d2817de3124575134040c0, 0x1e74b20711940f69171b48614281704c0ce3585547d64ca240, 0xf7834891956da5cb81f1131d629960220551139d70140d300, 0x185c510a56051a38b0811c60db3cc25e21d45059c65f353480, 0x150c93c679b15a81d09120e50b29f4c164d11c407498317580, 0x203990c25dd5084de48f54c2da10158d70a1df2581911506c0]
  let inverses : Fin 7 → ℕ := ![0x1340710f79a34860c19c38551129709f5527590e058b25b040, 0x1b2ca6554d85d219f7851081c345038980d75c59468204f300, 0xf1607d55176883841c60d359960a24c78205d71245b2d0340, 0x1551f18565838d5d068949d20380708158f70b45b29378c100, 0x1a10c2864181607c76d90812483d70ce59c34b4d279d455500, 0x1739b5886982c408181134550775228340f79319c6497d5300, 0x2021668b0507866cd4d95d510251f31244a1d82450cf75c380]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPMPMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), 9, (-11), (-12), 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0xc2547d64ca41b69720511c35961e0cf56074719244e2c2040, 0x1e75a10165035854c2d759c1df2893db18508e8112144d20c0, 0xb21379b30339468545775c6561c43c660281f40134a552240, 0x645058d7dc04c78955480b7483855c26992874c40db4983c0, 0x1275414b44220734c5ce65f11605340f6a029c6d80c919e540, 0x1825b1507137de2205d445d08d10a0476435463123ce68b580, 0x2015d38d4d91101d278f3185c17c921a45c1830942ca5956c0]
  let inverses : Fin 7 → ℕ := ![0xa74e25261740f59c2de6c61593044600da7d5207513342040, 0x74207d231e6d85135c40c219a34865654f38544b29d049700, 0x921d4d271744b5100d878254735915b80405f3cc58e68a180, 0x136d745a10b28235d5541c37de04f71848959022038614c640, 0xa4827c81cb4c655005e3a06cd3145d670911960375115a3c0, 0x1665849b7832e05412546864dc14440708e7d730874f291340, 0x203d578a04c6924430866d62d851d71314438d5c97d9207400]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPMPMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), 9, (-11), (-12), (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x207dc4d961e6da5d65527544503ce34c2ca2481c61440c2040, 0x185d469138b2050a075c6564d034a1c405f7956d23cc2460c0, 0x1e75a81738550b0912132816501df58d11c6d83c654c0d2240, 0xf5436c950268880e74b5c545c2991d61130507cd60678c480, 0xc5c23991106c649180b58135c1d37896033da15d2147ca540, 0xb6843de21704c6c541c19174749808d6433944df25580a580, 0x63185548052d15dd08839a65f10a4167011cd4d278324f6c0]
  let inverses : Fin 7 → ℕ := ![0x207da4de65871b5d65527544503ce34c2ca2481c61440c2040, 0x162895541dd4e07d221e44671015b3c468e0d934260c0572c0, 0x1d3a07ca25e44870d1595025901db3046130553c668b0d7480, 0x171c35507593854cc7db28144881618250f71834448b79a240, 0x150cd19064870b7d304439759a25d4605023053d81db29e480, 0x319c4545df2ce6811081cf49574931880215b41359e28d640, 0x1b40558b05245e5cc75c1c660d09321f64e0d426068f115280]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPMMPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), (-9), 11, 12, 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x66d015a3d831579365f10309421d3a045758b28948770d040, 0x126cf30b21e1985d445a81d14204734a71059525f4c464e0c0, 0x2014459f71b68260d31e48f5542460d92931dd45005720e2c0, 0x161c42a02052d119c05f51a64d4d03ce09775260978355b300, 0x1e6c330921a5cb7428144dc44538d7d010158a1d96154863c0, 0x152906567043422071855cc05349139475a2e07de3c325b600, 0x93c468e5e05463120d879d71904a7c740d59321108b5056c0]
  let inverses : Fin 7 → ℕ := ![0xc5173837dc55a2896105852de6cd09920718f120753491040, 0x1319a48b7d40d85c921616054a78235d70c1db3994440503c0, 0x2071421b69931711d4502931c648259504b3c324e7de358140, 0x1c5052560924472a00d33c860e34c40165d19b7d769e10b540, 0x153605d27da1856491144c344c04f39d60871b1c240b796280, 0x81c62db08a7414dc80c40f39e14d65225f0d759551a118440, 0x1a35349105d4146c964321618b7dc29710e80731809e5453c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPMMPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), (-9), 11, 12, (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1e48f0c260c2465546a02172d139d15b4161131cd2997dc040, 0x164d064d3015dd0918052c83942521c670a7c468f61579b0c0, 0x66da65835654a24f79305f1dc4040cc4915e038220551d2c0, 0xf5497de0d26d81856881d62d40a075140d70404a4d9397300, 0x150d91dd7116820562903ce2e07d421e18c6c9617144353480, 0x978c55b3c42a051114e3422da5d671904741f4c8752183600, 0x2055261e75a3832484463cc2ca1c46567cd0501425d44dc6c0]
  let inverses : Fin 7 → ℕ := ![0x140e038231511b48a5d621f40b78f19a4456531d834975c040, 0x1524360b0877456601107ce59e19171b4ca3d234c508057680, 0x84950907de75c25a64350b28f5876cc0585c546010e3464c0, 0xe75c3496551180927d015a30b8032814467944d75886cf1c0, 0x103cc71b25978719680e0816944d20ca45520d74b1447d85c0, 0x1821f14d7103013ce7571c45896d44de45980628355a0922c0, 0x202dc6c205a35d14c7c40de5484d92924505d63d41ce606240]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPMMPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), (-9), 11, (-12), 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1e1855e055245d08e2d468f6d80d97ca4d034c2481c459c040, 0xc54a80815140f39a2dd49879b19c35605709425f1d36440c0, 0x64876417c429059321168538d0985dd71b31e0c93d55202c0, 0x96c308129c10d4df79d6a014b20e5115d61d06585463123c0, 0x207dc4463d82526d01422d751d21e4c46993833011cd296540, 0x162d13972144d278955b68281d14404d7d07192871833cc600, 0x120d578f11005370774e81108869730b28919835959f5056c0]
  let inverses : Fin 7 → ℕ := ![0x1c3606024533907436d42da64a49624854c1c615f7843d7040, 0x1d19150e4160d228c7c811369961736055e1dc14f6c20492c0, 0x26c830b29374e35710359f5181514090591957a049a1cf700, 0x1259551a7d31c62ca14d5c230804e60341b80f24445979d700, 0x207ce41e5cb29a4820513587566c91074c364f15c54c214180, 0x112d740951320172055a65878a0dd3027c759b1853ce112340, 0x1311d55704f18838578362049a7141cd30b29058909b7d1640]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPMMPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), (-9), 11, (-12), (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0xf7861442907074d97cd3096150d26da80e5022d17485d6040, 0x162ca65878c5544df11a08140f3977521cd71180815b2460c0, 0x1e7450a055244e6975097dc6c63d835320741904a5840cc2c0, 0x202da2115cc05f29340551d08e0cf6d819c10d647595789480, 0x921e4d260309118c6d059c64404774b5c538d2a07d468f540, 0x654a24f31279b0d938b21481d6854503567c71137015c2600, 0xc6178052d445a6564c134220e75c2871923c441f7832556c0]
  let inverses : Fin 7 → ℕ := ![0xb55f15934c5910c24095ce19a80a5131db48461e75c3c8040, 0x759b34911475c3a06585cc21140f29a7de0c62c2155053480, 0x1c4e07d245720e5856d531a6493d834204650b2907840dd1c0, 0x2060348a35e1cc6c511358171539021a7d709d18b5093d1640, 0x615e35254345b2d304475c61408921630781f3972906993c0, 0x1125940560f5810ca7d219a34c7152db51e7532203875c2100, 0x1d1853ce0585df79609a54a6472504e06cd0d130b708112500]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPMMMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), (-9), (-11), 12, 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x126152544d929f7861443ce0a020735671b0cc5dd68b450040, 0x1e6c568e2c874711958a70131581109751f40d4d23d82460c0, 0xb29379219115781d7197c96cf55468220e3415874040d8300, 0x207dc41b6025052dd45a6411d20ce5d654631e21310d2893c0, 0x156cc49d39935f4d03da5c12871987832481422e0511704580, 0x63cc25e74205f10a4190d549b6a014e5084572d64c770d600, 0x94913a029578f0c234c2d47454167c76585c86840537066c0]
  let inverses : Fin 7 → ℕ := ![0x1061718b28569f1cc79c6e00c24d234811974f396554251040, 0xf2a06537dd58431540b1c638915c2116d40da60279704d480, 0x174dd59544d5026073ce79c68540a24181f48b19b6440cc200, 0x207c859e7144db34c2d919055d04e1095c308744a6053da480, 0x660d7037d468e4c18055dd11655b65e1d12ca40f242308480, 0xe61c6c340f50120648b1512557cc09e1d674a1203574da640, 0x1c3594430472ca24e69211f78f61d5544db8083024065d6140]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPMMMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), (-9), (-11), 12, (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0xb20e0a051a5c510d3127475956c93c361e19170a4197d3040, 0x631775a10a24844e2d67191d06d85601540817cd4d23de0c0, 0x2074b28735809759f71b3ce51115a6434865497884d0101300, 0xf5547c40c960c6da20770614e7424572e02993414164de480, 0x1578c25246021d14b5137103da08d29f1c465819b0ce5c1580, 0x1e6c541f2463cc2d16a038d58a5430885d475c1136411d2600, 0x95081422da3995843d85e07de75140d7012931c60cc5526c0]
  let inverses : Fin 7 → ℕ := ![0x1c0ca4c73da10b65141b09420535e59580639f48961731d040, 0xc1c27533dc48e79434a1445d00d619f55a6584602db049200, 0x205877d550e35a61725114b4044d26c179d20670a3c3319080, 0xa7423d35d62193047de0c13458101d82c969551245c6ce180, 0x1a31f6131902480c181551c6d244439e58d7592c75ca14f080, 0x147202487d51412d13ca18259d6534985d06cc0da78738d100, 0x124503cb05a6144d70df20238d5593046c981e1c675615c280]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPMMMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), (-9), (-11), (-12), 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x91920c221a10f30b50544e64a5956d85e07de75c1cd4d0040, 0x1e6c538d29c18c49825445a5d60537c440f5607422c81d90c0, 0xb45704a41c6c355274e68234c24852014459f1d36587863c0, 0x645c10135958741b68508e80b7484de0cc5d47ca2523d8540, 0x1278f6a045065f25b19808131551d1c40ce5c814b29370d580, 0x2029578844251a64435f7011c60c93ce2d77454164d26cc600, 0xc7895461570a020e51310a1d245d68b59c6417d03580cf6c0]
  let inverses : Fin 7 → ℕ := ![0xa2481c635a44c2cf3950de4c261211759081b15f51975c040, 0x83601da7d20964502543974cb29d71815b5440d978c0463c0, 0xc20355a6531447895cd1967db05445081c3ce1c22ca612740, 0x111cc3de5956822590483447d70d26ca40614e62051d2d3700, 0x1c61f38359d65424140f1206da78a0911855c83551cc2d3480, 0x2051d2530d85c12867991446c734c5422df39c4502163da480, 0x181df38a04d24468b7555103c609616031279745c6d30d9200]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PPMMMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 3, (-6), (-9), (-11), (-12), (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0xc2d47c74d035c1853995843db25879d21780a543491682040, 0xf31275a2052d181f70a24655408e5c11cd6444164de6d80c0, 0xb5817ca41b6a039d08d6063d578c5c55117044d90c9207480, 0x649b15070134c25480b2137de0cf39a6585c245d1c4296540, 0x1e2523d856074544e2ca64141f10d4dc1c631b0c2214697580, 0x201422d751d7191d67c955b18338d29349e21140f68404c600, 0x93de1915dd2da1440cc5526028083944c12874197cd59c6c0]
  let inverses : Fin 7 → ℕ := ![0x974d31840350e2931de6c511a4556607c83cb717592182040, 0x175847550dc24234645015e60780e29f6544db2d268804f300, 0x1874f58969919335f40b1c129b45750e81c103092308155780, 0x1545019b78c2ca24205649f1dc38d6585035d31607443c8680, 0x1a42064c2034dc0816c435e5d17563895547c52ca60f1c6480, 0x2054a6994856017164db30b20718f38274d5095d17c441e0c0, 0xf15e6820581916c34cc2d27077cd11464980e21d5d6550280]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMPPPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, 9, 11, 12, 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1525e7512ce21a5058025d63441d94d230660f0db40a71f040, 0x37985c876068b09438d7d311640165c4456d528930f487180, 0x1b48360d30b8111855da65011c58a7de54f382053207754240, 0x186cc05c4d664d4072846912205ce0c215d49519e3c97d42c0, 0x161c111f40f19b69d70d0984890d93915172c521e4ca815300, 0x205082dd5cc79244268e1440c67104c77d928d05655825b3c0, 0x1218920274e81f58b2815d140568f11960c0d551334771b780]
  let inverses : Fin 7 → ℕ := ![0x1509e7431983894d281734c70521a44b6c47d93ca5901d4040, 0x1a4df6cc25935e7502164832cf11550560719c081291817380, 0x1934c0d08144dd54f2c219f61228971b68e0451175917881c0, 0x100c629c7d36603da2026c949714e61e0551115872d434c740, 0x37065956173922a008b15131b68d5012444077d921d3d3780, 0x202d970f0952846c615f3585ce05421a7490de3104d24561c0, 0x196016c308f30b4d72071a049139a14a59579d11f40d25c500]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMPPPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, 9, 11, 12, (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x2055420719c7d665349140f38d30b2897986da7571440c2040, 0x150de75c5904ca65848c6c97cd10705744b15438880268f180, 0x36066d02846942c25ce15d81f4c758d05971121e49530f240, 0x183de4cd0856911952a05092173015847107d93836d21dd2c0, 0x1628111f5024456cf0d93501dc4c82e05da39d486795258300, 0x1b54f11940580e0985d62da21d4544c170a3477de306243480, 0xf4893031852027545cb39181a64729f05011359560d71b780]
  let inverses : Fin 7 → ℕ := ![0x2064b1da2485ca1987de59551349140f38d31d71b1440c2040, 0x545e75c4c35d631b8086552da08741429848638124f7c4340, 0x1140648975929f54d1183c521c0943035db04739e4da8162c0, 0x1425e08b15922040d59374460a7c770f0554910d768c19b380, 0xc7052105ca5022e011b3c76525894c135f0ce44661d55a780, 0x191c640b8127165547ce3413db7982454ca0d120469d097300, 0x113015c30903c554719621f48a81311d50d79939b6897182c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMPPPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, 9, 11, (-12), 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x161d94056de4ca34471f5204482ce69d4953c93031985c2040, 0x180de25b30f3912ca11f04d0852145da65c5904d21dd815180, 0x202c55c809d3836d531849e3c670d1c14df40a59911a454240, 0x1b18580260d7de7574507074d60440d928955438868f48c2c0, 0xc19e54a71b4917488173851077d62c26944cd4016582433c0, 0x120c25054462487983db68b75c4c44072a07d938d3015d6540, 0x35586d03c458d65320719225f28171108e81a15d50b5cc780]
  let inverses : Fin 7 → ℕ := ![0x1251a3156cd7840e029364b45d24e5c73d82107c5716182040, 0x351e10a70c2e034908e1c660869949b5d674f1414157d14c0, 0x2029268f5c41947475822d30c94593957c805c35078561b300, 0x1d6585d380531b59024844355410768204b28649f78e35c3c0, 0x153de5db68b14450e74a25960705322035c0d641f49108c180, 0xa2574505132160c205d3e06cd54718548b65831a70e7de100, 0x940118d7485de0d97c559231c6ca60210f4555131da80b380]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMPPPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, 9, 11, (-12), (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1610319e2553db48c2da4544df64e1481dd81709835070a040, 0xf11f0597162c26857542434874cd31b40a80e21e5585d1180, 0x37983ce75246054c19c6da2142d75994c141f3421441ca240, 0x1b18550e6994132963447070573184950cf25f79d2200912c0, 0x1818921715b54a3591df58111a5202ce4503de30309d713480, 0xc05c45d5da3c64896036de4c82ca64440581f50238d1d6540, 0x2069d2c544808135c7ca1135901c65545ce0d961b24c3d2780]
  let inverses : Fin 7 → ℕ := ![0x941c2836143c62206924574c464e1565426cc2dd35f787040, 0x978655b3177040da1543d108b80838d64a4c740159f498740, 0x1821f6d44d231e38d5d02da64975c1d63c20510d5144806280, 0x420719381b68e41631d60d09929c54f05724549f7942c3440, 0xe5081036905a071364f0812ca24c5c735879d55f6d1185480, 0x921271e4da3556c204745774b6451203ce5900d828c5067c0, 0x2054179619f2072d134c4826d00ca5c475415a3ce713259600]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMPPMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, 9, (-11), 12, 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1849d44b38540719b7953c309a11c4cd31759928950881f040, 0x35602843da38d7c97985d109d5135906d230b1481c165c180, 0x1561b30f19e20b7600941576990ce45c4047d328158d1d2240, 0x1b68b81150e2023504c41d96090c615d5c171629f78f495300, 0xb09721d3a069114465029551f58770d0537920d830625b3c0, 0x205ce0856942ca71b54660f2484d245004c0de7477d9344580, 0x1219121a75c7d03ce6531ca3580811036c58145cb59524c780]
  let inverses : Fin 7 → ℕ := ![0x309578e59022028950535f7594db30b70718461768f491040, 0x1e5d54022da0d44cd7cf38a48c6d960921d5861411dc811100, 0x1625a5cc79141f48581420234b70e11d6070590db4ca3d5180, 0x1d18530981f4912c809b54371611a5c17874194ce3543d8280, 0x1a40970d09954678f49128861405b3058130dd3845d61df2c0, 0x201481d759b1137c155a3ce34c49e0ca65845019470225d2c0, 0x96416da2dc5501c51085207985d64421920dd4df28d30f380]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMPPMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, 9, (-11), 12, (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x186d275c28d3062430855131d66503ce4482da11f795817040, 0x1b7888025da74771f4c140a64d61245438510f24c2d6543180, 0xb81409d45c6da6585ce3507d610704c0de4953c61484ca240, 0x1560f0db25421715011358d70679d2ce09a46029f0591d2300, 0x2039971641334729531b3de6064456947c921d5cb081103480, 0xf4865496024506c581a2077cd1190ce7542ca05c4de317580, 0x360c3da38808d0562847101c66d551744b15d81f653489780]
  let inverses : Fin 7 → ℕ := ![0x318575c7c83e009011349e2ce34c69925b5ca458507595040, 0x1d59f65781a44f6c40cc54e35320b4061521de60128909c500, 0x1f44a71a6585d655021e0c96d21d44cc80204438614f2dd340, 0x818f39170a11f61381a50225678c4813476d90d05d574b140, 0x202d221d50d7911dc58c6813db4df655197289610383085100, 0x154442c65d439b08174a15f65880c40324871349e58f35a1c0, 0x71812133dc15f31638d1032d275b61e29509a4502548195c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMPPMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, 9, (-11), (-12), 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x124544c44077de3db30309a74e35970616028920b595617040, 0x379808134c3ce1504d225b56045d50b5c86847d929c587180, 0x1b79d81a2ca5541441c14d66580cf19231739120235071f240, 0x1824c79519109d21328d1d20ce80b15758164471b6947d03c0, 0xc2ce69940a0443c90db19e21480215d5d17074df58d612540, 0xb08e65378951769141b14881f05c3440d530660f49d1ca580, 0x205c250e20764318954f68544b75c4cd7ca1164013186d2780]
  let inverses : Fin 7 → ℕ := ![0xa65844d59238308511e7607db5d03d518920768c2dc513040, 0x101df38448919e2c344d5543d66586da3054ca0815c881d700, 0x1d09f78381c4502926584cc20438914b6da04754d5d63c6500, 0xf0dd60718526030b70459268205051e3957d74db348459280, 0xf19230951d7032c50501c229b5de1207da59121335854e640, 0x1141b10e51774760129970559519e3498026920c84cc2df3c0, 0x202c13ce0d36447c855d34244751c30540a59b69748961e180]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMPPMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, 9, (-11), (-12), (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x309170749d80b69940a54c3ce3586c61444df7892145d6040, 0x185d12c57488023470447ca65c5906c90ce6944de54f48c180, 0xf6844077d634c2c205960319255481738545d71b7884ca240, 0xb28d7130507c954378c60645409a7571603881d66443db480, 0x202841d33503c624c6da15439121705c7d90d279809d2d6540, 0xc0db1482d708e64719581a4504d22583de7547c134470a580, 0x1b55849181f3594d61033c950b39d1ca04c5da202150706780]
  let inverses : Fin 7 → ℕ := ![0x1920769d35758e0c24c425b7954503d261418570c2ca81f040, 0x194c66d03494607cf1481c378e10a5c275231a5817142d8540, 0xd6c520719f51331a3ce0d025d80b6585c204471129e496540, 0xa65535d08e1533065d070145a0c979481f6081d22c458f6c0, 0x202c710c55428638205270841a6516d60df5cf7584de245340, 0x131ca2437925cc6815083ce4502d81606c235c5957447d9180, 0x1b68138380861e2567d15dd7044cf64a40c4873421555062c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMPMPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, (-9), 11, 12, 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x207d425e3d21851030985da3882dd45065358771b31528d040, 0x121c15993502847de4dc45475730b3a020215a3d825b0d5180, 0x1b40468204a24c18f38379d16051720765c7d33565584912c0, 0x157986cf0d929c1164131c625f05781114868b50e342752300, 0x1629349524360c04464e45a5087600972c56de19c35f1d03c0, 0x330f2487926d551310d1dd3822ca81a6417167d0157446600, 0x948319b69d71005321109414e5d62e054f10729f65834c780]
  let inverses : Fin 7 → ℕ := ![0x207dc3871922d44c911e29a34c6d10853c3750219617595040, 0xc5d645410870641d0925604da1cd6cf39914b7c12580ca780, 0x1025348a81d2c438614f20309f5951d805a64d31745e51c6c0, 0xd41f0d874969e39680750231570614121944a4d22d76c43c0, 0xe1083c625255932071179d4c20541582df6d00c729668d5c0, 0xd1db48964c2c110861759a0c679151f3ce75c4c2155810280, 0xc18169971b1443ce2d259f5182900c234781521d4497935c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMPMPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, (-9), 11, 12, (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x961731b6997103d24607d44c82ca3561071950de745382040, 0x2055424809830f79348758a7c111a75715b41935c44b383180, 0xf25255834776050e5da21119b0c21447de30140a6537162c0, 0x164055022e038875c2840d91c15d168f6126d578625f4cd300, 0x360671b24c54f10d41f1ca4c159939151781a09d2c521e480, 0x1b3c330b51d48615a38d0914044c771f6412a021759525e600, 0x152890d23063ce7511600972da5081d04d67cd05c11961b780]
  let inverses : Fin 7 → ℕ := ![0x144c615971b69f78c2124565585c335d3ce81028910b1c2040, 0x2045734628e21a3137de5951496031d911275c5012cf09b400, 0x182ca64341415c54275711e4878166c90467d369134c3ce200, 0x1a1075d624d48b3e021d0ca39f3190816d51584467944dc400, 0x950219d70839f28f64b44131560d59a1526c34de117807400, 0x830268d8162c118511b3d94917d551d7090c73985d0793280, 0x142415c609010348a80f2dc58c65821b45f78e35a5457531c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMPMPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, (-9), 11, (-12), 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0xc5580c649e3db40a24852008539745a2dd71f1d94c4356040, 0x120c276069938d1d03c97ca11655e61730171151320b15b180, 0x2021e1854423833c441c59961b54a35f05348775769424c2c0, 0x1b0d97074df78948c60d40111a09438845d15758b2a05463c0, 0x330f6126de7481c13592964137047d45c22ce685811189540, 0x96da75254f3912d41480815e07d06440de4d61ca70d306600, 0x167d904a4cd09824355474e80b5c868f49140510719c6cc780]
  let inverses : Fin 7 → ℕ := ![0x1221a28960c19e3827d315b35764f0e02d65541dc404751040, 0x1c4ce74909b68d3103c71a021655960b1125055c10d17de280, 0x2031e1d44054911933c42896d55d934204e0df21d71661a2c0, 0x469929d8107952070ce6d72d304d51618560c7022517cf480, 0x535a64f6c751d2d204c41c11178855f2530985c318e80a580, 0x103ca7457de3414486d625c60e6991035c68141c254c2d3480, 0x117c14c40cd7983e05546cb28931268241c5ce185207599740]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMPMPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, (-9), 11, (-12), (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0xc3de24809152069d2d759f29938d71b413495603185107040, 0x1610308b69425279320741961715b54f39d71181f04a34c180, 0xf49b18954379834775730140a11359971f50239a1602112c0, 0x931579d20b3833db6991d37cd5811101545d119c2a0098480, 0x33186de1924503c97c72962d44cd6417046827453885e0540, 0x1b0d21c63c47d94c135071655476039708545a21e30b289600, 0x202c521439175231b24364434205768f60654a4dc1d641f780]
  let inverses : Fin 7 → ℕ := ![0x1849e58d31740751321928968b7cf3a055175c08510319b040, 0x719728939b49142035a59821330b0c27046555013df79d140, 0x429954b78631850d6c939f0918075d305070359d14f688480, 0x445d70659550224f78a48120c5d941f68581b4c72cd603380, 0x255c1cb74935e0d20503da6585c539f45358451b18a808300, 0xe6463d38086013124505de2546cd54510308775c29a7cb580, 0x2008164658d4cb38425c1d868331b4577c855d14a7925103c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMPMMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, (-9), (-11), 12, 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x921151d1441c66cf48c2ca35641371f64355e61781a382040, 0xb15a11934705c59561b30f2433880945d140a4d27607de180, 0x1b0c615010f39961244b8027576947d358a5497881dc341300, 0x120c25c82d416045a74e35f0531161d064a71b54660931e3c0, 0x158143917106c521a65379d1ca7c94863c331704435808b580, 0x202896da08d3064453972dd7040de4955084c764159f40f600, 0x360c54f68b3a021d4421575997062544cd4012847c749b780]
  let inverses : Fin 7 → ℕ := ![0x530870d5c42c719025d39578f5834544d281f6586da282040, 0x40c215851e7152d758c1c628948f6d380844e6817dd40d640, 0x1334744480f61740b24e31655c6990c150a20615e75b7d2080, 0x184825492162c574e1da4205cc0544c36ca11c34664f7de440, 0x1f3d349b65654420181e50d71a2dd14909039744c6062831c0, 0x2010e49175c1c150530b24d5c30956994df78a2185903db180, 0x1814158f09b41f49174c2c354971929e68735710e4c6814200]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMPMMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, (-9), (-11), 12, (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0xb58a4de1892077043c348c6d580e65809745a51d1507cd040, 0x2008140a10d61b2433153d27576994c759f7882c550e45c180, 0xf38235c41b79244b2990d85d654950874718581a11f4c1300, 0x1b0de30655408b69d4453978084d611971f1c128d40f258480, 0x33885cb80a7c949579819151334c3da09d71b1441d0641580, 0x93170440c215a2118147d91d219b3de74b38d5904dc295600, 0x150c63d830b5171480914044d26da39d81f05c599347289780]
  let inverses : Fin 7 → ℕ := ![0xf0dc19744834c29f40775324454e09281e69961b15650b040, 0x2028944260f39940b5053520dd4c46951dc5c830119b59f780, 0x71192dc6865124503cd0d85db81f74159538c2892054de080, 0x1129e58b81730248e6da3c154511319d6070d025c50d7d9200, 0x1b65528920c0d474159141748435f3ce71a61e1531c680b080, 0x154cc2c439848178709415058634921f28381744f65c6da740, 0xb2813083ce19c60781945051374d15b68309611e5d27d5240]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMPMMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, (-9), (-11), (-12), 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x93180ce2117606822ca10d7d94dc1c649e3db554157590040, 0x1b79d14e81f04c3d824869929c3504c40c251744b587495180, 0xc2ce4427570441ca3597066120de2547d06da1602135953c0, 0x202966414df7986c318949168b5c214851d1d07043ce34c540, 0xb52045c6c540a55e18f6847c90cc5c81d349d39960204d580, 0x126cc19150e5da75c59f1c12937882c51106433c956008d600, 0x35585e02dd20239a51334764458171f2896c615140f48c780]
  let inverses : Fin 7 → ℕ := ![0x1844a64e21741e1031c63cb68225c49f55481b34c153756040, 0x1b69f7908134962050893431ce5dc3d819155410174c2ca640, 0x62ce6d324851168308c11074a05e5607d63455d21d83dc640, 0x206992875d17583de04b6d34881440c241f50c25534658e700, 0x1e45621c6d31853415df28975950708e81840c2d56923c40c0, 0x450f5d67d824165515b42070a1da09e35118e4dd30b203480, 0x1c30168d25645e74f7d55031851174c26cb2994881d0818380]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMPMMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), 6, (-9), (-11), (-12), (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1b54308e34c61781a74b5137892071851103d245c2967d9040, 0x2028d1d665848c55e7570811137c90cf6943882c545071b180, 0x378c3ce7602d71504d605c19168850235911f1ca5586c9480, 0xc2da64741b78808552039745d71f04a4cd5843c9603192540, 0xb3994c140a2545da10330654f79809d1d26c521181f35c580, 0x956021370704c5d64190d274539151f7863db6822ca10d600, 0xf60624c6c339a1600912d65547485c13507ca65c1074d2780]
  let inverses : Fin 7 → ℕ := ![0x170d15468160996047d34881ca25c6da50540f38d30b79d040, 0x203d654308b6da51c5ca4191443097981df388741191353480, 0x1a21f6d20cf28461414d54141675c2de64608e1d15c980c4c0, 0x1439940f69e7454890552c245b1d32a07cc198703588117340, 0x510f30225678e5c145874a19b41f0d381a6472d221550d700, 0x1e30b45b2075015d67cd71239524f09814481d68a4034c6640, 0x162413c66d81df3524500c250a8192dc4c874e11e5c5695300]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMMPPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), 9, 11, 12, 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x186d254624839150b8173036504d61ca7de74215a3c470d040, 0x2009a2d115b40765f4ca7015c87520c660d11654c78f394240, 0x152a051738324f49830111934221a44615d71b7931df4162c0, 0x35496da3825dd81f5082ca0567136583c67924501441cd300, 0x1628d7c469d4572c251348719c40164e1488156097836cc3c0, 0x631225f0477546a014b38d4c42903c30985d665c4487956c0, 0x1219b3d55055da64a24c2dd3a044205320771f58d4040d8780]
  let inverses : Fin 7 → ℕ := ![0x152ca2437c646050e7573de61015909358c6da35c1c4488040, 0x205853d369e5cb4481c254e71910328675405060c6c935f480, 0x1e10728920e49670281d19734361b45505f64f14c2d3690500, 0x1758960f75c34c6507d53881c62db0814d27940ca14481a440, 0x97456900db34762021551364f04c7825df18a4912dc116380, 0x167036460571ca24809845e14e35349f50f7446a055030b6c0, 0x102014897985c264771b3203c57511944d654b29f6840ce340]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMMPPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), 9, 11, 12, (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x162ce51364d71b3de0c26914077c42892205585c575218c040, 0x66de54360c3ce44550221d81f0572da65c29010758d4d2240, 0xf1956c97d30501440d91ca34c49879d51a80e09759c4482c0, 0x205dd7011131c615b68838d41654a65f7924542c260f0c9300, 0x1530b2811dd4605093c47107cd08521768e0c679359961b480, 0x1834468f49551739d0816504c81dc7d62a014b44625e3036c0, 0x348734158464e15a74b80245731b40f54960671329f508780]
  let inverses : Fin 7 → ℕ := ![0xa3d61596136c81e025d7044915de6827cd30b40318e554040, 0x1141e48a7cc2db3857550c25c865811a3490531a05877143c0, 0x96cd30474a50e18578b68f0d88084500527024df5d6547640, 0x2030b79d5953457d03c868a2511134811ce0946585db0c6700, 0x1844769308b10330581718165254a41f79d58d6c839424f700, 0xa34458e05d4e060c69945b1d27177c320b1503c625e095500, 0x1310154739664941b2c319f44d31874f5052827885da812700]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMMPPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), 9, 11, (-12), 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x625f28d11a44260f3856de74852054c2d75874d20d941c040, 0x1835059550520b45d0811d97c471b49e4ca81739a3c6303240, 0xc05910a59c7de24f5585c23836c649140735321a8057542c0, 0x2045469938d0852ca2481df5815dd4986cc7835467131103c0, 0x1224c3db40110729c35f51359960318545768b74e80221e540, 0x163592814df4055cc48719878f10309a75c44880b3942556c0, 0x33d254a41365c1dd81f04d31825b6851162c251720e446780]
  let inverses : Fin 7 → ℕ := ![0xe7924424da11728934f1c664359570c2dd7d022051b158040, 0x944c58f3864a021d71b2cd5de1477c360a0594c4690095500, 0x56580da3c67944db54220d30b59126005c5c728e11d4127c0, 0x204893852dd70c3d11de10d7c205b68a5d65544c6603219400, 0x55021d670940f2910534a02db74655e2177c360d319384680, 0x76912ca04c7925e00846d52594057d619d0c851360f38d700, 0x1550159838d65018a74769e0db7c449125c3c55c230b8084c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMMPPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), 9, 11, (-12), (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0xf11c6d07ca64e35358b6881c615425879d8153034915c2040, 0x180c22176a015b78c3c65542ce4504c13597c4296707752240, 0x319e4d254a3441d665c7c14054540985cc6c93ce69d2202c0, 0x1611071364734239d2ca05714851a4607de2550db18c60f480, 0xc2c244625f5816446857548173833db49835c2901d321e540, 0x67011ca80e1444df51758d3127832482d174269940f5586c0, 0x200852d775c4483944ca24c0440d96064877cd41655b68f780]
  let inverses : Fin 7 → ℕ := ![0x96cb29e75364c0d520e58511c8185c751a3524503df182040, 0x1a2570c561b2a07064d23423ce5502d644705d1146487de300, 0x24de11424554c2d66ce75c3d11c664a05a2035df41880d480, 0xc2ca59d18e6c34a020f70135e09764455425068545f1d84c0, 0x116824c83155ca41905210b74634f2607c76c315c51639e600, 0x1b58f25f0471825130d55d028511a4912dc34c760658388780, 0x202416da10338d70615654b6470972127544d828c7903df440]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMMPMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), 9, (-11), 12, 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1225469929010f0d561b78838d30b81759c7d31c615d442040, 0xb3821501dc05349830319b3da45775422028d11665f795240, 0x1551311c6da3852dd8112077d62897836025c164d40f486300, 0x30942d655b49114868429c19879d1cd4d94013173a07c93c0, 0x62487423583d531e48339141b15a8145cb29f0441d9713580, 0x2015768b0884de3ce65824c49d71058d04729519151f1036c0, 0x185c82d170d7d04ca0561d256009a74e5051190c96cc3c6780]
  let inverses : Fin 7 → ℕ := ![0xd25310a51d71530b59e2200da61140f39b7d21c61595c2040, 0xa10335a49015638608c6173dc45f21580904b6d374751e640, 0x1544d59c6da1cb25081f7835051191815cf39348261d30a200, 0x40cf39269529019c6de2d96090453077530963515d481f200, 0xd21674340e11a2c160c0954916536d72897de1603c651c1c0, 0x2011840f05d55478d20565118e5d63127094da2877c309b2c0, 0x1064135b14e2207d444b5d27180cc68475619e4c22891cf540]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMMPMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), 9, (-11), 12, (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1561e49114881f58a6503c630309739d71b2542da1131cd040, 0x205cb28159960615a44839408d7101036d27477d378c3d5240, 0x66de21d8052ce0915da64d40759551f0447132893c3498300, 0x318961b3ce4545c574b8026881dc05058428d4d97de54c480, 0x1808541b6a02950ce64719171f3443de7544d22485c130b580, 0xf68e1441d219581420b08165c29f25e0d85dd4504d634c6c0, 0xb46038d60f4956c551a7422130472907c464324c5d6706780]
  let inverses : Fin 7 → ℕ := ![0x1961e30b28655f39780811d7144cd0911d625a0d26c540f040, 0x201c524f2d66997db09218a54e0d340479d0542185cd311700, 0x1b31e7097d44c254f38d20359115848164719d42068a1172c0, 0x1314454e71119d5cb0d81c164c6da2025097903df58a812340, 0x1a40c2d171b56014160a24849d3563c30991c651378e5df100, 0x1738c21005f44a24461615a1c681e0c250f3556d975c2d3480, 0x1e2c14c35d425b1446154197cc69d70680d1d138258a2123c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMMPMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), 9, (-11), (-12), 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x319274e1512202895586cc2d70947d01d970d4de3da116040, 0x205d63504c429c1df04c3d20db14b74220e45469961e546240, 0x126093170532906de0d580b59c19108e69d5052073597c43c0, 0x66177482c234c7893db6851100590ce52045c4df2961d2540, 0xc4896c679d1d364a5542d15c86a01503ce3580c204471f580, 0x183d53032545ce80268b28135f7884d245059910718575c6c0, 0xb39941c04728d1033c63180855da45d81f2485135956d2780]
  let inverses : Fin 7 → ℕ := ![0x183467494c429440254e1de68c15c2124575992df6c380f040, 0x205843584071857de0c86d225c4ca75439904b5c23da44c540, 0x130d62905cb11f7115096a039804c15d49978718f20254d6c0, 0xa19774851339f78404b1c225054c6586c559c0e049135a3c0, 0xe09b68374f5c844155461f48c2ca2604d679065c3441c6140, 0x1740f0c205522064979a34c2ca7d845d5136ce185107716480, 0xb28131c0ce7923c510718235d55f6138192486944175916c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMMPMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), 9, (-11), (-12), (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x32556d260f19151a80b08838541378c5dd1d611c28d65f040, 0x2009171329530349e7482ce6991103db1545d60477cd606240, 0xf38d10a5996176888052d175c18c6c951f7950c20501d3480, 0xb5c574235359c04c3de21480a64339141f2586da107192540, 0x65605ce65c1ca04d41b78931809a1512137c40cf49d50b580, 0x1878318510f69181f5955130591cd3122485c239d2ca41c6c0, 0xc2da7603940852074915c111365058d71f2893d56036c6780]
  let inverses : Fin 7 → ℕ := ![0x1508d2867560db2c879739c60f69110c5057d2259407813040, 0x2015655d31140324868a71778e3521194db0541822cf61f1c0, 0x1528945035769961b20b08148481f78e4dc3160cf51d1c6140, 0x112947581c63c87d905268230b54d6d681025310378539c5c0, 0x1e25311a50e6d07417c328531519c59109848b6603481cf5c0, 0x1759f18205942025551348c60368738d1442ca3dd71b788440, 0x1c28174b0de3c54cd19a41550e1db3207c9217582611119480]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMMMPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), (-9), 11, 12, 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x670d30b8115053825c869d49b0c93d561e4c458a7c7419040, 0x207d320719b40464a7015dd38d59578309468f6093124452c0, 0x354a24875c10764d40f3944d26172d16a008159f78615b300, 0x121dc7d421141359960d08b2a05496de74568e5cc0440c63c0, 0x97c428d0531dd80520e44631e4956cf0d971058b517682600, 0x161cd7d004a4dc4578082dd08511a64e0cc55425e3d21986c0, 0x1518948360c3c435365f04729015759c6da2ce814751088780]
  let inverses : Fin 7 → ℕ := ![0x1b14a49f41308b54731925168335779d7063941206083d6040, 0x207cd4956895c74cf38a7840d921140505619d71b09830b500, 0xa1856da08b5cf3877d245031551358135e75c6040d9809200, 0x1074c2de3495951d73dc62069904850649139b7c22840d3140, 0x177d060934328110738568f4c831471119d81565259e2c26c0, 0x1574649804e3425a02486445dc14c78a4da1d47c340f2d16c0, 0x750114c2ca55b38d80659d1106485da25178249f3d87034c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMMMPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), (-9), 11, 12, (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x1665c2897de3150c22ce45421775219b6a01441d03d8353040, 0x2038361b3d529f51769934244624c05611321e48775c4052c0, 0x655e4c759f35c10a8084572da0814193947456c324f498300, 0xf78671181f0440d91ca34c6d05952585c568e74220b513480, 0x1550949b78330b2997c43504d67011c614875168f397802600, 0x979d81409758b44538d04a4046881dc7d365818c3c34956c0, 0x318f1190573124507c735629371b24838215469d2e0558780]
  let inverses : Fin 7 → ℕ := ![0xa6da3de30b7c442061208e4c61540d955d7111cd2485d6040, 0x2060814471551d58c6972874436df4ce0593c919008b792340, 0x1569e2581d030249b7ca7434cd10b64145615472021718f380, 0x1b69f1dd44958c2cf3830817108084d211434555e2985c6640, 0x355b24f70758111081f45d2121854d961778a34c2d4682380, 0x1d2df78c04f24869909c2835d115550661280e34759011b4c0, 0x454118f3877026920c84185d678b4d915134c51f25d80a6c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMMMPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), (-9), 11, (-12), 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0xc2ca8055c85097d03c435655e4dc1dd4831986da64e442040, 0x1260d4df1ca41c4575990440c251d15b31e3d518920e6a02c0, 0x671f04a4d91074162d45e05580c949b79d08845a14e34c3c0, 0x93db41961e18511a75c04d7ca5874d24548082d708e0cc540, 0x35541514131160577486822ce81f7893121cd64a71b18f600, 0x204463185da2dd3944d67c44011d970d08521e0cf4952896c0, 0x1670428d4052d17600982556c365f51a3ce5cc053207192780]
  let inverses : Fin 7 → ℕ := ![0x1d5d030e1c61486d24593cb0d65444e07de61a349714282040, 0x270a39830351f59520f7605d924478b05a1856c73524504c0, 0x1278b29f3066904d64546cd1d70440c255c3886201593c9740, 0x945a55479671b18f04a34c2dd7c44821d08083996170c54c0, 0xf38d5451131c15987de68a71b09020b4463142437598125c0, 0x204c860d05a39c6d41165457d119731d6430893de2921cb400, 0x163815df44c3d426048d18261b2ca70865d4c510369e4151c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMMMPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), (-9), 11, (-12), (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x92175952a014b51d08e45a3d818c6c349e4dc10735065f040, 0xf7832556da09835349175c2966411107c718552020e5cc2c0, 0x205544df11a21e3180c624f38d58b29971b4054570811dd480, 0x1671f29365879d2d768520740f1033013424603942526c6540, 0x30882ce6a07de1921ca35911358141c4545dd15b24c3d5600, 0xc55e25f35c05714e0d91d610a41321469d8022d118f4986c0, 0x67074c128961780b69939d2114167d408510d3125433db780]
  let inverses : Fin 7 → ℕ := ![0x1a08a5883520d079d71724b4c445414e61b81f18f647315040, 0x62df4d26da3d80d070759550c8045c205174528920d799380, 0x2071808b29a31618f7de7411c949141738d4d90d421b545100, 0x879961f0d56da5a00467042514072cd5dd15348250f38a300, 0x1a65820c19b48124f08a4162cd0dc4c475415e5571d181f380, 0x971e29a04b5026127cc38318f1166e01d074d4c55d1548640, 0x1734149f09551960e14c74640f0d320759b6917a028910b700]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMMMMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), (-9), (-11), 12, 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x2029310d40f3996092115dd1d20cc5547de19b68214b59c040, 0x361e74e0882d151a81f41364a3561dc6c55c110f495189300, 0x951d44568429059970d7c131e4986c356008b3972131c63c0, 0x1274510734c3d525b78308129c1985cb81421a3914197d3580, 0x156cc5d629f1d905348645c4040c978f68b5053a021d08d600, 0xb7604425176990c615004729578838d4dc1167c93d83126c0, 0x630b28949169d71f1193415956025e01481d06cf0ce513780]
  let inverses : Fin 7 → ℕ := ![0x202ca4822076174c334c79051b69970e11f59544915d3c6040, 0x1551e74c2d645f24e11748561319c3c165009a34328781b200, 0xa4d079535b58e1972df10f7580475112198050c271a309480, 0xb0d57d058810e34160a0a01856476da3115c970f79d513480, 0x668d1127cb60175c8095954d130709e29b3856542103c35c0, 0x1e1cf7ca05960468841b2c275414d30381118e4965495dc4c0, 0xc5816171d950f35140309b6881844df79d70a2602d514e480]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMMMMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), (-9), (-11), 12, (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0xb39d80510d7063c33157881ca4d24506da6585d67c9502040, 0x949b3da3824455085cb80a55879d1cd59971f4c14040c6300, 0x207c41dc2904de19b0c235830b69d4545c520e64159524f480, 0x61503ce5dd71b25e0d808b51f04c49580845a10a353647580, 0xf78c6c538d04465f1c654349d0882d15da8144dc416289600, 0x32487452d67044c741f7926064603946825c129934c3d56c0, 0x1551d2ca7cd4190ce45c04748624c5e00856884d610f61b780]
  let inverses : Fin 7 → ℕ := ![0x1d1537992ca2481c65033ce34c5df69581011245871b582040, 0x1320f38979c29054b4571df64575b3015128163426040da180, 0x207d839c58f1d22c510c64135a0884d141b0c975729e554180, 0xb4166996080d46c131110d25e75c14e4865ca0a07c75533c0, 0x959f40674a5c12c44c81d130581b69e34308e55471848f640, 0xe51375904b19125a08c5d23d50cd1446c77de59071880a200, 0xc6c179408960334681f1d155911668e75c3c84902855cb4c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMMMMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), (-9), (-11), (-12), 15} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0x64833a008b45d1ca41670d65f7884c43db31825551a157040, 0x96c539a2dd7013561d04d91033124570885207ca5587863c0, 0xb39151d1506da11665c19808131780a3537c920749e0cf540, 0x308521a64110718c2ca2544d256045c6de74e35f40f617580, 0x202d655e24c3d26c318545a0945dd20e64a4dc7c44011cd600, 0xc78f69d8052d721108e51f1d358129c10d4190d51894986c0, 0x1274234c55b19141c1d960324f3976a020b50510a59f053780]
  let inverses : Fin 7 → ℕ := ![0x1c40f61328444809418535f6552dd4896961ce5e00cc79b040, 0x81c36997dc4843161494ce35405d5cf6c680a54279140b600, 0xd24471465855239605d28579a09f2cf80c2071936d70d1400, 0xe18a24c2dc6c30813d24503451081d65544dd61779981f680, 0x201dc3885d22c13de7502584c564c09a7ca6cd0d5506591100, 0x1b49f70c05d20260f1934035897942a064d11744568b1d5380, 0xc1017d668d5133856c90a061740f75c28644b55920749e0c0]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_PMMMMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-3), (-6), (-9), (-11), (-12), (-15)} : Finset (ZMod 33)) := by
  let words : Fin 7 → ℕ := ![0xf4914165585da65c6de7603944df34c2ca2481c61440c2040, 0x207de3171506c95023991d610f60645d2da21304d70a543480, 0xc60339d2147ca6444de24f6854602d708d58141c1d26c6540, 0xb51d1d07c960245c1927885c131b14e6843590cf560293580, 0x955e18f6c33127455202116822ce5d67c74dc11064128d600, 0x631551a74220e4578052d67011cd4d97c42903de0c94986c0, 0x318930f38d4134956da8021482d151775c7c1107296658780]
  let inverses : Fin 7 → ℕ := ![0x123944d65585da65c6d03df79d81134c2ca2481c61440c2040, 0x207de30564a50f7120d720135a41519d2c46094ce6d10961c0, 0xe6547060d15df30905a5443c749d2a03584db14241678b200, 0x46d379638b21944115f0945dc18c24f80369275534a1d8400, 0x142de5c86d114134c7d525848670e0993c381329d587690100, 0x152c66d105c30259279d3435c81d839f4c91193e050a15a400, 0x132412ca5540c230458d61739971b69d3c579019f447812200]
  let row (i : Fin 7) (j : Fin 33) : ZMod 33 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 7) (x : ZMod 33) : Fin 33 := Fin.ofNat 33 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 7) (by decide) row pos <;> decide +kernel


private theorem packet33_MPPPPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), (-6), (-9), (-11), (-12), (-15)}) (by decide +kernel) packet33_PMMMMMM


private theorem packet33_MPPPPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, 9, 11, 12, (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), (-6), (-9), (-11), (-12), 15}) (by decide +kernel) packet33_PMMMMMP


private theorem packet33_MPPPPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, 9, 11, (-12), 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), (-6), (-9), (-11), 12, (-15)}) (by decide +kernel) packet33_PMMMMPM


private theorem packet33_MPPPPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, 9, 11, (-12), (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), (-6), (-9), (-11), 12, 15}) (by decide +kernel) packet33_PMMMMPP


private theorem packet33_MPPPMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, 9, (-11), 12, 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), (-6), (-9), 11, (-12), (-15)}) (by decide +kernel) packet33_PMMMPMM


private theorem packet33_MPPPMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, 9, (-11), 12, (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), (-6), (-9), 11, (-12), 15}) (by decide +kernel) packet33_PMMMPMP


private theorem packet33_MPPPMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, 9, (-11), (-12), 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), (-6), (-9), 11, 12, (-15)}) (by decide +kernel) packet33_PMMMPPM


private theorem packet33_MPPPMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, 9, (-11), (-12), (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), (-6), (-9), 11, 12, 15}) (by decide +kernel) packet33_PMMMPPP


private theorem packet33_MPPMPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, (-9), 11, 12, 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), (-6), 9, (-11), (-12), (-15)}) (by decide +kernel) packet33_PMMPMMM


private theorem packet33_MPPMPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, (-9), 11, 12, (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), (-6), 9, (-11), (-12), 15}) (by decide +kernel) packet33_PMMPMMP


private theorem packet33_MPPMPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, (-9), 11, (-12), 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), (-6), 9, (-11), 12, (-15)}) (by decide +kernel) packet33_PMMPMPM


private theorem packet33_MPPMPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, (-9), 11, (-12), (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), (-6), 9, (-11), 12, 15}) (by decide +kernel) packet33_PMMPMPP


private theorem packet33_MPPMMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, (-9), (-11), 12, 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), (-6), 9, 11, (-12), (-15)}) (by decide +kernel) packet33_PMMPPMM


private theorem packet33_MPPMMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, (-9), (-11), 12, (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), (-6), 9, 11, (-12), 15}) (by decide +kernel) packet33_PMMPPMP


private theorem packet33_MPPMMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, (-9), (-11), (-12), 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), (-6), 9, 11, 12, (-15)}) (by decide +kernel) packet33_PMMPPPM


private theorem packet33_MPPMMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, 6, (-9), (-11), (-12), (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), (-6), 9, 11, 12, 15}) (by decide +kernel) packet33_PMMPPPP


private theorem packet33_MPMPPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), 9, 11, 12, 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), 6, (-9), (-11), (-12), (-15)}) (by decide +kernel) packet33_PMPMMMM


private theorem packet33_MPMPPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), 9, 11, 12, (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), 6, (-9), (-11), (-12), 15}) (by decide +kernel) packet33_PMPMMMP


private theorem packet33_MPMPPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), 9, 11, (-12), 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), 6, (-9), (-11), 12, (-15)}) (by decide +kernel) packet33_PMPMMPM


private theorem packet33_MPMPPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), 9, 11, (-12), (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), 6, (-9), (-11), 12, 15}) (by decide +kernel) packet33_PMPMMPP


private theorem packet33_MPMPMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), 9, (-11), 12, 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), 6, (-9), 11, (-12), (-15)}) (by decide +kernel) packet33_PMPMPMM


private theorem packet33_MPMPMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), 9, (-11), 12, (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), 6, (-9), 11, (-12), 15}) (by decide +kernel) packet33_PMPMPMP


private theorem packet33_MPMPMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), 9, (-11), (-12), 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), 6, (-9), 11, 12, (-15)}) (by decide +kernel) packet33_PMPMPPM


private theorem packet33_MPMPMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), 9, (-11), (-12), (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), 6, (-9), 11, 12, 15}) (by decide +kernel) packet33_PMPMPPP


private theorem packet33_MPMMPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), (-9), 11, 12, 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), 6, 9, (-11), (-12), (-15)}) (by decide +kernel) packet33_PMPPMMM


private theorem packet33_MPMMPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), (-9), 11, 12, (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), 6, 9, (-11), (-12), 15}) (by decide +kernel) packet33_PMPPMMP


private theorem packet33_MPMMPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), (-9), 11, (-12), 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), 6, 9, (-11), 12, (-15)}) (by decide +kernel) packet33_PMPPMPM


private theorem packet33_MPMMPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), (-9), 11, (-12), (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), 6, 9, (-11), 12, 15}) (by decide +kernel) packet33_PMPPMPP


private theorem packet33_MPMMMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), (-9), (-11), 12, 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), 6, 9, 11, (-12), (-15)}) (by decide +kernel) packet33_PMPPPMM


private theorem packet33_MPMMMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), (-9), (-11), 12, (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), 6, 9, 11, (-12), 15}) (by decide +kernel) packet33_PMPPPMP


private theorem packet33_MPMMMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), (-9), (-11), (-12), 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), 6, 9, 11, 12, (-15)}) (by decide +kernel) packet33_PMPPPPM


private theorem packet33_MPMMMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 3, (-6), (-9), (-11), (-12), (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, (-3), 6, 9, 11, 12, 15}) (by decide +kernel) packet33_PMPPPPP


private theorem packet33_MMPPPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, 9, 11, 12, 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, (-6), (-9), (-11), (-12), (-15)}) (by decide +kernel) packet33_PPMMMMM


private theorem packet33_MMPPPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, 9, 11, 12, (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, (-6), (-9), (-11), (-12), 15}) (by decide +kernel) packet33_PPMMMMP


private theorem packet33_MMPPPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, 9, 11, (-12), 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, (-6), (-9), (-11), 12, (-15)}) (by decide +kernel) packet33_PPMMMPM


private theorem packet33_MMPPPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, 9, 11, (-12), (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, (-6), (-9), (-11), 12, 15}) (by decide +kernel) packet33_PPMMMPP


private theorem packet33_MMPPMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, 9, (-11), 12, 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, (-6), (-9), 11, (-12), (-15)}) (by decide +kernel) packet33_PPMMPMM


private theorem packet33_MMPPMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, 9, (-11), 12, (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, (-6), (-9), 11, (-12), 15}) (by decide +kernel) packet33_PPMMPMP


private theorem packet33_MMPPMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, 9, (-11), (-12), 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, (-6), (-9), 11, 12, (-15)}) (by decide +kernel) packet33_PPMMPPM


private theorem packet33_MMPPMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, 9, (-11), (-12), (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, (-6), (-9), 11, 12, 15}) (by decide +kernel) packet33_PPMMPPP


private theorem packet33_MMPMPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, (-9), 11, 12, 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, (-6), 9, (-11), (-12), (-15)}) (by decide +kernel) packet33_PPMPMMM


private theorem packet33_MMPMPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, (-9), 11, 12, (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, (-6), 9, (-11), (-12), 15}) (by decide +kernel) packet33_PPMPMMP


private theorem packet33_MMPMPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, (-9), 11, (-12), 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, (-6), 9, (-11), 12, (-15)}) (by decide +kernel) packet33_PPMPMPM


private theorem packet33_MMPMPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, (-9), 11, (-12), (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, (-6), 9, (-11), 12, 15}) (by decide +kernel) packet33_PPMPMPP


private theorem packet33_MMPMMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, (-9), (-11), 12, 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, (-6), 9, 11, (-12), (-15)}) (by decide +kernel) packet33_PPMPPMM


private theorem packet33_MMPMMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, (-9), (-11), 12, (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, (-6), 9, 11, (-12), 15}) (by decide +kernel) packet33_PPMPPMP


private theorem packet33_MMPMMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, (-9), (-11), (-12), 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, (-6), 9, 11, 12, (-15)}) (by decide +kernel) packet33_PPMPPPM


private theorem packet33_MMPMMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), 6, (-9), (-11), (-12), (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, (-6), 9, 11, 12, 15}) (by decide +kernel) packet33_PPMPPPP


private theorem packet33_MMMPPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), 9, 11, 12, 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, 6, (-9), (-11), (-12), (-15)}) (by decide +kernel) packet33_PPPMMMM


private theorem packet33_MMMPPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), 9, 11, 12, (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, 6, (-9), (-11), (-12), 15}) (by decide +kernel) packet33_PPPMMMP


private theorem packet33_MMMPPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), 9, 11, (-12), 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, 6, (-9), (-11), 12, (-15)}) (by decide +kernel) packet33_PPPMMPM


private theorem packet33_MMMPPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), 9, 11, (-12), (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, 6, (-9), (-11), 12, 15}) (by decide +kernel) packet33_PPPMMPP


private theorem packet33_MMMPMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), 9, (-11), 12, 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, 6, (-9), 11, (-12), (-15)}) (by decide +kernel) packet33_PPPMPMM


private theorem packet33_MMMPMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), 9, (-11), 12, (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, 6, (-9), 11, (-12), 15}) (by decide +kernel) packet33_PPPMPMP


private theorem packet33_MMMPMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), 9, (-11), (-12), 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, 6, (-9), 11, 12, (-15)}) (by decide +kernel) packet33_PPPMPPM


private theorem packet33_MMMPMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), 9, (-11), (-12), (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, 6, (-9), 11, 12, 15}) (by decide +kernel) packet33_PPPMPPP


private theorem packet33_MMMMPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), (-9), 11, 12, 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, 6, 9, (-11), (-12), (-15)}) (by decide +kernel) packet33_PPPPMMM


private theorem packet33_MMMMPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), (-9), 11, 12, (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, 6, 9, (-11), (-12), 15}) (by decide +kernel) packet33_PPPPMMP


private theorem packet33_MMMMPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), (-9), 11, (-12), 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, 6, 9, (-11), 12, (-15)}) (by decide +kernel) packet33_PPPPMPM


private theorem packet33_MMMMPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), (-9), 11, (-12), (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, 6, 9, (-11), 12, 15}) (by decide +kernel) packet33_PPPPMPP


private theorem packet33_MMMMMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), (-9), (-11), 12, 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, 6, 9, 11, (-12), (-15)}) (by decide +kernel) packet33_PPPPPMM


private theorem packet33_MMMMMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), (-9), (-11), 12, (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, 6, 9, 11, (-12), 15}) (by decide +kernel) packet33_PPPPPMP


private theorem packet33_MMMMMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), (-9), (-11), (-12), 15} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, 6, 9, 11, 12, (-15)}) (by decide +kernel) packet33_PPPPPPM


private theorem packet33_MMMMMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-3), (-6), (-9), (-11), (-12), (-15)} : Finset (ZMod 33)) :=
  reflectPacket (D := {1, 3, 6, 9, 11, 12, 15}) (by decide +kernel) packet33_PPPPPPP


set_option maxHeartbeats 2000000 in
private theorem allDirections33 (S : Finset (ZMod 33)) (h0 : 0 ∉ S)
    (hskew : ∀ d ≠ 0, d ∈ S ↔ -d ∉ S) : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) S := by
  apply coverFromSigns (by decide) ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)) (by decide) (by decide) ?_ S h0 hskew
  intro c h
  rcases h 1 with h1|h1 <;> rcases h 3 with h3|h3 <;> rcases h 6 with h6|h6 <;> rcases h 9 with h9|h9 <;> rcases h 11 with h11|h11 <;> rcases h 12 with h12|h12 <;> rcases h 15 with h15|h15
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, 6, 9, 11, 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPPPPPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, 6, 9, 11, 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPPPPPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, 6, 9, 11, (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPPPPMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, 6, 9, 11, (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPPPPMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, 6, 9, (-11), 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPPPMPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, 6, 9, (-11), 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPPPMPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, 6, 9, (-11), (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPPPMMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, 6, 9, (-11), (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPPPMMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, 6, (-9), 11, 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPPMPPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, 6, (-9), 11, 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPPMPPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, 6, (-9), 11, (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPPMPMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, 6, (-9), 11, (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPPMPMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, 6, (-9), (-11), 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPPMMPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, 6, (-9), (-11), 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPPMMPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, 6, (-9), (-11), (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPPMMMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, 6, (-9), (-11), (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPPMMMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, (-6), 9, 11, 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPMPPPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, (-6), 9, 11, 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPMPPPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, (-6), 9, 11, (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPMPPMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, (-6), 9, 11, (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPMPPMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, (-6), 9, (-11), 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPMPMPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, (-6), 9, (-11), 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPMPMPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, (-6), 9, (-11), (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPMPMMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, (-6), 9, (-11), (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPMPMMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, (-6), (-9), 11, 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPMMPPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, (-6), (-9), 11, 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPMMPPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, (-6), (-9), 11, (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPMMPMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, (-6), (-9), 11, (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPMMPMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, (-6), (-9), (-11), 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPMMMPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, (-6), (-9), (-11), 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPMMMPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, (-6), (-9), (-11), (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPMMMMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, 3, (-6), (-9), (-11), (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PPMMMMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), 6, 9, 11, 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMPPPPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), 6, 9, 11, 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMPPPPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), 6, 9, 11, (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMPPPMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), 6, 9, 11, (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMPPPMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), 6, 9, (-11), 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMPPMPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), 6, 9, (-11), 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMPPMPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), 6, 9, (-11), (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMPPMMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), 6, 9, (-11), (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMPPMMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), 6, (-9), 11, 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMPMPPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), 6, (-9), 11, 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMPMPPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), 6, (-9), 11, (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMPMPMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), 6, (-9), 11, (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMPMPMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), 6, (-9), (-11), 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMPMMPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), 6, (-9), (-11), 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMPMMPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), 6, (-9), (-11), (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMPMMMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), 6, (-9), (-11), (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMPMMMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), (-6), 9, 11, 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMMPPPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), (-6), 9, 11, 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMMPPPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), (-6), 9, 11, (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMMPPMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), (-6), 9, 11, (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMMPPMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), (-6), 9, (-11), 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMMPMPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), (-6), 9, (-11), 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMMPMPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), (-6), 9, (-11), (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMMPMMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), (-6), 9, (-11), (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMMPMMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), (-6), (-9), 11, 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMMMPPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), (-6), (-9), 11, 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMMMPPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), (-6), (-9), 11, (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMMMPMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), (-6), (-9), 11, (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMMMPMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), (-6), (-9), (-11), 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMMMMPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), (-6), (-9), (-11), 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMMMMPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), (-6), (-9), (-11), (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMMMMMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {1, (-3), (-6), (-9), (-11), (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_PMMMMMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, 6, 9, 11, 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPPPPPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, 6, 9, 11, 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPPPPPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, 6, 9, 11, (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPPPPMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, 6, 9, 11, (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPPPPMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, 6, 9, (-11), 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPPPMPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, 6, 9, (-11), 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPPPMPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, 6, 9, (-11), (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPPPMMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, 6, 9, (-11), (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPPPMMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, 6, (-9), 11, 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPPMPPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, 6, (-9), 11, 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPPMPPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, 6, (-9), 11, (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPPMPMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, 6, (-9), 11, (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPPMPMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, 6, (-9), (-11), 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPPMMPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, 6, (-9), (-11), 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPPMMPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, 6, (-9), (-11), (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPPMMMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, 6, (-9), (-11), (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPPMMMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, (-6), 9, 11, 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPMPPPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, (-6), 9, 11, 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPMPPPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, (-6), 9, 11, (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPMPPMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, (-6), 9, 11, (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPMPPMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, (-6), 9, (-11), 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPMPMPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, (-6), 9, (-11), 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPMPMPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, (-6), 9, (-11), (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPMPMMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, (-6), 9, (-11), (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPMPMMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, (-6), (-9), 11, 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPMMPPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, (-6), (-9), 11, 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPMMPPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, (-6), (-9), 11, (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPMMPMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, (-6), (-9), 11, (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPMMPMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, (-6), (-9), (-11), 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPMMMPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, (-6), (-9), (-11), 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPMMMPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, (-6), (-9), (-11), (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPMMMMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), 3, (-6), (-9), (-11), (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MPMMMMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), 6, 9, 11, 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMPPPPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), 6, 9, 11, 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMPPPPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), 6, 9, 11, (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMPPPMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), 6, 9, 11, (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMPPPMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), 6, 9, (-11), 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMPPMPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), 6, 9, (-11), 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMPPMPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), 6, 9, (-11), (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMPPMMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), 6, 9, (-11), (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMPPMMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), 6, (-9), 11, 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMPMPPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), 6, (-9), 11, 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMPMPPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), 6, (-9), 11, (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMPMPMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), 6, (-9), 11, (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMPMPMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), 6, (-9), (-11), 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMPMMPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), 6, (-9), (-11), 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMPMMPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), 6, (-9), (-11), (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMPMMMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), 6, (-9), (-11), (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMPMMMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), (-6), 9, 11, 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMMPPPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), (-6), 9, 11, 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMMPPPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), (-6), 9, 11, (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMMPPMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), (-6), 9, 11, (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMMPPMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), (-6), 9, (-11), 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMMPMPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), (-6), 9, (-11), 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMMPMPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), (-6), 9, (-11), (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMMPMMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), (-6), 9, (-11), (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMMPMMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), (-6), (-9), 11, 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMMMPPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), (-6), (-9), 11, 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMMMPPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), (-6), (-9), 11, (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMMMPMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), (-6), (-9), 11, (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMMMPMM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), (-6), (-9), (-11), 12, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMMMMPP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), (-6), (-9), (-11), 12, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMMMMPM
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), (-6), (-9), (-11), (-12), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMMMMMP
  · have he : ({1, 3, 6, 9, 11, 12, 15} : Finset (ZMod 33)).image c = {(-1), (-3), (-6), (-9), (-11), (-12), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h3, h6, h9, h11, h12, h15]
    rw [he]
    exact packet33_MMMMMMM


private theorem packet35_PPPPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x1c38460a7da5476cd0d725d3c579950689332045009622148b040, 0x143626d130205a4ce2481e06520e171519f7902c47585d63ca140, 0x1960e34668c1614c489d7174880df40909b50a78f0552e05911c0, 0x154066d61dc4840d825e51315a64f20174e8a181f4425cd30b280, 0x1e7532626112830a048d85721c6da40158c1c614464b7d550f380, 0x2250564a24481b32168b1817d84d244370d21d59538709e5d03c0]
  let inverses : Fin 6 → ℕ := ![0xd10a75152265c41f5866cf3032484e160b09e54568e4a05c7040, 0x2041430b1cf7da4c61443a265278a0d885d2425d654d04845c6c0, 0x1768440959531d8a150318b65308f2207dc14a39205e6d844d1c0, 0xb28921635c7d245815e89551b1e140c1030815cf7604da646380, 0x1e5581628524501dd50d10381770f08158c19b7d32ca248699380, 0x2261b4c428d6977d20c92214503c204731959e74b19581c385500]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PPPPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 5, 7, 10, 14, (-15)} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x1c21d25e4026da54e34c8606544e261758f1440d22ca7d11c6040, 0x1e64f05a41f54b1a250d0d81206c75825d244a24885c39d4cc140, 0xf20308175655419f78a6583898a15cd71b4502e04844c568c1c0, 0x226cd2172584437da1951c281630b0503de75c4a14ce119154280, 0x1505f2c47584c909180c6d620771740615e50f28385a652362380, 0x192da4d22015913027970dc55024489d3ce1e07d828584d19b500]
  let inverses : Fin 6 → ℕ := ![0x1055415e8226da4cf38d65244811d3185d61c67e10c22ca25c040, 0x181d272210645e85434f6d70cc2dd80558268a24841905354e7c0, 0x1140861774d3035543dc6da1472ca8933822564a105910681f780, 0x2221364c2ca85811c7925821c96ce34681140175f5570c56943c0, 0x21d780c75154615c41488b6c460f2810d67c969348e35e219840, 0xf14a2573940a088859b4c17de69234c11984745d2c3190558700]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PPPPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 5, 7, 10, (-14), 15} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0xe89325748d2161d550a60344240f1616991207de75c6cc2c6040, 0x2236171759140b6520c205d20781b69519f29e50f3891184cc140, 0x1e65434c81604f28385245f68b1227585c871540909b1854ce1c0, 0x1489b58f75311280b7d844c09e24885740154e34370719a159280, 0x1960974e70d1a28604476d44d22017d52ca1440d709631a41e3c0, 0x1c48b05a4e13070a064f2037d019415e5cd6d1289898384756540]
  let inverses : Fin 6 → ℕ := ![0x2138a2481c614d31579a61781d4d14227040d67db6423cb512040, 0x2281130a51f40f64479d3890d871b20784268b19348d0455d6540, 0x105dd5223cb19384e35c2a00d65496827de49920c0451116076c0, 0x213d95d274780409639f2e271a54d78a2546014501850db213300, 0x1a6583c27dd5448a12063944d25c305e70534c81159b2ca247400, 0x77184ce0e22de5c634205076129258531b8092156913c45197c0]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PPPPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 5, 7, 10, (-14), (-15)} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x1e75385c4a07da6585d655489b4503ce34c2ca2481c61440c2040, 0x2275c6d644c1c279748d20385a5502c605f6133891206543ca140, 0x1c5d02426d43468a18163c805a4cc15e6522c475844a0df54e1c0, 0x193c54c98983844888573437152c175630244781b69019f794280, 0xf7495c34917cb64584d6c754141e29811388e70858280c686500, 0xe7485c241f29912235c1d604f7896034602da1544d284c6c6540]
  let inverses : Fin 6 → ℕ := ![0x137dc6e285e49a6585d655481d4503ce34c2ca2481c61440c2040, 0x224c63198607d214b61e4442977500c959c3c22156ce04751a340, 0x1961710e2627523488560dc44c1e05426d02c67d405a3ca15e4c0, 0x1d5c91033d320789c58e4827d92c685b54d44179828581a50c400, 0xb5c56d084954364e7c74c131d71188a58468f80850260d786480, 0x1814c7118560ca68f7d40481c635d4a25c42db42054225939e4c0]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PPPMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 5, 7, (-10), 14, 15} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x151db0a07de74f21c5d64506992836094cc16148b10e894346040, 0x1e5c805d3874425a048d3217037d02c66da5543ca244658893140, 0x1478f65270d5d00812e045b31655f1a275828510385a4ce2481c0, 0x1c5464097992ca7da05621d11844c8070978534833626d414f380, 0x2224230771b3612035d212065418568b7d129e40154e6137563c0, 0xa5131228606d61c668c2d540f05f61725d70e3484910c2785640]
  let inverses : Fin 6 → ℕ := ![0x529e75c6d881348f5d68843495546860cc2113998422c741f040, 0x351846279334c1448592ca0976d025d5953c81e070e04649a7c0, 0xe1d642135d5067cc6d246215e55a8047135cb0c204f289219600, 0x62cf65d52215871231684428945f0811d06da7953a00d320d5c0, 0x2269434a0dd70f4c55c21d21163090466df38b859791415620200, 0x1e75c40330b6d704f39a52180719348a25656234865809f144440]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PPPMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 5, 7, (-10), 14, (-15)} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x1c5d009e6453ce2484840d829f2e01d13214e27565543466da040, 0x1505f1a25137497902da65810e34c1dc2030978604916d63ca140, 0x226c205646030b11339d3d950616169541f78a2585d27033481c0, 0xf2012c64094c511948d5c37da31681b1c244a51e7588a1715380, 0xa64b54758874488e6133056860503de5c90a07d10d284d71b500, 0x1e1543c175c3871957d845069348b2838485d608c6cd889120640]
  let inverses : Fin 6 → ℕ := ![0xa31049e2620c27548481c62d73a06da14d4536583c471655f040, 0x1e2488196ce15655428489d7071980d24505c268d3df05330b840, 0x2241c30b58584f5081de39360674d5570db68a2420524591207c0, 0x510f4c81c33926065500896d72dd8815917ca72135e69950c800, 0x1914a24e6c309385735d7c15862103d811582231c79251a1cb440, 0x53425e275c1d30562ca6204915547db18840f10c699843389780]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PPPMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 5, 7, (-10), (-14), 15} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x1e5d65503dd38d30b28921c1db68512065845f1948938520c2040, 0xe25348d85c6cc1c279912275681f61720345068b1815543ca140, 0x1c54688909645b50d5e16817584cc1592837d078f21280b10e1c0, 0x226c240b65479d21605f29825749131a4c40e180754e70d1853c0, 0xa5054ce8a13163d949c5d004b7de25d1180cd20744281b19a540, 0x144dd7035c232044a78584804f39888d6d61c64091122d57da640]
  let inverses : Fin 6 → ℕ := ![0x714e2a271449134c8607c81842de75b6996175954c940f0c2040, 0x147514174dc6c958f39214481f2ca0e279a20284d647055318180, 0x1f5852c94e26953925dc8594466ca20261010d7870603c331d500, 0x2228959b68584e7544981dc35141f04610f7954d920308c2e05c0, 0x1d70545039610260c55a0617d71d465e29b4a23c920380d2c64c0, 0xf55a0d781f34205074c12284664949139b1582142ca58779c4c0]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PPPMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 5, 7, (-10), (-14), (-15)} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x1c5503ce3481c614489b69374960386030b65245f294797582040, 0xe2444a01d63ca0cd71b1944e285a6584502d505f79d21708c140, 0x1e2853dd1030a065434c6814094d22c655f62239c5e121645b1c0, 0xa24241f2da1a275604f79915384d5d27080d130754e60481b500, 0xf6444ce75c1c24607da15488d1907892012ca6170d284c6d6540, 0x2225741a5543c848d6c278585c0df1817584cc5a02c438744a640]
  let inverses : Fin 6 → ℕ := ![0x173ce2054e25952d110384650a2607de74d30749c6da658402040, 0x1245e2071975903ce11c2944df34c6e26022da845755060643240, 0xa19a32278809564b1c43584500d37c95d63e148504e81d71b500, 0x1a44379564d09c5053d81c148e29f58640976284c21b4c42e05c0, 0x131585cf75c0d68492020547c665089e4842ca38d6d15601da300, 0x224c84153525de04c80975c2d90df6c560a1c285a10f506456380]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PPMPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 5, (-7), 10, 14, 15} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x1e40668b48885c5d675838d3076d10898931032856607d550f040, 0x151c281140f58c85234370e2442ca7946e21817da6585c8753140, 0x781645825d7121228457992df0c20483ce5466cc4da417354280, 0x225067d009b6952c15880d74993c53201182911dc3614c979d380, 0x144ce11928921c6cd89d05540b8120d87d13025871856a15de3c0, 0x1950511d3ca7de09725005a30b18d2073a26134910e181b595700]
  let inverses : Fin 6 → ℕ := ![0xd6c61625da45f1d665810331d42109551378939c4a020b28f040, 0xc65f24f0d53481c615b88e09879d7145da4504c484b0525a0280, 0x185e149571b24651e1202c21da7c534c0c84c174e88a5994503c0, 0x2218e7c308871b48c5176a115329e4411cf64b11626040d55d600, 0x1711134259a64578e0c952285031306060b49d71b20719f3ca540, 0xc1856da78111488b6030a128921674d41349c5cf39181f1d9540]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PPMPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 5, (-7), 10, 14, (-15)} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x1e6546e28607da55c5d67584d24503ce34c2ca2481c61440c2040, 0x2275338911981b6a17123480d87d540b1815913070977943ca140, 0x193c56901952c17de75c6d11d6302812217343853258384894280, 0x151e058885726260a64b48474f05a31315e4026cd5067d10dc380, 0xf5824581136866c770874978a7cb80c84d88e5414170d2645500, 0x739d0483de08941f0ca46010b6996174a114c6d65544e218d700]
  let inverses : Fin 6 → ℕ := ![0x1e75c6e25587da8545d66604d24503ce34c2ca2481c61440c2040, 0x2261b44585769971218b40481628f0df54938279420d05d4c7300, 0x324f6585d655f88631270220e51e8452d16c11cd4dd804290680, 0x1a76014c4c22505d971f88739510b48120f5986de8463540ca440, 0xb34f45355765b0de1a12417047c788a30e41251661a09d160200, 0x431461c80125140f3881c614d55976108a49669e8832d35db7c0]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PPMPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 5, (-7), 10, (-14), 15} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x193ca7898983842d23544da14c8111d541722171b19f0c259d040, 0x1488d6d644c4d280460385778240154b7da64a25d20f39c1c6140, 0x221812070a06da55c36115e7584ce2440d74917d03d630b654280, 0xe34c08920329161f54650511d7175876e24e149980b05a41e3c0, 0x1e50f1591227532502c66a181605f2985cd21c4834426cc1ce540, 0x781f7996095c204f74e8a131a2ca1531122165546d1406343700]
  let inverses : Fin 6 → ℕ := ![0x1d29119f08921489c30339655840d85b5d266078b3c74da144040, 0x215593532047cc2d751e3e26da75118581c38a2470c2058592400, 0x2259c2544d86da0d230664244b2881d05c51013df7a154e35d800, 0xc28760249134421940f5d52c968306286019b79d39651371f140, 0x1c5134226ca15578e3520616891d88023045cf64b0d67dd206440, 0x1552181f5c11d279d6ca24838c1856160d345070b8843cd09a640]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PPMPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 5, (-7), 10, (-14), (-15)} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0xf15e51b88e55c20718d3136a15d245810308941f2ca66059d040, 0x1e29838912218140f75c5c26c75544e181f0d234859130b699140, 0x758c0901952c13ce3548a17122034606da14475325779961f280, 0x2235b59505f7824502d93ca2584ce7485c37078044a131a185500, 0xe71b1943d605a41e74922114c1c280b4991138985cd0ca45f540, 0x1950a1534a031b4473842c67da5505d608120f78989d60384d700]
  let inverses : Fin 6 → ℕ := ![0x1d48422009a79314e4436df5103c989c5951c629961784d30b040, 0x1c38d3225d64c30a05474503ca19961f24512178849b05d2d4680, 0x1550e08525334c1031a17162123de6585e06c11d189d2ca41f680, 0x2218971b3cb80459235f7814476585508455d44ce28308831a740, 0x950f0985e181a3081dc05e28d0d976219238459545f4cb1506c0, 0x70dc4c91816928853ce46179d65029709b56020b6147d610d300]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PPMMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 5, (-7), (-10), 14, 15} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x2219a30b7de64a51375c36114f3985c92121030a06d6547450040, 0x146cd3073894c489d05519009620385271778f6604587da2ca140, 0x1e74f29108910b5506815a07c66e2505321207703357499613380, 0x70817d02c634875828978569570e8a14d20d75916cc8046543c0, 0xa7d10d825d10e5547905c83c12e048d8936a171b08c587185640, 0x157c329e0978601db6992d244c4c511888940f59d38d506048700]
  let inverses : Fin 6 → ℕ := ![0x2250875c5d61e06d03c615960c0c249155f79a38d1214cb289040, 0x193c814b60d8442463125a26ce1d429d81f0c271179505a4135c0, 0x103144e284945710319564f0857988011cd69f70b29239b21d580, 0xf3857d56511d30d828948234c21e0506c675759a89c5042e1800, 0xd29085770920b05e54565830f8164da38646275410309b7c7480, 0xd6da85e20161758e7098854544cb28719255f30264440f81d0c0]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PPMMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 5, (-7), (-10), 14, (-15)} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x227584da84511951b34c2c640f5957de29180738921749c0c2040, 0x1540b6817d131b1d609785c3982998121033483de7494e2506140, 0xf2856863544dd05645b88941778232181f2d51dc203499604380, 0x1e64b28912285314c1c604849140281b59d3ce35c5c361f695500, 0xa7c38481d16175a010b48d88654141a31339d71b08978550f640, 0x70910ca51e41f19b69914f04b80c5887444d284d5c9622395700]
  let inverses : Fin 6 → ℕ := ![0x2274b3ce84461e6a01914197c53134895d654d20729471b0c2040, 0x454f7481d469f41259888314e7212532db81118a64204d317780, 0x1538d31168859f10349829c6c55d388174f2e150725e802190640, 0x1c6cf1223083838451cd0816934912ca25881f7945d665d190540, 0x137d884528920e05b69944331570f08b50d5a219e752117807400, 0x425169c3416175851cf09d2ca81b50321049e18e89954c7e14c0]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PPMMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 5, (-7), (-10), (-14), 15} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x1e74e88d50f6584c42d27038481d10894175957ca14c81b19a040, 0x148a13137412c640f29e2480cd5d266010e55c1db0964587da140, 0x70902df0ca51e1591188894ce35b59d71785281131a5460483c0, 0x224da8607c634858739c6cc2ca24449141e65414f7580d7081540, 0xa61721c36115348345f78231680755004f38974488651b68b640, 0xe6095de3d605f41a64a45b89d21234c1c61440c280b5544e1700]
  let inverses : Fin 6 → ℕ := ![0x1f4c52628551026da30b29d65640d7207865c83924431d850f040, 0x2180e0d674a2023c44462e279015960c49f6d755425a04d4c7700, 0x152c979a38d40661630f15b4ca2200524477dc5028846577610c0, 0x227de74c1d65602c611904a84f38d2176d44d245a61c250143080, 0x771159525e1030618123c56995ce30b7530a229f4066c8614340, 0x1308769e4815185e17dc1440d05597623ce19681134c2ca2486c0]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PPMMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 5, (-7), (-10), (-14), (-15)} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x1e6546c739c0ca4505c22584e284531a18d20f59d11281f2d5040, 0x222480d244c6d60503d960439d7070a02c655f2944da84d5de140, 0xe2442d980758241f1853de29888d31374121285c5c345b695500, 0xa25078204b49910335c6e21943dd21645f6854ce617860307540, 0x71813ce35b09180489d61f0e130b28551e25349c21759541a640, 0xf2991444e12074580c231681b1902da05f79d25748d522395700]
  let inverses : Fin 6 → ℕ := ![0x1244512221c7ce8545c90a04c665829d30f0da54b78d4076d6040, 0x2214e2824916c65950da2c81de7585d311c34986040c0547cf640, 0x1125d6143481037921db08138a15956240f7d384b7175a019a300, 0x1414431f41654b68718e05225b3604485c372284f09329961e740, 0x1749950c58870205518510d2896837de75140f2c78a13984db800, 0x471330b28148e8182140857476508831953e125b6917de5d6340]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PMPPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-5), 7, 10, 14, 15} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x1415928979d4d25c81e009b3468a10dc38461158c2df55a40f040, 0x1961d3ce4c98840d771b81244a79418b40258834c16169f0551c0, 0x579734360e1dc48481f4097626d464f2214cc44205654668b280, 0x2251360a0df79054b0466da65221d70d8604473025d63c5109380, 0x1c55429f4501856931192e05876cc8520c805d38d8985c909e3c0, 0x153a24c528f50d48b11d59b44308719f60921c85740168c819780]
  let inverses : Fin 6 → ℕ := ![0x1141619d70e50480b6491626da28308d4c81df7985d284c3d5040, 0x1b1951118175858a160b0907544cd7de24839270a04f1da64c0c0, 0x123175a14da4433dd8061502d925539c7ca08150d6c48987881c0, 0x2234c71b40f5544df1c66618122da14138961e0912961037485c0, 0x73d47822a245958615386060e75c04921055f10c49b6973432c0, 0x2024338158a50508d21589b7d94c772168461d30b40f797491180]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PMPPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-5), 7, 10, 14, (-15)} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0xf21d8844d838d19b81f44758c15e50a6528570dc54b690242040, 0x1569330b0467d85d03ce12058279d2626d464584d71244a0c81c0, 0x2261d70e1e065e5cd3026d141f54158f51324885a18510348b280, 0x1960474f14a7cb8125c979019550d0c24566c770805a3214e2380, 0x1c86031b35221759539d4c56992c42584437de28f0500871a2500, 0x55062d05473118025dc6da7c175620d8a10d828939348464f780]
  let inverses : Fin 6 → ℕ := ![0x1f2d759080860535c2931cf74c54489b69218e0e151945e242040, 0xe2546d14073612da65388c8061585d621f7843c205c2950d2740, 0x2225c49a81f5486e164f44d30351339e6170812ca747185116400, 0x21196d57c92c68a15cc4910d835478140569c5882937603ce1c0, 0x28602ca5a279348e69960155c34621775f4493db1035103051c0, 0xd3194c14565540ca5d076118569e08739b7c920f7208842d8480]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PMPPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-5), 7, 10, (-14), 15} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x1979d20d84c4561c62ca3ce4c98980d771b69f415505112802040, 0x224cc09e51961d59b81f2837124503c585734668b10920154e1c0, 0xe3434478194887152c176285a40909b19f78f5131185d6305280, 0x148840df61109004615e5c81d56938522d928974e70d6cc8163c0, 0x1c1cc68564475360e89b44a7895d01943520c25813c88602df540, 0x54d25c21db50a6093848117c16993dd7210c85951a234c2d0780]
  let inverses : Fin 6 → ℕ := ![0x117432a180d30b89039a2074c46c955479c5d649f6581853c2040, 0x2235759e69360971b3190dd8524503c22e021518504a38751f100, 0x144dd30b55939270614460921b7d12a28435c141a78d08780f580, 0x213c379624715131d5424a240e71a04818434b2944d85e07db640, 0x171440936e259f75944904e68c5501d83600d448684f79c2ca200, 0x63154c138d7114197c921b8605023d71440da60a7478962de480]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PMPPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-5), 7, 10, (-14), (-15)} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x2210909e5dc4a02d03dd20d6d44e10d158c14a65838755a19f040, 0x194a15d07d80c244a3de24804688e11d4cc6e05952da15435c1c0, 0x1c54e4d25c26d11d605a40961d88d1851037de5193c886030b280, 0x584c09078a0dc20718b04f39d59b6991132626173524607d5500, 0xe34c45f2895c32163d48a169360448b64579d71b1e0081406540, 0xf15389b19429845054174939c84d0d22175821cc69f2c4819780]
  let inverses : Fin 6 → ℕ := ![0x2241a09e59c4c424874d15245b3985c750c64a8151832e13df040, 0x1180a7563822c689c7c920436165e5d00cc1d855405214f6da4c0, 0x111442ca4a26d62137588497de6951e040308150664f38d31c5c0, 0xa8440dd49a40f38921108130615e5131e059c2d961788d6df540, 0x1550678b2892133516d805648f7c35e286039d7191c2310685100, 0x1f44318155278709a30b5dc80e65889340815b50d25d8443ca580]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PMPMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-5), 7, (-10), 14, 15} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x2285a2df4505544d825d58848481978f3873052835dc3466c2040, 0x564a3c175c0df6116e049724259518b10e36251e41a4cc8481c0, 0x151d109e5d03c805681f18584335271b68c2ca5196221094dd380, 0x1436148321c3a24c51185d66cc44a7c155a64b8021c640979d3c0, 0x1c8601db34c58f5068893934910d829e15a04b55f4025c8744640, 0xa24835785310308c8115877153987626d414f6522d004669f780]
  let inverses : Fin 6 → ℕ := ![0x2285178f5860e04181d56da65375c38d14b7c95d4304292202040, 0xa0d668875c5c68595114091556077cc2c43a04c204f88d6d2780, 0x64d759e08f38d2077588890d081c6c144c2ca11a85550549f640, 0x1a8093c309c4cc2d655436265f44505b85229011d1c6617788380, 0x1786020e0e278c05015b25951348769575c28f5847d83424462c0, 0xe7570813d334325079548c7085862917d81e28605042db699140]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PMPMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-5), 7, (-10), 14, (-15)} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x1c85348b54e34c44a2587625191448021d66da7c640f7970c8040, 0x2239829979068c1618125dc6cd18b1090910df0565544dd3c81c0, 0xa0c20507cb80c84d5c94c56865477084916d479d58f658884380, 0xf39d2483628436044cc2da0466c74500975a06527157de14a500, 0x550688938731b81f45609e28f04b41569361784875c0cd484640, 0x1505d1034a16992ca7d84601c614f50d70e4e26c2316217409780]
  let inverses : Fin 6 → ℕ := ![0x1484f2455622ca49610c75381f64719c6da7985c23484500ce040, 0x2261729d1144db7a05481c615631c0e149a41f38205164f2cd240, 0x365b74920f2d31445c744a54d31e18161a72258e4125028607c0, 0x1c6ca14480745425930b1815c83ce8a17565427de4120d868d4c0, 0x1f2596141c668d04b2963a13035cf49d11b413788720882155440, 0xa7145c180d25b69610688f2dd54340c3876580854d245f788840]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PMPMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-5), 7, (-10), (-14), 15} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x226d46527216854c460344a25709e3dd20754e34c5a02df190040, 0x53c83618116c204b2837d024e4cc6996221125dc54651e7561c0, 0x148a13207c174e1db18529e5c870d48309655a2d91094d84503c0, 0xe88d6cc45f61d7035d078908719a4d22c481928f505848581540, 0xa61785280230b4155137440cd1a224804f39c1d159b69f785640, 0x1c6e01cc14439825d89384321244241a0462d57ca50d5d63d9780]
  let inverses : Fin 6 → ℕ := ![0x2270611039d85b7d74872e065e5423ca2481544cd303698591040, 0xc79d5440c86cf38d2421c544a7148527d06174e004688b59a640, 0x2181e7546d160a2044cc2e214f0c205a41f25519265758738d700, 0x2114b7156997d029b5c30473ce75622281e34950449118c613080, 0x107dd10354a18506180761759e21930b49b6a23ce2510944dc340, 0x1756024162284e09a14428759244f0db19e2c86537cc75c510340]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PMPMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-5), 7, (-10), (-14), (-15)} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0xa0d25d03de24e76235c1d55196044cc6c616121680245f2da040, 0x226da65e7563c80507d85dc86030550d19539348b10344a2421c0, 0x1c5412d069f28f39888481915374921284c45609e5c335b1c6500, 0x53d949c20d31a19025708174438759b5138a10df78a61180b540, 0xe70309055a4e13575813d478511245b81f1a22587481cc2ca640, 0xf75c6c231655f0462d91094d80c85e168529488e352807450780]
  let inverses : Fin 6 → ℕ := ![0x1828711c6563424917c85133e015e75a5ce0e26c954c2d0846040, 0x224d25de7548607d655c30f2891586cb3912040da04d407182640, 0x1735570846211d5181ca84148e2de69914c7db40f0c24d6189800, 0xb2832074de39a80558f04d31f11885171b0865dd419892255500, 0xa68d3131e139c0486177546d03de5626440c224614b49181f580, 0x93856818607cd5923dc6ca4c60c28881dd5cb51011831545e640]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PMMPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-5), (-7), 10, 14, 15} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x530225019b68b4998162215de74f5131032911ce55c36261f040, 0x2250569f78f04875c6d10963218121192d054718d0d724e4d8280, 0x731159519f0c83525dc85315960976210b29e51b80205a40f380, 0x155062df40159b32011d3a24da65e08771244361736114a2483c0, 0x1464a3c510979009759d0552e07d160e34c4d22076e219a843700, 0x193d61e04505c870e1187532628520c26cd50a7d568c2c1185780]
  let inverses : Fin 6 → ℕ := ![0x451709244671b6034d61cf39929e40816168b7d525d88d320040, 0x2249179d6585df3821942e10d058c70421334115a28980f1d56c0, 0xe54770a3d62044915df78951880308166130b41a89d4cd6c6140, 0x1419879058d69244921b8a14cc2dd0551d97c40c23a015728f700, 0x60d245b5811c484f6175222ca41a7ce34c4e070920579d099540, 0x1245e2415593478966e020b51075c85830614a4da7c30973ce100]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PMMPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-5), (-7), 10, 14, (-15)} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x510b29159d71264f3956905c979418d0c81e03026e285361f040, 0x73842483c158c2d07d572115465e09736261d4da19b812443280, 0x2251b34c4d25c370886008140f5952da7d11c615e299604749380, 0x192e01138867de74f14a25054168c8434885dc6c758245838d500, 0x1550a3de4062c121d88e4c961759b6a135211914c4607c3087700, 0xf51315a66058835c39d04654731b4500898840d829f2d2857780]
  let inverses : Fin 6 → ℕ := ![0x614a09171b1d56434dd59011a79461738981f48c2cf8a1348040, 0xc5055d029518844b39b5922440d876135a6417de8874e008f700, 0x225d63480d980e1856d142175c3134817de3c70982ca244695500, 0x1d3e06da64a2518842c74c178d15460309085654c21c5df386480, 0x1738615e60140f2934918a154c1dd7d63486e051909c24b103680, 0xb0dc18159841e74809b4e18043ce89765114731a4947ca24d540]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PMMPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-5), (-7), 10, (-14), 15} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x141534a059571b3114177898847481c668b6587ca3ce3610c2040, 0x193d44d824e1037215c26d11cc81f79d88d48858118b415685280, 0xe54b49929875c1db1857948a180425734344258c4da7d00483c0, 0x2260e70d30b05a40650a78f7532488456444917c35d66e0087540, 0x780b29159d3931180c835b8867c155465e08940f14c6a1497700, 0x510b7d518d51b69981161721c4832897413d61ce89384c090780]
  let inverses : Fin 6 → ℕ := ![0x1311e25545b68d2ca59d72281f6171c61593085103ce8520c2040, 0xd61140f39954389e5c91207cb50585c31218174a4c709b696200, 0x134911556da60679c3898541df2c406234881d3c265759030a0c0, 0x223c42554df15a3611c605748b29952079d71645009838c2036c0, 0x1312144c70150535809d3ce68378921b54681f2968921d95cb400, 0x71577c135269961550a79b1915822c870480f39325d8a1403300]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PMMPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-5), (-7), 10, (-14), (-15)} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x228577946da66059d4d87d57124503ce34c2ca2481c61440c2040, 0x193c54c95cd0d11d52c16a181f79d71b89838448858c090194280, 0xf5826c780c45f2da19505078a60474988e4e135c2170d2645500, 0xe74884c6857896037075813d488d6c67ca6444d25c24602d0540, 0x739569f0ca4566e010b4a114c4e218d51961d0483de089417700, 0x528f76210939c84320d4a008731b4585d65544da41f0462d9780]
  let inverses : Fin 6 → ℕ := ![0x2285a55f61375c6d681951e5d24503ce34c2ca2481c61440c2040, 0xd51349140f39588c7476027c968484b7065c178864380a6c5580, 0xd29d6933c87d80d11a15812c46d488c25c652387797090160540, 0x117c435b8573dd2d91d50522481424e241e0cc6a058e70a606500, 0x1051878628165f30b09a80d4556c31e139259c10888f4d7745240, 0x1e6541817da40808e34c2ca2553c781b5910e171748489d613140]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PMMMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-5), (-7), (-10), 14, 15} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x1415a2d008978f3a24d21192916175957c66cd3201dc84321d040, 0x1551314c5883c12ca25d88461f0cd85245b8021c66997905dc380, 0x2218d51b68c4dd3982484998042df7825874500557035e114a3c0, 0xa51e1442536228607d10c25c81ce35271b30b54641a05674f640, 0x731159b08120d8893956a14c40d829f40f5061592e049779d700, 0x53d681108c84870d5c94151db89465874439369f0462d20ca780]
  let inverses : Fin 6 → ℕ := ![0x1814835b0862e051140f3a25d649e6992897d37031cc85511d040, 0x153cb4855823071930dd8a180e3446c141e6585dc2487d444a680, 0x2211340f68779d51814d21f6d52ca05981c4425d63210d218e240, 0x1a6585e00cd30605b4c426170e5870903cb2a27524487de554140, 0x1950638308179521011f58b4c580d3176a11cf61b88a25245d700, 0x116df2013594893ce5e051028479584b61c14259a4c688c0dd1c0]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PMMMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-5), (-7), (-10), 14, (-15)} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x719568c2ca24e6177210c876251314f59b35211979009181f040, 0x551e2910cd88961d10b5415881cc6c25e14da7c640f66049c380, 0x157de14a64b8020506866c745810e4e284d31675c0d25c920f500, 0x2218510308738d7085de74941f4565546da86031360a3c12d2640, 0xf7823116e239d0483575a01094d284569961f0ca5062d0547700, 0xa7cb68118d51914c8484914170d88844dd3ce55c6e01d6089780]
  let inverses : Fin 6 → ℕ := ![0x125830874d731f21960d81140a10639a2de75c6d48a13c9545040, 0x1b3042606023ca1593535612c378718171059f69244889774e500, 0xe35b86024855775214a8813c64d809030b71e1035167d11da640, 0x222ca49655934c0475d03ce20245315b6890c651872181f79d100, 0x1c3d42a168174d30b5950c745078489b5df148498086393260640, 0xf5c68413081df69048425b3555132ca71882209615d64e443780]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PMMMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-5), (-7), (-10), (-14), 15} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0x148936a14996175957de75c6e04503ce34c2ca2481c61440c2040, 0x228607d005519415311825d39c3572120d10961db31a2d929e3c0, 0xe88d51e25384c5813dd21c1d16c66856444a02df2980d7090540, 0xa51b08c4dd10e62225770336121680755a04b4917c641e14f640, 0x739361d0483d465e08941a7c329159b8863525e114c8042d5700, 0x528f59d88424e5544d27210c835b6998021cc4587c118b417780]
  let inverses : Fin 6 → ℕ := ![0x217925d65544df71b69962281d4503ce34c2ca2481c61440c2040, 0x228607c251220611640a71a60e31e05344714354f25b65734b740, 0x216ca21e59444f34611905f70b4825e281a2477554d038c143600, 0x1848f1c471580c05959036174920509a4de2a25d13860db51f2c0, 0xd2054d878139465f24f09a80a4156e12c60d159c88c1c4497740, 0x1d50d1c179540f38809f6585d624381a44a1216d22c589c4cc180]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_PMMMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-5), (-7), (-10), (-14), (-15)} : Finset (ZMod 35)) := by
  let words : Fin 6 → ℕ := ![0xf59551349141a6585e181f79d71b88e34c2ca2481c61440c2040, 0x2284d6c754141e28f74960439c2170d280c58245f2d9153686500, 0xe6034602da15488d7075813de2570907ca6444dd21284c6c6540, 0xa6222538485a01d16c231a04b55f1905dc0cd51e14f39d112640, 0x739388635759d0483d978225055a84531161f0ca51b8042d2700, 0x529159b69f0462d03d466008731361d88424e55c84320d497780]
  let inverses : Fin 6 → ℕ := ![0xf59551349141a6585e181f79d71b88e34c2ca2481c61440c2040, 0x2284d21a5d27c319540b74110e25b61380c1d95917821543ca700, 0x1915e3522170dc2e141505a2467ce4e260474c4475826ca80f500, 0x2075a40810c5d406135b44978260e1852954a27dc64f1c32d64c0, 0x1f3c529568119058b71b4478023125e174d0c84d889e384254640, 0xd1d470138879d54f09f2564038185ca1116612c549a88c1936c0]
  let row (i : Fin 6) (j : Fin 35) : ZMod 35 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 6) (x : ZMod 35) : Fin 35 := Fin.ofNat 35 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 6) (by decide) row pos <;> decide +kernel


private theorem packet35_MPPPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 5, 7, 10, 14, 15} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, (-5), (-7), (-10), (-14), (-15)}) (by decide +kernel) packet35_PMMMMM


private theorem packet35_MPPPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 5, 7, 10, 14, (-15)} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, (-5), (-7), (-10), (-14), 15}) (by decide +kernel) packet35_PMMMMP


private theorem packet35_MPPPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 5, 7, 10, (-14), 15} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, (-5), (-7), (-10), 14, (-15)}) (by decide +kernel) packet35_PMMMPM


private theorem packet35_MPPPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 5, 7, 10, (-14), (-15)} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, (-5), (-7), (-10), 14, 15}) (by decide +kernel) packet35_PMMMPP


private theorem packet35_MPPMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 5, 7, (-10), 14, 15} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, (-5), (-7), 10, (-14), (-15)}) (by decide +kernel) packet35_PMMPMM


private theorem packet35_MPPMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 5, 7, (-10), 14, (-15)} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, (-5), (-7), 10, (-14), 15}) (by decide +kernel) packet35_PMMPMP


private theorem packet35_MPPMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 5, 7, (-10), (-14), 15} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, (-5), (-7), 10, 14, (-15)}) (by decide +kernel) packet35_PMMPPM


private theorem packet35_MPPMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 5, 7, (-10), (-14), (-15)} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, (-5), (-7), 10, 14, 15}) (by decide +kernel) packet35_PMMPPP


private theorem packet35_MPMPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 5, (-7), 10, 14, 15} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, (-5), 7, (-10), (-14), (-15)}) (by decide +kernel) packet35_PMPMMM


private theorem packet35_MPMPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 5, (-7), 10, 14, (-15)} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, (-5), 7, (-10), (-14), 15}) (by decide +kernel) packet35_PMPMMP


private theorem packet35_MPMPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 5, (-7), 10, (-14), 15} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, (-5), 7, (-10), 14, (-15)}) (by decide +kernel) packet35_PMPMPM


private theorem packet35_MPMPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 5, (-7), 10, (-14), (-15)} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, (-5), 7, (-10), 14, 15}) (by decide +kernel) packet35_PMPMPP


private theorem packet35_MPMMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 5, (-7), (-10), 14, 15} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, (-5), 7, 10, (-14), (-15)}) (by decide +kernel) packet35_PMPPMM


private theorem packet35_MPMMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 5, (-7), (-10), 14, (-15)} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, (-5), 7, 10, (-14), 15}) (by decide +kernel) packet35_PMPPMP


private theorem packet35_MPMMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 5, (-7), (-10), (-14), 15} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, (-5), 7, 10, 14, (-15)}) (by decide +kernel) packet35_PMPPPM


private theorem packet35_MPMMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 5, (-7), (-10), (-14), (-15)} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, (-5), 7, 10, 14, 15}) (by decide +kernel) packet35_PMPPPP


private theorem packet35_MMPPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-5), 7, 10, 14, 15} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, 5, (-7), (-10), (-14), (-15)}) (by decide +kernel) packet35_PPMMMM


private theorem packet35_MMPPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-5), 7, 10, 14, (-15)} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, 5, (-7), (-10), (-14), 15}) (by decide +kernel) packet35_PPMMMP


private theorem packet35_MMPPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-5), 7, 10, (-14), 15} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, 5, (-7), (-10), 14, (-15)}) (by decide +kernel) packet35_PPMMPM


private theorem packet35_MMPPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-5), 7, 10, (-14), (-15)} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, 5, (-7), (-10), 14, 15}) (by decide +kernel) packet35_PPMMPP


private theorem packet35_MMPMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-5), 7, (-10), 14, 15} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, 5, (-7), 10, (-14), (-15)}) (by decide +kernel) packet35_PPMPMM


private theorem packet35_MMPMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-5), 7, (-10), 14, (-15)} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, 5, (-7), 10, (-14), 15}) (by decide +kernel) packet35_PPMPMP


private theorem packet35_MMPMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-5), 7, (-10), (-14), 15} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, 5, (-7), 10, 14, (-15)}) (by decide +kernel) packet35_PPMPPM


private theorem packet35_MMPMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-5), 7, (-10), (-14), (-15)} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, 5, (-7), 10, 14, 15}) (by decide +kernel) packet35_PPMPPP


private theorem packet35_MMMPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-5), (-7), 10, 14, 15} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, 5, 7, (-10), (-14), (-15)}) (by decide +kernel) packet35_PPPMMM


private theorem packet35_MMMPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-5), (-7), 10, 14, (-15)} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, 5, 7, (-10), (-14), 15}) (by decide +kernel) packet35_PPPMMP


private theorem packet35_MMMPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-5), (-7), 10, (-14), 15} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, 5, 7, (-10), 14, (-15)}) (by decide +kernel) packet35_PPPMPM


private theorem packet35_MMMPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-5), (-7), 10, (-14), (-15)} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, 5, 7, (-10), 14, 15}) (by decide +kernel) packet35_PPPMPP


private theorem packet35_MMMMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-5), (-7), (-10), 14, 15} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, 5, 7, 10, (-14), (-15)}) (by decide +kernel) packet35_PPPPMM


private theorem packet35_MMMMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-5), (-7), (-10), 14, (-15)} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, 5, 7, 10, (-14), 15}) (by decide +kernel) packet35_PPPPMP


private theorem packet35_MMMMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-5), (-7), (-10), (-14), 15} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, 5, 7, 10, 14, (-15)}) (by decide +kernel) packet35_PPPPPM


private theorem packet35_MMMMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-5), (-7), (-10), (-14), (-15)} : Finset (ZMod 35)) :=
  reflectPacket (D := {1, 5, 7, 10, 14, 15}) (by decide +kernel) packet35_PPPPPP


set_option maxHeartbeats 2000000 in
private theorem allDirections35 (S : Finset (ZMod 35)) (h0 : 0 ∉ S)
    (hskew : ∀ d ≠ 0, d ∈ S ↔ -d ∉ S) : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) S := by
  apply coverFromSigns (by decide) ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)) (by decide) (by decide) ?_ S h0 hskew
  intro c h
  rcases h 1 with h1|h1 <;> rcases h 5 with h5|h5 <;> rcases h 7 with h7|h7 <;> rcases h 10 with h10|h10 <;> rcases h 14 with h14|h14 <;> rcases h 15 with h15|h15
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, 5, 7, 10, 14, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PPPPPP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, 5, 7, 10, 14, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PPPPPM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, 5, 7, 10, (-14), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PPPPMP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, 5, 7, 10, (-14), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PPPPMM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, 5, 7, (-10), 14, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PPPMPP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, 5, 7, (-10), 14, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PPPMPM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, 5, 7, (-10), (-14), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PPPMMP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, 5, 7, (-10), (-14), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PPPMMM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, 5, (-7), 10, 14, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PPMPPP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, 5, (-7), 10, 14, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PPMPPM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, 5, (-7), 10, (-14), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PPMPMP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, 5, (-7), 10, (-14), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PPMPMM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, 5, (-7), (-10), 14, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PPMMPP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, 5, (-7), (-10), 14, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PPMMPM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, 5, (-7), (-10), (-14), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PPMMMP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, 5, (-7), (-10), (-14), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PPMMMM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, (-5), 7, 10, 14, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PMPPPP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, (-5), 7, 10, 14, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PMPPPM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, (-5), 7, 10, (-14), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PMPPMP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, (-5), 7, 10, (-14), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PMPPMM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, (-5), 7, (-10), 14, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PMPMPP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, (-5), 7, (-10), 14, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PMPMPM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, (-5), 7, (-10), (-14), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PMPMMP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, (-5), 7, (-10), (-14), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PMPMMM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, (-5), (-7), 10, 14, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PMMPPP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, (-5), (-7), 10, 14, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PMMPPM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, (-5), (-7), 10, (-14), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PMMPMP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, (-5), (-7), 10, (-14), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PMMPMM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, (-5), (-7), (-10), 14, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PMMMPP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, (-5), (-7), (-10), 14, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PMMMPM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, (-5), (-7), (-10), (-14), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PMMMMP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {1, (-5), (-7), (-10), (-14), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_PMMMMM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), 5, 7, 10, 14, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MPPPPP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), 5, 7, 10, 14, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MPPPPM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), 5, 7, 10, (-14), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MPPPMP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), 5, 7, 10, (-14), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MPPPMM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), 5, 7, (-10), 14, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MPPMPP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), 5, 7, (-10), 14, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MPPMPM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), 5, 7, (-10), (-14), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MPPMMP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), 5, 7, (-10), (-14), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MPPMMM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), 5, (-7), 10, 14, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MPMPPP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), 5, (-7), 10, 14, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MPMPPM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), 5, (-7), 10, (-14), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MPMPMP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), 5, (-7), 10, (-14), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MPMPMM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), 5, (-7), (-10), 14, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MPMMPP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), 5, (-7), (-10), 14, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MPMMPM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), 5, (-7), (-10), (-14), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MPMMMP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), 5, (-7), (-10), (-14), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MPMMMM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), (-5), 7, 10, 14, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MMPPPP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), (-5), 7, 10, 14, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MMPPPM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), (-5), 7, 10, (-14), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MMPPMP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), (-5), 7, 10, (-14), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MMPPMM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), (-5), 7, (-10), 14, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MMPMPP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), (-5), 7, (-10), 14, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MMPMPM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), (-5), 7, (-10), (-14), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MMPMMP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), (-5), 7, (-10), (-14), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MMPMMM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), (-5), (-7), 10, 14, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MMMPPP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), (-5), (-7), 10, 14, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MMMPPM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), (-5), (-7), 10, (-14), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MMMPMP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), (-5), (-7), 10, (-14), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MMMPMM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), (-5), (-7), (-10), 14, 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MMMMPP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), (-5), (-7), (-10), 14, (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MMMMPM
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), (-5), (-7), (-10), (-14), 15} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MMMMMP
  · have he : ({1, 5, 7, 10, 14, 15} : Finset (ZMod 35)).image c = {(-1), (-5), (-7), (-10), (-14), (-15)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h5, h7, h10, h14, h15]
    rw [he]
    exact packet35_MMMMMM


private theorem packet49_PPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 7, 14, 21} : Finset (ZMod 49)) := by
  let words : Fin 4 → ℕ := ![0x1c6d4370bda305a2780bb991039985c90a542cae458f3aa8d51c6a628534912ad7de748040, 0x2388d185be88606580df289b25797595530a5b69330b9d212eb6645008191d3c8aea70e1c0, 0x2aa541b089b34ca13be16851204ae9d92ca99f6110edb1709e4099643c1add5881e3715380, 0x306c68944c584cbee81f46d60a0c2b1e24892338da6869948b1279a55d03eb58175c1ea540]
  let inverses : Fin 4 → ℕ := ![0x2cae31985d236799f69644c2e51440f0bea89e75542e289219513b699077023cea2181b040, 0x1aad03e114466a4ce809c2fa6891f2036179e679d71b59234c1c2b9552388606db1194b280, 0x2c95e513270be775934c12b920610203aa37174870ae99f58f2c1a686da38616d8a1551280, 0x309e689d20255438d31962da6591c144bd34a12c706cad18ca2575a84206da0eea8f7de180]
  let row (i : Fin 4) (j : Fin 49) : ZMod 49 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 4) (x : ZMod 49) : Fin 49 := Fin.ofNat 49 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 4) (by decide) row pos <;> decide +kernel


private theorem packet49_PPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 7, 14, (-21)} : Finset (ZMod 49)) := by
  let words : Fin 4 → ℕ := ![0x2354770e370be14e830b8049e67d828922baa989b50615a66e4910edb100a579758f91d040, 0x2a71b346c22529a2168c16f4d212e9e064b29f0d8b519a55d025e0acacf06421d5953a31c0, 0x30a4d8866dabee8122c40e62ad7d142524206b916207aa37155133211689d9617b1e74f380, 0x15a8e1c6a5bc1434cbe86931446529cbbad99844a0c25c9b259238a181f7903c8056add700]
  let inverses : Fin 4 → ℕ := ![0x2aa5030b699626860203c17a237c70ad59245e185bd59cf38a12cae591d71bb944e2349040, 0x2b89e54c2f0a277534880aa99c60e1afba56d6445129860510283b646993c706c8df5cd240, 0x30a68805613bca2627174ad3277c40d1aea20719640f3a679d081b8d9616d552c2e48da640, 0x2995b6910efae475940f38d30b289081aa37d84c4c2889e5c81ee9e6716486b6c860554140]
  let row (i : Fin 4) (j : Fin 49) : ZMod 49 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 4) (x : ZMod 49) : Fin 49 := Fin.ofNat 49 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 4) (by decide) row pos <;> decide +kernel


private theorem packet49_PPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 7, (-14), 21} : Finset (ZMod 49)) := by
  let words : Fin 4 → ℕ := ![0x30bda652bad2a645f61740996475ca953878e235ba4651332816180b9c40c27acad63c8040, 0x2a8ce7155226c6c0da6885a153bcc2c4ba74a065846d9837ca257090b2579d5a404fac81c0, 0xeaa950d1a2c1b69384c16fa2782e2d911244a0ed6267de242b179503dd21606b923707540, 0x1c6d4c298a1bee6679a508176ba871851207edb092243ce34c6a84d22ca6034507975958c0]
  let inverses : Fin 4 → ℕ := ![0x30beba8615d5502e886065838d9877de5aeb659047134ac9e30db5d13298826943ca248040, 0x277db50b0f0964693286bea8d844922da625d6387b2b81954c12e99e7503c206885c48d140, 0x2989e58f1afba181434512a95f4d2283a2771538806d99a64c2f0b247584490ab8db5d01c0, 0x2da6861781fb0e9a591406ba9a645870bcf9c91030ae34c1c64d24502ca59579d71b223880]
  let row (i : Fin 4) (j : Fin 49) : ZMod 49 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 4) (x : ZMod 49) : Fin 49 := Fin.ofNat 49 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 4) (by decide) row pos <;> decide +kernel


private theorem packet49_PPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, 7, (-14), (-21)} : Finset (ZMod 49)) := by
  let words : Fin 4 → ℕ := ![0x1539caa31c6c0d6d4a62845bcc693a2782e48b1196267c3b512897974250acac858f91d040, 0x3050d3054d245f79d715aa9a21bee2e01030815ab3ce8e219b6999e6298b6c4095e59081c0, 0xe3626f0a465133216afa05112819ba72ca7ed98361141eb252425d69013c876ba87563700, 0x2a38771ba4d1856a830b6529c4bad28346695e0903dd595522c2f4e181f617b09201ae48c0]
  let inverses : Fin 4 → ℕ := ![0x2985a4481ed95d714283b248db4cd0ae9df595305c2679940b12fa2060f386aea897489040, 0x307de2485a38a134c1034d281ca279a540f38a15792faeaa47554bad74b182051b1b699600, 0x2c91d611185ae371740b0ae99f6521c1b6579534c0e9a20513270be76da3c812a8a158e280, 0xf39f7870f0ae685a64205030b29852db278c92134913626d656faa591d185ba9a20717100]
  let row (i : Fin 4) (j : Fin 49) : ZMod 49 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 4) (x : ZMod 49) : Fin 49 := Fin.ofNat 49 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 4) (by decide) row pos <;> decide +kernel


private theorem packet49_PMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-7), 14, 21} : Finset (ZMod 49)) := by
  let words : Fin 4 → ℕ := ![0x71a96da30b9ee658291b439a5417588add90f3aa55c8e2354c2f161a1348481f789b02040, 0x23a9c6cda701a25131686a132fb842d26609e64437cab585c940296c79d20f064ad6547380, 0x306e2853bda1440ca2655c27903d675c1eaa5418d3289d92ee8124587e6b6cac12248ce540, 0x1c38dc22a68be180b2a66030892078d551b1853136991274aeb5f450b177a591605d3eba80]
  let inverses : Fin 4 → ℕ := ![0xf3a88c36d6b8ba618194d2307185694b6c9e679d55028991f61746baa511cc2f348882040, 0x2a81f4cc16fae4658346c2889a54b2aeb636d24440e799c5cf201b217544090a995e58e1c0, 0x30ad02481da6544ca9040eeb4f2e175cbea48c8de058b0e3607c25954669456d7a689e2180, 0x2da503cb081aea4a420776ca2738913069552328671b59134c0efb979a581f7996138a1140]
  let row (i : Fin 4) (j : Fin 49) : ZMod 49 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 4) (x : ZMod 49) : Fin 49 := Fin.ofNat 49 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 4) (by decide) row pos <;> decide +kernel


private theorem packet49_PMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-7), 14, (-21)} : Finset (ZMod 49)) := by
  let words : Fin 4 → ℕ := ![0x3050614c4da66e10360ab5f790089207a8e8d571b362a68be18272d2466957b2b3e459d040, 0x231c634cbee8121192ca7d10c25c942592b0483d656aa5bc2251315a8689e662db1e75c380, 0x151ce3546e21a9c2f4e868c84510bb929d981f9ad0ca4585de0a526c40f05622b7648ea700, 0x77238a14d26587c398a25e96c08190874f39552937019b6af16830b8049eeb514175aba80]
  let inverses : Fin 4 → ℕ := ![0x304688c719b4d238a24465440f8a10975aaa6520362facc2e015a56c36479d72eb6799f040, 0x11aea1856944ca24871bc102e98c40c248c9877d654f3a889d5c1b6c964798bee367860640, 0x2799d58c182a246d73840ea859610141ae3692448c2c95c4cb2aeb62794347be981f54f240, 0x144081e008158e26585dbadb0b9e26ef491a68103617aea18569954d3248dcc133ca99f780]
  let row (i : Fin 4) (j : Fin 49) : ZMod 49 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 4) (x : ZMod 49) : Fin 49 := Fin.ofNat 49 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 4) (by decide) row pos <;> decide +kernel


private theorem packet49_PMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-7), (-14), 21} : Finset (ZMod 49)) := by
  let words : Fin 4 → ℕ := ![0x756388d6da1538689e60d17ca250b2b2167643ce72aa46530bcc2d911282eb585de942040, 0x1c6e2c0da544da8607de76ba87185328bee2d2667103291626b6c0895e540f5812248ce540, 0x306c634c4d246d0c241e2481cea95522a68161bda6609ee10b2987e696c5d692b04f75c8c0, 0xe3546e9c068a131aa13bc51202e74ae6580dfb4a99141709eb0996405d20fad655c1e3a80]
  let inverses : Fin 4 → ℕ := ![0x103c81dd7144e69640d8bad9c9844655aea30615abd1a0a89e5d6b0e3607dbc12a4b8c2040, 0x2d6da3ce8a1adc5902840ee9e69648f0be85d12c706aa58489202b1d65330581f79550d180, 0x305d2a0a19f6da4cc2c705c6143640c2bd654e24879daeaa65120b6c40f8e286e6519e6140, 0x2b8dc5cf1c1b2579534c0a9a20610284b666da48616e91d513230be77d63890ea8a16512c0]
  let row (i : Fin 4) (j : Fin 49) : ZMod 49 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 4) (x : ZMod 49) : Fin 49 := Fin.ofNat 49 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 4) (by decide) row pos <;> decide +kernel


private theorem packet49_PMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({1, (-7), (-14), (-21)} : Finset (ZMod 49)) := by
  let words : Fin 4 → ℕ := ![0x30529185313a2798a7deb0921d7238a1804491417964acf595a8738d6dabee2d962d0c2040, 0x15522c0d3211440d87edb2b20719ba68bd3699b928272ca46694941e09759d04f923a8e700, 0x772aa4d88651bc2f31a8681534999c42e0bad45f9832985ec42508979dac15a420f3958c0, 0xe8c755c6e2a7018d51386f15aa0c2d29ee11981f0d1626b4a2577a5b0240f7640485aba80]
  let inverses : Fin 4 → ℕ := ![0x302481234cfba9a2755479d71b96481f2ca18559142fa9961748d32b1e68a13adb1a0c2040, 0x2d6d792388375c5103c512ea9594c201799626289c2f69644d182b2b4d23a181fa689cb1c0, 0x2799961026eb6275538606b8da58b2afa247924470a981f5cf103b256d3305c2a85c50d200, 0x2889a44b081a5f6d2306bea8d758d1ecae0613383b6591c50923099e7503c4ba785954a140]
  let row (i : Fin 4) (j : Fin 49) : ZMod 49 := ((words i >>> (6*j.val)) % 64 : ℕ)
  let pos (i : Fin 4) (x : ZMod 49) : Fin 49 := Fin.ofNat 49 ((inverses i >>> (6*x.val)) % 64)
  apply packetOfTables (by decide) _ (m := 4) (by decide) row pos <;> decide +kernel


private theorem packet49_MPPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 7, 14, 21} : Finset (ZMod 49)) :=
  reflectPacket (D := {1, (-7), (-14), (-21)}) (by decide +kernel) packet49_PMMM


private theorem packet49_MPPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 7, 14, (-21)} : Finset (ZMod 49)) :=
  reflectPacket (D := {1, (-7), (-14), 21}) (by decide +kernel) packet49_PMMP


private theorem packet49_MPMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 7, (-14), 21} : Finset (ZMod 49)) :=
  reflectPacket (D := {1, (-7), 14, (-21)}) (by decide +kernel) packet49_PMPM


private theorem packet49_MPMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), 7, (-14), (-21)} : Finset (ZMod 49)) :=
  reflectPacket (D := {1, (-7), 14, 21}) (by decide +kernel) packet49_PMPP


private theorem packet49_MMPP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-7), 14, 21} : Finset (ZMod 49)) :=
  reflectPacket (D := {1, 7, (-14), (-21)}) (by decide +kernel) packet49_PPMM


private theorem packet49_MMPM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-7), 14, (-21)} : Finset (ZMod 49)) :=
  reflectPacket (D := {1, 7, (-14), 21}) (by decide +kernel) packet49_PPMP


private theorem packet49_MMMP : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-7), (-14), 21} : Finset (ZMod 49)) :=
  reflectPacket (D := {1, 7, 14, (-21)}) (by decide +kernel) packet49_PPPM


private theorem packet49_MMMM : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) ({(-1), (-7), (-14), (-21)} : Finset (ZMod 49)) :=
  reflectPacket (D := {1, 7, 14, 21}) (by decide +kernel) packet49_PPPP


set_option maxHeartbeats 2000000 in
private theorem allDirections49 (S : Finset (ZMod 49)) (h0 : 0 ∉ S)
    (hskew : ∀ d ≠ 0, d ∈ S ↔ -d ∉ S) : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) S := by
  apply coverFromSigns (by decide) ({1, 7, 14, 21} : Finset (ZMod 49)) (by decide) (by decide) ?_ S h0 hskew
  intro c h
  rcases h 1 with h1|h1 <;> rcases h 7 with h7|h7 <;> rcases h 14 with h14|h14 <;> rcases h 21 with h21|h21
  · have he : ({1, 7, 14, 21} : Finset (ZMod 49)).image c = {1, 7, 14, 21} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h7, h14, h21]
    rw [he]
    exact packet49_PPPP
  · have he : ({1, 7, 14, 21} : Finset (ZMod 49)).image c = {1, 7, 14, (-21)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h7, h14, h21]
    rw [he]
    exact packet49_PPPM
  · have he : ({1, 7, 14, 21} : Finset (ZMod 49)).image c = {1, 7, (-14), 21} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h7, h14, h21]
    rw [he]
    exact packet49_PPMP
  · have he : ({1, 7, 14, 21} : Finset (ZMod 49)).image c = {1, 7, (-14), (-21)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h7, h14, h21]
    rw [he]
    exact packet49_PPMM
  · have he : ({1, 7, 14, 21} : Finset (ZMod 49)).image c = {1, (-7), 14, 21} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h7, h14, h21]
    rw [he]
    exact packet49_PMPP
  · have he : ({1, 7, 14, 21} : Finset (ZMod 49)).image c = {1, (-7), 14, (-21)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h7, h14, h21]
    rw [he]
    exact packet49_PMPM
  · have he : ({1, 7, 14, 21} : Finset (ZMod 49)).image c = {1, (-7), (-14), 21} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h7, h14, h21]
    rw [he]
    exact packet49_PMMP
  · have he : ({1, 7, 14, 21} : Finset (ZMod 49)).image c = {1, (-7), (-14), (-21)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h7, h14, h21]
    rw [he]
    exact packet49_PMMM
  · have he : ({1, 7, 14, 21} : Finset (ZMod 49)).image c = {(-1), 7, 14, 21} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h7, h14, h21]
    rw [he]
    exact packet49_MPPP
  · have he : ({1, 7, 14, 21} : Finset (ZMod 49)).image c = {(-1), 7, 14, (-21)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h7, h14, h21]
    rw [he]
    exact packet49_MPPM
  · have he : ({1, 7, 14, 21} : Finset (ZMod 49)).image c = {(-1), 7, (-14), 21} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h7, h14, h21]
    rw [he]
    exact packet49_MPMP
  · have he : ({1, 7, 14, 21} : Finset (ZMod 49)).image c = {(-1), 7, (-14), (-21)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h7, h14, h21]
    rw [he]
    exact packet49_MPMM
  · have he : ({1, 7, 14, 21} : Finset (ZMod 49)).image c = {(-1), (-7), 14, 21} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h7, h14, h21]
    rw [he]
    exact packet49_MMPP
  · have he : ({1, 7, 14, 21} : Finset (ZMod 49)).image c = {(-1), (-7), 14, (-21)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h7, h14, h21]
    rw [he]
    exact packet49_MMPM
  · have he : ({1, 7, 14, 21} : Finset (ZMod 49)).image c = {(-1), (-7), (-14), 21} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h7, h14, h21]
    rw [he]
    exact packet49_MMMP
  · have he : ({1, 7, 14, 21} : Finset (ZMod 49)).image c = {(-1), (-7), (-14), (-21)} := by
      simp only [Finset.image_insert,Finset.image_singleton,h1, h7, h14, h21]
    rw [he]
    exact packet49_MMMM


/-- For the remaining primary moduli, find cyclic vertex orderings for a
set of directions containing every nonunit. All omitted directions supply
their own Hamilton cycles by translation. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n], 7 ≤ n → Odd n → IsPrimePow n → ¬ n.Prime → n ≠ 27 → n ≠ 49 →
    ∀ S : Finset (ZMod n), 0 ∉ S → (∀ d ≠ 0, d ∈ S ↔ -d ∉ S) →
      ∃ D : Finset (ZMod n), D ⊆ S ∧ (∀ d ∈ S, d ∉ D → IsUnit d) ∧
        ∃ w : D → (Fin n ≃ ZMod n),
          (∀ i j, w i (finRotate n j) - w i j ∈ D) ∧
          ∀ x, Function.Injective (fun i => w i (finRotate n ((w i).symm x)))

/-- On products of nontrivial coprime odd factors, the remaining arithmetic
problem asks for such cyclic orders on residue pairs. Successive differences
are taken componentwise, and each source has distinct successors. -/
def H2 : Prop :=
  ∀ (a b : ℕ) [NeZero a] [NeZero b], 1 < a → 1 < b → a.Coprime b → Odd (a*b) →
    a*b ≠ 33 → a*b ≠ 35 →
    ∀ S : Finset (ZMod a × ZMod b), 0 ∉ S → (∀ d ≠ 0, d ∈ S ↔ -d ∉ S) →
      ∃ D : Finset (ZMod a × ZMod b), D ⊆ S ∧ (∀ d ∈ S, d ∉ D → IsUnit d) ∧
        ∃ w : D → (Fin (a*b) ≃ (ZMod a × ZMod b)),
          (∀ i j, w i (finRotate (a*b) j) - w i j ∈ D) ∧
          ∀ x, Function.Injective (fun i => w i (finRotate (a*b) ((w i).symm x)))

theorem main : H1 → H2 → OMA.R_mo_97194_R1.H1 := by
  classical
  intro primary mixed
  have all (n : ℕ) [NeZero n] (hn : 7 ≤ n) (ho : Odd n)
      (S : Finset (ZMod n)) (hz : 0 ∉ S) (hs : ∀ d ≠ 0, d ∈ S ↔ -d ∉ S) : (fun {n : ℕ} [NeZero n] (D : Finset (ZMod n)) =>
    ∃ p : D → Equiv.Perm (ZMod n),
      (∀ i, (p i).IsCycle ∧ ∀ x, p i x ≠ x) ∧
      (∀ i x, p i x - x ∈ D) ∧
      ∀ x, Function.Injective (fun i => p i x)) S := by
    by_cases hp : n.Prime
    · exact primeDirections hp S hz
    by_cases h27 : n = 27
    · subst n
      exact allDirections27 S hz hs
    by_cases h33 : n = 33
    · subst n
      exact allDirections33 S hz hs
    by_cases h35 : n = 35
    · subst n
      exact allDirections35 S hz hs
    by_cases h49 : n = 49
    · subst n
      exact allDirections49 S hz hs
    by_cases hpp : IsPrimePow n
    · obtain ⟨D,sub,units,w,edges,apart⟩ := primary n hn ho hpp hp h27 h49 S hz hs
      exact extendPacket (by omega) D S sub units (packetOfOrderings (by omega) D w edges apart)
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := coprimeParts (by omega : 2 ≤ n) hpp
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    let e := ZMod.chineseRemainder hab
    let K := S.image e
    have mem (y : ZMod a × ZMod b) : y ∈ K ↔ e.symm y ∈ S := by
      constructor
      · intro h
        obtain ⟨s,hst,rfl⟩ := Finset.mem_image.mp h
        simpa using hst
      · intro h
        exact Finset.mem_image.mpr ⟨e.symm y,h,e.apply_symm_apply y⟩
    have h0 : 0 ∉ K := fun h => hz (by simpa using (mem _).mp h)
    have hskew (y : ZMod a × ZMod b) (hy : y ≠ 0) : y ∈ K ↔ -y ∉ K := by
      rw [mem,mem,map_neg]
      exact hs _ (fun h => hy (by simpa using congrArg e h))
    obtain ⟨D,sub,units,w,edges,apart⟩ := mixed a b ha hb hab ho h33 h35 K h0 hskew
    exact pullCertificate (by omega) e S D sub units w edges apart
  intro k hk T hir hasym htour hout _ hcir
  obtain ⟨e,S,hcoord⟩ := hcir
  exact circulantReduction T hir hasym htour hout e S hcoord
    (all (2*k+1) (by omega) ⟨k,rfl⟩)

end OMA.R_mo_97194_R1_H1_R1
