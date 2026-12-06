import OMAReductions.R_mo_515645_R1_H2_R1
import Mathlib

/-!
# Exact composition matrices at the two remaining finite Fubini ranks

The two pairs are (21,15) and (32,23), as also identified in public PR #159306.
For each pair index the two matrix levels by actual ordered compositions. An
edge merges one adjacent pair of blocks. The rational cap is calculated from
the breakpoints v(t)/L(t). Adding one to every entry of the conductance
Laplacian removes the constant direction. The determinant is proved nonzero
by a maximum principle: all positive compositions of fixed length connect
by transferring a unit between adjacent blocks, each transfer factoring
through a common refinement. Multiplication by the inverse then fixes the
potential, including its additive constant. Each remaining condition is just
one family of rational comparisons on the incident edges of that fixed matrix.

The theorem `sparse_edge_bound` gives an alternative to computing the dense
inverse. Supply a rational trial vector, its column residuals, and a lower
bound on the conductance of each pair of distinct coarse shapes with a common
refinement. The sum of the absolute residuals divided by that lower bound
controls the error in each edge strain. The proof cuts the graph at the
larger of the two error potentials; every edge crossing the cut contributes
with the same sign.

Source: https://mathoverflow.net/questions/515645 . Background: Rossi,
arXiv:2611.34537. The parent reduction supplies the adjacent-merge lemmas.
-/

namespace OMA.R_mo_515645_R1_H2_R1_H1_R2
open Finset Matrix
open scoped Classical

theorem sum_on_support {U S : Type*} [Fintype U] [Fintype S]
    (f : U → S) (hf : Function.Injective f) (g : S → ℚ)
    (hg : ∀ s, s ∉ Set.range f → g s = 0) : (∑ u, g (f u)) = ∑ s, g s := by
  classical
  calc
    _ = ∑ s ∈ univ.image f, g s := (sum_image (fun _ _ _ _ e => hf e)).symm
    _ = _ := sum_subset (subset_univ _) (fun s _ hs => hg s (by
      rintro ⟨u,rfl⟩
      exact hs (mem_image.mpr ⟨u,mem_univ _,rfl⟩)))

theorem compose_injective (n k : ℕ) :
    Function.Injective (fun (c : {c : Composition n // c.length = k}) (i : Fin k) =>
      (⟨c.val.blocksFun (Fin.cast c.property.symm i),
        Nat.lt_succ_of_le (c.val.blocksFun_le _)⟩ : Fin (n+1))) := by
  intro a b h
  apply Subtype.ext
  apply Composition.ext
  apply List.ext_getElem
  · exact a.property.trans b.property.symm
  · intro j ha hb
    let i : Fin k := ⟨j, a.property ▸ ha⟩
    exact congrArg Fin.val (congrFun h i)

theorem compose_covers {n k : ℕ} (s : Fin k → Fin (n+1))
    (hp : ∀ i, 0 < (s i).val) (hs : ∑ i, (s i).val = n) :
    ∃ c : {c : Composition n // c.length = k},
      (fun i : Fin k => (⟨c.val.blocksFun (Fin.cast c.property.symm i),
        Nat.lt_succ_of_le (c.val.blocksFun_le _)⟩ : Fin (n+1))) = s := by
  let c : Composition n :=
    { blocks := List.ofFn (fun i => (s i).val)
      blocks_pos := by simpa using hp
      blocks_sum := by simpa only [List.sum_ofFn] using hs }
  have len : c.length = k := by simp [c, Composition.length]
  refine ⟨⟨c,len⟩,?_⟩
  ext i
  simp [c,Composition.blocksFun]

theorem balance_from_matrix {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (w : U → ℚ) (c : U → V → ℚ) (target : V → ℚ)
    (rows : ∀ s t, (∑ i, c s i) * c s t / w s = c s t)
    (total : ∑ i, target i = ∑ i, ∑ s, c s i)
    (q : V → ℚ)
    (equation : (fun i j => (if i = j then ∑ s, c s i else 0)
        - ∑ s, c s i * c s j / w s + 1 : Matrix V V ℚ) *ᵥ q
      = fun i => (∑ s, c s i) - target i) :
    ∀ t, ∑ s, c s t * (1 + (∑ j, c s j * q j)/w s - q t) = target t := by
  classical
  let L := fun i => ∑ s, c s i
  let P := fun i j => ∑ s, c s i * c s j / w s
  have col (j : V) : (∑ i, P i j) = L j := by
    dsimp [P,L]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [←sum_div, ←sum_mul, rows]
  have eq (i : V) : L i * q i - ∑ j, P i j * q j + ∑ j, q j = L i - target i := by
    have hi := congrFun equation i
    change (∑ j, ((if i = j then L i else 0) - P i j + 1) * q j) = _ at hi
    simpa [add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,ite_mul] using hi
  have zeroSum : (∑ j, q j) = 0 := by
    have h := Finset.sum_congr (s₁:=univ) rfl (fun i _ => eq i)
    have hp : (∑ i, ∑ j, P i j * q j) = ∑ j, L j * q j := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [←sum_mul, col]
    simp only [sum_add_distrib,sum_sub_distrib,hp,sub_self,zero_add] at h
    change (∑ i : V, ∑ j, q j) = (∑ i, L i) - ∑ i, target i at h
    rw [total] at h
    change (∑ i : V, ∑ j, q j) = (∑ i, L i) - ∑ i, L i at h
    rw [sub_self, sum_const, card_univ, nsmul_eq_mul] at h
    rcases isEmpty_or_nonempty V with empty | inhabited
    · simp
    · exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  intro i
  have mix : (∑ j, P i j * q j) = ∑ s, c s i * ((∑ j, c s j * q j)/w s) := by
    dsimp [P]
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [Finset.sum_div, mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have hi := eq i
  rw [zeroSum, add_zero, mix] at hi
  simp only [mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,←sum_mul]
  change L i + _ - L i * q i = _
  linarith

theorem cap_segment {T : Type*} [Fintype T] (v L : T → ℚ)
    (hL : ∀ t, 0 ≤ L t) {a b : ℚ} (hab : a ≤ b)
    (below : ∀ t, a * L t < v t → 0 < L t → b * L t ≤ v t) :
    (∑ t, min (v t) (b * L t)) = (∑ t, min (v t) (a * L t))
      + (b-a) * ∑ t, if a * L t < v t then L t else 0 := by
  classical
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases active : a * L t < v t
  · rw [if_pos active,min_eq_right active.le]
    rcases (hL t).eq_or_lt with hz | hp
    · rw [←hz,mul_zero,mul_zero,mul_zero,add_zero]
      rw [←hz,mul_zero] at active
      exact min_eq_right active.le
    · rw [min_eq_right (below t active hp)]
      ring
  · have lo := le_of_not_gt active
    have hi := lo.trans (mul_le_mul_of_nonneg_right hab (hL t))
    simp [active,min_eq_left lo,min_eq_left hi]

theorem finite_cap {T : Type*} [Fintype T] (v L : T → ℚ)
    (hv : ∀ t, 0 ≤ v t) (hL : ∀ t, 0 ≤ L t)
    (capacity : (∑ t, L t) ≤ ∑ t, if 0 < L t then v t else 0) :
    let W := ∑ t, L t
    let F (x : ℚ) := ∑ t, min (v t) (x * L t)
    let stops := insert 1 ((univ.image (fun t => v t / L t)).filter (fun x => F x ≤ W))
    let a := stops.max' (insert_nonempty _ _)
    let D := ∑ t, if a * L t < v t then L t else 0
    let μ := a + (W-F a) / D
    1 ≤ μ ∧ F μ = W := by
  classical
  dsimp only
  let W := ∑ t, L t
  let F (x : ℚ) := ∑ t, min (v t) (x * L t)
  let stops := insert 1 ((univ.image (fun t => v t / L t)).filter (fun x => F x ≤ W))
  let a := stops.max' (insert_nonempty _ _)
  let D := ∑ t, if a * L t < v t then L t else 0
  let μ := a + (W-F a) / D
  change 1 ≤ μ ∧ F μ = W
  have ha : 1 ≤ a := stops.le_max' _ (mem_insert_self ..)
  have hFa : F a ≤ W := by
    have m := stops.max'_mem (insert_nonempty _ _)
    change a ∈ insert 1 _ at m
    rcases mem_insert.mp m with e | he
    · rw [e]
      exact sum_le_sum (fun i _ => by simpa only [one_mul] using min_le_right (v i) (1*L i))
    · exact (mem_filter.mp he).2
  have hD : 0 ≤ D := sum_nonneg (fun t _ => by split_ifs <;> simp [hL])
  have haμ : a ≤ μ := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hFa) hD)
  refine ⟨ha.trans haμ,?_⟩
  by_cases ea : ∃ t, a * L t < v t ∧ 0 < L t
  · obtain ⟨t0,ha0,hp0⟩ := ea
    let thresholds := (univ.filter fun t => a * L t < v t ∧ 0 < L t).image (fun t => v t / L t)
    have inh : thresholds.Nonempty := ⟨_,mem_image.mpr ⟨t0,by simp [ha0,hp0],rfl⟩⟩
    let b := thresholds.min' inh
    obtain ⟨t,ht,htb⟩ := mem_image.mp (thresholds.min'_mem inh)
    obtain ⟨hlt,hpos⟩ := (mem_filter.mp ht).2
    have hab : a < b := by
      change v t / L t = b at htb
      rw [←htb]
      exact (lt_div_iff₀ hpos).mpr hlt
    have low t (hx : a * L t < v t) (hp : 0 < L t) : b * L t ≤ v t := by
      apply (le_div_iff₀ hp).mp
      exact thresholds.min'_le _ (mem_image.mpr ⟨t,by simp [hx,hp],rfl⟩)
    have fb : F b = F a + (b-a)*D := cap_segment v L hL hab.le low
    have high : W < F b := by
      by_contra! hn
      have hb : b ∈ stops := mem_insert_of_mem (mem_filter.mpr
        ⟨mem_image.mpr ⟨t, mem_univ _, htb⟩, hn⟩)
      exact (not_lt_of_ge (stops.le_max' _ hb)) hab
    have dpos : 0 < D := by
      apply lt_of_lt_of_le hp0
      calc
        L t0 = (if a * L t0 < v t0 then L t0 else 0) := by rw [if_pos ha0]
        _ ≤ D := single_le_sum (f:=fun i => if a*L i < v i then L i else 0)
          (fun i _ => by split_ifs <;> simp [hL]) (mem_univ t0)
    have hbμ : μ ≤ b := by
      have hdiv : (W - F a)/D ≤ b - a := (div_le_iff₀ dpos).mpr (by linarith [fb,high])
      dsimp [μ]; linarith
    have hseg : F μ = F a + (μ-a)*D := cap_segment v L hL haμ
      (fun t h hp => (mul_le_mul_of_nonneg_right hbμ hp.le).trans (low t h hp))
    rw [hseg]
    dsimp only [μ]
    rw [add_sub_cancel_left,div_mul_cancel₀ _ dpos.ne']
    ring
  · push Not at ea
    have same : F a = ∑ t, if 0 < L t then v t else 0 := by
      apply sum_congr rfl
      intro t _
      by_cases hp : 0 < L t
      · rw [if_pos hp,min_eq_left]
        by_contra! hx
        exact (not_lt_of_ge (ea t hx)) hp
      · have hz : L t = 0 := le_antisymm (le_of_not_gt hp) (hL t)
        simp [hz,min_eq_right (hv t)]
    have eq := le_antisymm hFa (by simpa only [same] using capacity)
    have hm : μ = a := by simp [μ, eq]
    simpa only [hm] using eq

theorem restore_support {S T U V : Type*} [Fintype S] [Fintype T] [Fintype U] [Fintype V]
    (f : U → S) (g : V → T) (hf : Function.Injective f) (hg : Function.Injective g)
    (w : S → ℚ) (v : T → ℚ) (E : S → T → Prop) (c : S → T → ℚ)
    (edges : ∀ s t, E s t → s ∈ Set.range f ∧ t ∈ Set.range g)
    (vzero : ∀ t, t ∉ Set.range g → v t = 0) (czero : ∀ s t, ¬ E s t → c s t = 0)
    (μ : ℚ) (q : V → ℚ)
    (edgeBound : ∀ s t, E (f s) (g t) →
      q t ≤ 1 + (∑ j, c (f s) (g j) * q j) / w (f s))
    (balanced : ∀ t, ∑ s, c (f s) (g t) *
      (1 + (∑ j, c (f s) (g j) * q j)/w (f s) - q t) =
      min (v (g t)) (μ * ∑ s, c (f s) (g t))) :
    ∃ Q : T → ℚ, (∀ s t, E s t → Q t ≤ 1 + (∑ j, c s j * Q j) / w s) ∧
      ∀ t, ∑ s, c s t * (1 + (∑ j, c s j * Q j)/w s - Q t)
        = min (v t) (μ * ∑ s, c s t) := by
  classical
  let Q := Function.extend g q (fun _ => 0)
  have qg (j : V) : Q (g j) = q j := hg.extend_apply _ _ _
  have czs s t (hs : s ∉ Set.range f) : c s t = 0 := czero _ _ (fun h => hs (edges _ _ h).1)
  have czt s t (ht : t ∉ Set.range g) : c s t = 0 := czero _ _ (fun h => ht (edges _ _ h).2)
  have m (s : S) : (∑ j, c s j * Q j) = ∑ j, c s (g j) * q j := by
    rw [←sum_on_support g hg (fun j => c s j * Q j) (fun j hj => by rw [czt _ _ hj,zero_mul])]
    simp only [qg]
  refine ⟨Q,?_,?_⟩
  · intro s t h
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := edges _ _ h
    rw [qg,m]
    exact edgeBound i j h
  · intro t
    by_cases ht : t ∈ Set.range g
    · obtain ⟨i,rfl⟩ := ht
      rw [←sum_on_support f hf (fun s => c s (g i) * _) (fun s hs => by rw [czs _ _ hs,zero_mul])]
      rw [←sum_on_support f hf (fun s => c s (g i)) (fun s hs => czs _ _ hs)]
      simpa only [qg,m] using balanced i
    · simp [czt _ _ ht,vzero _ ht]

theorem coefficient_rows {U V : Type*} [Fintype U] [Fintype V]
    (w : U → ℚ) (v : V → ℚ) (E : U → V → Prop) :
    let c s t := if E s t then w s * v t / (∑ j, if E s j then v j else 0) else 0
    ∀ s t, (∑ i, c s i) * c s t / w s = c s t := by
  classical
  intro c s t
  let d (j : V) := if E s j then v j else 0
  let z := ∑ j, d j
  have ce (j : V) : c s j = w s * d j / z := by
    dsimp [c,d,z]; split_ifs <;> simp_all
  have sumc : (∑ i, c s i) = w s * z / z := by
    simp only [ce,←sum_div,←mul_sum,z]
  by_cases hw : w s = 0
  · simp [ce,hw]
  by_cases hz : z = 0
  · simp [ce,hz]
  rw [sumc,mul_div_cancel_right₀ _ hz]
  field_simp

theorem finite_matrix_test {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (w : U → ℚ) (v : V → ℚ) (E : U → V → Prop) (c : U → V → ℚ)
    (hv : ∀ t, 0 ≤ v t) (hc : ∀ s t, 0 ≤ c s t)
    (rows : ∀ s t, (∑ i, c s i) * c s t / w s = c s t)
    (test : let L := fun t => ∑ s, c s t
      let W := ∑ t, L t
      let F (x : ℚ) := ∑ t, min (v t) (x * L t)
      let stops := insert 1 ((univ.image (fun t => v t / L t)).filter (fun x => F x ≤ W))
      let a := stops.max' (insert_nonempty _ _)
      let D := ∑ t, if a * L t < v t then L t else 0
      let μ := a + (W-F a) / D
      let B : Matrix V V ℚ := fun i j => (if i = j then L i else 0)
        - ∑ s, c s i * c s j / w s + 1
      let d := fun i => L i - min (v i) (μ * L i)
      let q := B⁻¹ *ᵥ d
      W ≤ (∑ t, if 0 < L t then v t else 0) ∧ B.det ≠ 0 ∧
        ∀ s t, E s t → q t ≤ 1 + (∑ j, c s j * q j) / w s) :
    ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q : V → ℚ,
      (∀ s t, E s t → q t ≤ 1 + (∑ j, c s j * q j) / w s) ∧
      ∀ t, ∑ s, c s t * (1 + (∑ j, c s j * q j)/w s - q t)
        = min (v t) (μ * ∑ s, c s t) := by
  classical
  let L := fun t => ∑ s, c s t
  let W := ∑ t, L t
  let F (x : ℚ) := ∑ t, min (v t) (x * L t)
  let stops := insert 1 ((univ.image (fun t => v t / L t)).filter (fun x => F x ≤ W))
  let a := stops.max' (insert_nonempty _ _)
  let D := ∑ t, if a * L t < v t then L t else 0
  let μ := a + (W-F a) / D
  let B : Matrix V V ℚ := fun i j => (if i = j then L i else 0)
    - ∑ s, c s i * c s j / w s + 1
  let d := fun i => L i - min (v i) (μ * L i)
  let q := B⁻¹ *ᵥ d
  obtain ⟨capacity,det,edges⟩ := test
  change W ≤ ∑ t, if 0 < L t then v t else 0 at capacity
  change B.det ≠ 0 at det
  change ∀ s t, E s t → q t ≤ 1 + (∑ j, c s j * q j) / w s at edges
  have out := finite_cap v L hv (fun t => sum_nonneg fun s _ => hc s t) capacity
  change 1 ≤ μ ∧ F μ = W at out
  refine ⟨μ,out.1,q,edges,?_⟩
  apply balance_from_matrix w c (fun t => min (v t) (μ * L t)) rows out.2 q
  change B *ᵥ B⁻¹ *ᵥ d = d
  rw [mulVec_mulVec, mul_nonsing_inv _ det.isUnit, one_mulVec]

theorem capacity_from_incidence {U V : Type*} [Fintype U] [Fintype V]
    (w : U → ℚ) (v : V → ℚ) (E : U → V → Prop)
    (hw : ∀ s, 0 ≤ w s) (hv : ∀ t, 0 ≤ v t)
    (mass : (∑ s, w s) ≤ ∑ t, v t)
    (neighbor : ∀ t, 0 < v t → ∃ s, E s t ∧ 0 < w s) :
    let c s t := if E s t then w s * v t / (∑ j, if E s j then v j else 0) else 0
    let L := fun t => ∑ s, c s t
    (∑ t, L t) ≤ ∑ t, if 0 < L t then v t else 0 := by
  classical
  intro c L
  let den (s : U) := ∑ j, if E s j then v j else 0
  have hd s : 0 ≤ den s := sum_nonneg (fun j _ => by split_ifs <;> simp [hv])
  have hden s t (e : E s t) : v t ≤ den s := by
    calc v t = (if E s t then v t else 0) := by rw [if_pos e]
         _ ≤ _ := single_le_sum (f:=fun j => if E s j then v j else 0)
           (fun j _ => by split_ifs <;> simp [hv]) (mem_univ t)
  have ce s t : c s t = w s * (if E s t then v t else 0) / den s := by
    dsimp [c,den]; split_ifs <;> simp_all
  have hc s t : 0 ≤ c s t := by
    rw [ce]
    apply div_nonneg (mul_nonneg (hw s) _) (hd s)
    split_ifs <;> simp [hv]
  have row s : (∑ t, c s t) ≤ w s := by
    simp only [ce,←sum_div,←mul_sum]
    change w s * den s / den s ≤ w s
    by_cases hz : den s = 0
    · simp [hz,hw]
    · rw [mul_div_cancel_right₀ _ hz]
  have support t : (if 0 < L t then v t else 0) = v t := by
    by_cases hp : 0 < v t
    · obtain ⟨s,e,ws⟩ := neighbor t hp
      have pos : 0 < c s t := by
        rw [ce,if_pos e]
        exact div_pos (mul_pos ws hp) (hp.trans_le (hden _ _ e))
      rw [if_pos (pos.trans_le (single_le_sum (fun s _ => hc s t) (mem_univ s)))]
    · simp [le_antisymm (le_of_not_gt hp) (hv t)]
  simp only [support,L,sum_comm (f:=fun t s => c s t)]
  exact (sum_le_sum (fun s _ => row s)).trans mass

theorem compressed_test {S T U V : Type*} [Fintype S] [Fintype T] [Fintype U] [Fintype V]
    [DecidableEq V] (f : U → S) (g : V → T)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (mass : S → ℚ) (cap : T → ℚ) (adj : S → T → Prop)
    (hw : ∀ s, 0 ≤ mass s) (hv : ∀ t, 0 ≤ cap t)
    (edges : ∀ s t, adj s t → s ∈ Set.range f ∧ t ∈ Set.range g)
    (vzero : ∀ t, t ∉ Set.range g → cap t = 0)
    (E : U → V → Prop) (edgeEq : ∀ s t, adj (f s) (g t) ↔ E s t)
    (test :
      let w := fun s => mass (f s)
      let v := fun t => cap (g t)
      let c s t := if E s t then w s * v t / (∑ j, if E s j then v j else 0) else 0
      let L := fun t => ∑ s, c s t
      let W := ∑ t, L t
      let F (x : ℚ) := ∑ t, min (v t) (x * L t)
      let stops := insert 1 ((univ.image (fun t => v t / L t)).filter (fun x => F x ≤ W))
      let a := stops.max' (insert_nonempty _ _)
      let D := ∑ t, if a * L t < v t then L t else 0
      let μ := a + (W-F a) / D
      let B : Matrix V V ℚ := fun i j => (if i = j then L i else 0)
        - ∑ s, c s i * c s j / w s + 1
      let d := fun i => L i - min (v i) (μ * L i)
      let q := B⁻¹ *ᵥ d
      W ≤ (∑ t, if 0 < L t then v t else 0) ∧ B.det ≠ 0 ∧
        ∀ s t, E s t → q t ≤ 1 + (∑ j, c s j * q j) / w s) :
    let C s t := if adj s t then mass s * cap t / (∑ j, if adj s j then cap j else 0) else 0
    ∃ μ : ℚ, 1 ≤ μ ∧ ∃ Q : T → ℚ, (∀ s t, adj s t → Q t ≤ 1 + (∑ j, C s j * Q j) / mass s) ∧
      ∀ t, ∑ s, C s t * (1 + (∑ j, C s j * Q j)/mass s - Q t)
        = min (cap t) (μ * ∑ s, C s t) := by
  classical
  intro C
  let w := fun s => mass (f s)
  let v := fun t => cap (g t)
  let c (s : U) (t : V) := if E s t then w s * v t / (∑ j, if E s j then v j else 0) else 0
  have hden (s : U) : (∑ j, if adj (f s) j then cap j else 0) =
      ∑ j, if E s j then v j else 0 := by
    rw [←sum_on_support g hg (fun j => if adj (f s) j then cap j else 0) (fun j hj => by
      rw [if_neg (fun h => hj (edges _ _ h).2)])]
    simp_rw [edgeEq]
    rfl
  have compressed (s : U) (t : V) : C (f s) (g t) = c s t := by
    dsimp only [C,c]
    rw [hden,edgeEq]
  have hc s t : 0 ≤ c s t := by
    dsimp [c]; split_ifs
    · exact div_nonneg (mul_nonneg (hw _) (hv _))
        (sum_nonneg (fun j _ => by split_ifs <;> simp [v,hv]))
    · rfl
  obtain ⟨μ,hμ,q,edge,balance⟩ := finite_matrix_test w v E c (fun t => hv _) hc
    (coefficient_rows w v E) test
  refine ⟨μ,hμ,?_⟩
  apply restore_support f g hf hg mass cap adj C edges vzero
    (fun s t hn => if_neg hn) μ q
  · intro s t h
    simpa only [compressed] using edge s t ((edgeEq s t).mp h)
  · intro t
    simpa only [compressed] using balance t

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem exceptional_ranks {n k : ℕ} (hk : k < n)
    (order : (k+1).factorial * Nat.stirlingSecond n (k+1) ≤ k.factorial * Nat.stirlingSecond n k)
    (window : 11*k+2 < 8*n) (hn : n ≤ 34) :
    (n=21 ∧ k=15) ∨ (n=32 ∧ k=23) := by
  let table : Array (Array ℕ) := #[
    #[1],
    #[0,1],
    #[0,1,1],
    #[0,1,3,1],
    #[0,1,7,6,1],
    #[0,1,15,25,10,1],
    #[0,1,31,90,65,15,1],
    #[0,1,63,301,350,140,21,1],
    #[0,1,127,966,1701,1050,266,28,1],
    #[0,1,255,3025,7770,6951,2646,462,36,1],
    #[0,1,511,9330,34105,42525,22827,5880,750,45,1],
    #[0,1,1023,28501,145750,246730,179487,63987,11880,1155,55,1],
    #[0,1,2047,86526,611501,1379400,1323652,627396,159027,22275,1705,66,1],
    #[0,1,4095,261625,2532530,7508501,9321312,5715424,1899612,359502,39325,2431,78,1],
    #[0,1,8191,788970,10391745,40075035,63436373,49329280,20912320,5135130,752752,66066,3367,91,1],
    #[0,1,16383,2375101,42355950,210766920,420693273,408741333,216627840,67128490,12662650,1479478,106470,4550,105,1],
    #[0,1,32767,7141686,171798901,1096190550,2734926558,3281882604,2141764053,820784250,193754990,28936908,2757118,165620,6020,120,1],
    #[0,1,65535,21457825,694337290,5652751651,17505749898,25708104786,20415995028,9528822303,2758334150,512060978,62022324,4910178,249900,7820,136,1],
    #[0,1,131071,64439010,2798806985,28958095545,110687251039,197462483400,189036065010,106175395755,37112163803,8391004908,1256328866,125854638,8408778,367200,9996,153,1],
    #[0,1,262143,193448101,11259666950,147589284710,693081601779,1492924634839,1709751003480,1144614626805,477297033785,129413217791,23466951300,2892439160,243577530,13916778,527136,12597,171,1],
    #[0,1,524287,580606446,45232115901,749206090500,4306078895384,11143554045652,15170932662679,12011282644725,5917584964655,1900842429486,411016633391,61068660380,6302524580,452329200,22350954,741285,15675,190,1],
    #[0,1,1048575,1742343625,181509070050,3791262568401,26585679462804,82310957214948,132511015347084,123272476465204,71187132291275,26826851689001,6833042030178,1204909218331,149304004500,13087462580,809944464,34952799,1023435,19285,210,1],
    #[0,1,2097151,5228079450,727778623825,19137821912055,163305339345225,602762379967440,1142399079991620,1241963303533920,835143799377954,366282500870286,108823356051137,22496861868481,3295165281331,345615943200,26046574004,1404142047,53374629,1389850,23485,231,1],
    #[0,1,4194303,15686335501,2916342574750,96416888184100,998969857983405,4382641999117305,9741955019900400,12320068811796900,9593401297313460,4864251308951100,1672162773483930,401282560341390,68629175807115,8479404429331,762361127264,49916988803,2364885369,79781779,1859550,28336,253,1],
    #[0,1,8388607,47063200806,11681056634501,485000783495250,6090236036084530,31677463851804540,82318282158320505,120622574326072500,108254081784931500,63100165695775560,24930204590758260,6888836057922000,1362091021641000,195820242247080,20677182465555,1610949936915,92484925445,3880739170,116972779,2454606,33902,276,1],
    #[0,1,16777215,141197991025,46771289738810,2436684974110751,37026417000002430,227832482998716310,690223721118368580,1167921451092973005,1203163392175387500,802355904438462660,362262620784874680,114485073343744260,25958110360896000,4299394655347200,526655161695960,48063331393110,3275678594925,166218969675,6220194750,168519505,3200450,40250,300,1],
    #[0,1,33554431,423610750290,187226356946265,12230196160292565,224595186974125331,1631853797991016600,5749622251945664950,11201516780955125625,13199555372846848005,10029078340998476760,5149507353856958820,1850568574253550060,477898618396288260,90449030191104000,12725877242482560,1343731795378830,107025546101760,6433839018750,290622864675,9759104355,238929405,4126200,47450,325,1],
    #[0,1,67108863,1270865805301,749329038535350,61338207158409090,1359801318005044551,11647571772911241531,47628831813556336200,106563273280541795575,143197070509423605675,123519417123830092365,71823166587281982600,29206898819153109600,8541149231801585700,1834634071262848260,294063066070824960,35569317763922670,3270191625210510,229268487458010,12246296312250,495564056130,15015551265,333832005,5265000,55575,351,1],
    #[0,1,134217727,3812664524766,2998587019946701,307440364830580800,8220146115188676396,82892803728383735268,392678226281361931131,1006698291338432496375,1538533978374777852325,1501910658871554621690,985397416171213883565,451512851236272407400,148782988064375309400,36060660300744309600,6539643128396047620,898741468057510350,94432767017711850,7626292886912700,474194413703010,22653141490980,825906183960,22693687380,460192005,6654375,64701,378,1],
    #[0,1,268435455,11438127792025,11998160744311570,1540200411172850701,49628317055962639176,588469772213874823272,3224318613979279184316,9452962848327254398506,16392038075086211019625,18059551225961878690915,13326679652926121224470,6855064482242755179765,2534474684137526739000,689692892575539953400,140694950355081071520,21818248085373723570,2598531274376323650,239332331869053150,17110181160972900,949910385013590,40823077538100,1347860993700,33738295500,626551380,8336601,74907,406,1],
    #[0,1,536870911,34314651811530,48004081105038305,7713000216608565075,299310102746948685757,4168916722553086402080,26383018684048108297800,88300984248924568770870,173373343599189364594756,215047101560666876619690,177979707061075333384555,102442517922081938561415,42337710060168129525765,12879868072770626040000,2940812098256837097720,511605167806434372210,68591811024147549270,7145845579888333500,581535955088511150,37058299246258290,1848018090851790,71823880393200,2157580085700,49402080000,843303006,10359090,86275,435,1],
    #[0,1,1073741823,102944492305501,192050639071964750,38613005164147863680,1803573616698300679617,29481727160618553500317,215233066194937952784480,821091876924369227235630,1822034420240818214718430,2538891460766525007411346,2350803586293570877234350,1509732440048140534682950,695170458764435751922125,235535731151727520125765,59932861644880019603520,11638099950966221425290,1746257766241090259070,204362877042025885770,18776564681658556500,1359760239259935240,77714697244997670,3499967339895390,123605802450000,3392632085700,71327958156,1122998436,12774790,98890,465,1],
    #[0,1,2147483647,308834550658326,768305500780164501,193257076459811283150,10860054705353951941382,208175663741028175181836,1751346256720122175776157,7605059958514260997905150,19041436079332551374419930,29749840488672593296243236,30748534496289375534223546,21977325306919397828112700,11242118862750241061592700,4228206426040348553808600,1194461517469807833782085,257780560811305783833450,43070739743305846088550,5629152430039582088700,579894170675197015770,47331529706117196540,3069483578649883980,158213946062591640,6466506598695390,208421604592500,5247158997756,101648915928,1480692556,15642600,112840,496,1],
    #[0,1,4294967295,926505799458625,3073530837671316330,967053687799836580251,65353585308583522931442,1468089700892551178214234,14218945717502005581391092,70196885883348471156922507,198019420751839774742104450,346289681454731077633095526,398732254444145099706925788,316453763486241547299688646,179366989385422772690410500,74665215253355469368721700,23339590705557273894321960,5576731051262006158950735,1033053876190811013427350,150024635914057905773850,17227035843543522404100,1573856294503658143110,114860168436414644100,6708404338089491700,313410104431281000,11677046713507890,344847738534156,7991679727812,143108307496,1934327956,19027800,128216,528,1],
    #[0,1,8589934591,2779521693343170,12295049856484723945,4838341969836854217585,393088565539300974168903,10341981491556441770431080,115219655440908595829342970,645990918667638245993693655,2050391093401746218577967007,4007205916753881628706155236,5131076734784472274116204982,4512631179765285214602878186,2827591614882160364965435646,1299345218185754813221236000,448098666542271851677873060,118144018577011378596484455,24171700822696604400643035,3883521958557911223130500,494565352784928353855850,50278018028120343409410,4100780000104780313310,269153468212472953200,14230246844440235700,605336272268978250,20643087915395946,560623091185080,11998712337700,199203818220,2505161956,23002496,145112,561,1]]
  let value (i j : ℕ) := (table.getD i #[]).getD j 0
  have first : ∀ j : Fin 35, value 0 j = Nat.stirlingSecond 0 j := by decide +kernel
  have zero : ∀ i : Fin 34, value (i.val+1) 0 = 0 := by decide +kernel
  have successor : ∀ i j : Fin 34, value (i.val+1) (j.val+1) =
    (j.val+1) * value i (j.val+1) + value i j := by decide +kernel
  have values : ∀ i ≤ 34, ∀ j ≤ 34, value i j = Nat.stirlingSecond i j := by
    intro i hi
    induction i with
    | zero => intro j hj; exact first ⟨j,by omega⟩
    | succ i ih =>
      intro j hj
      cases j with
      | zero => simpa using zero ⟨i,by omega⟩
      | succ j =>
        rw [successor ⟨i,by omega⟩ ⟨j,by omega⟩,Nat.stirlingSecond_succ_succ]
        rw [ih (by omega) j (by omega), ih (by omega) (j+1) (by omega)]
  have cases' : ∀ i j : Fin 35, j.val < i.val →
      (j.val+1).factorial * value i (j.val+1) ≤ j.val.factorial * value i j →
      11*j.val+2 < 8*i.val → (i.val=21 ∧ j.val=15) ∨ (i.val=32 ∧ j.val=23) := by decide +kernel
  apply cases' ⟨n,by omega⟩ ⟨k,by omega⟩ hk _ window
  simpa only [values n hn (k+1) (by omega),values n hn k (by omega)] using order

open OMA.R_mo_515645_R1 in
theorem all_weights (n r : ℕ) :
    let weight (s : Fin r → Fin (n+1)) : ℚ :=
      ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
        n.factorial / ∏ i, (s i).val.factorial else 0 : ℕ) : ℚ)
    (∑ s, weight s) = (r.factorial * Nat.stirlingSecond n r : ℕ) := by
  classical
  intro weight
  let Word := {f : Fin n → Fin r // Function.Surjective f}
  let shape (u : Word) (i : Fin r) : Fin (n+1) := ⟨(univ.filter (fun j => u.val j = i)).card,
    Nat.lt_succ_of_le (by simpa using card_le_univ (univ.filter (fun j => u.val j = i)))⟩
  have h (s : Fin r → Fin (n+1)) :
      weight s = ((univ.filter fun u => shape u = s).card : ℚ) :=
    congrArg (fun m : ℕ => (m : ℚ)) (bounded_shape_weight n r s).symm
  have fib := Finset.card_eq_sum_card_fiberwise (s:=(univ : Finset Word))
    (f:=shape) (t:=univ) (fun u _ => mem_univ (shape u))
  calc
    _ = ∑ s, ((univ.filter (fun u => shape u = s)).card : ℚ) := sum_congr rfl (fun s _ => h s)
    _ = (Fintype.card Word : ℚ) := by
      rw [←Nat.cast_sum]
      exact congrArg (fun m : ℕ => (m : ℚ)) (fib.symm.trans (Finset.card_univ : _ = Fintype.card Word))
    _ = _ := congrArg (fun m : ℕ => (m : ℚ)) (PartitionRank.cardinal_surjections n r)

open OMA.R_mo_515645_R1 in
theorem coarse_neighbor (n k : ℕ) (hk : k < n) :
    let A (r : ℕ) (s : Fin r → Fin (n+1)) : ℚ :=
      ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
        n.factorial / ∏ i, (s i).val.factorial else 0 : ℕ) : ℚ)
    let adj (s : Fin (k+1) → Fin (n+1)) (t : Fin k → Fin (n+1)) :=
      0 < A k t ∧ 0 < A (k+1) s ∧ ∃ π : Fin (k+1) → Fin k,
        Monotone π ∧ Function.Surjective π ∧
        ∀ i, (t i).val = ∑ j ∈ univ.filter (fun j => π j = i), (s j).val
    ∀ t, 0 < A k t → ∃ s, adj s t := by
  classical
  intro A adj t ht
  let Word (r : ℕ) := {f : Fin n → Fin r // Function.Surjective f}
  let shape (r : ℕ) (u : Word r) (i : Fin r) : Fin (n+1) := ⟨(univ.filter (fun j => u.val j = i)).card,
    Nat.lt_succ_of_le (by simpa using card_le_univ (univ.filter (fun j => u.val j = i)))⟩
  let counts (r : ℕ) (s : Fin r → Fin (n+1)) : ℚ := (univ.filter fun u => shape r u = s).card
  have hA : A = counts := by
    funext r s
    exact congrArg (fun m : ℕ => (m : ℚ)) (bounded_shape_weight n r s).symm
  have nc : 0 < counts k t := hA ▸ ht
  let value (X : (r : ℕ) → (Fin r → Fin (n+1)) → ℚ) :=
    ∑ s, @ite ℚ (0 < X k t ∧ 0 < X (k+1) s ∧ ∃ π : Fin (k+1) → Fin k,
      Monotone π ∧ Function.Surjective π ∧
      ∀ i, (t i).val = ∑ j ∈ univ.filter (fun j => π j = i), (s j).val)
      (Classical.propDecidable _) (X (k+1) s) 0
  have ref : 0 < value counts := (shape_neighbors n k hk).1 t nc
  have pos : 0 < ∑ s, @ite ℚ (adj s t) (Classical.propDecidable _) (A (k+1) s) 0 :=
    (congrArg (fun X => 0 < value X) hA).mpr ref
  by_contra! absent
  simp [absent] at pos

theorem conductance_det {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → V → ℚ) (hs : ∀ i j, P i j = P j i) (hp : ∀ i j, 0 ≤ P i j)
    (connected : ∀ F : V → Prop, (∃ i, F i) →
      (∀ i j, 0 < P i j → F i → F j) → ∀ j, F j) :
    Matrix.det (fun i j => (if i=j then ∑ u, P i u else 0) - P i j + 1) ≠ 0 := by
  classical
  let L i := ∑ j, P i j
  let B : Matrix V V ℚ := fun i j => (if i=j then L i else 0) - P i j + 1
  change B.det ≠ 0
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  let q := x-y
  have null : B *ᵥ q = 0 := by simp [q,Matrix.mulVec_sub,hxy]
  have eq (i : V) : L i * q i - ∑ j, P i j * q j + ∑ j, q j = 0 := by
    have hi := congrFun null i
    change (∑ j, ((if i=j then L i else 0) - P i j + 1) * q j) = 0 at hi
    simpa only [add_mul,sub_mul,one_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib,
      Finset.sum_ite_eq,mem_univ,if_true] using hi
  have hsum := sum_congr (s₁:=univ) rfl (fun i _ => eq i)
  have mass : (∑ i, ∑ j, P i j * q j) = ∑ j, L j * q j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [←sum_mul]
    congr 1
    exact sum_congr rfl (fun i _ => hs i j)
  simp only [sum_add_distrib,sum_sub_distrib,mass,sub_self,zero_add,sum_const_zero,
    sum_const,card_univ,nsmul_eq_mul] at hsum
  rcases isEmpty_or_nonempty V with empty | inhabited
  · exact Subsingleton.elim _ _
  have hzero : (∑ j, q j) = 0 := (mul_eq_zero.mp hsum).resolve_left
    (by exact_mod_cast Fintype.card_ne_zero)
  obtain ⟨top,_,htop⟩ := univ.exists_max_image q univ_nonempty
  have all : ∀ t, q t = q top := by
    apply connected (fun t => q t = q top) ⟨top,rfl⟩
    intro i j positive imax
    have so : (∑ t, P i t * (q i-q t)) = 0 := by
      simp only [mul_sub,sum_sub_distrib,←sum_mul]
      change L i * q i - ∑ t, P i t * q t = 0
      simpa only [hzero,add_zero] using eq i
    have every := (sum_eq_zero_iff_of_nonneg (fun t (_ : t ∈ univ) =>
      mul_nonneg (hp i t) (sub_nonneg.mpr (imax ▸ htop t (mem_univ t))))).mp so j (mem_univ j)
    have same := sub_eq_zero.mp ((mul_eq_zero.mp every).resolve_left positive.ne')
    exact same.symm.trans imax
  have qtop : q top = 0 := by
    have ht : (∑ j : V, q top) = 0 := (sum_congr (s₁:=univ) rfl (fun j _ => all j)).symm.trans hzero
    simp only [sum_const,card_univ,nsmul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  funext i
  exact sub_eq_zero.mp ((all i).trans qtop)

theorem shape_det {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (w : U → ℚ) (c : U → V → ℚ) (E : U → V → Prop)
    (hw : ∀ s, 0 < w s) (hc : ∀ s t, 0 ≤ c s t) (onEdge : ∀ s t, E s t → 0 < c s t)
    (rows : ∀ s t, (∑ i, c s i) * c s t / w s = c s t)
    (connected : ∀ F : V → Prop, (∃ i, F i) →
      (∀ s i j, E s i → E s j → F i → F j) → ∀ j, F j) :
    Matrix.det (fun i j => (if i=j then ∑ s, c s i else 0) -
      ∑ s, c s i * c s j / w s + 1) ≠ 0 := by
  classical
  let P (i j : V) := ∑ s, c s i * c s j / w s
  have marg (i : V) : (∑ j, P i j) = ∑ s, c s i := by
    dsimp [P]; rw [sum_comm]
    apply sum_congr rfl
    intro s _
    simp only [←sum_div,←mul_sum]
    rw [mul_comm,rows]
  have term s i j : 0 ≤ c s i * c s j / w s := div_nonneg (mul_nonneg (hc _ _) (hc _ _)) (hw s).le
  have pos s i j (ei : E s i) (ej : E s j) : 0 < P i j :=
    sum_pos' (fun s _ => term s i j)
      ⟨s,mem_univ _,div_pos (mul_pos (onEdge _ _ ei) (onEdge _ _ ej)) (hw _)⟩
  have det := conductance_det P (fun i j => sum_congr rfl (fun s _ => by rw [mul_comm (c s i)]))
    (fun i j => sum_nonneg (fun s _ => term s i j))
    (fun F start next => connected F start (fun s i j hi hj => next i j (pos s i j hi hj)))
  simpa only [marg,P] using det

/-- The current on any edge is at most the total absolute divergence. Cut at
the larger endpoint voltage. All edges that cross the cut point downhill. -/
theorem cut_current {V : Type*} [Fintype V] (P : V → V → ℚ) (e : V → ℚ)
    (symm : ∀ i j, P i j = P j i) (nonnegative : ∀ i j, 0 ≤ P i j) (i j : V) :
    P i j * (e i - e j) ≤ ∑ u, |∑ v, P u v * (e u - e v)| := by
  classical
  let G (u v : V) := P u v * (e u - e v)
  let r (u : V) := ∑ v, G u v
  let A := univ.filter fun u => e i ≤ e u
  have hr : 0 ≤ ∑ u, |r u| := sum_nonneg (fun _ _ => abs_nonneg _)
  by_cases low : e i ≤ e j
  · exact (mul_nonpos_of_nonneg_of_nonpos (nonnegative _ _) (sub_nonpos.mpr low)).trans hr
  have im : i ∈ A := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  have jm : j ∈ Aᶜ := mem_compl.mpr (fun h => low (mem_filter.mp h).2)
  have sign u (hu : u ∈ A) v (hv : v ∈ Aᶜ) : 0 ≤ G u v := by
    have lo : e v < e i := lt_of_not_ge (fun h => (mem_compl.mp hv) (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact mul_nonneg (nonnegative u v) (sub_nonneg.mpr (lo.le.trans (mem_filter.mp hu).2))
  have cancel : (∑ u ∈ A, ∑ v ∈ A, G u v) = 0 := by
    have eq : (∑ u ∈ A, ∑ v ∈ A, G u v) = -(∑ u ∈ A, ∑ v ∈ A, G u v) := by
      calc
        _ = ∑ u ∈ A, ∑ v ∈ A, G v u := sum_comm
        _ = _ := by
          rw [←sum_neg_distrib]
          apply sum_congr rfl
          intro u _
          rw [←sum_neg_distrib]
          exact sum_congr rfl (fun v _ => by dsimp [G]; rw [symm v u]; ring)
    linarith
  have cross : (∑ u ∈ A, ∑ v ∈ Aᶜ, G u v) = ∑ u ∈ A, r u := by
    calc
      _ = (∑ u ∈ A, ∑ v ∈ A, G u v) + ∑ u ∈ A, ∑ v ∈ Aᶜ, G u v := by rw [cancel,zero_add]
      _ = _ := by
        rw [←sum_add_distrib]
        exact sum_congr rfl (fun u _ => sum_add_sum_compl _ _)
  calc
    G i j ≤ ∑ v ∈ Aᶜ, G i v := single_le_sum (fun v hv => sign i im v hv) jm
    _ ≤ ∑ u ∈ A, ∑ v ∈ Aᶜ, G u v := single_le_sum
      (fun u hu => sum_nonneg (fun v hv => sign u hu v hv)) im
    _ = ∑ u ∈ A, r u := cross
    _ ≤ ∑ u ∈ A, |r u| := sum_le_sum (fun u _ => le_abs_self _)
    _ ≤ ∑ u, |r u| := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)

/-- A sparse rational certificate for an exact edge bound. The trial vector
can come from any source. Only its residual, its trial edge strains, and a
lower bound on pair conductance use arithmetic in the certificate. -/
theorem sparse_edge_bound {U V : Type*} [Fintype U] [Fintype V]
    (w : U → ℚ) (c : U → V → ℚ) (E : U → V → Prop)
    (target q trial : V → ℚ) (lower : ℚ) (positive : 0 < lower)
    (hw : ∀ s, 0 < w s) (hc : ∀ s i, 0 ≤ c s i) (rows : ∀ s, ∑ j, c s j = w s)
    (exactBalance : ∀ i, (∑ s, c s i *
      (1 + (∑ j, c s j * q j)/w s - q i)) = target i)
    (pairBound : ∀ s i j, E s i → 0 < c s j → i ≠ j →
      lower ≤ ∑ u, c u i * c u j / w u)
    (certificate : ∀ s i, E s i →
      trial i - (∑ j, c s j * trial j)/w s +
      (∑ t, |(∑ u, c u t * (1 + (∑ j, c u j * trial j)/w u - trial t)) - target t|)/lower ≤ 1) :
    ∀ s i, E s i → q i ≤ 1 + (∑ j, c s j * q j)/w s := by
  classical
  let P (i j : V) := ∑ s, c s i * c s j / w s
  let e (i : V) := q i-trial i
  let r (i : V) := (∑ u, c u i * (1 + (∑ j, c u j * trial j)/w u - trial i)) - target i
  let R := ∑ t, |r t|
  have posP (i j : V) : 0 ≤ P i j := sum_nonneg (fun s _ =>
    div_nonneg (mul_nonneg (hc _ _) (hc _ _)) (hw s).le)
  have symm (i j : V) : P i j=P j i :=
    sum_congr rfl (fun s _ => by rw [mul_comm (c s i)])
  have resid (i : V) : (∑ j, P i j * (e i-e j)) = r i := by
    dsimp only [P,r]
    rw [←exactBalance,←sum_sub_distrib]
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    calc
      _ = c s i/w s *
          (e i * (∑ j, c s j) - (∑ j, c s j*q j) + ∑ j, c s j*trial j) := by
        simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
        apply sum_congr rfl
        intro j _
        dsimp [e]
        ring
      _ = _ := by rw [rows]; dsimp [e]; field_simp [ne_of_gt (hw s)]; ring
  have gap s i j (edge : E s i) (entry : 0 < c s j) : e i - e j ≤ R/lower := by
    have total : 0 ≤ R/lower := div_nonneg (sum_nonneg (fun t _ => abs_nonneg _)) positive.le
    by_cases ord : e i ≤ e j
    · exact (sub_nonpos.mpr ord).trans total
    have ne : i ≠ j := fun h => ord (h ▸ le_rfl)
    have bound := cut_current P e symm posP i j
    simp_rw [resid] at bound
    apply (le_div_iff₀ positive).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pairBound s i j edge entry ne) (sub_nonneg.mpr (le_of_not_ge ord))).trans bound
  intro s i hi
  have avg : e i * w s - ∑ j, c s j * e j ≤ (R/lower) * w s := by
    rw [←rows s, mul_sum, mul_sum, ←sum_sub_distrib]
    apply sum_le_sum
    intro j _
    rcases (hc s j).eq_or_lt with hz | hp
    · simp [←hz]
    · have h := mul_le_mul_of_nonneg_right (gap s i j hi hp) hp.le
      linarith only [h,show (e i-e j)*c s j = e i*c s j-c s j*e j by ring]
  simp only [e,mul_sub,sum_sub_distrib] at avg
  have cert := certificate s i hi
  change trial i - _ / w s + R / lower ≤ 1 at cert
  have cm := (le_div_iff₀ (hw s)).mp (show trial i + R/lower - 1 ≤ (∑ j, c s j*trial j)/w s by linarith)
  have aligned : (q i-1)*w s ≤ ∑ j, c s j*q j := by nlinarith only [avg,cm]
  have bound := (le_div_iff₀ (hw s)).mpr aligned
  linarith only [bound]

theorem all_compositions_connected (P : List ℕ → Prop)
    (shift : ∀ pre post a b, 0 < a → 0 < b →
      (P (pre ++ (a+1)::b::post) ↔ P (pre ++ a::(b+1)::post)))
    {x y : List ℕ} (hx : ∀ z ∈ x, 0 < z) (hy : ∀ z ∈ y, 0 < z)
    (len : x.length = y.length) (total : x.sum = y.sum) : P x ↔ P y := by
  have move (pre post : List ℕ) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      P (pre ++ a::b::post) ↔ P (pre ++ 1::(a+b-1)::post) := by
    induction a generalizing b with
    | zero => omega
    | succ a ih =>
      by_cases z : a=0
      · subst a; simp [Nat.add_comm]
      · have ss := shift pre post a b (by omega) hb
        have rest := ih (b+1) (by omega) (by omega)
        simpa only [show a+(b+1)-1=a+1+b-1 by omega] using ss.trans rest
  have same : ∀ l (pre x y : List ℕ), x.length=l → y.length=l → x.sum=y.sum →
      (∀ z ∈ x, 0<z) → (∀ z ∈ y,0<z) → (P (pre++x) ↔ P (pre++y)) := by
    intro l
    induction l with
    | zero =>
      intro pre x y xl yl _ _ _
      simp_all
    | succ l ih =>
      intro pre x y xl yl sum px py
      cases x with
      | nil => simp at xl
      | cons a xs =>
        cases y with
        | nil => simp at yl
        | cons b ys =>
          cases xs with
          | nil =>
            have yl' : ys = [] := by apply List.length_eq_zero_iff.mp; simp_all
            subst ys
            simpa using congrArg (fun z => P (pre ++ [z])) (by simpa using sum : a=b) |>.to_iff
          | cons c xt =>
            cases ys with
            | nil => simp_all
            | cons d yt =>
              have pa : 0<a := px _ (by simp)
              have pb : 0<b := py _ (by simp)
              have pc : 0<c := px _ (by simp)
              have pd : 0<d := py _ (by simp)
              have mid := ih (pre++[1]) ((a+c-1)::xt) ((b+d-1)::yt)
                (by simpa using xl) (by simpa using yl)
                (by simp only [List.sum_cons] at sum ⊢; omega)
                (by intro z hz; rcases List.mem_cons.mp hz with rfl | hz
                    · omega
                    · exact px z (by simp [hz]))
                (by intro z hz; rcases List.mem_cons.mp hz with rfl | hz
                    · omega
                    · exact py z (by simp [hz]))
              simp only [List.append_assoc,List.singleton_append] at mid
              exact (move pre xt a c pa pc).trans (mid.trans (move pre yt b d pb pd).symm)
  simpa using same x.length [] x y rfl len.symm total hx hy

theorem merge_list_rows {n k : ℕ} (fine : {x : Composition n // x.length = k+1})
    (coarse : {x : Composition n // x.length = k})
    (pre post : List ℕ) (a b : ℕ)
    (hf : fine.val.blocks = pre ++ a::b::post) (hc : coarse.val.blocks = pre ++ (a+b)::post) :
    ∃ m : Fin k, ∀ i : Fin k,
      coarse.val.blocksFun (Fin.cast coarse.property.symm i) =
      ∑ j ∈ univ.filter (fun j : Fin (k+1) =>
        (if j.val ≤ m.val then j.val else j.val-1) = i.val),
        fine.val.blocksFun (Fin.cast fine.property.symm j) := by
  classical
  have len := coarse.property
  change coarse.val.blocks.length=k at len
  rw [hc,List.length_append,List.length_cons] at len
  let m : Fin k := ⟨pre.length,by omega⟩
  have ev {r} (c : {x : Composition n // x.length=r}) (i : Fin r) :
      c.val.blocksFun (Fin.cast c.property.symm i) = (c.val.blocks[i.val]?).getD 0 := by
    rw [List.getElem?_eq_getElem (by change i.val<c.val.length; rw [c.property]; exact i.isLt)]
    rfl
  refine ⟨m,?_⟩
  intro i
  rw [ev, hc]
  simp_rw [ev fine,hf]
  rcases lt_trichotomy i.val pre.length with low | mid | high
  · have cut : (univ.filter (fun j : Fin (k+1) =>
        (if j.val ≤ m.val then j.val else j.val-1) = i.val)) = {i.castSucc} := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff,Fin.val_castSucc]
      dsimp [m]
      split <;> omega
    rw [cut,sum_singleton]
    simp [List.getElem?_append,low]
  · have cut : (univ.filter (fun j : Fin (k+1) =>
        (if j.val ≤ m.val then j.val else j.val-1) = i.val)) = {i.castSucc,i.succ} := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Fin.ext_iff,
        Fin.val_castSucc,Fin.val_succ]
      dsimp [m]
      split <;> omega
    have ne : i.castSucc ≠ i.succ := by intro e; have := congrArg Fin.val e; simp at this
    rw [cut,sum_pair ne]
    simp [mid]
  · have cut : (univ.filter (fun j : Fin (k+1) =>
        (if j.val ≤ m.val then j.val else j.val-1) = i.val)) = {i.succ} := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff,Fin.val_succ]
      dsimp [m]
      split <;> omega
    rw [cut,sum_singleton]
    obtain ⟨d,hd⟩ : ∃ d, i.val=pre.length+d+1 := ⟨i.val-pre.length-1,by omega⟩
    simp [Fin.val_succ,hd,List.getElem?_append, show ¬ pre.length+d+1 < pre.length by omega,
      show ¬ pre.length+d+1+1 < pre.length by omega,
      show pre.length+d+1-pre.length=d+1 by omega,
      show pre.length+d+1+1-pre.length=d+1+1 by omega]

theorem incidence_connected (n k : ℕ)
    (E : {x : Composition n // x.length=k+1} → {x : Composition n // x.length=k} → Prop)
    (merges : ∀ s t pre post a b, s.val.blocks = pre ++ a::b::post →
      t.val.blocks = pre ++ (a+b)::post → E s t) :
    ∀ F : {x : Composition n // x.length=k} → Prop, (∃ i, F i) →
      (∀ s i j, E s i → E s j → F i → F j) → ∀ j, F j := by
  intro F ⟨start,mem⟩ next goal
  let P (l : List ℕ) := ∀ x : {x : Composition n // x.length=k}, x.val.blocks=l → F x
  have shift pre post a b (ha : 0<a) (hb : 0<b) :
      P (pre++(a+1)::b::post) ↔ P (pre++a::(b+1)::post) := by
    let left := pre++(a+1)::b::post
    let right := pre++a::(b+1)::post
    let middle := pre++a::1::b::post
    by_cases used : ∃ c : {x : Composition n // x.length=k},
        c.val.blocks=left ∨ c.val.blocks=right
    · obtain ⟨x,hx⟩ := used
      have sz := x.property
      change x.val.blocks.length=k at sz
      have nn := x.val.blocks_sum
      have pp : ∀ z ∈ x.val.blocks, 0<z := fun _ hz => x.val.blocks_pos hz
      have params : pre.length+post.length+2=k ∧ pre.sum+post.sum+a+b+1=n ∧
          (∀ z∈pre,0<z) ∧ (∀ z∈post,0<z) := by
        rcases hx with hx | hx <;>
          rw [hx] at sz nn pp <;>
          simp only [left,right,List.length_append,List.length_cons,List.sum_append,List.sum_cons] at sz nn <;>
          refine ⟨by omega, by omega, ?_, ?_⟩ <;>
          intro z hz <;> exact pp z (by simp [left,right,hz])
      obtain ⟨hlen,hsum,hpre,hpost⟩ := params
      let aComp : {x : Composition n // x.length=k} :=
        ⟨{ blocks:=left
           blocks_pos:=by
             intro z hz
             rcases List.mem_append.mp hz with h | h
             · exact hpre _ h
             · rcases List.mem_cons.mp h with rfl | h
               · omega
               · rcases List.mem_cons.mp h with rfl | h
                 · exact hb
                 · exact hpost _ h
           blocks_sum:=by simp only [left,List.sum_append,List.sum_cons]; omega },
          by change left.length=k; simp only [left,List.length_append,List.length_cons]; omega⟩
      let bComp : {x : Composition n // x.length=k} :=
        ⟨{ blocks:=right
           blocks_pos:=by
             intro z hz
             rcases List.mem_append.mp hz with h | h
             · exact hpre _ h
             · rcases List.mem_cons.mp h with rfl | h
               · exact ha
               · rcases List.mem_cons.mp h with rfl | h
                 · omega
                 · exact hpost _ h
           blocks_sum:=by simp only [right,List.sum_append,List.sum_cons]; omega },
          by change right.length=k; simp only [right,List.length_append,List.length_cons]; omega⟩
      let common : {x : Composition n // x.length=k+1} :=
        ⟨{ blocks:=middle
           blocks_pos:=by
             intro z hz
             rcases List.mem_append.mp hz with h | h
             · exact hpre _ h
             · rcases List.mem_cons.mp h with rfl | h
               · exact ha
               · rcases List.mem_cons.mp h with rfl | h
                 · decide
                 · rcases List.mem_cons.mp h with rfl | h
                   · exact hb
                   · exact hpost _ h
           blocks_sum:=by simp only [middle,List.sum_append,List.sum_cons]; omega },
          by change middle.length=k+1; simp only [middle,List.length_append,List.length_cons]; omega⟩
      have ea := merges common aComp pre (b::post) a 1 rfl rfl
      have eb := merges common bComp (pre++[a]) post 1 b
        (by change middle=_; simp [middle]) (by change right=_; simp [right,Nat.add_comm])
      constructor
      · intro h y hy
        have eq : y=bComp := Subtype.ext (Composition.ext hy)
        exact eq ▸ next common aComp bComp ea eb (h aComp rfl)
      · intro h y hy
        have eq : y=aComp := Subtype.ext (Composition.ext hy)
        exact eq ▸ next common bComp aComp eb ea (h bComp rfl)
    · constructor
      · intro _ x hx
        exact (used ⟨x,Or.inr hx⟩).elim
      · intro _ x hx
        exact (used ⟨x,Or.inl hx⟩).elim
  have step := all_compositions_connected P shift (fun z hz => start.val.blocks_pos hz)
    (fun z hz => goal.val.blocks_pos hz) (start.property.trans goal.property.symm)
    (start.val.blocks_sum.trans goal.val.blocks_sum.symm)
  apply (step.mp (fun x hx => ?_)) goal rfl
  have eq : x=start := Subtype.ext (Composition.ext hx)
  exact eq ▸ mem

theorem positive_composition {n r : ℕ} (x : {x : Composition n // x.length=r}) :
    let s (i : Fin r) := x.val.blocksFun (Fin.cast x.property.symm i)
    0 < ((if (∀ i, 0 < s i) ∧ ∑ i, s i = n then
        n.factorial / ∏ i, (s i).factorial else 0 : ℕ) : ℚ) := by
  rcases x with ⟨x,rfl⟩
  intro s
  have positive : ∀ i, 0<s i := fun i => x.one_le_blocksFun i
  have total : ∑ i, s i = n := x.sum_blocksFun
  rw [if_pos ⟨positive,total⟩]
  have p := Nat.multinomial_pos univ s
  change 0 < (∑ i, s i).factorial / ∏ i, (s i).factorial at p
  rw [total] at p
  exact_mod_cast p

open OMA.R_mo_515645_R1_H2_R1 in
theorem merge_test {n k : ℕ} (t : Fin k → Fin (n+1)) (s : Fin (k+1) → Fin (n+1)) :
    (∃ g : Fin (k+1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (t i).val = ∑ j ∈ univ.filter (fun j => g j = i), (s j).val) ↔
    ∃ a : Fin k, ∀ i,
      (t i).val = ∑ j ∈ univ.filter (fun j : Fin (k+1) =>
        (if j.val ≤ a.val then j.val else j.val-1) = i.val), (s j).val := by
  let merge (a : Fin k) (j : Fin (k+1)) : Fin k :=
    ⟨if j.val ≤ a.val then j.val else j.val-1,by split <;> omega⟩
  have prop (a : Fin k) (j : Fin (k+1)) (i : Fin k) : merge a j = i ↔
      (if j.val ≤ a.val then j.val else j.val-1) = i.val := Fin.ext_iff
  constructor
  · rintro ⟨g,gm,gs,e⟩
    obtain ⟨a,ha,hrest⟩ := adjacent_rank_surjection_fibers g gs
    have ge : g = merge a := monotone_succ_rank_merge_unique gm
      (standard_merge_monotone a) a ha (standard_merge_double_card a)
      hrest (fun b hb => standard_merge_single_fiber a b hb)
    refine ⟨a,?_⟩
    subst g
    simpa only [prop] using e
  · rintro ⟨a,e⟩
    exact ⟨merge a, standard_merge_monotone a, standard_merge_surjective a,
      by simpa only [prop] using e⟩

set_option maxHeartbeats 5000000 in
theorem fixed_case (n k : ℕ) (hk : k < n)
    (order : (k+1).factorial * Nat.stirlingSecond n (k+1) ≤ k.factorial * Nat.stirlingSecond n k)
    (h : let U := {x : Composition n // x.length = k+1}
      let V := {x : Composition n // x.length = k}
      let f (x : U) (i : Fin (k+1)) : Fin (n+1) :=
        ⟨x.val.blocksFun (Fin.cast x.property.symm i),Nat.lt_succ_of_le (x.val.blocksFun_le _)⟩
      let g (x : V) (i : Fin k) : Fin (n+1) :=
        ⟨x.val.blocksFun (Fin.cast x.property.symm i),Nat.lt_succ_of_le (x.val.blocksFun_le _)⟩
      let A (r : ℕ) (s : Fin r → Fin (n+1)) : ℚ :=
        ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
          n.factorial / ∏ i, (s i).val.factorial else 0 : ℕ) : ℚ)
      let w := fun s => A (k+1) (f s)
      let v := fun t => A k (g t)
      let E (s : U) (t : V) := 0 < v t ∧ 0 < w s ∧ ∃ a : Fin k, ∀ i,
        (g t i).val = ∑ j ∈ univ.filter (fun j : Fin (k+1) =>
          (if j.val ≤ a.val then j.val else j.val-1) = i.val), (f s j).val
      let c (s : U) (t : V) := @ite ℚ (E s t) (Classical.propDecidable _)
        (w s * v t / (∑ j, @ite ℚ (E s j) (Classical.propDecidable _) (v j) 0)) 0
      let L := fun t => ∑ s, c s t
      let W := ∑ t, L t
      let F (x : ℚ) := ∑ t, min (v t) (x * L t)
      let stops := insert 1 ((univ.image (fun t => v t / L t)).filter (fun x => F x ≤ W))
      let a := stops.max' (insert_nonempty _ _)
      let D := ∑ t, if a * L t < v t then L t else 0
      let μ := a + (W-F a) / D
      let B : Matrix V V ℚ := fun i j => (if i = j then L i else 0)
        - ∑ s, c s i * c s j / w s + 1
      let d := fun i => L i - min (v i) (μ * L i)
      let q := B⁻¹ *ᵥ d
      ∀ s t, E s t → q t ≤ 1 + (∑ j, c s j * q j) / w s) :
    let a (s: Fin k → Fin (n + 1)) : ℚ :=
        ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
          n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
      let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
        ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
          n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
      let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
        0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
          ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
      let w := b
      let v := a
      let E := fun t s => joins s t
      let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
        (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
      let L t := ∑ s, c s t
      let m (q : (Fin k → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
      ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
        ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t) := by
  classical
  let U := {x : Composition n // x.length = k+1}
  let V := {x : Composition n // x.length = k}
  let f (x : U) (i : Fin (k+1)) : Fin (n+1) :=
    ⟨x.val.blocksFun (Fin.cast x.property.symm i),Nat.lt_succ_of_le (x.val.blocksFun_le _)⟩
  let g (x : V) (i : Fin k) : Fin (n+1) :=
    ⟨x.val.blocksFun (Fin.cast x.property.symm i),Nat.lt_succ_of_le (x.val.blocksFun_le _)⟩
  let A (r : ℕ) (s : Fin r → Fin (n+1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / ∏ i, (s i).val.factorial else 0 : ℕ) : ℚ)
  let w := fun s => A (k+1) (f s)
  let v := fun t => A k (g t)
  let E (s : U) (t : V) := 0 < v t ∧ 0 < w s ∧ ∃ a : Fin k, ∀ i,
    (g t i).val = ∑ j ∈ univ.filter (fun j : Fin (k+1) =>
      (if j.val ≤ a.val then j.val else j.val-1) = i.val), (f s j).val
  let c (s : U) (t : V) := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ j, @ite ℚ (E s j) (Classical.propDecidable _) (v j) 0)) 0
  let adj (s : Fin (k+1) → Fin (n+1)) (t : Fin k → Fin (n+1)) :=
    0 < A k t ∧ 0 < A (k+1) s ∧ ∃ π : Fin (k+1) → Fin k,
      Monotone π ∧ Function.Surjective π ∧
      ∀ i, (t i).val = ∑ j ∈ univ.filter (fun j => π j = i), (s j).val
  have weights (r : ℕ) (s : Fin r → Fin (n+1)) : 0 ≤ A r s := Nat.cast_nonneg _
  have supported (r : ℕ) (s : Fin r → Fin (n+1)) (positive : 0 < A r s) :
      ∃ x : {x : Composition n // x.length = r},
        (fun i : Fin r => (⟨x.val.blocksFun (Fin.cast x.property.symm i),
          Nat.lt_succ_of_le (x.val.blocksFun_le _)⟩ : Fin (n+1))) = s := by
    by_cases valid : (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n
    · exact compose_covers s valid.1 valid.2
    · simp only [A,if_neg valid,Nat.cast_zero,lt_self_iff_false] at positive
  have endpoints s t (h : adj s t) : s ∈ Set.range f ∧ t ∈ Set.range g :=
    ⟨supported _ _ h.2.1,supported _ _ h.1⟩
  have absent t (h : t ∉ Set.range g) : A k t = 0 :=
    le_antisymm (le_of_not_gt (fun hp => h (supported _ _ hp))) (weights _ _)
  have edge s t : adj (f s) (g t) ↔ E s t := by
    exact and_congr_right' (and_congr_right' (merge_test _ _))
  have fineTotal : (∑ s, w s) = ((k+1).factorial * Nat.stirlingSecond n (k+1) : ℕ) :=
    (sum_on_support f (compose_injective n (k+1)) (A (k+1)) (fun t ht =>
      le_antisymm (le_of_not_gt (fun hp => ht (supported _ _ hp))) (weights _ _))).trans (all_weights n (k+1))
  have coarseTotal : (∑ t, v t) = (k.factorial * Nat.stirlingSecond n k : ℕ) :=
    (sum_on_support g (compose_injective n k) (A k) absent).trans (all_weights n k)
  have compare : (∑ s, w s) ≤ ∑ t, v t := by
    rw [fineTotal,coarseTotal]
    exact_mod_cast order
  have incident (t : V) (p : 0 < v t) : ∃ s, E s t ∧ 0 < w s := by
    obtain ⟨s,hs⟩ := coarse_neighbor n k hk (g t) p
    change adj s (g t) at hs
    obtain ⟨u,rfl⟩ := supported _ _ hs.2.1
    exact ⟨u,(edge u t).mp hs,hs.2.1⟩
  have capacity := capacity_from_incidence w v E (fun s => weights _ _) (fun t => weights _ _)
    compare incident
  have wp (s : U) : 0 < w s := positive_composition s
  have vp (t : V) : 0 < v t := positive_composition t
  have cnonnegative s t : 0 ≤ c s t := by
    dsimp only [c]
    split_ifs
    · exact div_nonneg (mul_nonneg (wp _).le (vp _).le)
        (sum_nonneg (fun j _ => by split_ifs <;> simp [(vp j).le]))
    · rfl
  have cpositive s t (e : E s t) : 0 < c s t := by
    dsimp only [c]
    rw [if_pos e]
    apply div_pos (mul_pos (wp _) (vp _))
    apply sum_pos' (fun j _ => by split_ifs <;> simp [(vp j).le])
    exact ⟨t,mem_univ _,by rw [if_pos e]; exact vp t⟩
  have connected := incidence_connected n k E (fun s t pre post a b hf hc =>
    ⟨vp t,wp s,merge_list_rows s t pre post a b hf hc⟩)
  have det := shape_det w c E wp cnonnegative cpositive (coefficient_rows w v E) connected
  have transfer := compressed_test f g (compose_injective n (k+1)) (compose_injective n k)
    (A (k+1)) (A k) adj (weights _) (weights _) endpoints absent E edge
  have complete := transfer (by
    refine ⟨?_,?_,?_⟩
    · exact capacity
    · exact det
    · exact h)
  exact complete

/-- The finite matrix test at total size 21 and coarse length 15. -/
def H1 : Prop :=
  let n : ℕ := 21
  let k : ℕ := 15
  let U := {x : Composition n // x.length = k+1}
  let V := {x : Composition n // x.length = k}
  let f (x : U) (i : Fin (k+1)) : Fin (n+1) :=
    ⟨x.val.blocksFun (Fin.cast x.property.symm i),Nat.lt_succ_of_le (x.val.blocksFun_le _)⟩
  let g (x : V) (i : Fin k) : Fin (n+1) :=
    ⟨x.val.blocksFun (Fin.cast x.property.symm i),Nat.lt_succ_of_le (x.val.blocksFun_le _)⟩
  let A (r : ℕ) (s : Fin r → Fin (n+1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / ∏ i, (s i).val.factorial else 0 : ℕ) : ℚ)
  let w := fun s => A (k+1) (f s)
  let v := fun t => A k (g t)
  let E (s : U) (t : V) := 0 < v t ∧ 0 < w s ∧ ∃ a : Fin k, ∀ i,
    (g t i).val = ∑ j ∈ univ.filter (fun j : Fin (k+1) =>
      (if j.val ≤ a.val then j.val else j.val-1) = i.val), (f s j).val
  let c (s : U) (t : V) := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ j, @ite ℚ (E s j) (Classical.propDecidable _) (v j) 0)) 0
  let L := fun t => ∑ s, c s t
  let W := ∑ t, L t
  let F (x : ℚ) := ∑ t, min (v t) (x * L t)
  let stops := insert 1 ((univ.image (fun t => v t / L t)).filter (fun x => F x ≤ W))
  let a := stops.max' (insert_nonempty _ _)
  let D := ∑ t, if a * L t < v t then L t else 0
  let μ := a + (W-F a) / D
  let B : Matrix V V ℚ := fun i j => (if i = j then L i else 0)
    - ∑ s, c s i * c s j / w s + 1
  let d := fun i => L i - min (v i) (μ * L i)
  let q := B⁻¹ *ᵥ d
  ∀ s t, E s t → q t ≤ 1 + (∑ j, c s j * q j) / w s

/-- The finite matrix test at total size 32 and coarse length 23. -/
def H2 : Prop :=
  let n : ℕ := 32
  let k : ℕ := 23
  let U := {x : Composition n // x.length = k+1}
  let V := {x : Composition n // x.length = k}
  let f (x : U) (i : Fin (k+1)) : Fin (n+1) :=
    ⟨x.val.blocksFun (Fin.cast x.property.symm i),Nat.lt_succ_of_le (x.val.blocksFun_le _)⟩
  let g (x : V) (i : Fin k) : Fin (n+1) :=
    ⟨x.val.blocksFun (Fin.cast x.property.symm i),Nat.lt_succ_of_le (x.val.blocksFun_le _)⟩
  let A (r : ℕ) (s : Fin r → Fin (n+1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / ∏ i, (s i).val.factorial else 0 : ℕ) : ℚ)
  let w := fun s => A (k+1) (f s)
  let v := fun t => A k (g t)
  let E (s : U) (t : V) := 0 < v t ∧ 0 < w s ∧ ∃ a : Fin k, ∀ i,
    (g t i).val = ∑ j ∈ univ.filter (fun j : Fin (k+1) =>
      (if j.val ≤ a.val then j.val else j.val-1) = i.val), (f s j).val
  let c (s : U) (t : V) := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ j, @ite ℚ (E s j) (Classical.propDecidable _) (v j) 0)) 0
  let L := fun t => ∑ s, c s t
  let W := ∑ t, L t
  let F (x : ℚ) := ∑ t, min (v t) (x * L t)
  let stops := insert 1 ((univ.image (fun t => v t / L t)).filter (fun x => F x ≤ W))
  let a := stops.max' (insert_nonempty _ _)
  let D := ∑ t, if a * L t < v t then L t else 0
  let μ := a + (W-F a) / D
  let B : Matrix V V ℚ := fun i j => (if i = j then L i else 0)
    - ∑ s, c s i * c s j / w s + 1
  let d := fun i => L i - min (v i) (μ * L i)
  let q := B⁻¹ *ᵥ d
  ∀ s t, E s t → q t ≤ 1 + (∑ j, c s j * q j) / w s

theorem main : H1 → H2 → OMA.R_mo_515645_R1_H2_R1.H1 := by
  intro h₁ h₂ n k hk order window hn
  rcases exceptional_ranks hk order window hn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact fixed_case 21 15 hk order h₁
  · exact fixed_case 32 23 hk order h₂

end OMA.R_mo_515645_R1_H2_R1_H1_R2
