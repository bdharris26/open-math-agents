import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R1
import Mathlib

/-! An odd-order graph embeds into a connected graph of even order by adding one leaf.
Contracting this edge in a simple path preserves every original edge, with its exact
cover multiplicity. The two remaining tasks concern only even order. The 3-degenerate
case is covered by Zhang, Liu and Hong, Discrete Math. 347 (2024), 114057,
https://doi.org/10.1016/j.disc.2024.114057 . Credit: @bdharris26. -/

namespace GallaiPendant
open SimpleGraph

variable {V : Type} (G : SimpleGraph V) (root : V)

/-- Add one new vertex joined only to the chosen root. -/
private abbrev pendant : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some v => root = v
    | some u, none => u = root
    | some u, some v => G.Adj u v
  symm := ⟨by
    rintro (_ | a) (_ | b) h
    · exact h
    · exact h.symm
    · exact h.symm
    · exact G.adj_symm h⟩
  loopless := ⟨by rintro (_ | a); exact id; exact G.loopless.irrefl a⟩

private abbrev project : Option V → V
  | none => root
  | some v => v

private def downEdge {a b : Option V} (h : (pendant G root).Adj a b) :
    G.Walk (project root a) (project root b) :=
  match a, b, h with
  | some _, some _, h => .cons h .nil
  | none, some _, h => h ▸ .nil
  | some _, none, h => h ▸ .nil
  | none, none, h => False.elim h

/-- Forget the pendant edge while retaining the order of all old edges. -/
private def projectWalk {a b : Option V} (p : (pendant G root).Walk a b) :
    G.Walk (project root a) (project root b) :=
  match p with
  | .nil => .nil
  | .cons h q => (downEdge G root h).append (projectWalk q)

private theorem project_from_leaf {c : Option V} (p : (pendant G root).Walk (some root) c)
    (h : (pendant G root).Adj none (some root)) :
    projectWalk G root (.cons h p) = projectWalk G root p := rfl

private theorem project_to_leaf {c : Option V} (p : (pendant G root).Walk none c)
    (h : (pendant G root).Adj (some root) none) :
    projectWalk G root (.cons h p) = projectWalk G root p := rfl

private theorem project_old_edge {a b : V} {c : Option V}
    (p : (pendant G root).Walk (some b) c) (h : (pendant G root).Adj (some a) (some b)) :
    projectWalk G root (.cons h p) = .cons (show G.Adj a b from h) (projectWalk G root p) := rfl

private theorem project_support {a b : Option V} (p : (pendant G root).Walk a b) (z : V)
    (hz : z ∈ (projectWalk G root p).support) :
    some z ∈ p.support ∨ (a = none ∧ z = root) := by
  induction p with
  | @nil a =>
    cases a with
    | none => right; exact ⟨rfl, by simpa [projectWalk, project] using hz⟩
    | some a => left; simpa [projectWalk, project] using hz
  | @cons a b c h p ih =>
    cases a with
    | none =>
      cases b with
      | none => exact False.elim h
      | some b =>
        change root = b at h
        subst b
        rw [project_from_leaf] at hz
        left
        exact List.mem_cons_of_mem _ ((ih hz).resolve_right (by simp))
    | some a =>
      cases b with
      | none =>
        change a = root at h
        subst a
        rw [project_to_leaf] at hz
        left
        rcases ih hz with ht | ⟨_,rfl⟩
        · exact List.mem_cons_of_mem _ ht
        · exact List.mem_cons_self
      | some b =>
        rcases (show z=a ∨ z ∈ (projectWalk G root p).support by
          simpa only [project_old_edge,Walk.support_cons,List.mem_cons] using hz) with rfl | ht
        · left; exact List.mem_cons_self
        · have hm := ih ht
          left; exact List.mem_cons_of_mem _ (hm.resolve_right (by simp))

theorem project_isPath {a b : Option V} (p : (pendant G root).Walk a b) (hp : p.IsPath) :
    (projectWalk G root p).IsPath := by
  induction p with
  | nil => simp [projectWalk]
  | @cons a b c h p ih =>
    have ht := (Walk.cons_isPath_iff h p).mp hp
    cases a with
    | none =>
      cases b with
      | none => exact False.elim h
      | some b =>
        change root=b at h
        subst b
        rw [project_from_leaf]; exact ih ht.1
    | some a =>
      cases b with
      | none =>
        change a=root at h
        subst a
        rw [project_to_leaf]; exact ih ht.1
      | some b =>
        rw [project_old_edge, Walk.cons_isPath_iff]
        refine ⟨ih ht.1, fun ha => ht.2 ?_⟩
        simpa using project_support G root p a ha

theorem edge_project {a b : Option V} (p : (pendant G root).Walk a b) (x y : V) :
    s(x,y) ∈ (projectWalk G root p).edges ↔ s(some x,some y) ∈ p.edges := by
  induction p with
  | nil => simp [projectWalk]
  | @cons a b c h p ih =>
    cases a with
    | none =>
      cases b with
      | none => exact False.elim h
      | some b =>
        change root=b at h
        subst b
        simpa [project_from_leaf,Walk.edges_cons,Sym2.eq_iff] using ih
    | some a =>
      cases b with
      | none =>
        change a=root at h
        subst a
        simpa [project_to_leaf,Walk.edges_cons,Sym2.eq_iff] using ih
      | some b =>
        simp only [project_old_edge,Walk.edges_cons,List.mem_cons,Sym2.eq_iff,Option.some.injEq,ih]

theorem pendant_connected (hc : G.Connected) : (pendant G root).Connected := by
  let inclusion : G →g pendant G root := ⟨some, fun h => h⟩
  apply ((pendant G root).connected_iff_exists_forall_reachable).2
  refine ⟨some root, ?_⟩
  rintro (_ | w)
  · exact SimpleGraph.Adj.reachable (G := pendant G root) (u := some root) (v := none) rfl
  · exact (hc root w).map inclusion

/-- Every nonempty induced subgraph contains a vertex of degree at most k. -/
private def Degenerate (k : ℕ) : Prop :=
  ∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ k

theorem degenerate_original {k : ℕ} (h : Degenerate (pendant G root) k) :
    Degenerate G k := by
  intro S hS
  obtain ⟨w, ⟨v, hv, rfl⟩, hw⟩ := h (some '' S) (hS.image some)
  have hi : (some '' S) ∩ (pendant G root).neighborSet (some v) =
      some '' (S ∩ G.neighborSet v) := by
    ext w
    cases w with
    | none => simp
    | some w => simp [mem_neighborSet]
  rw [hi,Set.ncard_image_of_injective _ (Option.some_injective V)] at hw
  exact ⟨v,hv,hw⟩

open OMA.S_opg_decomposing_a_connected_graph_into_paths

theorem restrict_decomposition {m : ℕ} (d : HasPathDecomposition (pendant G root) m) :
    HasPathDecomposition G m := by
  obtain ⟨P, simple, cover⟩ := d
  let Q (i : Fin m) : Σ u v, G.Walk u v :=
    ⟨project root (P i).1, project root (P i).2.1, projectWalk G root (P i).2.2⟩
  refine ⟨Q, fun i => project_isPath G root _ (simple i), ?_⟩
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have lifted : s(some x, some y) ∈ (pendant G root).edgeSet := he
    simpa only [Q,edge_project] using cover _ lifted

end GallaiPendant

namespace OMA.R_opg_decomposing_a_connected_graph_into_paths_R1_H2_R1
open SimpleGraph GallaiPendant OMA.S_opg_decomposing_a_connected_graph_into_paths

/-- Even order, with a 3-core and without a 4-core. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected → Fintype.card V % 2 = 0 →
    ¬ (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 2) →
    (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 3) →
    ∃ m : ℕ, 2*m ≤ Fintype.card V ∧ HasPathDecomposition G m

/-- Even order, with an induced subgraph of minimum degree at least four. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected → Fintype.card V % 2 = 0 →
    ¬ (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 3) →
    ∃ m : ℕ, 2*m ≤ Fintype.card V ∧ HasPathDecomposition G m

theorem main : H1 → H2 → OMA.R_opg_decomposing_a_connected_graph_into_paths_R1.H2 := by
  intro sparse dense
  have ev (V : Type) [Fintype V] (G : SimpleGraph V) (hc : G.Connected)
      (hn : Fintype.card V % 2 = 0) (core : ¬ Degenerate G 2) :
      ∃ m : ℕ, 2*m ≤ Fintype.card V ∧ HasPathDecomposition G m := by
    by_cases h : Degenerate G 3
    · exact sparse V G hc hn core h
    · exact dense V G hc hn h
  intro V _ G hc core
  by_cases evenOrder : Fintype.card V % 2 = 0
  · obtain ⟨m, bound, paths⟩ := ev V G hc evenOrder core
    exact ⟨m, by omega, paths⟩
  · obtain ⟨root⟩ := hc.nonempty
    have hsize : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
    obtain ⟨m, bound, paths⟩ := ev (Option V) (pendant G root) (pendant_connected G root hc)
      (by omega) (fun h => core (degenerate_original G root h))
    exact ⟨m, by omega, restrict_decomposition G root paths⟩

end OMA.R_opg_decomposing_a_connected_graph_into_paths_R1_H2_R1
