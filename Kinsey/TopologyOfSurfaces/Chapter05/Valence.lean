import Kinsey.TopologyOfSurfaces.Chapter05.Graphs

noncomputable section
namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter01 Drawing Drawing.Point Finset

variable {G H : Drawing}

def p101_l20 (v : Fin G.vertices) := G.degree v = 1
abbrev Endpoint := @p101_l20

def p101_l21 (v : Fin G.vertices) := 2 < G.degree v
abbrev BranchVertex := @p101_l21

def valence : G.Point → ℕ
  | .node v => G.degree v
  | .edge _ _ => 2

theorem p101_l26 (e : G.Point ≃ₜ H.Point) (x : G.Point) :
    valence (e x) = valence x := by
  cases x with
  | node v =>
    cases h : e (node v) with
    | node w => exact (branch_card e h (at_node v) (at_node w)).symm
    | edge i s =>
      exact Fintype.card_bool.symm.trans (branch_card e h (at_node v) (at_edge i s)).symm
  | edge k t =>
    cases h : e (edge k t) with
    | node w => exact (branch_card e h (at_edge k t) (at_node w)).symm.trans Fintype.card_bool
    | edge => rfl
abbrev HomeomorphismPreservesValence := @p101_l26

lemma handshake (G : Drawing) : ∑ v, G.degree v = 2 * G.strokes := by
  have h := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := G.attach)
    (fun _ _ => mem_univ _)
  simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  simp only [degree,Ends,Fintype.card_subtype]
  exact h.symm.trans (Nat.mul_comm _ _)

private def defect (x : G.Point) : ℤ := 2 - (valence x : ℤ)

private lemma total (G : Drawing) :
    ∑ v : Fin G.vertices, defect (node (G := G) v) = 2 * GraphEuler G := by
  simp only [defect,valence,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Nat.cast_sum,handshake,GraphEuler,definition_5_4]
  push_cast
  ring

/-- The finite union of the two vertex sets suffices. Interior points
make zero contribution, without any need to match parametrizations. -/
private lemma total_on (s : Finset G.Point) (hs : ∀ v, node v ∈ s) :
    ∑ x ∈ s, defect x = 2 * GraphEuler G := by
  classical
  rw [← total G,← sum_image (f := defect) (g := node (G := G))
    (show Set.InjOn (node (G := G)) ↑(univ : Finset (Fin G.vertices)) from
      fun _ _ _ _ => Point.node.inj)]
  symm
  apply sum_subset
  · intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact hs v
  · intro x _ hn
    cases x with
    | node v => exact (hn (mem_image_of_mem _ (mem_univ v))).elim
    | edge k t => simp [defect,valence]

theorem theorem_5_7 (e : G.Point ≃ₜ H.Point) : GraphEuler G = GraphEuler H := by
  classical
  let s := univ.image (node (G := G)) ∪ univ.image (fun w => e.symm (node w))
  have hs : ∀ v, node v ∈ s := fun v => mem_union_left _ (mem_image_of_mem _ (mem_univ v))
  have ht : ∀ w, node w ∈ s.image e := fun w =>
    mem_image.mpr ⟨e.symm (node w),mem_union_right _
      (mem_image_of_mem (fun z => e.symm (node z)) (mem_univ w)),e.apply_symm_apply _⟩
  have h := total_on (s.image e) ht
  rw [sum_image e.injective.injOn] at h
  have eq : ∑ x ∈ s, defect (e x) = ∑ x ∈ s, defect x :=
    sum_congr rfl fun x _ => by simp only [defect,p101_l26 e]
  rw [eq,total_on s hs] at h
  omega
abbrev GraphEulerHomeomorphismInvariant := @theorem_5_7

end Kinsey.TopologyOfSurfaces.Chapter05
