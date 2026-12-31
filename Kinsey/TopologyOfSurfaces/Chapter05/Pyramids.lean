import Kinsey.TopologyOfSurfaces.Chapter05.Polyhedra
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Finset

namespace Pyramid

private lemma polygonOrder {A : Type} {s : Finset A} (size : 3 ≤ s.card) :
    HasPolygonOrder s := by
  obtain ⟨k,hk⟩ : ∃ k, s.card = k + 3 := ⟨s.card - 3,by omega⟩
  let e := Fintype.equivFinOfCardEq (α := ↥s) ((Fintype.card_coe s).trans hk)
  let G := SimpleGraph.cycleGraph (k + 3)
  refine ⟨card_pos.mp (by omega),G.comap e,inferInstance,?_⟩
  intro x
  exact ((SimpleGraph.Iso.comap e G).degree_eq x).symm.trans
    SimpleGraph.cycleGraph_degree_three_le

abbrev Rim (n : ℕ) := Fin (n + 4)

variable {n : ℕ}

-- `none` denotes the apex among vertices and the base among faces.
-- Edges in the left summand run around the rim, those on the right to the apex.
def corners : Option (Rim n) → Finset (Option (Rim n))
  | none => univ.image some
  | some i => {none,some i,some (i+1)}

def sides : Option (Rim n) → Finset (Rim n ⊕ Rim n)
  | none => univ.image Sum.inl
  | some i => {Sum.inl i,Sum.inr i,Sum.inr (i+1)}

private lemma advance (i : Rim n) : i ≠ i + 1 := by
  simp [Rim,left_eq_add]

private lemma previous (i : Rim n) : i ≠ i - 1 := by
  rw [ne_eq,eq_sub_iff_add_eq]
  exact (advance i).symm

private lemma incidence (e : Rim n ⊕ Rim n) :
    (univ.filter fun f => e ∈ sides f).card = 2 := by
  cases e with
  | inl i =>
    have h : (univ.filter fun f => Sum.inl i ∈ sides f) = {none,some i} := by
      ext f
      cases f <;> simp [sides,eq_comm]
    rw [h,card_pair (by simp)]
  | inr i =>
    have h : (univ.filter fun f => Sum.inr i ∈ sides f) = {some i,some (i-1)} := by
      ext f
      cases f <;> simp [sides,eq_sub_iff_add_eq,sub_eq_iff_eq_add,eq_comm]
    rw [h,card_pair (by simpa using previous i)]

private lemma links (v : Option (Rim n)) :
    HasPolygonOrder (univ.filter fun f => v ∈ corners f) := by
  apply polygonOrder
  cases v with
  | none =>
    have h : (univ.filter fun f => none ∈ corners (n := n) f) = univ.image some := by
      ext f
      cases f <;> simp [corners]
    rw [h,card_image_of_injective _ (Option.some_injective _),card_univ,Fintype.card_fin]
    omega
  | some i =>
    have h : (univ.filter fun f => some i ∈ corners f) = {none,some i,some (i-1)} := by
      ext f
      cases f <;> simp [corners,eq_sub_iff_add_eq,sub_eq_iff_eq_add,eq_comm]
    rw [h]
    simp [previous i]

theorem sideCounts : (sides (n := n) none).card = n + 4 ∧
    ∀ i : Rim n, (sides (some i)).card = 3 := by
  constructor
  · rw [sides,card_image_of_injective _ (fun _ _ h => Sum.inl.inj h),card_univ,Fintype.card_fin]
  · intro i
    simp [sides,advance i]

def shell (n : ℕ) : Shell (Option (Rim n)) (Rim n ⊕ Rim n) (Option (Rim n)) where
  corners := corners
  sides := sides
  paired := incidence
  same := by
    rintro (_|i)
    · rw [corners,card_image_of_injective _ (Option.some_injective _),card_univ,
        Fintype.card_fin,sideCounts.1]
    · rw [sideCounts.2 i]
      simp [corners,advance i]
  polygon := by
    rintro (_|i) <;> apply polygonOrder
    · rw [corners,card_image_of_injective _ (Option.some_injective _),card_univ,Fintype.card_fin]
      omega
    · simp [corners,advance i]
  link := links

end Pyramid

open Pyramid in
theorem p109_l28 (bound : ℕ) :
    ∃ k, bound < Fintype.card (Option (Rim k)) ∧
      euler (Fintype.card (Option (Rim k))) (Fintype.card (Rim k ⊕ Rim k))
        (Fintype.card (Option (Rim k))) = 2 ∧
      ∀ a b, ¬ RegularPolyhedron (shell k) a b := by
  refine ⟨bound,?_,?_,?_⟩
  · simp [Rim] <;> omega
  · simp [euler,Rim] <;> omega
  · intro a b regular
    have h : (sides (n := bound) none).card = (sides (some (0 : Rim bound))).card :=
      (regular.1 none).trans (regular.1 (some 0)).symm
    rw [sideCounts.1,sideCounts.2] at h
    omega
abbrev ArbitrarilyLargeIrregularPyramids := p109_l28

end Kinsey.TopologyOfSurfaces.Chapter05
