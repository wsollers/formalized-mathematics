import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose
import Mathlib.Topology.Homeomorph.Lemmas

namespace Kinsey.TopologyOfSurfaces.Chapter01

open Set

section
variable {X Y I J : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A punctured open neighborhood split into arms, all incident to the center. -/
structure Fan (p : X) (arm : I → Set X) : Prop where
  hub : IsOpen (insert p (⋃ i, arm i))
  opened : ∀ i, IsOpen (arm i)
  whole : ∀ i, IsPreconnected (arm i)
  away : ∀ i, p ∉ arm i
  separate : ∀ {i j x}, x ∈ arm i → x ∈ arm j → i = j
  incident : ∀ i U, IsOpen U → p ∈ U → (arm i ∩ U).Nonempty

def BranchesAt (p : X) (I : Type) : Prop :=
  ∀ U : Set X, IsOpen U → p ∈ U → ∃ a : I → Set X, Fan p a ∧ ∀ i, a i ⊆ U

private lemma arm_unique {p : X} {a : I → Set X} (h : Fan p a)
    {s : Set X} (hs : IsPreconnected s) (hs' : s ⊆ ⋃ i, a i)
    {i j : I} (hi : (s ∩ a i).Nonempty) (hj : (s ∩ a j).Nonempty) : i = j := by
  classical
  let v := ⋃ k : {k // k ≠ i}, a k.val
  have hv : IsOpen v := isOpen_iUnion fun k => h.opened k.val
  have hd : Disjoint (a i) v := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx'
    exact k.property (h.separate hk hx)
  have hcov : s ⊆ a i ∪ v := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hs' hx)
    by_cases he : k = i
    · exact Or.inl (he ▸ hk)
    · exact Or.inr (mem_iUnion_of_mem (⟨k, he⟩ : {k // k ≠ i}) hk)
  obtain ⟨x, hx, hjx⟩ := hj
  exact h.separate (hs.subset_left_of_subset_union (h.opened i) hv hd hcov hi hx) hjx

private lemma branches_le [Fintype I] [Fintype J] {x : X} {y : Y}
    (e : X ≃ₜ Y) (he : e x = y) (hx : BranchesAt x I) (hy : BranchesAt y J) :
    Fintype.card I ≤ Fintype.card J := by
  subst y
  obtain ⟨a, ha, -⟩ := hx univ isOpen_univ (mem_univ _)
  obtain ⟨b, hb, hb'⟩ := hy _ (e.isOpenMap _ ha.hub)
    (mem_image_of_mem e (mem_insert x _))
  have meets (i : I) : ∃ j, (e ⁻¹' b j ∩ a i).Nonempty := by
    obtain ⟨z, hz, hz'⟩ := ha.incident i _ (hb.hub.preimage e.continuous)
      (show e x ∈ insert (e x) (⋃ j, b j) from mem_insert _ _)
    rcases (show e z = e x ∨ e z ∈ ⋃ j, b j from hz') with h | h
    · exact (ha.away i (e.injective h ▸ hz)).elim
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact ⟨j, z, hj, hz⟩
  choose f hf using meets
  have sub (j : J) : e ⁻¹' b j ⊆ ⋃ i, a i := by
    intro z hz
    obtain ⟨w, hw, hew⟩ := hb' j hz
    have hwz := e.injective hew
    subst w
    exact Or.resolve_left hw fun h => hb.away j (h ▸ (show e z ∈ b j from hz))
  apply Fintype.card_le_of_injective f
  intro i k hik
  have hk := hf k
  rw [← hik] at hk
  exact arm_unique ha (e.isPreconnected_preimage.mpr (hb.whole (f i))) (sub (f i)) (hf i) hk

theorem branch_card [Fintype I] [Fintype J] {x : X} {y : Y}
    (e : X ≃ₜ Y) (he : e x = y) (hx : BranchesAt x I) (hy : BranchesAt y J) :
    Fintype.card I = Fintype.card J :=
  le_antisymm (branches_le e he hx hy)
    (branches_le e.symm (by rw [← he, e.symm_apply_apply]) hy hx)

end
end Kinsey.TopologyOfSurfaces.Chapter01
