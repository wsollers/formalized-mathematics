import Kinsey.TopologyOfSurfaces.Chapter03.Products

namespace Kinsey.TopologyOfSurfaces.Chapter03
open Set TopologicalSpace
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def BasicCoverTest (B : Set (Set X)) :=
  ∀ (V : X → Set X), (∀ x, V x ∈ B) → (∀ x, x ∈ V x) →
    ∃ s : Finset X, ∀ y, ∃ x ∈ s, y ∈ V x

private theorem compact_of_pointwise {B : Set (Set X)} (hb : IsTopologicalBasis B)
    (test : BasicCoverTest B) : CompactSpace X := by
  classical
  apply isCompact_univ_iff.mp
  apply isCompact_of_finite_subcover
  intro ι U ho h
  choose i hi using fun x => mem_iUnion.mp (h (mem_univ x))
  choose V hV hx hsub using fun x => hb.isOpen_iff.mp (ho (i x)) x (hi x)
  obtain ⟨s,hs⟩ := test V hV hx
  refine ⟨s.image i,fun y _ => ?_⟩
  obtain ⟨x,hxs,hy⟩ := hs y
  exact mem_iUnion₂.mpr ⟨i x,Finset.mem_image_of_mem _ hxs,hsub x hy⟩

theorem lemma_3_32 {B : Set (Set X)} (hb : IsTopologicalBasis B)
    (h : ∀ {ι : Type u} (U : ι → Set X), (∀ i, U i ∈ B) → (univ ⊆ ⋃ i, U i) →
      ∃ s : Finset ι, univ ⊆ ⋃ i ∈ s, U i) : CompactSpace X := by
  apply compact_of_pointwise hb
  intro V hv hx
  obtain ⟨centers, covers⟩ := h V hv (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  refine ⟨centers, fun y => ?_⟩
  obtain ⟨x, selected, containsPoint⟩ := mem_iUnion₂.mp (covers (mem_univ y))
  exact ⟨x, selected, containsPoint⟩
abbrev CompactByBasisCovers := @lemma_3_32

theorem exercise_3_30 {B : Set (Set X)} (hb : IsTopologicalBasis B)
    (h : ∀ {ι : Type u} (U : ι → Set X), (∀ i, U i ∈ B) → (univ ⊆ ⋃ i, U i) →
      ∃ s : Finset ι, univ ⊆ ⋃ i ∈ s, U i) : CompactSpace X :=
  lemma_3_32 hb h
abbrev CompactFromAllBasisCovers := @exercise_3_30

theorem figure_3_6 [CompactSpace X] (y : Y) (U : X → Set X) (V : X → Set Y)
    (hu : ∀ x, IsOpen (U x)) (hv : ∀ x, IsOpen (V x))
    (hc : ∀ x, (x,y) ∈ U x ×ˢ V x) :
    ∃ s : Finset X, IsOpen (⋂ i ∈ s, V i) ∧ y ∈ ⋂ i ∈ s, V i ∧
      univ ×ˢ (⋂ i ∈ s, V i) ⊆ ⋃ i ∈ s, U i ×ˢ V i := by
  have h : univ ⊆ ⋃ i, U i := fun x _ => mem_iUnion.mpr ⟨x,(hc x).1⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hu h
  refine ⟨s,isOpen_biInter_finset (fun i _ => hv i), mem_iInter₂.mpr
    (fun i _ => (hc i).2), fun p hp => ?_⟩
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ p.1))
  exact mem_iUnion₂.mpr ⟨i,hi,hx,mem_iInter₂.mp hp.2 i hi⟩
abbrev FiniteRectangleTube := @figure_3_6

theorem p056_l17 [CompactSpace Y] (W : X × Y → Set (X × Y))
    (s : Y → Finset X) (T : Y → Set Y) (ho : ∀ y, IsOpen (T y)) (hy : ∀ y, y ∈ T y)
    (ht : ∀ y, univ ×ˢ T y ⊆ ⋃ x ∈ s y, W (x,y)) :
    ∃ t : Finset (X × Y), ∀ p, ∃ q ∈ t, p ∈ W q := by
  classical
  obtain ⟨a,ha⟩ := isCompact_univ.elim_finite_subcover T ho
    (fun y _ => mem_iUnion.mpr ⟨y,hy y⟩)
  refine ⟨a.biUnion (fun y => (s y).image (fun x => (x,y))),fun p => ?_⟩
  obtain ⟨y,hay,hpy⟩ := mem_iUnion₂.mp (ha (mem_univ p.2))
  obtain ⟨x,hx,hp⟩ := mem_iUnion₂.mp (ht y (show p ∈ univ ×ˢ T y from ⟨trivial,hpy⟩))
  exact ⟨(x,y),Finset.mem_biUnion.mpr ⟨y,hay,Finset.mem_image_of_mem _ hx⟩,hp⟩
abbrev FiniteAssemblyOfTubes := @p056_l17

theorem theorem_3_31 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] : CompactSpace (X × Y) := by
  classical
  apply compact_of_pointwise (definition_3_28 X Y)
  intro W hW hp
  change ∀ p, ∃ U : Set X, IsOpen U ∧ ∃ V : Set Y, IsOpen V ∧ U ×ˢ V = W p at hW
  choose U hu V hv he using hW
  have tube (y : Y) : ∃ s : Finset X, ∃ T : Set Y, IsOpen T ∧ y ∈ T ∧
      univ ×ˢ T ⊆ ⋃ x ∈ s, W (x,y) := by
    obtain ⟨s,ho,hy,ht⟩ := figure_3_6 y (fun x => U (x,y)) (fun x => V (x,y))
      (fun x => hu (x,y)) (fun x => hv (x,y)) (fun x => by rw [he]; exact hp _)
    exact ⟨s,_,ho,hy,by simpa only [he] using ht⟩
  choose s T ho hy ht using tube
  exact p056_l17 W s T ho hy ht
abbrev CompactProduct := theorem_3_31

end Kinsey.TopologyOfSurfaces.Chapter03
