import Kinsey.TopologyOfSurfaces.Chapter03.Continuity
import Kinsey.TopologyOfSurfaces.Chapter03.Compactness
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Logic.Equiv.Set

namespace Kinsey.TopologyOfSurfaces.Chapter03
open Set Topology
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem definition_3_20 (X : Type*) [TopologicalSpace X] :
    T0Space X ↔ Pairwise fun x y => ∃ U : Set X, IsOpen U ∧ Xor (x ∈ U) (y ∈ U) :=
  t0Space_iff_exists_isOpen_xor_mem X
abbrev DistinguishablePoints := definition_3_20

theorem definition_3_21 (X : Type*) [TopologicalSpace X] :
    T1Space X ↔ Pairwise fun x y => ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
      x ∈ U ∧ y ∉ U ∧ y ∈ V ∧ x ∉ V := by
  rw [t1Space_iff_exists_open]
  constructor
  · intro h x y hxy
    obtain ⟨U,hu,hx,hy⟩ := h hxy
    obtain ⟨V,hv,hy',hx'⟩ := h hxy.symm
    exact ⟨U,V,hu,hv,hx,hy,hy',hx'⟩
  · intro h x y hxy
    obtain ⟨U,_,hu,_,hx,hy,_⟩ := h hxy
    exact ⟨U,hu,hx,hy⟩
abbrev TwoSeparatingOpens := definition_3_21

theorem definition_3_22 (X : Type*) [TopologicalSpace X] :
    T2Space X ↔ Pairwise fun x y => ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V :=
  ⟨fun h => h.t2, fun h => ⟨h⟩⟩
abbrev HausdorffCondition := definition_3_22

def oneOpen := pairSpace (fun x => x = true)

theorem p052_l13 :
    (∀ U, IsOpen[oneOpen] U ↔ U = ∅ ∨ U = univ ∨ U = {true}) ∧
    @T0Space Bool oneOpen ∧ ¬ @T1Space Bool oneOpen := by
  letI : TopologicalSpace Bool := oneOpen
  have spec (U) : IsOpen[oneOpen] U ↔ U = ∅ ∨ U = univ ∨ U = {true} := by
    exact (figure_3_1.1 (fun x => x = true) U).trans (by simp)
  refine ⟨spec,(definition_3_20 _).mpr ?_,fun h => ?_⟩
  · intro x y h
    refine ⟨{true}, (spec _).mpr (Or.inr (Or.inr rfl)), ?_⟩
    cases x <;> cases y <;> simp_all [xor_iff_not_iff]
  · obtain ⟨U,hu,hf,ht⟩ := t1Space_iff_exists_open.mp h (show false ≠ true by decide)
    exact ht (hu false true (by decide) hf)
abbrev SierpinskiSeparation := p052_l13

theorem p043_l11 : ¬ @TopologicalSpace.MetrizableSpace Bool oneOpen := by
  letI : TopologicalSpace Bool := oneOpen
  intro h
  letI := h
  exact p052_l13.2.2 inferInstance
abbrev NonmetrizableExample := p043_l11

abbrev NatCofinite := CofiniteTopology ℕ

theorem p052_l19 (U : Set NatCofinite) :
    IsOpen U ↔ U = ∅ ∨ Uᶜ.Finite := CofiniteTopology.isOpen_iff'
abbrev CofiniteOpens := p052_l19

theorem p052_l25_counterexample :
    IsOpen (∅ : Set NatCofinite) ∧ IsOpen (univ : Set NatCofinite) ∧
    ¬ ((∅ : Set NatCofinite) ∩ univ).Infinite := ⟨isOpen_empty,isOpen_univ,by simp⟩
abbrev CofiniteEmptyOpenException := p052_l25_counterexample

-- Nonempty open sets: added because of Errata Kinsey-033.
theorem p052_l25 {U V : Set NatCofinite} (hu : IsOpen U) (hv : IsOpen V)
    (hx : U.Nonempty) (hy : V.Nonempty) : (U ∩ V).Infinite := by
  apply infinite_of_finite_compl
  rw [compl_inter]
  exact (CofiniteTopology.isOpen_iff.mp hu hx).union (CofiniteTopology.isOpen_iff.mp hv hy)
abbrev NonemptyCofiniteOpensOverlapInfinitely := @p052_l25

theorem p052_l22 : T1Space NatCofinite ∧ ¬ T2Space NatCofinite := by
  refine ⟨inferInstance,fun h => ?_⟩
  let e : ℕ ≃ NatCofinite := CofiniteTopology.of
  obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := h.t2 (e.injective.ne (show 0 ≠ 1 by decide))
  obtain ⟨z,hz,kz⟩ := (p052_l25 hu hv ⟨_,hx⟩ ⟨_,hy⟩).nonempty
  exact disjoint_left.mp hd hz kz
abbrev CofiniteTOneNotHausdorff := p052_l22

theorem exercise_3_22 : ConnectedSpace NatCofinite := inferInstance
abbrev CofiniteNaturalsConnected := exercise_3_22

abbrev definition_3_23 (X : Type*) [TopologicalSpace X] := T3Space X
abbrev RegularWithClosedPoints := definition_3_23

abbrev definition_3_24 (X : Type*) [TopologicalSpace X] := T4Space X
abbrev NormalWithClosedPoints := definition_3_24

theorem p053_l02 (n : ℕ) : T4Space (Chapter02.Point n) := inferInstance
abbrev EuclideanNormal := p053_l02

theorem exercise_3_23 (X : Type*) [TopologicalSpace X] :
    (T4Space X → T3Space X) ∧ (T3Space X → T2Space X) ∧
    (T2Space X → T1Space X) ∧ (T1Space X → T0Space X) :=
  ⟨fun h => by letI := h; infer_instance, fun h => by letI := h; infer_instance,
   fun h => by letI := h; infer_instance, fun h => by letI := h; infer_instance⟩
abbrev SeparationImplications := exercise_3_23

def separatesList (r : Three → Three → Prop) :=
  Pairwise fun x y => ∃ U ∈ openList r, Xor (x ∈ U) (y ∈ U)

theorem exercise_3_24 (r : Three → Three → Prop) :
    (@T0Space Three (arrowSpace r) ↔ separatesList r) ∧
    (@T1Space Three (arrowSpace r) ↔ ∀ U, U ∈ openList r) ∧
    (@T2Space Three (arrowSpace r) ↔ ∀ U, U ∈ openList r) ∧
    (@T3Space Three (arrowSpace r) ↔ ∀ U, U ∈ openList r) ∧
    (@T4Space Three (arrowSpace r) ↔ ∀ U, U ∈ openList r) := by
  classical
  letI : TopologicalSpace Three := arrowSpace r
  have listed := exercise_3_3.1 r
  have hd (h : ∀ U, U ∈ openList r) : DiscreteTopology Three := by
    constructor
    apply TopologicalSpace.ext_iff.mpr
    intro S
    exact ⟨fun _ => trivial, fun _ => by simpa using (listed _).mp (h S.toFinset)⟩
  have all [T1Space Three] (U : Finset Three) : U ∈ openList r :=
    (listed U).mpr (isOpen_discrete _)
  refine ⟨?_, ⟨fun h => by letI := h; exact all, fun h => by letI := hd h; infer_instance⟩,
    ⟨fun h => by letI := h; exact all, fun h => by letI := hd h; infer_instance⟩,
    ⟨fun h => by letI := h; exact all, fun h => by letI := hd h; infer_instance⟩,
    ⟨fun h => by letI := h; exact all, fun h => by letI := hd h; infer_instance⟩⟩
  rw [definition_3_20]
  constructor
  · intro h x y hxy
    obtain ⟨U,hu,hsep⟩ := h hxy
    exact ⟨U.toFinset,(listed _).mpr (by simpa using hu),by simpa using hsep⟩
  · intro h x y hxy
    obtain ⟨U,hu,hsep⟩ := h hxy
    exact ⟨U,(listed U).mp hu,hsep⟩
abbrev ThreePointSeparationTable := exercise_3_24

theorem exercise_3_25 [T2Space X] {A : Set X} (ha : IsCompact A) {x : X} (hx : x ∉ A) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ A ⊆ V ∧ Disjoint U V := by
  obtain ⟨V,U,hv,hu,hav,hxu,hd⟩ := ha.separation_of_notMem hx
  exact ⟨U,V,hu,hv,hxu,hav,hd.symm⟩
abbrev PointVersusCompactSet := @exercise_3_25

theorem theorem_3_25 [T2Space X] {A : Set X} (h : IsCompact A) : IsClosed A := h.isClosed
abbrev CompactHausdorffSubsetClosed := @theorem_3_25

theorem exercise_3_26 [T2Space X] {A : Set X} (h : IsCompact A) : IsClosed A := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨U,V,hu,_,hxu,hav,hd⟩ := exercise_3_25 h hx
  exact Filter.mem_of_superset (hu.mem_nhds hxu) fun _ hy ha => disjoint_left.mp hd hy (hav ha)
abbrev SeparationProvesClosedness := @exercise_3_26

theorem exercise_3_27 [CompactSpace X] [T2Space Y] (f : X → Y)
    (h : Continuous f) (hb : Function.Bijective f) :
    ∃ e : X ≃ₜ Y, ⇑e = f := by
  let e := Equiv.ofBijective f hb
  have hi : Continuous e.symm := by
    apply (exercise_3_9 _).mpr
    intro C hc
    rw [← e.image_eq_preimage_symm]
    exact theorem_3_25 ((theorem_3_18 hc).image h)
  exact ⟨{ toEquiv := e, continuous_toFun := h, continuous_invFun := hi }, rfl⟩
abbrev InverseContinuousByClosedSets := @exercise_3_27

theorem theorem_3_26 [CompactSpace X] [T2Space Y] (f : X → Y)
    (h : Continuous f) (hi : Function.Injective f) (hs : Function.Surjective f) :
    ∃ e : X ≃ₜ Y, ⇑e = f := exercise_3_27 f h ⟨hi,hs⟩
abbrev CompactHausdorffBijection := @theorem_3_26

end
end Kinsey.TopologyOfSurfaces.Chapter03
