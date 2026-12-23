import Wilansky.TopologyForAnalysis.Chapter02.TopologyProblems
import Wilansky.TopologyForAnalysis.Chapter03.Nets
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.AlexandrovDiscrete
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.GDelta.MetrizableSpace

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology Chapter02 Chapter03
universe u
variable {X : Type u} [TopologicalSpace X]

abbrev p066_l20 (X : Type*) [TopologicalSpace X] := T0Space X
abbrev Kolmogorov := @p066_l20

theorem example_4_1_1 (X : Type*) [Nontrivial X] : ¬ @T0Space X ⊤ := by
  letI : TopologicalSpace X := ⊤
  intro separated
  obtain ⟨x,y,different⟩ := exists_pair_ne X
  obtain ⟨U,opened,distinguishes⟩ := exists_isOpen_xor_mem different
  rcases (TopologicalSpace.isOpen_top_iff _).1 opened with rfl | rfl <;>
    simp [xor_iff_not_iff] at distinguishes
abbrev IndiscreteNotKolmogorov := example_4_1_1

def rayTopology := ((p029_l20 _).1 problem_2_1_5_a).choose
theorem rayOpen (U : Set ℝ) :
    IsOpen[rayTopology] U ↔ U = ∅ ∨ U = univ ∨ ∃ a, U = Ioi a :=
  (((p029_l20 _).1 problem_2_1_5_a).choose_spec U).symm

theorem example_4_1_2 : @T0Space ℝ rayTopology := by
  letI := rayTopology
  apply (t0Space_iff_exists_isOpen_xor_mem ℝ).2
  intro x y different
  rcases lt_or_gt_of_ne different with less | greater
  · exact ⟨Ioi x,(rayOpen _).2 (.inr (.inr ⟨x,rfl⟩)),by simp [xor_iff_not_iff,less]⟩
  · exact ⟨Ioi y,(rayOpen _).2 (.inr (.inr ⟨y,rfl⟩)),by simp [xor_iff_not_iff,greater]⟩
abbrev UpperRaysDistinguish := example_4_1_2

theorem example_4_1_3 {Y : Type*} [PseudoMetricSpace Y] [T0Space Y] :
    ∀ x y : Y, dist x y = 0 → x = y := by
  intro x y zero
  exact (Metric.inseparable_iff.2 zero).eq
abbrev KolmogorovSemimetricSeparates := @example_4_1_3

abbrev p067_l05 (X : Type*) [TopologicalSpace X] := T1Space X
abbrev ClosedPoints := @p067_l05

theorem p067_l07 : ¬ @T1Space ℝ rayTopology := by
  letI := rayTopology
  intro separated
  have follows : (2 : ℝ) ⤳ 1 := by
    apply specializes_iff_forall_open.2
    intro U opened inside
    rcases (rayOpen U).1 opened with rfl | rfl | ⟨a,rfl⟩
    · exact inside.elim
    · trivial
    · exact lt_trans inside (by norm_num : (1 : ℝ) < 2)
  exact (by norm_num : (2 : ℝ) ≠ 1) follows.eq
abbrev UpperRaysNotTOne := p067_l07

theorem p067_l08 (X : Type*) : @T1Space X .cofinite := by
  letI : TopologicalSpace X := .cofinite
  exact ⟨fun x => (example_2_1_9 {x}).2 (.inr (finite_singleton x))⟩
abbrev CofiniteClosedPoints := p067_l08

theorem theorem_4_1_1 : T1Space X ↔ ∀ S : Set X, S.Finite → IsClosed S :=
  ⟨fun _ _ finite => finite.isClosed, fun closed => ⟨fun x => closed _ (finite_singleton x)⟩⟩
abbrev ClosedFiniteSetsCriterion := @theorem_4_1_1

abbrev p067_l19 (A B : Set X) := Disjoint (𝓝ˢ A) (𝓝ˢ B)
abbrev SeparatedByNeighborhoods := @p067_l19

theorem p067_l21 (A B : Set X) : SeparatedByNeighborhoods A B ↔ SeparatedNhds A B :=
  separatedNhds_iff_disjoint.symm
abbrev OpenSetsSufficeForSeparation := @p067_l21

abbrev p067_l23 (X : Type*) [TopologicalSpace X] := T2Space X
abbrev Hausdorff := @p067_l23

theorem p067_l26_meet {Y : Type*} [Infinite Y] {U V : Set Y}
    (left : IsOpen[.cofinite] U) (right : IsOpen[.cofinite] V)
    (first : U.Nonempty) (second : V.Nonempty) : (U ∩ V).Nonempty := by
  by_contra empty
  apply Set.infinite_univ (α := Y)
  exact ((left first).union (right second)).subset fun z _ =>
    or_iff_not_imp_left.2 fun inside other => empty ⟨z,not_not.mp inside,other⟩
abbrev InfiniteCofiniteOpensMeet := @p067_l26_meet

theorem p067_l26 (X : Type*) [Infinite X] : ¬ @T2Space X .cofinite := by
  letI : TopologicalSpace X := .cofinite
  intro separated
  obtain ⟨x,y,different⟩ := exists_pair_ne X
  obtain ⟨U,V,left,right,first,second,apart⟩ := t2_separation different
  obtain ⟨z,inside,other⟩ := p067_l26_meet left right ⟨x,first⟩ ⟨y,second⟩
  exact disjoint_left.1 apart inside other
abbrev InfiniteCofiniteNotHausdorff := p067_l26

theorem p067_l28 : T2Space ℝ := inferInstance
abbrev EuclideanLineHausdorff := p067_l28

def uniqueNets (X : Type u) [TopologicalSpace X] :=
  ∀ (D : Type u) [Preorder D] [IsDirectedOrder D] [Nonempty D] (net : D → X)
    (x y : X), Tendsto net atTop (𝓝 x) → Tendsto net atTop (𝓝 y) → x = y
def uniqueFilters (X : Type*) [TopologicalSpace X] :=
  ∀ (F : Filter X) [F.NeBot] (x y : X), F ≤ 𝓝 x → F ≤ 𝓝 y → x = y

theorem canonicalMap (F : Filter X) [F.NeBot] :
    map (CanonicalNet (B := F.sets)) atTop = F :=
  (example_3_4_6_b (p052_l50 F)).trans (originalBase F)

theorem theorem_4_1_2 : (T2Space X ↔ uniqueNets X) ∧ (uniqueNets X ↔ uniqueFilters X) := by
  have nets : T2Space X → uniqueNets X := by
    intro separated D order directed inhabited net x y first second
    exact tendsto_nhds_unique first second
  have filters : uniqueNets X → uniqueFilters X := by
    intro unique F proper x y first second
    obtain ⟨inhabited,directed⟩ := example_3_4_6_a (p052_l50 F)
    exact unique (CanonicalIndex F.sets) CanonicalNet x y
      ((canonicalMap F).le.trans first) ((canonicalMap F).le.trans second)
  have hausdorff : uniqueFilters X → T2Space X := by
    intro unique
    apply t2Space_iff_disjoint_nhds.2
    intro x y different
    by_contra intersect
    haveI : NeBot (𝓝 x ⊓ 𝓝 y) := ⟨fun empty => intersect (_root_.disjoint_iff.mpr empty)⟩
    exact different (unique _ x y inf_le_left inf_le_right)
  exact ⟨⟨nets,hausdorff ∘ filters⟩,⟨filters,nets ∘ hausdorff⟩⟩
abbrev HausdorffByUniqueLimits := @theorem_4_1_2

abbrev p068_l23 (X : Type*) [TopologicalSpace X] := RegularSpace X
abbrev PointClosedSeparation := @p068_l23

theorem p068_l33 (X : Type*) : @RegularSpace X ⊤ := by
  letI : TopologicalSpace X := ⊤
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro x U near
  obtain ⟨V,inside,opened,member⟩ := mem_nhds_iff.1 near
  have whole := ((TopologicalSpace.isOpen_top_iff V).1 opened).resolve_left
    (show V.Nonempty from ⟨x,member⟩).ne_empty
  exact ⟨univ,univ_mem,isClosed_univ,whole ▸ inside⟩
abbrev IndiscreteRegular := p068_l33

theorem p068_l36 : RegularSpace ℝ := inferInstance
abbrev EuclideanLineRegular := p068_l36

theorem p068_l47 (X : Type*) [Infinite X] : ¬ @RegularSpace X .cofinite := by
  letI : TopologicalSpace X := .cofinite
  haveI : T1Space X := p067_l08 X
  intro regular
  exact p067_l26 X (inferInstanceAs (T2Space X))
abbrev InfiniteCofiniteNotRegular := p068_l47

theorem theorem_4_1_3 :
    RegularSpace X ↔ ∀ x : X, LocalBase x {S | S ∈ 𝓝 x ∧ IsClosed S} := by
  constructor
  · intro regular x
    refine ⟨fun _ member => member.1,fun U near => ?_⟩
    obtain ⟨V,contains,closed,inside⟩ := exists_mem_nhds_isClosed_subset near
    exact ⟨V,⟨contains,closed⟩,inside⟩
  · intro basis
    apply RegularSpace.of_exists_mem_nhds_isClosed_subset
    intro x U near
    obtain ⟨V,⟨contains,closed⟩,inside⟩ := (basis x).2 U near
    exact ⟨V,contains,closed,inside⟩
abbrev RegularByClosedLocalBases := @theorem_4_1_3

theorem p068_l63 : T3Space X ↔ RegularSpace X ∧ T1Space X :=
  ⟨fun _ => ⟨inferInstance,inferInstance⟩,fun ⟨_,_⟩ => inferInstance⟩
abbrev TThreeConvention := @p068_l63

theorem p068_l64_real : T3Space ℝ := inferInstance
abbrev EuclideanLineTThree := p068_l64_real

theorem p068_l64_examples (X : Type*) [Infinite X] :
    ¬ @T3Space X ⊤ ∧ ¬ @T3Space X .cofinite :=
  ⟨fun separated => example_4_1_1 X separated.toT0Space,
   fun separated => p068_l47 X separated.toRegularSpace⟩
abbrev TwoFailuresOfTThree := p068_l64_examples

abbrev p069_l03 (X : Type*) [TopologicalSpace X] := NormalSpace X
abbrev ClosedPairSeparation := @p069_l03
theorem p069_l04 : T4Space X ↔ NormalSpace X ∧ T1Space X :=
  ⟨fun _ => ⟨inferInstance,inferInstance⟩,fun ⟨_,_⟩ => inferInstance⟩
abbrev TFourConvention := @p069_l04

theorem p069_l05 (X : Type*) : @NormalSpace X ⊤ := by
  letI : TopologicalSpace X := ⊤
  have opened (S : Set X) (closed : IsClosed S) : IsOpen S := by
    rcases (TopologicalSpace.isOpen_top_iff _).1 closed.isOpen_compl with empty | full
    · rw [← compl_compl S, empty, compl_empty]; exact isOpen_univ
    · rw [← compl_compl S, full, compl_univ]; exact isOpen_empty
  exact ⟨fun A B left right apart =>
    ⟨A,B,opened A left,opened B right,Subset.rfl,Subset.rfl,apart⟩⟩
abbrev IndiscreteNormal := p069_l05

theorem p069_l07 (Y : Type*) [PseudoMetricSpace Y] : NormalSpace Y := inferInstance
abbrev SemimetricNormal := p069_l07
theorem p069_l08 (Y : Type*) [MetricSpace Y] : T4Space Y := inferInstance
abbrev MetricTFour := p069_l08

theorem p066_l07 : (T4Space X → T35Space X) ∧ (T35Space X → T3Space X) ∧
    (T3Space X → T2Space X) ∧ (T2Space X → T1Space X) ∧ (T1Space X → T0Space X) :=
  ⟨fun _ => inferInstance,fun _ => inferInstance,fun _ => inferInstance,
    fun _ => inferInstance,fun _ => inferInstance⟩
abbrev FullSeparationHierarchy := @p066_l07

theorem p069_l11 : @RegularSpace Bool ⊤ ∧ ¬ @T2Space Bool ⊤ := by
  letI : TopologicalSpace Bool := ⊤
  exact ⟨p068_l33 Bool,fun _ => example_4_1_1 Bool (inferInstanceAs (T0Space Bool))⟩
abbrev RegularWithoutHausdorff := p069_l11

end Wilansky.TopologyForAnalysis.Chapter04
