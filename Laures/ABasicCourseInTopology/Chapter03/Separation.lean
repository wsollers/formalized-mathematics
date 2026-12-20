import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Irreducible
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter03
open Set Topology Filter Metric
variable {X : Type*} [TopologicalSpace X]

theorem definition_3_2_1_t1 : T1Space X ↔
    ∀ x y : X, x ≠ y → ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, y ∉ U ∧ x ∉ V := by
  constructor
  · exact fun _ x y h => ⟨_,compl_singleton_mem_nhds h,_,compl_singleton_mem_nhds h.symm,
      fun hy => hy rfl,fun hx => hx rfl⟩
  · intro h
    apply t1Space_iff_exists_open.mpr
    intro x y hxy
    obtain ⟨U,hU,_,_,hy,_⟩ := h x y hxy
    exact ⟨_,isOpen_interior,mem_interior_iff_mem_nhds.mpr hU,fun h => hy (interior_subset h)⟩
abbrev ExcludingOtherPoint := @definition_3_2_1_t1

theorem definition_3_2_1_t2 : T2Space X ↔
    ∀ x y : X, x ≠ y → ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, Disjoint U V := by
  rw [t2Space_iff_disjoint_nhds]
  exact ⟨fun h _ _ e => Filter.disjoint_iff.mp (h e),fun h _ _ e => Filter.disjoint_iff.mpr (h _ _ e)⟩
abbrev DisjointPointNeighborhoods := @definition_3_2_1_t2

theorem p056_l16 (A U : Set X) :
    U ∈ 𝓝ˢ A ↔ ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ V ⊆ U :=
  mem_nhdsSet_iff_exists
abbrev NeighborhoodOfSet := @p056_l16

theorem definition_3_2_1_t3 : RegularSpace X ↔
    ∀ (A : Set X) (x : X), IsClosed A → x ∉ A → ∃ U ∈ 𝓝ˢ A, ∃ V ∈ 𝓝 x, Disjoint U V :=
  ⟨fun h _ _ hc hx => Filter.disjoint_iff.mp (h.regular hc hx),
    fun h => ⟨fun hc hx => Filter.disjoint_iff.mpr (h _ _ hc hx)⟩⟩
abbrev PointClosedSetSeparation := @definition_3_2_1_t3

theorem definition_3_2_1_t4 : NormalSpace X ↔
    ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
      ∃ U ∈ 𝓝ˢ A, ∃ V ∈ 𝓝ˢ B, Disjoint U V :=
  ⟨fun h A B ha hb d => Filter.disjoint_iff.mp (h.normal A B ha hb d).disjoint_nhdsSet,
    fun h => ⟨fun A B ha hb d => separatedNhds_iff_disjoint.mpr
      (Filter.disjoint_iff.mpr (h A B ha hb d))⟩⟩
abbrev ClosedPairSeparation := @definition_3_2_1_t4

abbrev definition_3_2_1_hausdorff (X : Type*) [TopologicalSpace X] := T2Space X
abbrev Hausdorff := @definition_3_2_1_hausdorff

theorem definition_3_2_1_normal :
    T4Space X ↔ T1Space X ∧ T2Space X ∧ RegularSpace X ∧ NormalSpace X := by
  constructor
  · exact fun _ => ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  · rintro ⟨h,_,_,hn⟩
    infer_instance
abbrev AllFourSeparations := @definition_3_2_1_normal

theorem examples_3_2_2_metric (M : Type*) [MetricSpace M] :
    T2Space M ∧ ∀ x y : M, x ≠ y → ∀ ε : ℝ, 0 < ε → ε ≤ dist x y / 2 →
      Disjoint (ball x ε) (ball y ε) :=
  ⟨inferInstance,fun _ _ _ _ _ h => ball_disjoint_ball (by linarith)⟩
abbrev HalfDistanceBalls := @examples_3_2_2_metric

theorem examples_3_2_2_hausdorff [T2Space X] : T1Space X := inferInstance
abbrev HausdorffImpliesFirst := @examples_3_2_2_hausdorff

theorem examples_3_2_2_points : T1Space X ↔ ∀ x : X, IsClosed ({x} : Set X) :=
  ⟨fun _ _ => isClosed_singleton,fun h => ⟨h⟩⟩
abbrev ClosedSingletonCriterion := @examples_3_2_2_points

theorem examples_3_2_2_cofinite :
    T1Space (CofiniteTopology ℕ) ∧ ¬ T2Space (CofiniteTopology ℕ) ∧
      ¬ RegularSpace (CofiniteTopology ℕ) ∧ ¬ NormalSpace (CofiniteTopology ℕ) := by
  have hn : ¬ T2Space (CofiniteTopology ℕ) := by
    intro h
    have hs := (IrreducibleSpace.isIrreducible_univ (CofiniteTopology ℕ)).2.subsingleton
    exact Nat.zero_ne_one (CofiniteTopology.of.injective
      (hs (mem_univ (CofiniteTopology.of 0)) (mem_univ (CofiniteTopology.of 1))))
  exact ⟨inferInstance,hn,fun _ => hn inferInstance,fun _ => hn inferInstance⟩
abbrev CofiniteNaturals := examples_3_2_2_cofinite

theorem p056_l35 (M : Type*) [MetricSpace M] : T4Space M := inferInstance
abbrev MetricNormal := @p056_l35

end Laures.ABasicCourseInTopology.Chapter03
