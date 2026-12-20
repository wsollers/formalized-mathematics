import Laures.ABasicCourseInTopology.Chapter01.OpenSets
import Mathlib.Topology.Instances.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter01
open Set Filter Topology Real

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem definition_1_3_1 (S : Set X) : IsClosed S ↔ IsOpen Sᶜ := isOpen_compl_iff.symm
abbrev ClosedByComplement := @definition_1_3_1

theorem p021_l33 : IsClopen (∅ : Set X) ∧ IsClopen (univ : Set X) :=
  ⟨isClopen_empty, isClopen_univ⟩
abbrev UniversalClopens := @p021_l33

abbrev rationals := range ((↑) : ℚ → ℝ)

theorem p021_l35 : ¬ IsOpen rationals ∧ ¬ IsClosed rationals := by
  have h : Dense rationalsᶜ := dense_irrational
  constructor
  · intro ho
    have he := ho.isClosed_compl.closure_eq.symm.trans h.closure_eq
    have hz : (0 : ℝ) ∈ rationalsᶜ := he.symm ▸ mem_univ _
    exact hz ⟨0,by simp⟩
  · intro hc
    have hd : Dense rationals := Rat.denseRange_cast
    have he := hc.closure_eq.symm.trans hd.closure_eq
    obtain ⟨x,hx⟩ := h.nonempty
    exact hx (he.symm ▸ mem_univ _)
abbrev RationalsNeither := p021_l35

theorem remark_1_3_2 {ι κ : Type*} [Finite κ] (S : ι → Set X) (T : κ → Set X)
    (hs : ∀ i, IsClosed (S i)) (ht : ∀ i, IsClosed (T i)) :
    IsClosed (⋂ i, S i) ∧ IsClosed (⋃ i, T i) :=
  ⟨isClosed_iInter hs, isClosed_iUnion_of_finite ht⟩
abbrev ClosedFamilyLaws := @remark_1_3_2

theorem p021_l37 {ι : Type*} (S : ι → Set X) :
    (⋃ i, S i)ᶜ = (⋂ i, (S i)ᶜ) ∧ (⋂ i, S i)ᶜ = ⋃ i, (S i)ᶜ :=
  ⟨compl_iUnion S, compl_iInter S⟩
abbrev IndexedDeMorgan := @p021_l37

theorem remark_1_3_3 (f : X → Y) :
    Continuous f ↔ ∀ S, IsClosed S → IsClosed (f ⁻¹' S) := continuous_iff_isClosed
abbrev ClosedPreimageCriterion := @remark_1_3_3

abbrev p022_l09 := @TopologicalSpace.ofClosed
abbrev TopologyFromClosedSets := @p022_l09

theorem definition_1_3_4 (S : Set X) :
    closure S = ⋂₀ {U | IsClosed U ∧ S ⊆ U} ∧ IsClosed (closure S) ∧
    S ⊆ closure S ∧ (Dense S ↔ closure S = univ) :=
  ⟨rfl, isClosed_closure, subset_closure, dense_iff_closure_eq⟩
abbrev ClosureAndDensity := @definition_1_3_4

theorem example_1_3_5_reciprocal :
    let S := range (fun n : ℕ => (1 : ℝ) / (n + 1))
    closure S = insert 0 S ∧ ∀ A, IsClosed A → S ⊆ A → (0 : ℝ) ∈ A := by
  let u (n : ℕ) := (1 : ℝ) / (n + 1)
  have ht : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz (A : Set ℝ) (ha : IsClosed A) (hs : range u ⊆ A) : (0 : ℝ) ∈ A :=
    ha.mem_of_tendsto ht (Eventually.of_forall fun n => hs ⟨n,rfl⟩)
  exact ⟨subset_antisymm (closure_minimal (subset_insert _ _) ht.isCompact_insert_range.isClosed)
    (insert_subset (hz _ isClosed_closure subset_closure) subset_closure), hz⟩
abbrev PositiveReciprocalClosure := example_1_3_5_reciprocal

theorem example_1_3_5_interval : closure (Ico (0 : ℝ) 1) = Icc 0 1 :=
  closure_Ico zero_ne_one
abbrev HalfOpenUnitClosure := example_1_3_5_interval

theorem example_1_3_5_dense : Dense rationals := Rat.denseRange_cast
abbrev RationalDensity := example_1_3_5_dense

theorem remark_1_3_6 (S : Set X) :
    (IsClosed S ↔ closure S = S) ∧ closure (closure S) = closure S :=
  ⟨closure_eq_iff_isClosed.symm, closure_closure⟩
abbrev FixedClosedSets := @remark_1_3_6

theorem definition_1_3_7 (S : Set X) :
    interior S = (closure Sᶜ)ᶜ ∧ frontier S = closure S \ interior S :=
  ⟨interior_eq_compl_closure_compl,rfl⟩
abbrev InteriorAndRelativeBoundary := @definition_1_3_7

theorem remark_1_3_8 (S : Set X) :
    IsGreatest {U : Set X | IsOpen U ∧ U ⊆ S} (interior S) :=
  ⟨⟨isOpen_interior,interior_subset⟩, fun _ h => interior_maximal h.2 h.1⟩
abbrev LargestOpenPart := @remark_1_3_8

theorem example_1_3_9_rational : frontier rationals = univ := by
  have h : Dense rationalsᶜ := dense_irrational
  rw [frontier_eq_closure_inter_closure, h.closure_eq, example_1_3_5_dense.closure_eq, inter_univ]
abbrev RationalFrontier := example_1_3_9_rational

theorem example_1_3_9_bounded {a b : ℝ} (h : a < b) :
    frontier (Ioo a b) = {a,b} ∧ frontier (Ioc a b) = {a,b} ∧
    frontier (Ico a b) = {a,b} ∧ frontier (Icc a b) = {a,b} :=
  ⟨frontier_Ioo h, frontier_Ioc h, frontier_Ico h, frontier_Icc h.le⟩
abbrev IntervalFrontiers := @example_1_3_9_bounded

theorem example_1_3_9_unbounded (a : ℝ) :
    frontier (Iio a) = {a} ∧ frontier (Iic a) = {a} ∧
    frontier (Ioi a) = {a} ∧ frontier (Ici a) = {a} ∧ frontier (univ : Set ℝ) = ∅ :=
  ⟨frontier_Iio, frontier_Iic, frontier_Ioi, frontier_Ici, frontier_univ⟩
abbrev RayFrontiers := example_1_3_9_unbounded

abbrev definition_1_3_10_closed (f : X → Y) := Continuous f ∧ IsClosedMap f
abbrev ContinuousClosedMap := @definition_1_3_10_closed
abbrev definition_1_3_10_open (f : X → Y) := Continuous f ∧ IsOpenMap f
abbrev ContinuousOpenMap := @definition_1_3_10_open

theorem example_1_3_11_id :
    Continuous (id : ℝ → ℝ) ∧ IsClosedMap (id : ℝ → ℝ) ∧ IsOpenMap (id : ℝ → ℝ) :=
  ⟨continuous_id, fun S h => by simpa using h, fun S h => by simpa using h⟩
abbrev IdentityBoth := example_1_3_11_id

theorem example_1_3_11_constant :
    let f := fun _ : ℝ => (0 : ℝ)
    Continuous f ∧ IsClosedMap f ∧ ¬ IsOpenMap f := by
  refine ⟨continuous_const,isClosedMap_const, fun h => example_1_2_4_real 0 ?_⟩
  simpa using h univ isOpen_univ
abbrev ZeroOnlyClosed := example_1_3_11_constant

theorem example_1_3_11_arctan :
    Continuous arctan ∧ ¬ IsClosedMap arctan ∧ IsOpenMap arctan := by
  refine ⟨continuous_arctan, fun h => ?_, ?_⟩
  · have hc : IsClosed (range arctan) := by simpa using h univ isClosed_univ
    obtain ⟨x,hx⟩ := hc.mem_of_tendsto (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
      (Eventually.of_forall fun x => mem_range_self x)
    exact (arctan_lt_pi_div_two x).ne hx
  · exact isOpen_Ioo.isOpenMap_subtype_val.comp tanOrderIso.toHomeomorph.symm.isOpenMap
abbrev ArctangentOnlyOpen := example_1_3_11_arctan

theorem example_1_3_11_fold :
    let f := fun x => |arctan x|
    Continuous f ∧ ¬ IsClosedMap f ∧ ¬ IsOpenMap f := by
  let f := fun x => |arctan x|
  refine ⟨continuous_arctan.abs, fun h => ?_, fun h => ?_⟩
  · have hc : IsClosed (range f) := by simpa [f] using h univ isClosed_univ
    have ht : Tendsto f atTop (𝓝 (π/2)) := by
      simpa [f, abs_of_pos (half_pos pi_pos)] using
        (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).abs
    obtain ⟨x,hx⟩ := hc.mem_of_tendsto ht (Eventually.of_forall fun x => mem_range_self x)
    exact (abs_lt.mpr (arctan_mem_Ioo x)).ne hx
  · have ho : IsOpen (range f) := by simpa [f] using h univ isOpen_univ
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho 0 ⟨0,by simp [f]⟩
    obtain ⟨x,hx⟩ := hs (show -r/2 ∈ Metric.ball (0 : ℝ) r by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith)
    have hn : 0 ≤ f x := abs_nonneg _
    linarith
abbrev FoldedArctangentNeither := example_1_3_11_fold

def p023_l19 (M : Set X) := {x | ∀ U ∈ 𝓝 x, (U ∩ M).Nonempty}
abbrev AdherentPoints := @p023_l19

theorem p023_l21 (M : Set X) :
    p023_l19 M = closure M ∧ M ⊆ p023_l19 M ∧ IsClosed (p023_l19 M) ∧
    ∀ A, IsClosed A → M ⊆ A → p023_l19 M ⊆ A := by
  have he : p023_l19 M = closure M := Set.ext fun _ => mem_closure_iff_nhds.symm
  rw [he]
  exact ⟨rfl,subset_closure,isClosed_closure,fun _ ha hs => closure_minimal hs ha⟩
abbrev AdherenceEqualsClosure := @p023_l21

theorem figure_1_4 {M : Set X} {x : X} (h : x ∈ frontier M) : x ∈ p023_l19 M := by
  rw [(p023_l21 M).1]
  exact frontier_subset_closure h
abbrev BoundaryImpliesAdherence := @figure_1_4

end Laures.ABasicCourseInTopology.Chapter01
