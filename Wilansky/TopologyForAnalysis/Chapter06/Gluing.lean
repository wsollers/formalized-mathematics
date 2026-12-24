import Wilansky.TopologyForAnalysis.Chapter06.QuotientTests
import Wilansky.TopologyForAnalysis.Chapter05.Dimension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Metric Topology Function

def wrap (x : Icc (0:ℝ) 1) := AddCircle.homeomorphCircle one_ne_zero (x.val : AddCircle (1:ℝ))
theorem wrapContinuous : Continuous wrap :=
  (AddCircle.homeomorphCircle one_ne_zero).continuous.comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val)
theorem wrapOnto : Surjective wrap := by
  intro y
  obtain ⟨a,rfl⟩ := (AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).surjective y
  obtain ⟨t,member,rfl⟩ := AddCircle.eq_coe_Ico a
  exact ⟨⟨t,Ico_subset_Icc_self member⟩,rfl⟩
theorem example_6_5_1_a : ¬ Chapter05.Homeomorphic (Icc (0:ℝ) 1) (Chapter05.UnitSphere 1) :=
  Chapter05.problem_5_2_4_c
abbrev IntervalNotCircumference := example_6_5_1_a
theorem example_6_5_1_b : IsQuotientMap wrap := theorem_6_5_3 wrapContinuous wrapOnto
abbrev ExponentialIntervalQuotient := example_6_5_1_b
def example_6_5_6 : Quot (AddCircle.EndpointIdent (1:ℝ) 0) ≃ₜ Circle :=
  (AddCircle.homeoIccQuot (1:ℝ) 0).symm.trans (AddCircle.homeomorphCircle one_ne_zero)
abbrev GlueIntervalEndpoints := example_6_5_6

def wrapHalf (t : Ico (0:ℝ) 1) := wrap ⟨t.val,Ico_subset_Icc_self t.property⟩
theorem wrapHalfBijective : Bijective wrapHalf := by
  constructor
  · intro x y same
    apply Subtype.ext
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show x.val ∈ Ico 0 (0+(1:ℝ)) by simpa using x.property)
      (show y.val ∈ Ico 0 (0+(1:ℝ)) by simpa using y.property)).mp
    exact (AddCircle.homeomorphCircle one_ne_zero).injective same
  intro y
  obtain ⟨a,rfl⟩ := (AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).surjective y
  obtain ⟨t,member,rfl⟩ := AddCircle.eq_coe_Ico a
  exact ⟨⟨t,member⟩,rfl⟩
theorem p123_l48 : IsOpenEmbedding (fun x : Ioo (0:ℝ) 1 =>
    wrap ⟨x.val,Ioo_subset_Icc_self x.property⟩) := by
  let angle : ℝ → AddCircle (1:ℝ) := (↑)
  have chart := AddCircle.isLocalHomeomorph_coe (1:ℝ)
  have opened : IsOpenMap (angle ∘ (Subtype.val : Ioo (0:ℝ) 1 → ℝ)) :=
    chart.isOpenMap.comp isOpen_Ioo.isOpenMap_subtype_val
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨(AddCircle.homeomorphCircle one_ne_zero).continuous.comp
    (chart.continuous.comp continuous_subtype_val),?_,
    (AddCircle.homeomorphCircle one_ne_zero).isOpenMap.comp opened⟩
  intro x y same
  have equal : (⟨x.val,Ioo_subset_Ico_self x.property⟩ : Ico (0:ℝ) 1) =
      ⟨y.val,Ioo_subset_Ico_self y.property⟩ := wrapHalfBijective.1 same
  exact Subtype.ext (congrArg (Subtype.val : Ico (0:ℝ) 1 → ℝ) equal)
abbrev InteriorWrappingEmbedding := p123_l48
theorem problem_6_5_9 : Surjective wrapHalf ∧ ¬ IsQuotientMap wrapHalf := by
  refine ⟨wrapHalfBijective.2,fun quotient => ?_⟩
  let e := (problem_6_5_5 quotient wrapHalfBijective.1).homeomorph wrapHalf
  haveI : CompactSpace (Ico (0:ℝ) 1) := e.symm.compactSpace
  have closed := (isCompact_iff_compactSpace.mpr (inferInstance :
    CompactSpace (Ico (0:ℝ) 1))).isClosed
  have full := closed.closure_eq
  rw [closure_Ico zero_ne_one] at full
  exact lt_irrefl (1:ℝ) (show (1:ℝ) ∈ Ico 0 1 by rw [← full]; exact ⟨zero_le_one,le_rfl⟩).2
abbrev HalfOpenRestrictionNotQuotient := problem_6_5_9
theorem example_6_5_1_c : ¬ IsOpenMap wrap := by
  intro opened
  let includeHalf : Ico (0:ℝ) 1 → Icc (0:ℝ) 1 := inclusion Ico_subset_Icc_self
  have embedding : IsOpenEmbedding includeHalf := by
    refine ⟨IsEmbedding.inclusion _,?_⟩
    have identity : range includeHalf = Subtype.val ⁻¹' Iio (1:ℝ) := by
      ext x
      exact ⟨by rintro ⟨t,rfl⟩; exact t.property.2,
        fun member => ⟨⟨x.val,x.property.1,member⟩,rfl⟩⟩
    rw [identity]; exact isOpen_Iio.preimage continuous_subtype_val
  exact problem_6_5_9.2 (theorem_6_5_1 (wrapContinuous.comp embedding.continuous)
    (opened.comp embedding.isOpenMap) wrapHalfBijective.2)
abbrev WrappingNotOpen := example_6_5_1_c
theorem problem_6_5_7_b : IsQuotientMap wrap ∧ IsClosedMap wrap ∧ ¬ IsOpenMap wrap :=
  ⟨example_6_5_1_b,wrapContinuous.isClosedMap,example_6_5_1_c⟩
abbrev ClosedNonopenQuotient := problem_6_5_7_b

abbrev Strip := Icc (-3:ℝ) 3 × Icc (-1:ℝ) 1
def seam (flip : Bool) (a b : Strip) :=
  a.1.val = 3 ∧ b.1.val = -3 ∧ b.2.val = if flip then -a.2.val else a.2.val
def rim (flip : Bool) (a b : Strip) :=
  a.2.val = 1 ∧ b.2.val = -1 ∧ b.1.val = if flip then -a.1.val else a.1.val
abbrev example_6_5_7 := Quot (seam false)
abbrev Cylinder := example_6_5_7
theorem p126_l09 : CompactSpace Cylinder := inferInstance
abbrev CylinderCompact := p126_l09
abbrev example_6_5_8 := Quot (seam true)
abbrev MobiusBand := example_6_5_8
abbrev example_6_5_9 := Quot (fun a b => seam true a b ∨ rim true a b)
abbrev ProjectiveRectangle := example_6_5_9
abbrev problem_6_5_104_def := Quot (fun a b => seam false a b ∨ rim false a b)
abbrev TorusRectangle := problem_6_5_104_def

abbrev Disk := closedBall (0:ℂ) 1
theorem problem_6_5_115 : ∃ f : Disk → Circle, Continuous f ∧ Surjective f := by
  let radius : Disk → Icc (0:ℝ) 1 := fun z => ⟨‖z.val‖,norm_nonneg _,by
    simpa only [dist_zero_right] using (Metric.mem_closedBall.mp z.property)⟩
  have regular : Continuous radius := continuous_subtype_val.norm.subtype_mk _
  have onto : Surjective radius := by
    intro t
    refine ⟨⟨(t.val : ℂ),by simp [Disk,mem_closedBall,abs_of_nonneg t.property.1,t.property.2]⟩,
      Subtype.ext ?_⟩
    simp [radius,abs_of_nonneg t.property.1]
  exact ⟨wrap ∘ radius,wrapContinuous.comp regular,wrapOnto.comp onto⟩
abbrev DiskSurjectsOntoBoundary := problem_6_5_115

end Wilansky.TopologyForAnalysis.Chapter06
