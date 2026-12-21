import Vasudeva.MetricSpaces.Chapter02.Derived
import Mathlib.Topology.UniformSpace.UniformEmbedding

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set Metric Chapter01
variable {X : Type*} [MetricSpace X] {Y : Set X}

theorem p085_l42 (Y : Set X) (inhabited : Y.Nonempty) :
    Chapter01.definition_1_2_1 (fun x y : Y => dist (x : X) y) := p035_l24 Y inhabited
abbrev RestrictedMetric := @p085_l42

def horizontal := {z : ℂ | z.im = 0}
def axisSegment := {z : ℂ | z.im = 0 ∧ z.re ∈ Ioo 0 1}

theorem p086_l04 : IsClosed horizontal ∧
    IsOpen ((Subtype.val : horizontal → ℂ) ⁻¹' axisSegment) ∧
    interior axisSegment = ∅ ∧ ¬IsOpen axisSegment := by
  have empty : interior axisSegment = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z inside
    obtain ⟨r, positive, fits⟩ := (definition_2_1_12 _ _).mp inside
    have flat := (show z ∈ axisSegment from interior_subset inside).1
    have near : z + (r/2 : ℝ) * Complex.I ∈ ball z r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos positive)]
      linarith
    have also := (fits near).1
    simp [flat] at also
    linarith
  have trace : (Subtype.val : horizontal → ℂ) ⁻¹' axisSegment =
      (fun z : horizontal => z.val.re) ⁻¹' Ioo 0 1 := by
    ext z
    exact ⟨fun member => member.2, fun member => ⟨z.property, member⟩⟩
  refine ⟨isClosed_eq Complex.continuous_im continuous_const,
    by rw [trace]; exact isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_subtype_val),
    empty, fun opened => ?_⟩
  have member : (1/2 : ℂ) ∈ axisSegment := by norm_num [axisSegment]
  rw [← opened.interior_eq, empty] at member
  exact member
abbrev RelativelyOpenAxisSegment := p086_l04

theorem p086_l03 :
    IsClosed (univ : Set (Ioo (0 : ℝ) 1)) ∧
    ¬IsClosed ((Subtype.val : Ioo (0 : ℝ) 1 → ℝ) '' univ) := by
  refine ⟨isClosed_univ, ?_⟩
  rw [image_univ, Subtype.range_coe]
  intro closed
  have equality := closed.closure_eq
  rw [closure_Ioo zero_ne_one] at equality
  exact lt_irrefl (0 : ℝ) (show (0 : ℝ) ∈ Ioo 0 1 by
    rw [← equality]; exact ⟨le_rfl, zero_le_one⟩).1
abbrev RelativelyClosedNonclosedImage := p086_l03

theorem lemma_2_2_1 (z : Y) (r : ℝ) :
    (Subtype.val : Y → X) '' ball z r = ball (z : X) r ∩ Y := by
  ext x
  constructor
  · rintro ⟨y, inside, rfl⟩
    exact ⟨inside, y.property⟩
  · rintro ⟨inside, belongs⟩
    exact ⟨⟨x, belongs⟩, inside, rfl⟩
abbrev RelativeBall := @lemma_2_2_1

def corner := {z : ℂ | z.re ∈ Ioc 0 1 ∧ z.im ∈ Ico 0 1 ∧ 1 ≤ z.re^2 + z.im^2}
theorem figure_2_6 :
    ball (⟨1, by norm_num [corner]⟩ : corner) (Real.sqrt 2) = univ := by
  refine eq_univ_of_forall fun z => ?_
  change dist (z.val) 1 < Real.sqrt 2
  obtain ⟨⟨positive, cap⟩, ⟨nonnegative, small⟩, _⟩ := z.property
  rw [dist_eq_norm, Complex.norm_def, Real.sqrt_lt_sqrt_iff (Complex.normSq_nonneg _)]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, sub_zero]
  nlinarith
abbrev CornerBallCoversSubspace := figure_2_6

theorem theorem_2_2_2_i (Z : Set Y) :
    IsOpen Z ↔ ∃ U : Set X, IsOpen U ∧ Subtype.val ⁻¹' U = Z := isOpen_induced_iff
abbrev RelativeOpenTrace := @theorem_2_2_2_i
theorem theorem_2_2_2_ii (Z : Set Y) :
    IsClosed Z ↔ ∃ F : Set X, IsClosed F ∧ Subtype.val ⁻¹' F = Z := isClosed_induced_iff
abbrev RelativeClosedTrace := @theorem_2_2_2_ii

theorem proposition_2_2_3_i (Y : Set X) :
    IsOpenMap (Subtype.val : Y → X) ↔ IsOpen Y := by
  refine ⟨fun sends => ?_, IsOpen.isOpenMap_subtype_val⟩
  simpa using sends univ isOpen_univ
abbrev OpenSubspaceTransfer := @proposition_2_2_3_i
theorem proposition_2_2_3_ii (Y : Set X) :
    IsClosedMap (Subtype.val : Y → X) ↔ IsClosed Y := by
  refine ⟨fun sends => ?_, IsClosed.isClosedMap_subtype_val⟩
  simpa using sends univ isClosed_univ
abbrev ClosedSubspaceTransfer := @proposition_2_2_3_ii

theorem proposition_2_2_4 (Z : Set Y) :
    closure Z = Subtype.val ⁻¹' closure ((Subtype.val : Y → X) '' Z) :=
  Set.ext fun _ => closure_subtype
abbrev RelativeClosure := @proposition_2_2_4

theorem p088_l34 (Z : Set Y) (x : Y) :
    x ∈ derivedSet Z ↔ (x : X) ∈ derivedSet ((Subtype.val : Y → X) '' Z) := by
  rw [definition_2_1_17, definition_2_1_17]
  constructor
  · intro frequent r positive
    obtain ⟨y, member, different, near⟩ := frequent r positive
    exact ⟨_, ⟨y, member, rfl⟩, fun equal => different (Subtype.ext equal), near⟩
  · intro frequent r positive
    obtain ⟨_, ⟨y, member, rfl⟩, different, near⟩ := frequent r positive
    exact ⟨y, member, fun equal => different (congrArg Subtype.val equal), near⟩
abbrev IntrinsicAccumulation := @p088_l34

theorem p088_l36 (Y : Set X) : CompleteSpace Y ↔ IsComplete Y :=
  completeSpace_coe_iff_isComplete
abbrev IntrinsicCompleteness := @p088_l36
theorem proposition_2_2_5 (complete : CompleteSpace Y) : IsClosed Y :=
  (completeSpace_coe_iff_isComplete.mp complete).isClosed
abbrev CompleteSubspacesClosed := @proposition_2_2_5
theorem proposition_2_2_6 [CompleteSpace X] (closed : IsClosed Y) : CompleteSpace Y :=
  completeSpace_coe_iff_isComplete.mpr closed.isComplete
abbrev ClosedSubspacesComplete := @proposition_2_2_6

end Vasudeva.MetricSpaces.Chapter02
