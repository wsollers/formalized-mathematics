import OSearcoid.MetricSpaces.Chapter10.Subsets
import OSearcoid.MetricSpaces.Chapter07.ProperProducts
import OSearcoid.MetricSpaces.Chapter08.Square
import OSearcoid.MetricSpaces.Chapter09.Contractions
import OSearcoid.MetricSpaces.Chapter09.Products
import OSearcoid.MetricSpaces.Chapter09.Growth

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10

open Set Filter Metric Chapter01 Chapter02 Chapter04 Chapter06 Chapter07 Chapter09 Real
open Chapter08 (NonnegativeRay)
open scoped Topology

theorem theorem_10_5_1 {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*}
    [∀ i, MetricSpace (E i)] [∀ i, Nonempty (E i)]
    {d : (∀ i, E i) → (∀ i, E i) → ℝ} (conserving : definition_1_6_2 d) :
    completeFor conserving.1.toSpace ↔ ∀ i, CompleteSpace (E i) := p139_l10 conserving
abbrev ConservingFiniteProductsDetectCompletenessOfEveryFactor := @theorem_10_5_1

def completeAndProper {X : Type*} (metric : MetricSpace X) :=
  letI := metric
  (CompleteSpace X ∧ definition_7_11_2 X) ∧
    ∀ S : Set X, IsClosed S → CompleteSpace S ∧ definition_7_11_2 S

theorem fromNearest {X : Type*} {metric : MetricSpace X} (nearest : nearestFor metric) :
    completeAndProper metric := by
  letI := metric
  refine ⟨⟨example_10_2_4 nearest, nearest⟩, fun S closed => ?_⟩
  have inherited := (theorem_7_12_1 nearest S).mpr closed
  exact ⟨example_10_2_4 inherited, inherited⟩

theorem example_10_5_2_real {n : ℕ} [NeZero n] {d : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (conserving : definition_1_6_2 (X := fun _ : Fin n => ℝ) d) :
    completeAndProper conserving.1.toSpace :=
  fromNearest ((theorem_7_13_1 conserving).mpr fun _ => example_7_11_3)
abbrev RealTuplesAndClosedPartsAreCompleteAndProper := @example_10_5_2_real

theorem example_10_5_2_complex {n : ℕ} [NeZero n] {d : (Fin n → ℂ) → (Fin n → ℂ) → ℝ}
    (conserving : definition_1_6_2 (X := fun _ : Fin n => ℂ) d) :
    completeAndProper conserving.1.toSpace :=
  fromNearest ((theorem_7_13_1 conserving).mpr fun _ => theorem_7_11_1_i.mpr inferInstance)
abbrev ComplexTuplesAndClosedPartsAreCompleteAndProper := @example_10_5_2_complex

def p186_l23 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ ≃ (Fin n × Fin n → ℝ) where
  toFun entries index := entries index.1 index.2
  invFun entries := Matrix.of fun i j => entries (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
abbrev SquareMatrixEntryCoordinates := p186_l23

theorem example_10_5_2_matrix {n : ℕ} [NeZero n]
    {d : (Fin n × Fin n → ℝ) → (Fin n × Fin n → ℝ) → ℝ}
    (conserving : definition_1_6_2 (X := fun _ : Fin n × Fin n => ℝ) d) :
    completeAndProper conserving.1.toSpace :=
  fromNearest ((theorem_7_13_1 conserving).mpr fun _ => example_7_11_3)
abbrev RealSquareArraysAndClosedPartsAreCompleteAndProper := @example_10_5_2_matrix

theorem p186_l34 : Continuous exp ∧ range exp = Ioi 0 ∧ 0 ∉ range exp ∧ ¬ IsComplete (range exp) := by
  rw [Real.range_exp]
  refine ⟨Real.continuous_exp, rfl, by simp, fun complete => ?_⟩
  exact lt_irrefl (0 : ℝ) (complete.isClosed.mem_of_tendsto example_6_1_7
    (Eventually.of_forall fun n => (reciprocalBounds n).1))
abbrev ExponentialHasIncompletePositiveRange := p186_l34

theorem theorem_10_6_1 {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X]
    (map : X ≃ Y) (continuous : Continuous map) (back : UniformContinuous map.symm) :
    CompleteSpace Y := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro sequence cauchy
  obtain ⟨limit, converges⟩ := cauchySeq_tendsto_of_complete (back.comp_cauchySeq cauchy)
  exact ⟨map limit, by simpa [Function.comp_def] using (continuous.tendsto limit).comp converges⟩
abbrev ContinuousBijectionWithUniformInversePreservesCompleteness := @theorem_10_6_1

def expHeight (x : NonnegativeRay) := exp x.val
theorem heightInjective : Function.Injective expHeight :=
  Real.exp_injective.comp Subtype.val_injective

def p187_l19 := MetricSpace.induced expHeight heightInjective (inferInstance : MetricSpace ℝ)
abbrev ExponentialRayMetric := p187_l19

theorem p187_l23 (a b : NonnegativeRay) : dist a b ≤ p187_l19.dist a b := by
  have ordered (x y : NonnegativeRay) (less : x.val < y.val) :
      y.val - x.val ≤ exp y.val - exp x.val := by
    have slope := (lt_div_iff₀ (sub_pos.mpr less)).mp (exercise_9_1 less)
    nlinarith [one_le_exp_iff.mpr x.property]
  change |a.val - b.val| ≤ |exp a.val - exp b.val|
  rcases lt_trichotomy a.val b.val with less | equal | greater
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr less), abs_sub_comm (exp a.val)]
    exact (ordered a b less).trans (le_abs_self _)
  · have same : a = b := Subtype.ext equal
    subst b
    simp
  rw [abs_of_pos (sub_pos.mpr greater)]
  exact (ordered b a greater).trans (le_abs_self _)
abbrev InverseIdentityOnTheExponentialRayIsNonexpansive := p187_l23

theorem p187_l21 (x : NonnegativeRay) (ε : ℝ) (positive : 0 < ε) :
    ∃ δ > 0, ∀ y, dist y x < δ → p187_l19.dist y x < ε :=
  Metric.continuous_iff.mp (Real.continuous_exp.comp continuous_subtype_val) x ε positive
abbrev IdentityIntoTheExponentialRayIsContinuous := p187_l21

theorem example_10_6_2 : CompleteSpace NonnegativeRay ∧ completeFor p187_l19 := by
  refine ⟨isClosed_Ici.isComplete.completeSpace_coe, ?_⟩
  have image : range expHeight = Ici 1 := by
    rw [show expHeight = exp ∘ (Subtype.val : NonnegativeRay → ℝ) from rfl, range_comp,
      Subtype.range_coe, Real.image_exp_Ici, Real.exp_zero]
  letI := p187_l19
  exact (p183_l33 (MetricSpace.isometry_induced expHeight heightInjective)).mpr
    (image.symm ▸ isClosed_Ici.isComplete)
abbrev BothUsualAndExponentialNonnegativeRaysAreComplete := example_10_6_2

private theorem inducedSequenceCriteria {X Y : Type*} [MetricSpace Y] (f : X → Y)
    (injective : Function.Injective f) (sequence : ℕ → X) :
    (cauchyFor (MetricSpace.induced f injective inferInstance) sequence ↔
      CauchySeq (f ∘ sequence)) ∧
    ∀ z, convergesFor (MetricSpace.induced f injective inferInstance) sequence z ↔
      Tendsto (f ∘ sequence) atTop (𝓝 (f z)) := by
  letI := MetricSpace.induced f injective (inferInstance : MetricSpace Y)
  have copy : Isometry f := MetricSpace.isometry_induced f injective
  refine ⟨?_, fun z => copy.tendsto_nhds_iff (g := sequence) (a := atTop) (b := z)⟩
  change CauchySeq sequence ↔ CauchySeq (f ∘ sequence)
  simp only [Metric.cauchySeq_iff, Function.comp_apply, copy.dist_eq]

theorem exercise_10_4 :
    (∀ sequence : ℕ → NonnegativeRay, CauchySeq sequence ↔ cauchyFor p187_l19 sequence) ∧
    (∀ x : NonnegativeRay, ∀ ε > 0, ∃ δ > 0, ∀ y, dist y x < δ → p187_l19.dist y x < ε) ∧
    ¬ (∀ ε > 0, ∃ δ > 0, ∀ x y : NonnegativeRay, dist x y < δ → p187_l19.dist x y < ε) := by
  refine ⟨fun sequence => ?_, p187_l21, ?_⟩
  · have criterion : cauchyFor p187_l19 sequence ↔ CauchySeq (expHeight ∘ sequence) :=
      (inducedSequenceCriteria expHeight heightInjective sequence).1
    rw [criterion]
    constructor
    · intro cauchy
      obtain ⟨x, converges⟩ := (theorem_10_2_1_iii _).mp example_10_6_2.1 sequence cauchy
      exact (((Real.continuous_exp.comp continuous_subtype_val).tendsto x).comp converges).cauchySeq
    intro cauchy
    exact Metric.cauchySeq_iff.mpr fun ε positive => by
      obtain ⟨N, near⟩ := Metric.cauchySeq_iff.mp cauchy ε positive
      exact ⟨N, fun m hm n hn => (p187_l23 _ _).trans_lt (near m hm n hn)⟩
  intro uniform
  obtain ⟨δ, positive, controls⟩ := uniform 1 zero_lt_one
  obtain ⟨gap, above, small⟩ := exists_between (lt_min positive zero_lt_one)
  have below := small.trans_le (min_le_right _ _)
  have negative := Real.log_neg above below
  obtain ⟨distance, jump⟩ := p165_l18 ⟨above,below⟩
  have near := controls ⟨gap - log gap, mem_Ici.mpr (sub_nonneg.mpr (negative.trans above).le)⟩
    ⟨-log gap, mem_Ici.mpr (neg_nonneg.mpr negative.le)⟩
    (distance.trans_lt (small.trans_le (min_le_left _ _)))
  exact (jump.trans_le (le_abs_self _)).not_ge near.le
abbrev IdenticalCauchySequencesDoNotForceUniformContinuityOfIdentity := exercise_10_4

def inversion : UpperRay ≃ₜ Ioc (0 : ℝ) 1 where
  toFun x := ⟨x.val⁻¹, inv_pos.mpr (zero_lt_one.trans_le x.property),
    inv_le_one_of_one_le₀ x.property⟩
  invFun y := ⟨y.val⁻¹, (one_le_inv₀ y.property.1).mpr y.property.2⟩
  left_inv _ := Subtype.ext (inv_inv _)
  right_inv _ := Subtype.ext (inv_inv _)
  continuous_toFun := (continuous_subtype_val.inv₀
    (fun x : UpperRay => (zero_lt_one.trans_le x.property).ne')).subtype_mk _
  continuous_invFun := (continuous_subtype_val.inv₀
    (fun y : Ioc (0 : ℝ) 1 => y.property.1.ne')).subtype_mk _

def p187_l30 := MetricSpace.induced inversion inversion.injective inferInstance
abbrev InverseDistanceOnTheClosedUpperRay := p187_l30

def countingRay (n : ℕ) : UpperRay := ⟨n + 1, by simp⟩

theorem p187_l31 : cauchyFor p187_l30 countingRay ∧
    ¬ ∃ limit, convergesFor p187_l30 countingRay limit := by
  have reciprocalImage : inversion ∘ countingRay = intervalReciprocal := by
    funext n; apply Subtype.ext
    change ((n : ℝ) + 1)⁻¹ = 1 / _
    rw [one_div]
  have criteria := inducedSequenceCriteria inversion inversion.injective countingRay
  rw [reciprocalImage] at criteria
  constructor
  · exact criteria.1.mpr example_6_8_5.1
  rintro ⟨z,limit⟩
  exact example_6_8_5.2 ⟨inversion z, (criteria.2 z).mp limit⟩
abbrev CountingSequenceIsCauchyButDivergesInInverseDistance := p187_l31

theorem example_10_6_3 : CompleteSpace UpperRay ∧ ¬ completeFor p187_l30 ∧
    underlyingTopology p187_l30 = (inferInstance : TopologicalSpace UpperRay) := by
  refine ⟨isClosed_Ici.isComplete.completeSpace_coe, ?_, inversion.isInducing.eq_induced.symm⟩
  letI := p187_l30
  exact fun complete => p187_l31.2 ((theorem_10_2_1_iii _).mp complete countingRay p187_l31.1)
abbrev HomeomorphicMetricsOnTheUpperRayDisagreeOnCompleteness := example_10_6_3

def oneRay : (Fin 1 → UpperRay) ≃ₜ UpperRay where
  toFun x := x 0
  invFun x _ := x
  left_inv x := funext fun i => congrArg x (Subsingleton.elim 0 i)
  right_inv _ := rfl
  continuous_toFun := continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_id

def oneRayMetric := MetricSpace.induced oneRay oneRay.injective p187_l30

private theorem completeForInducedEquiv {X Y : Type*} (map : X ≃ Y) (space : MetricSpace Y) :
    completeFor (MetricSpace.induced map map.injective space) ↔ completeFor space := by
  letI := space
  letI := MetricSpace.induced map map.injective space
  have copy : Isometry map := MetricSpace.isometry_induced map map.injective
  exact copy.isUniformInducing.completeSpace_congr map.surjective

theorem exercise_10_3 : CompleteSpace UpperRay ∧
    definition_4_5_2_metric (X := fun _ : Fin 1 => UpperRay) oneRayMetric ∧
    ¬ completeFor oneRayMetric := by
  refine ⟨example_10_6_3.1, ?_, ?_⟩
  · have same : underlyingTopology oneRayMetric =
        (inferInstance : TopologicalSpace (Fin 1 → UpperRay)) := by
      change TopologicalSpace.induced oneRay (underlyingTopology p187_l30) = _
      rw [example_10_6_3.2.2]
      exact oneRay.induced_eq
    change {S | @IsOpen _ (underlyingTopology oneRayMetric) S} = _
    rw [same]
    exact Set.ext fun W => (boxTopology W).symm
  exact fun complete => example_10_6_3.2.1
    ((completeForInducedEquiv oneRay.toEquiv p187_l30).mp complete)
abbrev OneCompleteFactorCanHaveAnIncompleteProductMetric := exercise_10_3

theorem exercise_10_6 : ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ ¬ IsComplete (range f) := by
  let f := fun x : ℝ => 1 / (|x| + 1)
  refine ⟨f, LipschitzWith.of_dist_le_mul fun x y => ?_, fun complete => ?_⟩
  · simp only [f, Real.dist_eq, NNReal.coe_one, one_mul]
    rw [div_sub_div _ _ (by positivity) (by positivity), abs_div,
      abs_of_pos (by positivity : 0 < (|x| + 1) * (|y| + 1)), div_le_iff₀ (by positivity)]
    simp only [one_mul,mul_one,add_sub_add_right_eq_sub]
    refine (abs_abs_sub_abs_le_abs_sub y x).trans ?_
    rw [abs_sub_comm y x]
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
  have member : (0 : ℝ) ∈ range f := complete.isClosed.mem_of_tendsto example_6_1_7
    (Eventually.of_forall fun n => ⟨(n : ℝ), by simp [f, reciprocal]⟩)
  obtain ⟨x, zero⟩ := member
  exact (show 0 < f x by unfold f; positivity).ne' zero
abbrev ReciprocalOfOnePlusAbsoluteValueHasIncompleteLipschitzImage := exercise_10_6

end OSearcoid.MetricSpaces.Chapter10
