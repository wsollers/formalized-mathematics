import Zorich.MathematicalAnalysis2.Chapter09.CompletionExistence
import Zorich.MathematicalAnalysis2.Chapter09.RiemannIncompleteness
import Mathlib.MeasureTheory.Function.ContinuousMapDense

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction
open Zorich.MathematicalAnalysis1.Chapter06

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

-- PDF 44:36–40. Definition 5′ alone still admits the identity
-- of the rationals, which is excluded by Definition 4.
theorem remark_9_5_1_obstruction :
    definition_9_5_5_prime ℚ ℚ ∧ ¬ ∃ i : ℚ → ℚ, definition_9_5_4 i := by
  refine ⟨p043_l23.mpr ⟨id,proposition_9_5_1_obstruction.1⟩,?_⟩
  rintro ⟨_,_,complete,_⟩
  exact example_9_5_7 complete

theorem remark_9_5_1_corrected :
    (definition_9_5_5_prime X Y ∧ CompleteSpace Y) ↔ ∃ i : X → Y, definition_9_5_4 i := by
  rw [p043_l23]
  constructor
  · rintro ⟨⟨i,dense⟩,complete⟩
    exact ⟨i,(p041_l32 i).mpr ⟨dense,complete⟩⟩
  rintro ⟨i,minimal⟩
  obtain ⟨dense,complete⟩ := (p041_l32 i).mp minimal
  exact ⟨⟨i,dense⟩,complete⟩

-- In any complete space containing the source, its closure gives
-- another completion. Proposition 1 compares it with the given one.
theorem p044_l38 {i : X → Y} {j : X → Z} (first : CompleteExtension i)
    (second : Isometry j) [CompleteSpace Z] :
    ∃ f : Y → Z, Isometry f ∧ (∀ x, f (i x) = j x) ∧ range f = closure (range j) := by
  let k : X → closure (range j) := inclusion subset_closure ∘ rangeFactorization j
  have dense : DenseRange k :=
    ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
      rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
  have preserves : Isometry k := isometry_iff_dist_eq.mpr fun x y => second.dist_eq x y
  have closed : CompleteExtension k :=
    ⟨⟨preserves,dense⟩,isClosed_closure.isComplete.completeSpace_coe⟩
  obtain ⟨e,fixes⟩ := p042_l42 first closed
  refine ⟨fun y => (e y).val,isometry_subtype_coe.comp e.isometry,
    fun x => congrArg Subtype.val (fixes x),?_⟩
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    exact (e y).property
  intro member
  obtain ⟨y,eq⟩ := e.surjective ⟨z,member⟩
  exact ⟨y,congrArg Subtype.val eq⟩

-- PDF 44:41–45. Cantor's construction fixes the rational line.
theorem remark_9_5_2 :
    ∃ e : p043_l39 ℚ ≃ᵢ ℝ, ∀ q : ℚ, e (p044_l06 q) = q :=
  p042_l42 ⟨⟨p044_l12 ℚ,p044_l19 ℚ⟩,p044_l27 ℚ⟩ p041_l26

-- PDF 44:46–48. Both spaces identify functions equal almost
-- everywhere on the interval, including at the two endpoints.
namespace IntegralCompletion

variable {a b : ℝ}

abbrev LebesgueClasses (a b : ℝ) := ℝ →₁[volume.restrict (Icc a b)] ℝ

lemma integrable (ab : a < b) (f : RiemannRepresentative a b) :
    Integrable f.val (volume.restrict (Icc a b)) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ab.le).mp (bridge f.property).1

def inclusion (ab : a < b) : RiemannClasses a b → LebesgueClasses a b :=
  Quotient.lift (fun f => (integrable ab f).toL1 f.val) (by
    intro f g same
    apply Lp.ext
    exact (integrable ab f).coeFn_toL1.trans
      (EventuallyEq.trans same (integrable ab g).coeFn_toL1.symm))

theorem distance (ab : a < b) (F G : RiemannClasses a b) :
    dist (inclusion ab F) (inclusion ab G) = p021_l21 a b 1 F G := by
  refine Quotient.inductionOn₂ F G fun f g => ?_
  change dist ((integrable ab f).toL1 f.val) ((integrable ab g).toL1 g.val) =
    p020_l40 a b 1 f.val g.val
  rw [L1.dist_eq_integral_dist,(p021_l06 _ _ _ _).1,intervalIntegral.integral_of_le ab.le,
    ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [(integrable ab f).coeFn_toL1,(integrable ab g).coeFn_toL1] with t hf hg
  rw [hf,hg,Real.dist_eq]

-- Every bounded continuous function on the line restricts to
-- a Riemann-integrable function. Its class is unchanged by inclusion.
theorem dense (ab : a < b) : DenseRange (inclusion ab) := by
  let μ := volume.restrict (Icc a b)
  letI : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have approximation : DenseRange
      (BoundedContinuousFunction.toLp 1 μ ℝ : (ℝ →ᵇ ℝ) →L[ℝ] LebesgueClasses a b) :=
    BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ ENNReal.one_ne_top
  apply approximation.mono
  rintro _ ⟨f,rfl⟩
  let g : RiemannRepresentative a b := ⟨f,corollary_6_1_1 ab f.continuous.continuousOn⟩
  refine ⟨Quotient.mk (p021_l19 a b) g,?_⟩
  apply Lp.ext
  exact (integrable ab g).coeFn_toL1.trans
    (BoundedContinuousFunction.coeFn_toLp 1 μ ℝ f).symm

end IntegralCompletion

theorem remark_9_5_3 {a b : ℝ} (ab : a < b) :
    letI : MetricSpace (RiemannClasses a b) := (example_9_1_9 a b (p := 1) le_rfl).toMetricSpace
    CompleteExtension (IntegralCompletion.inclusion ab) := by
  letI := (example_9_1_9 a b (p := 1) le_rfl).toMetricSpace
  exact ⟨⟨isometry_iff_dist_eq.mpr (IntegralCompletion.distance ab),IntegralCompletion.dense ab⟩,
    inferInstance⟩

abbrev DenseCopyNeedNotBeComplete := @remark_9_5_1_obstruction
abbrev MinimalCompletionByDenseCopy := @remark_9_5_1_corrected
abbrev CompletionInsideEveryCompleteExtension := @p044_l38
abbrev CantorRealLine := @remark_9_5_2
abbrev LebesgueCompletionOfRiemannClasses := @remark_9_5_3

end
end Zorich.MathematicalAnalysis2.Chapter09
