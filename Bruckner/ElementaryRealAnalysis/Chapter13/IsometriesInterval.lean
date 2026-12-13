import Bruckner.ElementaryRealAnalysis.Chapter13.Isometries
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.IntermediateValue

/-! Exercise 13.6.53. A one-field copy lets the ordinary metric and the
metric induced by `f` coexist without changing the instance on `[0,1]`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set TopologicalSpace

local notation "U" => Icc (0 : ℝ) 1

structure RegradedInterval (f : U → ℝ) (strict : StrictMono f) where
  point : U

variable {f : U → ℝ} (hf : StrictMono f)

private theorem regradingInjective :
    Function.Injective (fun x : RegradedInterval f hf => f x.point) := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact congrArg RegradedInterval.mk (hf.injective h)

instance : MetricSpace (RegradedInterval f hf) :=
  MetricSpace.induced _ (regradingInjective hf) inferInstance

private def regradingEquiv : RegradedInterval f hf ≃ᵢ range f :=
  IsometryEquiv.mk' (fun x => ⟨f x.point, x.point, rfl⟩)
    (fun y => ⟨y.property.choose⟩) (fun y => Subtype.ext y.property.choose_spec)
    (fun _ _ => rfl)

theorem p868_l04 :
    (∀ x y : RegradedInterval f hf, dist x y = |f x.point - f y.point|) ∧
    ∃ e : RegradedInterval f hf ≃ᵢ range f, ∀ x, (e x).val = f x.point :=
  ⟨fun _ _ => Real.dist_eq _ _, regradingEquiv hf, fun _ => rfl⟩

abbrev IncreasingFunctionMetricIsTheImageMetric := @p868_l04

theorem exercise_13_6_53_a :
    Nonempty (U ≃ₜ RegradedInterval f hf) ↔ Continuous f := by
  letI : PreconnectedSpace U := Subtype.preconnectedSpace isPreconnected_Icc
  constructor
  · rintro ⟨e⟩
    let h := e.trans (regradingEquiv hf).toHomeomorph
    have hr : IsPreconnected (range f) := by
      have hc := isPreconnected_range (continuous_subtype_val.comp h.continuous)
      simpa only [range_comp, h.surjective.range_eq, image_univ, Subtype.range_coe] using hc
    letI : OrdConnected (range f) := hr.ordConnected
    exact continuous_subtype_val.comp (hf.orderIso f).continuous
  · intro hc
    letI : OrdConnected (range f) := (isPreconnected_range hc).ordConnected
    exact ⟨(hf.orderIso f).toHomeomorph.trans (regradingEquiv hf).symm.toHomeomorph⟩

abbrev RegradedUnitIntervalHomeomorphicExactlyForContinuousFunctions := @exercise_13_6_53_a

private def leftEnd : U := ⟨0, le_rfl, zero_le_one⟩
private def rightEnd : U := ⟨1, zero_le_one, le_rfl⟩

include hf in
private theorem regradedRange (hc : Continuous f) :
    range f = Icc (f leftEnd) (f rightEnd) := by
  letI : PreconnectedSpace U := Subtype.preconnectedSpace isPreconnected_Icc
  refine Subset.antisymm ?_ ((isPreconnected_range hc).Icc_subset
    (mem_range_self leftEnd) (mem_range_self rightEnd))
  rintro _ ⟨x, rfl⟩
  exact ⟨hf.monotone (show leftEnd ≤ x from x.property.1),
    hf.monotone (show x ≤ rightEnd from x.property.2)⟩

theorem exercise_13_6_53_b :
    Nonempty (U ≃ᵢ RegradedInterval f hf) ↔ Continuous f ∧
      f ⟨1, zero_le_one, le_rfl⟩ - f ⟨0, le_rfl, zero_le_one⟩ = 1 := by
  change _ ↔ Continuous f ∧ f rightEnd - f leftEnd = 1
  constructor
  · rintro ⟨e⟩
    have hc := (exercise_13_6_53_a hf).mp ⟨e.toHomeomorph⟩
    have hd := isometricSubspacesDiam (e.trans (regradingEquiv hf))
    rw [regradedRange hf hc, Real.diam_Icc zero_le_one, sub_zero,
      Real.diam_Icc (hf.monotone (show leftEnd ≤ rightEnd from zero_le_one))] at hd
    exact ⟨hc, hd.symm⟩
  · rintro ⟨hc, hlen⟩
    have he : Nonempty (U ≃ᵢ range f) := by
      rw [regradedRange hf hc]
      refine ⟨IsometryEquiv.mk'
        (fun x => ⟨x.val + f leftEnd, by constructor <;> linarith [x.property.1, x.property.2]⟩)
        (fun y => ⟨y.val - f leftEnd, by constructor <;> linarith [y.property.1, y.property.2]⟩)
        (fun y => Subtype.ext (sub_add_cancel _ _))
        (isometry_iff_dist_eq.mpr fun x y => dist_add_right x.val y.val (f leftEnd))⟩
    exact he.map fun e => e.trans (regradingEquiv hf).symm

abbrev RegradedUnitIntervalIsometricExactlyForContinuousUnitRise := @exercise_13_6_53_b

theorem exercise_13_6_53_c (D : Type*) [TopologicalSpace D] [DiscreteTopology D] :
    ¬ Nonempty (RegradedInterval f hf ≃ₜ D) := by
  rintro ⟨e⟩
  let h := (regradingEquiv hf).symm.toHomeomorph.trans e
  letI : SeparableSpace D := h.surjective.denseRange.separableSpace h.continuous
  letI : Countable D := separableSpace_iff_countable.mp inferInstance
  have hinj : Function.Injective (fun x : U => e ⟨x⟩) := by
    intro x y hxy
    exact congrArg RegradedInterval.point (e.injective hxy)
  have hcount : (Icc (0 : ℝ) 1).Countable := countable_coe_iff.mp hinj.countable
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real zero_lt_one] at hcount
  exact Cardinal.aleph0_lt_continuum.not_ge hcount

abbrev NoRegradedIntervalIsHomeomorphicToADiscreteSpace := @exercise_13_6_53_c

end Bruckner.ElementaryRealAnalysis.Chapter13
