import Bruckner.ElementaryRealAnalysis.Chapter01.ChallengesCompleteField
import Bruckner.ElementaryRealAnalysis.Chapter01.OrderStructure
import Bruckner.ElementaryRealAnalysis.Chapter08.ContinuousIntegral
import Bruckner.ElementaryRealAnalysis.Chapter11.FunctionSpaces
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.Order.ProjIcc

/-! §13.1. Algebra, order and distance on the reals and on C[0,1]. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set Chapter08
open scoped Topology

abbrev p816_l10 := @Chapter01.exercise_1_11_3

abbrev CompleteOrderedFieldsHaveTheSameRealStructure := @p816_l10

theorem exercise_13_1_1_a (x y z : ℝ) : |x - z| ≤ |x - y| + |y - z| := by
  simpa only [Real.dist_eq] using dist_triangle x y z

abbrev OrderedRealDistanceTriangle := exercise_13_1_1_a

theorem exercise_13_1_1_b {u v : ℕ → ℝ} {a b : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun k => u k + v k) atTop (𝓝 (a + b)) := hu.add hv

abbrev AdditionRespectsMetricLimits := @exercise_13_1_1_b

theorem exercise_13_1_1_c {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ n : ℕ, 0 < n ∧ y < n * x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (y / x)
  exact ⟨n, by exact_mod_cast (div_pos hy hx).trans hn, (div_lt_iff₀ hx).mp hn⟩

abbrev PositiveMultiplesEventuallyExceedAnyPositiveBound := @exercise_13_1_1_c

abbrev exercise_13_1_1_d := Chapter01.exercise_1_4_2

abbrev PositiveCountingNumberDoesNotExceedItsSquare := exercise_13_1_1_d

theorem exercise_13_1_1_e {u v : ℕ → ℝ} {a : ℝ} (hu : Tendsto u atTop (𝓝 a))
    (h : ∀ k, u k ≤ v k ∧ v k ≤ a) : Tendsto v atTop (𝓝 a) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hu tendsto_const_nhds
    (fun k => (h k).1) (fun k => (h k).2)

abbrev OrderSqueezePreservesTheMetricLimit := @exercise_13_1_1_e

theorem exercise_13_1_1_f {E : Set ℝ} (hne : E.Nonempty) (hb : BddAbove E) :
    ∃ x, IsLUB E x := ⟨_, isLUB_csSup hne hb⟩

abbrev RealOrderSupremumExists := @exercise_13_1_1_f

abbrev p816_l17 := C(Icc (0 : ℝ) 1, ℝ)

abbrev UnitIntervalFunctions := p816_l17

private def coordinate : UnitIntervalFunctions := ⟨Subtype.val, continuous_subtype_val⟩

theorem p816_l18 : ∃ f : UnitIntervalFunctions, f ≠ 0 ∧ ¬ ∃ g, f * g = 1 := by
  refine ⟨coordinate, fun h => ?_, ?_⟩
  · have he := DFunLike.congr_fun h ⟨1, by simp⟩
    exact one_ne_zero (α := ℝ) he
  · rintro ⟨g, hg⟩
    have he := DFunLike.congr_fun hg ⟨0, by simp⟩
    change (0 : ℝ) * g ⟨0, by simp⟩ = 1 at he
    simp at he

abbrev PointwiseContinuousFunctionsDoNotFormAField := p816_l18

theorem exercise_13_1_2_a : Nonempty (Module ℝ UnitIntervalFunctions) :=
  (Chapter11.exercise_11_1_4 0 1).1

abbrev ContinuousUnitIntervalVectorSpace := exercise_13_1_2_a

theorem exercise_13_1_2_b (f g h : UnitIntervalFunctions) : f * (g * h) = f * g * h :=
  (mul_assoc _ _ _).symm

abbrev ContinuousFunctionMultiplicationAssociates := exercise_13_1_2_b

theorem exercise_13_1_2_c (f g h : UnitIntervalFunctions) : f * (g + h) = f * g + f * h :=
  mul_add _ _ _

abbrev ContinuousFunctionMultiplicationDistributes := exercise_13_1_2_c

theorem exercise_13_1_2_d (f g : UnitIntervalFunctions) (c : ℝ) :
    (c • f) * g = c • (f * g) := smul_mul_assoc _ _ _

abbrev ScalarsCommuteWithFunctionMultiplication := exercise_13_1_2_d

theorem note_288 (c : ℝ) (f : UnitIntervalFunctions) :
    c • f = ContinuousMap.const _ c * f := by ext x; rfl

abbrev ScalarActionIsMultiplicationByAConstantFunction := note_288

theorem note_288_nonunital :
    ∃ m : ℝ → ℝ → ℝ, (∀ x y z, m x (m y z) = m (m x y) z) ∧
      (∀ x y z, m x (y + z) = m x y + m x z) ∧
      (∀ c x y : ℝ, m (c • x) y = c • m x y) ∧
      ¬ ∃ e : ℝ, ∀ x : ℝ, m e x = (1 : ℝ) • x := by
  refine ⟨fun _ _ => 0, fun _ _ _ => rfl, by simp, by simp, ?_⟩
  rintro ⟨e, he⟩
  simpa using he 1

abbrev ZeroProductCannotRepresentTheIdentityScalar := note_288_nonunital

theorem exercise_13_1_3_a (f : UnitIntervalFunctions) : f ≤ f := le_rfl

abbrev PointwiseComparisonIsReflexive := exercise_13_1_3_a

theorem exercise_13_1_3_b {f g : UnitIntervalFunctions} (h : f ≤ g) (k : g ≤ f) :
    f = g := le_antisymm h k

abbrev PointwiseComparisonIsAntisymmetric := @exercise_13_1_3_b

theorem exercise_13_1_3_c {f g h : UnitIntervalFunctions} (hfg : f ≤ g) (hgh : g ≤ h) :
    f ≤ h := hfg.trans hgh

abbrev PointwiseComparisonIsTransitive := @exercise_13_1_3_c

theorem exercise_13_1_3 (f g h : UnitIntervalFunctions) :
    (f ≤ g ↔ ∀ x, f x ≤ g x) ∧ f ≤ f ∧ (f ≤ g → g ≤ f → f = g) ∧
      (f ≤ g → g ≤ h → f ≤ h) :=
  ⟨ContinuousMap.le_def, exercise_13_1_3_a f, exercise_13_1_3_b, exercise_13_1_3_c⟩

abbrev PointwiseComparisonIsAPartialOrder := exercise_13_1_3

theorem p816_l19 (f g : UnitIntervalFunctions) :
    f ≤ g ↔ ∀ x : Icc (0 : ℝ) 1, (x : ℝ) ∈ Ioo (0 : ℝ) 1 → f x ≤ g x := by
  refine ⟨fun h x _ => h x, fun h x => ?_⟩
  let P := projIcc (0 : ℝ) 1 zero_le_one
  have hp : Continuous P := continuous_projIcc
  have hi : ∀ y ∈ Ioo (0 : ℝ) 1, (f ∘ P) y ≤ (g ∘ P) y :=
    fun y hy => h (P y) (by simpa [P, projIcc_of_mem _ (Ioo_subset_Icc_self hy)] using hy)
  have hx : (x : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact x.property
  simpa [P, projIcc_of_mem _ x.property] using
    le_on_closure hi (f.continuous.comp hp).continuousOn (g.continuous.comp hp).continuousOn hx

abbrev InteriorPointwiseOrderExtendsToBothEndpoints := p816_l19

theorem p817_l04 : ∃ f g : UnitIntervalFunctions, ¬ f ≤ g ∧ ¬ g ≤ f := by
  refine ⟨coordinate, ContinuousMap.const _ (1 / 2 : ℝ), fun h => ?_, fun h => ?_⟩
  · have he : (1 : ℝ) ≤ 1 / 2 := h ⟨1, by simp⟩
    norm_num at he
  · have he : (1 : ℝ) / 2 ≤ 0 := h ⟨0, by simp⟩
    norm_num at he

abbrev ContinuousPointwiseOrderIsNotTotal := p817_l04

def note_289 (f g : UnitIntervalFunctions) : Prop :=
  f ≤ g ∧ ∃ u : ℝ → ℝ, DifferentiableOn ℝ u (Icc 0 1) ∧ ∀ x : Icc (0 : ℝ) 1,
    u x = g x - f x

abbrev NonnegativeDifferentiableDifference := note_289

theorem exercise_13_1_4 :
    (∀ f, note_289 f f) ∧ (∀ f g, note_289 f g → note_289 g f → f = g) ∧
    (∀ f g h, note_289 f g → note_289 g h → note_289 f h) ∧
    ∃ f g : UnitIntervalFunctions, f ≤ g ∧ ¬ note_289 f g := by
  refine ⟨fun f => ⟨le_rfl, fun _ => 0, differentiableOn_const _, by simp⟩,
    fun _ _ h k => le_antisymm h.1 k.1, ?_, ?_⟩
  · rintro f g h ⟨hfg, u, hu, eu⟩ ⟨hgh, v, hv, ev⟩
    refine ⟨hfg.trans hgh, v + u, hv.add hu, fun x => ?_⟩
    rw [Pi.add_apply, ev, eu, sub_add_sub_cancel]
  · let g : UnitIntervalFunctions := ⟨fun x => |(x : ℝ) - 1 / 2|, by fun_prop⟩
    refine ⟨0, g, fun x => abs_nonneg _, ?_⟩
    rintro ⟨_, u, hu, he⟩
    have hs : Icc (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    have hd : DifferentiableAt ℝ (fun x : ℝ => |x - 1 / 2|) (1 / 2) := by
      apply (hu.differentiableAt hs).congr_of_eventuallyEq
      filter_upwards [hs] with x hx
      simpa [g] using (he ⟨x, hx⟩).symm
    have h : DifferentiableAt ℝ (fun t : ℝ => t + 1 / 2) 0 := by fun_prop
    apply not_differentiableAt_abs_zero
    simpa [Function.comp_def] using (show DifferentiableAt ℝ (fun x : ℝ => |x - 1 / 2|)
      (0 + 1 / 2) by simpa using hd).comp 0 h

abbrev DifferentiableDifferenceOrderIsStrictlyFinerAsACondition := exercise_13_1_4

theorem exercise_13_1_5 :
    ∃ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧
      HasRiemannIntegral f 0 1 (1 / 2) ∧ HasRiemannIntegral g 0 1 (1 / 2) ∧
      ¬ EqOn f g (Icc 0 1) := by
  refine ⟨id, fun _ => 1 / 2, continuousOn_id, continuousOn_const, ?_, ?_, fun h => ?_⟩
  · have hi := continuous_hasRiemannIntegral (a := 0) (b := 1) zero_lt_one
      (continuousOn_id (α := ℝ))
    simpa [id, integral_id] using hi
  · have hi := continuous_hasRiemannIntegral (a := 0) (b := 1) zero_lt_one
      (continuousOn_const (c := (1 / 2 : ℝ)))
    simpa [intervalIntegral.integral_const] using hi
  · have he : (0 : ℝ) = 1 / 2 := h (left_mem_Icc.mpr zero_le_one)
    norm_num at he

abbrev EqualIntegralsDoNotForcePointwiseEquality := exercise_13_1_5

theorem exercise_13_1_6 (A B C : Set ℝ) :
    A ⊆ A ∧ (A ⊆ B → B ⊆ A → A = B) ∧ (A ⊆ B → B ⊆ C → A ⊆ C) :=
  ⟨Subset.rfl, Subset.antisymm, Subset.trans⟩

abbrev InclusionPartiallyOrdersRealSets := exercise_13_1_6

end Bruckner.ElementaryRealAnalysis.Chapter13
