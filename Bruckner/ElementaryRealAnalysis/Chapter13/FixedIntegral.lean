import Bruckner.ElementaryRealAnalysis.Chapter08.ContinuousIntegral
import Bruckner.ElementaryRealAnalysis.Chapter13.FunctionMetrics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Example 13.81, §13.11.3 and Problem 13.15.2. Both equations use the
tagged integral of Chapter 8. Only the upper limit changes. Projection
extends the integrand to the real line without extending the hypotheses
on the kernel, the unknown function or the inhomogeneous term. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Function Filter
open scoped Topology NNReal

variable {a b : ℝ} (hab : a ≤ b) (c : ℝ) (K : C(Icc a b × Icc a b, ℝ))
  (φ : ContinuousIntervalMaps a b)

def kernelProduct (f : ContinuousIntervalMaps a b) (x : Icc a b) (y : ℝ) : ℝ :=
  K (x, projIcc a b hab y) * f (projIcc a b hab y)

abbrev ExtendedKernelProduct := @kernelProduct

private theorem kernelProductContinuous (f : ContinuousIntervalMaps a b) :
    Continuous (uncurry (kernelProduct hab K f)) := by
  have hp : Continuous fun p : Icc a b × ℝ => projIcc a b hab p.2 :=
    (continuous_projIcc (h := hab)).comp continuous_snd
  exact (K.continuous.comp (continuous_fst.prodMk hp)).mul (f.continuous.comp hp)

private theorem kernelIntegral_iff (f : ContinuousIntervalMaps a b) (x : Icc a b)
    {u : ℝ} (hu : a ≤ u) (I : ℝ) :
    Chapter08.OrientedRiemannIntegral (kernelProduct hab K f x) a u I ↔
      I = ∫ y in a..u, kernelProduct hab K f x y := by
  unfold Chapter08.OrientedRiemannIntegral Chapter08.p492_l15
  rcases hu.lt_or_eq with h | h
  · rw [if_pos h]
    have ht := Chapter08.continuous_hasRiemannIntegral h
      ((kernelProductContinuous hab K f).uncurry_left x).continuousOn
    refine ⟨fun hI => Chapter08.exercise_8_2_2 hI ht, ?_⟩
    rintro rfl
    exact ht
  · subst u
    simp

private theorem continuousKernelFormula (f : ContinuousIntervalMaps a b)
    {u : Icc a b → ℝ} (hu : Continuous u) :
    Continuous fun x => c * (∫ y in a..u x, kernelProduct hab K f x y) + φ x :=
  (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := MeasureTheory.volume) (a₀ := a) (kernelProductContinuous hab K f) hu)).add φ.continuous

def p892_l06 (f : ContinuousIntervalMaps a b) : Prop :=
  ∀ x : Icc a b, ∃ I : ℝ, Chapter08.OrientedRiemannIntegral (kernelProduct hab K f x) a b I ∧
    f x = c * I + φ x

abbrev FredholmSolution := @p892_l06

theorem exercise_13_11_2 (f : ContinuousIntervalMaps a b) :
    Continuous fun x : Icc a b => c * (∫ y in a..b, kernelProduct hab K f x y) + φ x :=
  continuousKernelFormula hab c K φ f (u := fun _ => b) continuous_const

abbrev FredholmFormulaIsContinuous := @exercise_13_11_2

def p892_l13 (f : ContinuousIntervalMaps a b) : ContinuousIntervalMaps a b :=
  ⟨fun x => c * (∫ y in a..b, kernelProduct hab K f x y) + φ x,
    exercise_13_11_2 hab c K φ f⟩

abbrev FredholmOperator := @p892_l13

theorem p899_l27 (f : ContinuousIntervalMaps a b) :
    FredholmSolution hab c K φ f ↔
      ∀ x : Icc a b, f x = c * (∫ y in a..b, kernelProduct hab K f x y) + φ x := by
  unfold FredholmSolution p892_l06
  apply forall_congr'
  intro x
  simp only [kernelIntegral_iff hab K f x hab, exists_eq_left]

abbrev FredholmEquationAsIntervalIntegral := @p899_l27

private theorem equation_iff_fixed (A : ContinuousIntervalMaps a b → ContinuousIntervalMaps a b)
    (f : ContinuousIntervalMaps a b) : (∀ x, f x = A f x) ↔ IsFixedPt A f := by
  change _ ↔ A f = f
  exact ⟨fun h => ContinuousMap.ext fun x => (h x).symm,
    fun h x => congrArg (fun g : ContinuousIntervalMaps a b => g x) h.symm⟩

theorem example_13_81 (f : ContinuousIntervalMaps a b) :
    FredholmSolution hab c K φ f ↔ IsFixedPt (FredholmOperator hab c K φ) f :=
  (p899_l27 hab c K φ f).trans (equation_iff_fixed (FredholmOperator hab c K φ) f)

abbrev FredholmSolutionsAreExactlyFixedPoints := @example_13_81

include hab in
theorem p900_l08 : IsGreatest (range fun z => |K z|) ‖K‖ := by
  let x : Icc a b := ⟨a, le_rfl, hab⟩
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set (Icc a b × Icc a b)).Nonempty from ⟨(x, x), mem_univ _⟩)
    K.continuous.norm.continuousOn
  have h (w : Icc a b × Icc a b) : ‖K w‖ ≤ ‖K z‖ := hz (mem_univ w)
  have he : ‖K‖ = ‖K z‖ :=
    le_antisymm ((K.norm_le (norm_nonneg _)).mpr h) (K.norm_coe_le_norm z)
  rw [he]
  refine ⟨⟨z, (Real.norm_eq_abs _).symm⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  dsimp only
  rw [← Real.norm_eq_abs]
  exact h w

abbrev KernelNormIsMaximumAbsoluteValue := @p900_l08

/- Keep the majorant inside the integral: replacing it by its maximum
at every step would lose the factorial in Note 378. -/
private theorem kernelDifferenceBound (f g : ContinuousIntervalMaps a b) (x : Icc a b)
    {u M : ℝ} (hu : u ∈ Icc a b) (hM : ‖K‖ ≤ M) {D : ℝ → ℝ} (hD : Continuous D)
    (hfg : ∀ y : Icc a b, (y : ℝ) ≤ u → |f y - g y| ≤ D y) :
    |c * (∫ y in a..u, kernelProduct hab K f x y) + φ x -
      (c * (∫ y in a..u, kernelProduct hab K g x y) + φ x)| ≤
        |c| * M * (∫ y in a..u, D y) := by
  have hf := (kernelProductContinuous hab K f).uncurry_left x
  have hg := (kernelProductContinuous hab K g).uncurry_left x
  have hi : |∫ y in a..u, kernelProduct hab K f x y - kernelProduct hab K g x y| ≤
      ∫ y in a..u, M * D y := by
    refine (intervalIntegral.abs_integral_le_integral_abs hu.1).trans
      (intervalIntegral.integral_mono_on hu.1 ((hf.sub hg).abs.intervalIntegrable a u)
        ((continuous_const.mul hD).intervalIntegrable a u) ?_)
    intro y hy
    change |kernelProduct hab K f x y - kernelProduct hab K g x y| ≤ M * D y
    have hy' : y ∈ Icc a b := ⟨hy.1, hy.2.trans hu.2⟩
    have hk : |K (x, ⟨y, hy'⟩)| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact (K.norm_coe_le_norm _).trans hM
    simp only [kernelProduct, projIcc_of_mem hab hy', ← mul_sub, abs_mul]
    exact mul_le_mul hk (hfg ⟨y, hy'⟩ hy.2) (abs_nonneg _) ((norm_nonneg K).trans hM)
  rw [intervalIntegral.integral_const_mul] at hi
  rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
    ← intervalIntegral.integral_sub (hf.intervalIntegrable a u) (hg.intervalIntegrable a u),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg c)

theorem p900_l10 (f g : ContinuousIntervalMaps a b) :
    dist (FredholmOperator hab c K φ f) (FredholmOperator hab c K φ g) ≤
      |c| * ‖K‖ * (b - a) * dist f g := by
  have hba := sub_nonneg.mpr hab
  have hnn : 0 ≤ |c| * ‖K‖ * (b - a) * dist f g := by positivity
  apply (ContinuousMap.dist_le hnn).mpr
  intro x
  have h := kernelDifferenceBound hab c K φ f g x (u := b) ⟨hab, le_rfl⟩ le_rfl
    (D := fun _ => dist f g) continuous_const (fun y _ => by
      rw [← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist y)
  rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc] at h
  rw [Real.dist_eq]
  exact h

abbrev FredholmSupDistanceEstimate := @p900_l10

private theorem contractionOfBound {X : Type*} [MetricSpace X] {A : X → X} {r : ℝ}
    (hr : r < 1) (h : ∀ f g, dist (A f) (A g) ≤ r * dist f g) :
    ContractingWith (Real.toNNReal r) A := by
  refine ⟨Real.toNNReal_lt_one.mpr hr, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  exact (h f g).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal r) dist_nonneg)

theorem p900_l15 (h : |c| * ‖K‖ * (b - a) < 1) :
    ContractingWith (Real.toNNReal (|c| * ‖K‖ * (b - a))) (FredholmOperator hab c K φ) :=
  contractionOfBound h (p900_l10 hab c K φ)

abbrev FredholmContractionByProduct := @p900_l15

theorem p900_l16 (h : |c| < 1 / (‖K‖ * (b - a))) : |c| * ‖K‖ * (b - a) < 1 := by
  rw [mul_assoc]
  exact (lt_div_iff₀ (one_div_pos.mp ((abs_nonneg c).trans_lt h))).mp h

abbrev FredholmReciprocalBoundImpliesProductBound := @p900_l16

theorem p900_l19 (h : |c| * ‖K‖ * (b - a) < 1) :
    ∃ f : ContinuousIntervalMaps a b, FredholmSolution hab c K φ f ∧
      (∀ g, FredholmSolution hab c K φ g → g = f) ∧
      ∀ g, Tendsto (fun n : ℕ => (FredholmOperator hab c K φ)^[n] g) atTop (𝓝 f) := by
  have hc := p900_l15 hab c K φ h
  refine ⟨hc.fixedPoint (FredholmOperator hab c K φ),
    (example_13_81 hab c K φ _).mpr hc.fixedPoint_isFixedPt, ?_, hc.tendsto_iterate_fixedPoint⟩
  exact fun g hg => hc.fixedPoint_unique ((example_13_81 hab c K φ g).mp hg)

abbrev FredholmUniqueSolutionBySuccessiveApproximations := @p900_l19

abbrev p947_l05 {X : Type*} (A : X → X) (n : ℕ) := A^[n]

abbrev PowerOfASelfMap := @p947_l05

theorem exercise_13_15_2_a {X : Type*} [MetricSpace X] [Nonempty X] [CompleteSpace X]
    {A : X → X} {n : ℕ} {q : ℝ≥0} (h : ContractingWith q A^[n]) :
    ∃! x, IsFixedPt A x :=
  ⟨h.fixedPoint A^[n], h.isFixedPt_fixedPoint_iterate, fun _ hx => h.fixedPoint_unique (hx.iterate n)⟩

abbrev ContractingPowerGivesUniqueFixedPoint := @exercise_13_15_2_a

def p947_l10 (f : ContinuousIntervalMaps a b) : Prop :=
  ∀ x : Icc a b, ∃ I : ℝ, Chapter08.OrientedRiemannIntegral (kernelProduct hab K f x) a x I ∧
    f x = c * I + φ x

abbrev VolterraSolution := @p947_l10

def note_378_map (f : ContinuousIntervalMaps a b) : ContinuousIntervalMaps a b :=
  ⟨fun x => c * (∫ y in a..(x : ℝ), kernelProduct hab K f x y) + φ x,
    continuousKernelFormula hab c K φ f (u := fun x => x.val) continuous_subtype_val⟩

abbrev VolterraOperator := @note_378_map

theorem note_378_pointwise {M : ℝ} (hM : ‖K‖ ≤ M) (n : ℕ)
    (f g : ContinuousIntervalMaps a b) (x : Icc a b) :
    |((VolterraOperator hab c K φ)^[n] f) x - ((VolterraOperator hab c K φ)^[n] g) x| ≤
      (|c| * M) ^ n / (n.factorial : ℝ) * dist f g * ((x : ℝ) - a) ^ n := by
  induction n generalizing x with
  | zero =>
    simp only [iterate_zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      one_mul, mul_one, ← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist x
  | succ n ih =>
    let D := fun y : ℝ => (|c| * M) ^ n / (n.factorial : ℝ) * dist f g * (y - a) ^ n
    have hD : Continuous D :=
      continuous_const.mul ((continuous_id.sub continuous_const).pow n)
    have h := kernelDifferenceBound hab c K φ ((VolterraOperator hab c K φ)^[n] f)
      ((VolterraOperator hab c K φ)^[n] g) x x.property hM hD (fun y _ => ih y)
    have hi : (∫ y in a..(x : ℝ), D y) =
        (|c| * M) ^ n / (n.factorial : ℝ) * dist f g *
          (((x : ℝ) - a) ^ (n + 1) / ((n : ℝ) + 1)) := by
      unfold D
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ n) a,
        sub_self, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
    rw [hi] at h
    simp only [iterate_succ_apply']
    refine h.trans_eq ?_
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_add, Nat.cast_one,
      pow_succ (|c| * M), div_eq_mul_inv, mul_inv_rev]
    ring

abbrev VolterraIteratePointwiseEstimate := @note_378_pointwise

theorem note_378_estimate {M : ℝ} (hM : ‖K‖ ≤ M) (n : ℕ)
    (f g : ContinuousIntervalMaps a b) :
    dist ((VolterraOperator hab c K φ)^[n] f) ((VolterraOperator hab c K φ)^[n] g) ≤
      |c| ^ n * M ^ n * (b - a) ^ n / (n.factorial : ℝ) * dist f g := by
  have hM₀ : 0 ≤ M := (norm_nonneg K).trans hM
  have hba := sub_nonneg.mpr hab
  have hnn : 0 ≤ |c| ^ n * M ^ n * (b - a) ^ n / (n.factorial : ℝ) * dist f g := by
    positivity
  apply (ContinuousMap.dist_le hnn).mpr
  intro x
  rw [Real.dist_eq]
  refine (note_378_pointwise hab c K φ hM n f g x).trans ?_
  calc
    _ ≤ (|c| * M) ^ n / (n.factorial : ℝ) * dist f g * (b - a) ^ n :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr x.property.1) (sub_le_sub_right x.property.2 a) n)
        (by positivity)
    _ = _ := by rw [mul_pow]; ring

abbrev VolterraIterateSupDistanceEstimate := @note_378_estimate

theorem note_378 :
    ∃ M : ℝ, 0 < M ∧ ‖K‖ ≤ M ∧ ∃ n : ℕ, 0 < n ∧
      |c| ^ n * M ^ n * (b - a) ^ n / (n.factorial : ℝ) < 1 ∧
      ContractingWith (Real.toNNReal (|c| ^ n * M ^ n * (b - a) ^ n / (n.factorial : ℝ)))
        (VolterraOperator hab c K φ)^[n] := by
  let M := ‖K‖ + 1
  have hM : ‖K‖ ≤ M := le_add_of_nonneg_right zero_le_one
  have hs := FloorSemiring.tendsto_pow_div_factorial_atTop (|c| * M * (b - a))
  obtain ⟨n, hn, hsmall⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and ((tendsto_order.mp hs).2 1 zero_lt_one)).exists
  have h : |c| ^ n * M ^ n * (b - a) ^ n / (n.factorial : ℝ) < 1 := by
    simpa only [mul_pow] using hsmall
  exact ⟨M, add_pos_of_nonneg_of_pos (norm_nonneg K) zero_lt_one, hM, n, hn, h,
    contractionOfBound h (note_378_estimate hab c K φ hM n)⟩

abbrev VolterraHasAContractingPositivePower := @note_378

theorem exercise_13_15_2_b : ∃! f, VolterraSolution hab c K φ f := by
  obtain ⟨_, _, _, _, _, _, h⟩ := note_378 hab c K φ
  refine (existsUnique_congr ?_).mpr (exercise_13_15_2_a h)
  intro f
  refine Iff.trans ?_ (equation_iff_fixed (VolterraOperator hab c K φ) f)
  unfold VolterraSolution p947_l10
  apply forall_congr'
  intro x
  change _ ↔ f x = c * (∫ y in a..(x : ℝ), kernelProduct hab K f x y) + φ x
  simp only [kernelIntegral_iff hab K f x x.property.1, exists_eq_left]

abbrev VolterraEquationHasUniqueContinuousSolution := @exercise_13_15_2_b

end Bruckner.ElementaryRealAnalysis.Chapter13
