import Bridger.RealAnalysisConstructive.Chapter06.Quotients
import Bridger.RealAnalysisConstructive.Chapter05.Transforms
import Bridger.RealAnalysisConstructive.Chapter05.Oscillations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Real

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Real Filter Topology Chapter04 Chapter05 ProbabilityTheory
variable {f g F G : ℝ → ℝ} {a b c x : ℝ}

theorem proposition_6_5_1 {S : Set ℝ} (s : OrdConnected S) (m : S ⊆ Icc a b)
    {l r : ℝ} (o : l ≤ r) (u : UC f S) (v : UD g G (Icc l r)) (k : MapsTo g (Icc l r) S) :
    area (fun t => f (g t)*G t) l r = area f (g l) (g r) := by
  obtain ⟨M,_,h⟩ := p193_l33 u m
  have D := proposition_6_2_5 (theorem_6_3_1 s u (k (left_mem_Icc.mpr o))) v k
    ⟨M+1,fun t i => by linarith [h t i]⟩ (compactBound (proposition_6_1_11 v))
  simpa [Function.comp_def,areaSelf] using
    corollary_6_3_6 ordConnected_Icc D (left_mem_Icc.mpr o) (right_mem_Icc.mpr o)

theorem example_6_5_2_corrected :
    area (fun x => log x^3/x) 2 3 = area (fun u => u^3) (log 2) (log 3) ∧
    area (fun u => u^3) (log 2) (log 3) = (log 3^4-log 2^4)/4 := by
  have o : (2:ℝ) ≤ 3 := by norm_num
  have v := restrictD (proposition_6_1_15 (show (0:ℝ)<2 by norm_num)) (show Icc (2:ℝ) 3 ⊆ Ici 2 from fun _ j => j.1)
  constructor
  · simpa only [mul_one_div] using proposition_6_5_1 ordConnected_Icc (Subset.rfl (s := Icc (log 2) (log 3)))
      o (contUC (f := fun u => u^3) (by fun_prop)) v (fun t i =>
        ⟨log_le_log (by norm_num) i.1,log_le_log (by linarith [i.1]) i.2⟩)
  · have l := log_le_log (by norm_num) o
    rw [areaEq l (by fun_prop),integral_pow]; norm_num

theorem example_6_5_2_counterexample :
    area (fun x => log x^3/x) 2 3 ≠ (log 3^3-log 2^3)/3 := by
  rw [example_6_5_2_corrected.1,example_6_5_2_corrected.2]
  have i : (0.693:ℝ) < log 2 := by linarith [log_two_gt_d9]
  have j : log 2 < 0.694 := by linarith [log_two_lt_d9]
  have k : 1.098 < log 3 := by linarith [log_three_gt_d9]
  have l : log 3 < 1.099 := by linarith [log_three_lt_d9]
  apply ne_of_lt
  linarith [pow_le_pow_left₀ (by norm_num) i.le 4,pow_le_pow_left₀ (by linarith) j.le 3,
    pow_le_pow_left₀ (by norm_num) k.le 3,pow_le_pow_left₀ (by linarith) l.le 4]

theorem proposition_6_5_3 (o : a ≤ b) (u : UD f F (Icc a b)) (v : UD g G (Icc a b)) :
    area (fun x => f x*G x) a b = f b*g b-f a*g a-area (fun x => F x*g x) a b := by
  have L := corollary_6_3_6 ordConnected_Icc (mulD u v) (left_mem_Icc.mpr o) (right_mem_Icc.mpr o)
  try dsimp only
  rw [areaAdd (f := fun x => F x*g x) (g := fun x => f x*G x) o ((ucCont (proposition_6_1_11 u)).mul (continuousD v))
    ((continuousD u).mul (ucCont (proposition_6_1_11 v)))] at L
  linarith

theorem corollary_6_5_4 (o : a ≤ b) (u : UD f F (Icc a b)) (v : UD g G (Icc a b))
    (i : f a = 0) (j : f b = 0) :
    area (fun x => f x*G x) a b = -area (fun x => F x*g x) a b := by
  simp [proposition_6_5_3 o u v,i,j]

theorem example_6_5_5 (p : 0 < x) : log x = area (fun t => 1/t) 1 x := by
  simpa using (corollary_6_3_6 ordConnected_Ici (proposition_6_1_15 (lt_min one_pos p))
    (mem_Ici.mpr (min_le_left _ _)) (mem_Ici.mpr (min_le_right _ _))).symm

def example_6_5_6 (x : ℝ) := x*√(1-x^2)/2+area (fun t => √(1-t^2)) x 1

theorem p229_l42 (i : x ∈ Icc (-1) 1) : example_6_5_6 x = arccos x/2 := by
  have o := arccos_nonneg x
  have l := proposition_6_5_1 ordConnected_Icc (Subset.rfl (s := Icc (-1) 1)) o
    (contUC (f := fun t => √(1-t^2)) (by fun_prop))
    (restrictD summary_6_2_11_2 (subset_univ _)) (fun t _ => ⟨neg_one_le_cos t,cos_le_one t⟩)
  rw [areaCongr o (by fun_prop) (g := fun t => -(sin t^2)) (fun t j => by
    rw [← sin_eq_sqrt_one_sub_cos_sq j.1 (j.2.trans (arccos_le_pi x))]; ring),
    areaEq o (by fun_prop),intervalIntegral.integral_neg,integral_sin_sq,cos_zero,sin_zero,
    cos_arccos i.1 i.2,sin_arccos,areaFlip] at l
  unfold example_6_5_6; linarith

theorem p229_l56_counterexample : 2*example_6_5_6 (-1) = π ∧ example_6_5_6 1 = 0 ∧
    ¬ StrictMonoOn example_6_5_6 (Icc (-1) 1) := by
  have i : (-1:ℝ) ∈ Icc (-1) 1 := by norm_num
  have j : (1:ℝ) ∈ Icc (-1) 1 := by norm_num
  simp only [p229_l42 i,p229_l42 j,arccos_neg_one,arccos_one] at *
  exact ⟨by ring,by ring,fun h => by
    have A := h i j (by norm_num); rw [p229_l42 i,p229_l42 j,arccos_neg_one,arccos_one] at A
    linarith [pi_pos]⟩

theorem p229_l56_corrected : StrictAntiOn example_6_5_6 (Icc (-1) 1) ∧ cos π = -1 ∧
    ∀ θ ∈ Icc 0 π, example_6_5_6 (cos θ) = θ/2 ∧ sin θ = √(1-cos θ^2) := by
  refine ⟨fun x i y j o => ?_,cos_pi,fun θ t => ⟨?_,sin_eq_sqrt_one_sub_cos_sq t.1 t.2⟩⟩
  · rw [p229_l42 i,p229_l42 j]; exact div_lt_div_of_pos_right (strictAntiOn_arccos i j o) (by norm_num)
  · rw [p229_l42 ⟨neg_one_le_cos θ,cos_le_one θ⟩,arccos_cos t.1 t.2]

theorem example_6_5_7_atan (x : ℝ) : arctan x = area (fun t => 1/(1+t^2)) 0 x := by
  rw [areaEqUnordered (by fun_prop (disch := intros; positivity))]
  simp [one_div,integral_inv_one_add_sq]

theorem example_6_5_7_asin (k : x ∈ Ioo (-1) 1) :
    arcsin x = area (fun t => 1/√(1-t^2)) 0 x := by
  have S := ordConnected_Ioo.uIcc_subset (show (0:ℝ) ∈ Ioo (-1) 1 by norm_num) k
  have D := compactD (a := min 0 x) (b := max 0 x)
    (fun t i => hasDerivAt_arcsin (S i).1.ne' (S i).2.ne)
    (continuousOn_const.div (by fun_prop) (fun t i => (sqrt_pos.mpr
      (by nlinarith [(S i).1,(S i).2] : 0 < 1-t^2)).ne'))
  simpa using (corollary_6_3_6 ordConnected_Icc D left_mem_uIcc right_mem_uIcc).symm

theorem example_6_5_8 (x : ℝ) :
    gaussianReal 0 1 (Iic x) = ENNReal.ofReal ((1/√(2*π))*(∫ t in Iic x, exp (-t^2/2))) := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero,← MeasureTheory.integral_const_mul]
  simp [gaussianPDFReal,one_div]

def p230_l25 (f : ℝ → ℝ → ℝ) (a b x : ℝ) := area (f x) a b

abbrev IntegralSubstitution := @proposition_6_5_1
abbrev LogCubicSubstitution := @example_6_5_2_corrected
abbrev CubicPrimitiveMismatch := @example_6_5_2_counterexample
abbrev IntegrationByParts := @proposition_6_5_3
abbrev PartsVanishingBoundary := @corollary_6_5_4
abbrev IntegralLogarithm := @example_6_5_5
abbrev SectorArea := @example_6_5_6
abbrev SectorAngle := @p229_l42
abbrev SectorOrderFailure := @p229_l56_counterexample
abbrev SectorCosine := @p229_l56_corrected
abbrev IntegralArctangent := @example_6_5_7_atan
abbrev IntegralArcsine := @example_6_5_7_asin
abbrev StandardNormalCumulative := @example_6_5_8
abbrev ParameterIntegral := @p230_l25

end
end Bridger.RealAnalysisConstructive.Chapter06
