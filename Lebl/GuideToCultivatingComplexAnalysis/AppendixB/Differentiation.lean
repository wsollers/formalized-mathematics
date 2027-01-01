import Lebl.GuideToCultivatingComplexAnalysis.AppendixB.Uniform
import Lebl.BasicAnalysis1.Chapter06.Corners
import Lebl.BasicAnalysis1.Chapter07.Compact

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixB
open Lebl.BasicAnalysis1 Chapter06 Chapter07 Set Filter
open scoped Topology Real

abbrev example_B_1_14 := example_6_2_8
abbrev OscillatoryDerivatives := example_B_1_14

def damped (x : ℝ) := x^2*Real.sin x⁻¹

theorem dampedSlope (x : ℝ) : HasDerivAt damped (deriv damped x) x := by
  apply DifferentiableAt.hasDerivAt
  rcases eq_or_ne x 0 with rfl|h
  · apply HasDerivAt.differentiableAt (f' := 0)
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have b : (fun h : ℝ => h^2) =o[𝓝 0] fun h => h := by
      simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two
    apply Asymptotics.IsBigO.trans_isLittleO _ b
    exact Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h => by
      simpa [damped,abs_mul] using mul_le_of_le_one_right (sq_nonneg h) (Real.abs_sin_le_one _))
  · unfold damped
    exact (differentiableAt_id.pow 2).mul (differentiableAt_inv h).sin

theorem dampedJump : ¬ContinuousWithinAt (deriv damped) (Icc (-1) 1) 0 := by
  intro c
  have c := c.continuousAt (Icc_mem_nhds (by norm_num) zero_lt_one)
  have z : Tendsto (fun n : ℕ => ((n:ℝ)*(2*π))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have w : Tendsto (fun n : ℕ => (((n:ℝ)+1/2)*(2*π))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const (by positivity))
  have d {x : ℝ} (h : x ≠ 0) (s : Real.sin x⁻¹ = 0) : deriv damped x = -Real.cos x⁻¹ := by
    have k := ((hasDerivAt_id' x).fun_pow 2).fun_mul (hasDerivAt_inv h).sin
    have e := k.deriv
    change deriv damped x = _ at e
    rw [e,s]; field_simp; ring
  have a := tendsto_nhds_unique (c.tendsto.comp z) (tendsto_const_nhds (x := (-1:ℝ)) |>.congr'
    ((eventually_gt_atTop 0).mono fun n hn => by
      have p : (0:ℝ) < n := Nat.cast_pos.mpr hn
      have s : Real.sin (n*(2*π)) = 0 := by simpa using Real.sin_add_nat_mul_two_pi 0 n
      rw [Function.comp_apply,d (by positivity) (by rw [inv_inv,s]),inv_inv,
        Real.cos_nat_mul_two_pi]))
  have b := tendsto_nhds_unique (c.tendsto.comp w) (tendsto_const_nhds (x := (1:ℝ)) |>.congr'
    (Eventually.of_forall fun n => by
      have e : ((n:ℝ)+1/2)*(2*π) = π+n*(2*π) := by ring
      rw [Function.comp_apply,d (by positivity)
        (by rw [inv_inv,e,Real.sin_add_nat_mul_two_pi,Real.sin_pi]),inv_inv,e,
        Real.cos_add_nat_mul_two_pi,Real.cos_pi,neg_neg]))
  linarith

theorem p272_l20_counterexample :
    ∃ (F D : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
      (∀ n, Chapter04.DerivativesOn (F n) (D n) (Icc (-1) 1)) ∧
      Chapter02.conv (fun n => F n 0) ∧ UC D g (Icc (-1) 1) ∧
      ¬∃ f, UC F f (Icc (-1) 1) ∧ Chapter05.COne f g (-1) 1 :=
  ⟨fun _ => damped,fun _ => deriv damped,deriv damped,
    fun _ x _ => (dampedSlope x).hasDerivWithinAt,⟨_,tendsto_const_nhds⟩,
    Metric.tendstoUniformlyOn_iff.mpr fun e p => Eventually.of_forall fun _ _ _ => by simpa using p,
    fun ⟨_,_,k⟩ => dampedJump (k.2 0 (by norm_num))⟩
abbrev DiscontinuousDerivativeOfConstantSequenceLimit := p272_l20_counterexample
abbrev p272_l20_corrected := @p239_l24_corrected
abbrev DifferentiateWithoutDerivativeContinuity := @p272_l20_corrected
abbrev theorem_B_1_15 := @theorem_6_2_10
abbrev AnchoredConvergenceOfPrimitives := @theorem_B_1_15
abbrev p272_l28 := @p240_l03
abbrev RecoverFunctionFromAnchor := @p272_l28
abbrev p272_l37 := @p240_l15
abbrev PassToTheOrientedIntegral := @p272_l37
abbrev p273_l03 := @p240_l32
abbrev AnchoredUniformError := @p273_l03
abbrev p273_l101 := @p240_l135
abbrev UnboundedIntervalPointwiseVersion := @p273_l101
abbrev p273_l102 := p240_l136
abbrev LinearFailureOnTheLine := p273_l102

variable {a b : ℝ}

def jetDistance {e : a ≤ b} (u v : Jet a b e) :=
  ‖u.val.1-v.val.1‖ + ‖u.val.2-v.val.2‖

abbrev p273_l106 := @exercise_7_1_12
abbrev SumDistanceOnDerivativeGraphs := @p273_l106

private theorem liftLimit (e : a ≤ b) {u : ℕ → Segment a b} {v : Segment a b}
    (t : SeqLim u v) : UC (fun n => stretch e (u n)) (stretch e v) (Icc a b) := by
  refine p229_l35.mpr fun ε he => ?_
  obtain ⟨N,h⟩ := Metric.tendsto_atTop.mp t ε he
  refine ⟨N,fun n hn x hx => ?_⟩
  have k := (u n - v).norm_coe_le_norm (projIcc a b e x)
  simp only [dist_eq_norm] at h
  simpa only [stretch,ContinuousMap.sub_apply,Real.norm_eq_abs] using k.trans_lt (h n hn)

theorem example_B_1_16 (e : a < b) (u : ℕ → Jet a b e.le) (k : CauchyBy jetDistance u) :
    ∃ v, LimBy jetDistance u v := by
  have c : CauchySeq (fun n => (u n).val.1) ∧ CauchySeq (fun n => (u n).val.2) := by
    constructor
    · refine Metric.cauchySeq_iff.mpr fun ε he => ?_
      obtain ⟨M,w⟩ := k ε he
      refine ⟨M,fun n hn m hm => ?_⟩
      rw [dist_eq_norm]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans_lt (w n hn m hm)
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨M,w⟩ := k ε he
    refine ⟨M,fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans_lt (w n hn m hm)
  obtain ⟨f,h⟩ := cauchySeq_tendsto_of_complete c.1
  obtain ⟨g,t⟩ := cauchySeq_tendsto_of_complete c.2
  have d : ∀ n, Chapter04.DerivativesOn (stretch e.le (u n).val.1)
      (stretch e.le (u n).val.2) (Icc a b) := by
    intro n x hx
    exact (stretchVal e.le (u n).val.2 ⟨x,hx⟩).symm ▸ (u n).property ⟨x,hx⟩
  have l := passDeriv ordConnected_Icc d (liftLimit e.le t) (proposition_6_1_7 (liftLimit e.le h))
  have p : ∀ x : Icc a b, HasDerivWithinAt (stretch e.le f) (g x) (Icc a b) x := by
    intro x
    simpa only [stretchVal] using l x x.property
  refine ⟨⟨(f,g),p⟩,fun ε he => ?_⟩
  obtain ⟨N,i⟩ := Metric.tendsto_atTop.mp h _ (half_pos he)
  obtain ⟨M,j⟩ := Metric.tendsto_atTop.mp t _ (half_pos he)
  refine ⟨max N M,fun n hn => ?_⟩
  have z := add_lt_add (i n (le_of_max_le_left hn)) (j n (le_of_max_le_right hn))
  simpa only [jetDistance,dist_eq_norm,add_halves] using z
abbrev CompleteDerivativeGraphs := @example_B_1_16

abbrev exercise_B_1_14 := exercise_6_2_1
abbrev SmoothApproximationOfCorner := exercise_B_1_14
abbrev exercise_B_1_15 := exercise_6_2_2
abbrev WrongLeftDerivativeAtOne := exercise_B_1_15

end Lebl.GuideToCultivatingComplexAnalysis.AppendixB
