import Bridger.RealAnalysisConstructive.Chapter06.Waves
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Real.Pi.Bounds

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Real Set Filter Topology Chapter04 Chapter05

def tone (n : ℕ) (x : ℝ) := (1/2:ℝ)^n*cos (π*128^n*x)
def rough (x : ℝ) := 3+∑' n, tone n x

lemma toneMajorant (n : ℕ) (x : ℝ) : ‖tone n x‖ ≤ (1/2:ℝ)^n := by
  rw [Real.norm_eq_abs,tone,abs_mul,abs_of_pos (by positivity : 0 < (1/2:ℝ)^n)]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

lemma geomHalf : Summable (fun n : ℕ => (1/2:ℝ)^n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma toneSummable (x : ℝ) : Summable (fun n => tone n x) :=
  Summable.of_norm_bounded geomHalf (fun n => toneMajorant n x)

lemma lowError (n : ℕ) (x h : ℝ) :
    |∑ j ∈ Finset.range n, (tone j (x+h)-tone j x)| ≤ (64:ℝ)^n/8*|h| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range n, 64^j*(π*|h|) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [tone,tone,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (1/2:ℝ)^j)]
      apply (mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le _ _) (by positivity)).trans
      rw [mul_add,add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < π*128^j)]
      rw [show (64:ℝ)^j = (1/2:ℝ)^j*128^j by rw [← mul_pow]; norm_num]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.sum_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have A : 0 ≤ ∑ i ∈ Finset.range n, (64:ℝ)^i := by positivity
      linarith [geom_sum_mul (64:ℝ) n,mul_le_mul_of_nonneg_left (show π ≤ 4 by linarith [pi_lt_four]) A]

theorem p219_l33_uniform : UC rough univ := by
  have U := (tendstoUniformly_tsum_nat (f := tone) geomHalf toneMajorant).uniformContinuous (by
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    rw [Metric.uniformContinuous_iff]
    intro e p
    refine ⟨e/(64^n/8),by positivity,fun x y t => ?_⟩
    rw [Real.dist_eq] at t ⊢
    rw [← Finset.sum_sub_distrib]
    have L := lowError n y (x-y)
    rw [show y+(x-y) = x by ring] at L
    exact L.trans_lt ((lt_div_iff₀' (by positivity)).mp t))
  exact p156_l04.mpr ((uniformContinuous_const (b := (3:ℝ))).add U).uniformContinuousOn

lemma choosePhase (u : ℝ) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 2 ∧ (1:ℝ)/2 ≤ |cos (u+π*(r/2:ℝ))-cos u| := by
  rcases le_or_gt (1/4:ℝ) |cos u| with h|h
  · refine ⟨2,by decide,by decide,?_⟩
    norm_num [cos_add_pi]
    rw [show -cos u-cos u = -2*cos u by ring,abs_mul]
    norm_num; linarith
  · refine ⟨1,by decide,by decide,?_⟩
    rw [Nat.cast_one,mul_one_div,cos_add_pi_div_two]
    by_contra! k
    obtain ⟨A,B⟩ := abs_lt.mp h
    obtain ⟨C,D⟩ := abs_lt.mp k
    nlinarith [sin_sq_add_cos_sq u]

theorem p219_l33_secant (x : ℝ) (n : ℕ) : ∃ h : ℝ, 0 < h ∧ h ≤ (1/128:ℝ)^n ∧
    (64:ℝ)^n/4 ≤ |(rough (x+h)-rough x)/h| := by
  obtain ⟨r,p,q,A⟩ := choosePhase (π*128^n*x)
  let h := (r:ℝ)/2/128^n
  have H : 0 < h := by unfold h; positivity
  have B : h ≤ (1/128:ℝ)^n := by
    rw [div_pow,one_pow]; unfold h
    gcongr; rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast q
  have C (j : ℕ) : tone (j+(n+1)) (x+h) = tone (j+(n+1)) x := by
    have L : π*128^(j+(n+1))*(x+h) =
        π*128^(j+(n+1))*x+↑(32*r*128^j:ℕ)*(2*π) := by
      unfold h; push_cast; rw [pow_add,pow_succ]; field_simp; ring
    rw [tone,tone,L,cos_add_nat_mul_two_pi]
  have T : rough (x+h)-rough x =
      (∑ j ∈ Finset.range n, (tone j (x+h)-tone j x))+(tone n (x+h)-tone n x) := by
    unfold rough
    rw [← (toneSummable (x+h)).sum_add_tsum_nat_add (n+1),← (toneSummable x).sum_add_tsum_nat_add (n+1)]
    simp only [C,Finset.sum_range_succ,Finset.sum_sub_distrib]; ring
  have U : (1/2:ℝ)^n/2 ≤ |tone n (x+h)-tone n x| := by
    rw [tone,tone,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (1/2:ℝ)^n),
      mul_add,show π*128^n*h = π*(r/2:ℝ) by unfold h; field_simp <;> ring]
    linarith [mul_le_mul_of_nonneg_left A (by positivity : 0 ≤ (1/2:ℝ)^n)]
  have K : (64:ℝ)^n*h ≤ (1/2:ℝ)^n := by
    apply (mul_le_mul_of_nonneg_left B (by positivity : 0 ≤ (64:ℝ)^n)).trans
    rw [← mul_pow]; norm_num
  refine ⟨h,H,B,?_⟩
  rw [abs_div,abs_of_pos H,le_div_iff₀ H]
  have L := lowError n x h
  rw [abs_of_pos H] at L
  have D := abs_sub (rough (x+h)-rough x) (∑ j ∈ Finset.range n, (tone j (x+h)-tone j x))
  rw [T,add_sub_cancel_left] at D
  rw [T]; nlinarith only [K,L,D,U,show 0 ≤ (64:ℝ)^n*h by positivity]

theorem p219_l33 : UC rough univ ∧ UD (area rough 0) rough univ ∧
    ∀ x, ¬ DifferentiableAt ℝ rough x := by
  refine ⟨p219_l33_uniform,theorem_6_3_1 ordConnected_univ p219_l33_uniform trivial,fun x D => ?_⟩
  choose h Q using p219_l33_secant x
  have A : Tendsto h atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun n => (Q n).1.le) (fun n => (Q n).2.1)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)),
      Eventually.of_forall fun n => (Q n).1.ne'⟩
  have L := ((p202_l04.mp D.hasDerivAt).comp A).abs
  exact not_tendsto_atTop_of_tendsto_nhds L (tendsto_atTop_mono (fun n => (Q n).2.2)
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<64)).atTop_div_const (by norm_num)))

theorem p219_l35 (x L : ℝ) : ¬ Tendsto (fun h => rough (x+h)/h) (𝓝[≠] 0) (𝓝 L) := by
  intro t
  have A := t.mul (tendsto_id.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)))
  have B : Tendsto (fun h => rough (x+h)) (𝓝[≠] 0) (𝓝 0) := by
    rw [mul_zero] at A
    exact A.congr' (eventually_mem_nhdsWithin.mono fun _ k => div_mul_cancel₀ _ k)
  have C : ContinuousAt rough x := (uniformContinuousOn_univ.mp (p156_l04.mp p219_l33_uniform)).continuous.continuousAt
  have D := tendsto_nhds_unique B (show Tendsto (fun h => rough (x+h)) (𝓝[≠] 0) (𝓝 (rough x)) by
    simpa only [Function.comp_def] using (C.tendsto.comp (show Tendsto (fun h => x+h) (𝓝[≠] 0) (𝓝 x) by
      simpa using ((tendsto_id (x := (𝓝 (0 : ℝ)))).mono_left nhdsWithin_le_nhds).const_add x)))
  have R := norm_tsum_le_tsum_norm (toneSummable x).norm
  have W := (toneSummable x).norm.tsum_le_tsum (fun n => toneMajorant n x) geomHalf
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at W
  rw [Real.norm_eq_abs] at R
  unfold rough at D
  linarith [neg_le_abs (∑' n, tone n x)]

abbrev RoughUniform := @p219_l33_uniform
abbrev RoughSecants := @p219_l33_secant
abbrev NowhereDifferentiable := @p219_l33
abbrev UnsubtractedQuotient := @p219_l35

end
end Bridger.RealAnalysisConstructive.Chapter06
