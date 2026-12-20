import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Currents

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Complex MeasureTheory Set Filter Metric Function
open scoped ComplexConjugate ContDiff Real Topology
variable {n : ℕ} [NeZero n] {U V : Set (E n)} {f g : E n → ℂ} {z : E n}

-- In each real two-plane the outward flux of the barred derivative
-- uses (νₓ + i νᵧ)/2. The hypothesis here is the nonsingular divergence
-- theorem for arbitrary test fields, not a kernel reproducing identity.
structure FluxData (U : Set (E n)) where
  area : Measure ↥(frontier U)
  normal : ↥(frontier U) → E n
  unit : ∀ x, ‖normal x‖ = 1
  finite : IsFiniteMeasure area
  gauss : ∀ (F : Fin n → E n → ℂ),
    (∀ i, ∀ x ∈ closure U, ContDiffAt ℝ 1 (F i) x) →
      (∫ x in U, ∑ i, db i (F i) x) =
        (∫ x, ∑ i, F i x.val * normal x i / 2 ∂area)

def boundaryFlux (D : FluxData U) (z : E n) (f : E n → ℂ) :=
  (scale n:ℂ) * ∫ x, ∑ i, f x.val * raw 0 z i x.val * D.normal x i / 2 ∂D.area

private lemma raw_smooth {x : E n} (e : x ≠ z) (i : Fin n) :
    ContDiffAt ℝ 1 (raw 0 z i) x := by
  unfold raw
  simp only [pow_mul,← sq_dist,div_eq_mul_inv,← conjCLE_apply]
  apply ContDiffAt.mul (by fun_prop)
  apply ContDiffAt.inv (by unfold squareDist; simp only [← conjCLE_apply]; fun_prop)
  simp [sq_dist,sub_ne_zero.mpr e]

lemma action_eq_flux (D : FluxData U) (o : IsOpen U) (v : IsOpen V)
    (s : closure U ⊆ V) (h : ContDiffOn ℝ 1 f V) (d : ContDiff ℝ 1 g)
    (t : tsupport g ⊆ U) (e : z ∈ closure U → f =ᶠ[𝓝 z] g) :
    boundaryAction U z f g = boundaryFlux D z f := by
  let F (i : Fin n) (y : E n) := (f y - g y) * raw 0 z i y
  have smooth (i) (x) (hx : x ∈ closure U) : ContDiffAt ℝ 1 (F i) x := by
    by_cases a : x = z
    · subst x
      apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [e hx] with y hy
      simp [F,hy]
    exact ((h.contDiffAt (v.mem_nhds (s hx))).sub d.contDiffAt).mul (raw_smooth a i)
  rw [boundaryAction,integral_const_mul,D.gauss F smooth,boundaryFlux]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have zero : g x.val = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    x.property.2 (o.interior_eq.symm ▸ t h)
  simp [F,zero]

theorem theorem_5_1_1_gauss (D : FluxData U) (o : IsOpen U) (b : Bornology.IsBounded U)
    (v : IsOpen V) (s : closure U ⊆ V) (h : ContDiffOn ℝ 1 f V) (hz : z ∈ U) :
    f z = boundaryFlux D z f - ∫ x in U, wedge (fun i => db i f) z x := by
  obtain ⟨g,d,k,t,e⟩ := pole_removal o hz (h.mono (subset_closure.trans s))
  rw [← action_eq_flux D o v s h d t (fun _ => e)]
  exact theorem_5_1_1_current o b v s h hz d k t e
abbrev MartinelliFromGauss := @theorem_5_1_1_gauss

theorem p157_l28_gauss (D : FluxData U) (o : IsOpen U) (b : Bornology.IsBounded U)
    (v : IsOpen V) (s : closure U ⊆ V) (h : ContDiffOn ℝ 1 f V) (hz : z ∈ U)
    (a : DifferentiableOn ℂ f U) : f z = boundaryFlux D z f := by
  obtain ⟨g,d,k,t,e⟩ := pole_removal o hz (h.mono (subset_closure.trans s))
  rw [← action_eq_flux D o v s h d t (fun _ => e)]
  exact p157_l28_current o b v s h hz a d k t e
abbrev HolomorphicMartinelliFromGauss := @p157_l28_gauss

theorem exercise_5_1_3_gauss (D : FluxData U) (o : IsOpen U) (v : IsOpen V)
    (s : closure U ⊆ V) (h : ContDiffOn ℝ 1 f V) (hz : z ∉ closure U) :
    boundaryFlux D z f - (∫ x in U, wedge (fun i => db i f) z x) = 0 := by
  rw [← action_eq_flux D o v s h (g := 0) contDiff_const (by simp)
    (fun a => (hz a).elim)]
  exact exercise_5_1_3_current o (h.mono (subset_closure.trans s)) hz
abbrev ExteriorMartinelliFromGauss := @exercise_5_1_3_gauss

theorem p158_l67 (o : IsOpen U) (j : IntegrableOn f U) (z : E n) :
    Tendsto (fun r : ℝ => ∫ x in U \ ball z r, f x) (𝓝[>] 0) (𝓝 (∫ x in U, f x)) := by
  have lim : Tendsto (fun r : ℝ => ∫ x in U, (ball z r)ᶜ.indicator f x)
      (𝓝[>] 0) (𝓝 (∫ x in U, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
      (Eventually.of_forall fun _ => j.aestronglyMeasurable.indicator measurableSet_ball.compl)
      (Eventually.of_forall fun r => Eventually.of_forall fun x => ?_) j.norm ?_
    · by_cases h : x ∈ ball z r <;> simp [h]
    filter_upwards [ae_restrict_of_ae (volume.ae_ne z)] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (dist_pos.mpr hx))] with r hr
    exact (indicator_of_mem (show x ∈ (ball z r)ᶜ from
      not_lt.mpr (show r < dist x z from hr).le) f).symm
  simpa only [integral_indicator measurableSet_ball.compl,Measure.restrict_restrict
    measurableSet_ball.compl,inter_comm U,sdiff_eq] using lim
abbrev ExcisedBulkLimit := @p158_l67

variable {r : ℝ}

theorem p159_l08 (p : 0 < r) (D : FluxData (ball z r))
    (v : IsOpen V) (s : closedBall z r ⊆ V) (h : ContDiffOn ℝ 1 f V) :
    boundaryFlux D z f = (scale n:ℂ) / (r:ℂ)^(2*n) *
      ∫ x in ball z r, (n:ℂ)*f x + ∑ i, db i f x * conj (x i-z i) := by
  let F (i : Fin n) (x : E n) := f x * conj (x i-z i)
  have d (i) (x) (hx : x ∈ closure (ball z r)) : ContDiffAt ℝ 1 (F i) x :=
    (h.contDiffAt (v.mem_nhds (s (closure_ball_subset_closedBall hx)))).mul (by simp only [← conjCLE_apply]; fun_prop)
  have a : (∫ x in ball z r, (n:ℂ)*f x + ∑ i, db i f x * conj (x i-z i)) =
      ∫ x in ball z r, ∑ i, db i (F i) x := by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    have df := h.differentiableOn_one.differentiableAt (v.mem_nhds (s (ball_subset_closedBall hx)))
    have q (i) : db i (F i) x = db i f x * conj (x i-z i) + f x := by
      unfold F
      rw [db_mul df (show DifferentiableAt ℝ (fun y : E n => conj (y i-z i)) x by fun_prop),db_conj,if_pos rfl,mul_one]
    simp [q,Finset.sum_add_distrib,add_comm]
  rw [a,D.gauss F d,boundaryFlux,div_mul_eq_mul_div,mul_div_assoc,← integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have t : ‖x.val-z‖ = r := by simpa [frontier_ball _ p.ne',mem_sphere,dist_eq_norm_sub] using x.property
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [raw,F,t,ofReal_zero,add_zero]; ring
abbrev SphereFluxBySmoothNumerator := @p159_l08

theorem exercise_5_1_4_a_gauss (p : 0 < r) (D : FluxData (ball z r))
    (v : IsOpen V) (s : closedBall z r ⊆ V) (h : DifferentiableOn ℂ f V) :
    f z = (volume.real (ball z r))⁻¹ • ∫ x in ball z r, f x := by
  have c : ContDiffOn ℝ 1 f V := ((analytic_euclid v h).contDiffOn v.uniqueDiffOn).restrict_scalars ℝ
  have e := p157_l28_gauss D isOpen_ball isBounded_ball v
    (closure_ball_subset_closedBall.trans s) c (mem_ball_self p)
    (h.mono (ball_subset_closedBall.trans s))
  rw [p159_l08 p D v s c] at e
  have a : (∫ x in ball z r, (n:ℂ)*f x + ∑ i, db i f x * conj (x i-z i)) =
      ∫ x in ball z r, (n:ℂ)*f x :=
    setIntegral_congr_fun measurableSet_ball fun x hx => by
      simp [db_holo (h.differentiableAt (v.mem_nhds (s (ball_subset_closedBall hx))))]
  rw [a,integral_const_mul,← mul_assoc] at e
  have q : (scale n:ℂ) / (r:ℂ)^(2*n) * n = (volume.real (ball z r):ℂ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    exact_mod_cast p159_l53 z p
  simpa [q,Complex.real_smul] using e
abbrev BallMeanFromMartinelli := @exercise_5_1_4_a_gauss

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
