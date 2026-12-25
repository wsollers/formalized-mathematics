import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.GraphFrame
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.SmallSphere

/-!
# The Bochner–Martinelli formula, Theorem 5.1.1 (pp. 157–160)

Apply Stokes outside a small ball about the pole. The two applications
of Stokes use the same regular extension inside that ball, so their
difference only involves the original kernel. On the sphere the
denominator is constant. Apply Stokes to the smooth numerator and
normalize by the ball volume, just as on p. 159.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Complex MeasureTheory Set Filter Metric Function
open scoped ContDiff Real Topology ComplexConjugate
open Graph
variable {n : ℕ} [NeZero n] {U V : Set (E n)} {f g : E n → ℂ} {z : E n}

-- Reinserting the omitted barred letter crosses 2*i.val factors.
-- The barred-first blocks contribute (2i)^n by p157_l40. Multiplying
-- this by the complex prefactor gives scale n, as in p158_l14.
def martinelliIntegral (A : Atlas U V) (z : E n) (f : E n → ℂ) :=
  (scale n:ℂ) * ∑ i, barredIntegral A i (fun x => f x * raw 0 z i x)

omit [NeZero n] in
lemma regular_field (v : IsOpen V) (h : ContDiffOn ℝ 1 f V) (d : ContDiff ℝ 1 g)
    (e : f =ᶠ[𝓝 z] g) (i : Fin n) (x) (hx : x ∈ V) :
    ContDiffAt ℝ 1 (fun y => (f y-g y) * raw 0 z i y) x := by
  by_cases a : x = z
  · subst x
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [e] with y hy
    simp [hy]
  have regular : ContDiffAt ℝ 1 (raw 0 z i) x := by
    unfold raw
    simp only [pow_mul,← sq_dist,div_eq_mul_inv,← conjCLE_apply]
    apply ContDiffAt.mul (by fun_prop)
    apply ContDiffAt.inv (by unfold squareDist; simp only [← conjCLE_apply]; fun_prop)
    simp [sq_dist,sub_ne_zero.mpr a]
  exact ((h.contDiffAt (v.mem_nhds hx)).sub d.contDiffAt).mul regular

-- Stokes identifies the chart sum with the regularized action for
-- any extension supported in the interior and equal to f near z.
lemma geometric_action (A : Atlas U V) (o : IsOpen U) (b : Bornology.IsBounded U)
    (v : IsOpen V) (s : closure U ⊆ V) (h : ContDiffOn ℝ 1 f V) (d : ContDiff ℝ 1 g)
    (t : tsupport g ⊆ U) (e : f =ᶠ[𝓝 z] g) :
    boundaryAction U z f g = martinelliIntegral A z f := by
  let F (i : Fin n) (y : E n) := (f y - g y) * raw 0 z i y
  have smooth (i) (x) (hx : x ∈ V) : ContDiffAt ℝ 1 (F i) x :=
    regular_field v h d e i x hx
  have integrable (i) : IntegrableOn (db i (F i)) U :=
    ((differential_cont v s (fun x hx => (smooth i x hx).contDiffWithinAt) i).integrableOn_compact
      b.isCompact_closure).mono_set subset_closure
  unfold boundaryAction martinelliIntegral
  rw [integral_const_mul]
  change (scale n:ℂ) * (∫ x in U, ∑ i, db i (F i) x) = _
  rw [integral_finsetSum _ (fun i _ => integrable i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [barred_stokes A o b s (smooth i)]
  apply barred_trace A o
  intro x hx
  have zero : g x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    hx.2 (o.interior_eq.symm ▸ t h)
  simp [F,zero]

variable {r R : ℝ}

lemma atlas_independent {W : Set (E n)} (A : Atlas U V) (B : Atlas U W)
    (o : IsOpen U) (b : Bornology.IsBounded U) (v : IsOpen V) (w : IsOpen W)
    (s : closure U ⊆ V) (t : closure U ⊆ W) (h : ContDiffOn ℝ 1 f V)
    (k : ContDiffOn ℝ 1 f W) (hz : z ∈ U) :
    martinelliIntegral A z f = martinelliIntegral B z f := by
  obtain ⟨g,d,_,sub,e⟩ := pole_removal o hz (h.mono (subset_closure.trans s))
  rw [← geometric_action A o b v s h d sub e,← geometric_action B o b w t k d sub e]

-- The inner sphere has the opposite orientation on the annulus.
lemma excision (A : Atlas U V) (o : IsOpen U) (b : Bornology.IsBounded U)
    (v : IsOpen V) (s : closure U ⊆ V) (h : ContDiffOn ℝ 1 f V)
    (p : 0 < r) (t : ball z r ⊆ U) (B : Atlas (ball z r) V) :
    martinelliIntegral A z f - martinelliIntegral B z f =
      ∫ x in U \ ball z r, wedge (fun i => db i f) z x := by
  obtain ⟨g,d,_,sub,e⟩ := pole_removal isOpen_ball (mem_ball_self p)
    (h.mono ((t.trans subset_closure).trans s))
  have ballSub := (closure_mono t).trans s
  rw [← geometric_action A o b v s h d (sub.trans t) e,
      ← geometric_action B isOpen_ball isBounded_ball v ballSub h d sub e]
  let F (i : Fin n) (y : E n) := (f y-g y) * raw 0 z i y
  have cont (i : Fin n) : ContinuousOn (db i (F i)) (closure U) :=
    differential_cont v s (fun x hx => (regular_field v h d e i x hx).contDiffWithinAt) i
  have integrable : IntegrableOn (fun x => (scale n : ℂ) * ∑ i, db i (F i) x) U :=
    ((continuousOn_const.mul (continuousOn_finsetSum _ (fun i _ => cont i))).integrableOn_compact
      b.isCompact_closure).mono_set subset_closure
  unfold boundaryAction
  rw [← setIntegral_sdiff measurableSet_ball integrable t]
  apply setIntegral_congr_fun (o.measurableSet.diff measurableSet_ball)
  intro x hx
  have ne : x ≠ z := fun a => hx.2 (a.symm ▸ mem_ball_self p)
  have outside : x ∉ tsupport g := fun m => hx.2 (sub m)
  have agree : (fun y => f y - g y) =ᶠ[𝓝 x] f := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp outside] with y hy
    simp [hy]
  have df := h.differentiableOn_one.differentiableAt (v.mem_nhds (s (subset_closure hx.1)))
  dsimp only [F]
  rw [p158_l50 (f := fun y => f y - g y) ne (df.sub (d.differentiable one_ne_zero x))]
  simp only [wedge,db,Chapter04.barred,agree.fderiv_eq]

-- Replace the field on the sphere by its smooth numerator divided
-- by the constant radius power. Only its boundary trace matters.
lemma sphere_flux (B : Atlas (ball z r) V) (p : 0 < r)
    (v : IsOpen V) (s : closedBall z r ⊆ V) (h : ContDiffOn ℝ 1 f V) :
    martinelliIntegral B z f = (scale n:ℂ) / (r:ℂ)^(2*n) *
      ∫ x in ball z r, (n:ℂ)*f x + ∑ i, db i f x * conj (x i-z i) := by
  let c := ((r:ℂ)^(2*n))⁻¹
  let F (i : Fin n) (x : E n) := f x * conj (x i-z i) * c
  have smooth (i) (x) (hx : x ∈ V) : ContDiffAt ℝ 1 (F i) x :=
    ((h.contDiffAt (v.mem_nhds hx)).mul (by simp only [← conjCLE_apply]; fun_prop)).mul
      contDiffAt_const
  have sub := closure_ball_subset_closedBall.trans s
  have j (i) : IntegrableOn (db i (F i)) (ball z r) :=
    ((differential_cont v sub (fun x hx => (smooth i x hx).contDiffWithinAt) i).integrableOn_compact
      isBounded_ball.isCompact_closure).mono_set subset_closure
  have replace (i) : barredIntegral B i (fun x => f x * raw 0 z i x) =
      ∫ x in ball z r, db i (F i) x := by
    rw [barred_stokes B isOpen_ball isBounded_ball sub (smooth i)]
    apply barred_trace B isOpen_ball
    intro x hx
    have eq : ‖x-z‖ = r := by simpa [frontier_ball _ p.ne',mem_sphere,dist_eq_norm_sub] using hx
    simp [F,c,raw,eq,div_eq_mul_inv,mul_assoc]
  unfold martinelliIntegral
  simp_rw [replace]
  rw [← integral_finsetSum _ (fun i _ => j i),div_mul_eq_mul_div,mul_div_assoc,← integral_div]
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  have df := h.differentiableOn_one.differentiableAt (v.mem_nhds (s (ball_subset_closedBall hx)))
  have q (i : Fin n) : db i (F i) x = (db i f x * conj (x i-z i) + f x) * c := by
    have dc : DifferentiableAt ℝ (fun y : E n => conj (y i-z i)) x := by fun_prop
    unfold F
    rw [db_mul (f := fun y => f y * conj (y i-z i)) (df.mul dc) (differentiableAt_const c),db_mul df dc,db_conj,if_pos rfl]
    simp [db,Chapter04.barred]
  simp [q,← Finset.sum_mul,Finset.sum_add_distrib,add_comm,div_eq_mul_inv,c]

-- Separate the central value. Its coefficient is one, while the
-- remaining terms are bounded by twice the local bound times r.
lemma sphere_error (p : 0 < R) (v : IsOpen V) (s : closedBall z R ⊆ V)
    (h : ContDiffOn ℝ 1 f V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r, 0 < r → r ≤ R → ∀ B : Atlas (ball z r) V,
      ‖martinelliIntegral B z f - f z‖ ≤ 2*M*r := by
  obtain ⟨M,m,b⟩ := p159_l86 p v s h
  refine ⟨M,m,fun r q t B => ?_⟩
  let c := (scale n:ℂ) / (r:ℂ)^(2*n)
  let G (x : E n) := (n:ℂ)*f x + ∑ i, db i f x * conj (x i-z i)
  have sub := (closedBall_subset_closedBall t).trans s
  have mass : c * (∫ _x in ball z r, (n:ℂ) * f z) = f z := by
    have unit : c * n * (volume.real (ball z r) : ℂ) = 1 := by
      unfold c
      exact_mod_cast p159_l53 z q
    rw [setIntegral_const,Complex.real_smul]
    linear_combination f z * unit
  have cg : ContinuousOn G (closedBall z r) := by
    have dc (i) := differential_cont (U := closedBall z r) v
      (by rwa [isClosed_closedBall.closure_eq]) h i
    exact (continuousOn_const.mul (h.continuousOn.mono sub)).add
      (continuousOn_finsetSum _ fun i _ => ((dc i).mono subset_closure).mul (by fun_prop))
  have j : IntegrableOn G (ball z r) := (cg.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  have jk : IntegrableOn (fun _ => (n:ℂ) * f z) (ball z r) :=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  rw [sphere_flux B q v sub h]
  change ‖c * (∫ x in ball z r, G x) - f z‖ ≤ _
  conv_lhs => arg 1; rhs; rw [← mass]
  rw [← mul_sub,← integral_sub j jk]
  have bound (x) (hx : x ∈ ball z r) :
      ‖G x - (n:ℂ) * f z‖ ≤ 2*n*(M*r) := by
    have y := b x (closedBall_subset_closedBall t (ball_subset_closedBall hx))
    have e := mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp hx).le m
    have u := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (y.2 i).trans e)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at u
    unfold G
    rw [add_sub_right_comm,← mul_sub]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_natCast]
    linarith [(norm_sum_le _ _).trans u,
      mul_le_mul_of_nonneg_left (y.1.trans e) (Nat.cast_nonneg (α := ℝ) n)]
  simp only [c,norm_mul,norm_div,norm_pow,norm_real,Real.norm_of_nonneg q.le,
    Real.norm_of_nonneg (show 0 ≤ scale n by unfold scale; positivity)]
  apply (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const
    measure_ball_lt_top bound) (by unfold scale; positivity)).trans_eq
  linear_combination 2*M*r * p159_l53 z q

theorem theorem_5_1_1 (smooth : Chapter02.SmoothBoundary U) (b : Bornology.IsBounded U)
    (v : IsOpen V) (s : closure U ⊆ V) (h : ContDiffOn ℝ 1 f V) (hz : z ∈ U) :
    Nonempty (Atlas U V) ∧ ∀ A : Atlas U V,
      f z = martinelliIntegral A z f - ∫ x in U, wedge (fun i => db i f) z x := by
  have o := smooth.1
  refine ⟨atlas_exists o b (graph_of_smooth smooth) v s, fun A => ?_⟩
  obtain ⟨R,p,inner⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hz)
  obtain ⟨M,_,bound⟩ := sphere_error p v (inner.trans (subset_closure.trans s)) h
  let bulk (r : ℝ) := ∫ x in U \ ball z r, wedge (fun i => db i f) z x
  have limit := p158_l67 o (exercise_5_1_1 o b (differential_cont v s h) z) z
  have sphere : Tendsto (fun r => martinelliIntegral A z f - bulk r) (𝓝[>] 0) (𝓝 (f z)) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    have lim : Tendsto (fun r : ℝ => 2*M*r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).const_mul (2*M)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p),
      lim.eventually (gt_mem_nhds he)] with r hr hr' small
    have le := (show r < R from hr').le
    have inside := ball_subset_closedBall.trans ((closedBall_subset_closedBall le).trans inner)
    obtain ⟨B⟩ := atlas_exists isOpen_ball isBounded_ball (ball_boundary hr)
      v ((closure_mono inside).trans s)
    have annulus : martinelliIntegral A z f - martinelliIntegral B z f = bulk r :=
      excision A o b v s h hr inside B
    rw [dist_eq_norm_sub,← annulus,sub_sub_cancel]
    exact (bound r hr le B).trans_lt small
  exact tendsto_nhds_unique sphere (tendsto_const_nhds.sub limit)
abbrev BochnerMartinelliFormula := @theorem_5_1_1

-- The specialization on p. 157 keeps smoothness on the closure.
-- Holomorphicity is only needed in the interior.
theorem p157_l28 (smooth : Chapter02.SmoothBoundary U) (bounded : Bornology.IsBounded U)
    (openV : IsOpen V) (inside : closure U ⊆ V) (extension : ContDiffOn ℝ 1 f V)
    (hz : z ∈ U) (holomorphic : DifferentiableOn ℂ f U) :
    Nonempty (Atlas U V) ∧ ∀ A : Atlas U V, f z = martinelliIntegral A z f := by
  obtain ⟨charts,formula⟩ := theorem_5_1_1 smooth bounded openV inside extension hz
  have zero : EqOn (wedge (fun i => db i f) z) 0 U := by
    intro x hx
    have complexDerivative := holomorphic.differentiableAt (smooth.1.mem_nhds hx)
    simp [wedge,db_holo complexDerivative]
  refine ⟨charts,fun A => ?_⟩
  simpa [setIntegral_congr_fun smooth.1.measurableSet zero] using formula A
abbrev HolomorphicMartinelliFormula := @p157_l28

-- Exercise 5.1.3, p. 160. The pole can lie in the extension
-- neighborhood V. Cut off there, away from the entire closure of U,
-- so that the same charts and weights work for the exterior formula.
theorem exercise_5_1_3 (smooth : Chapter02.SmoothBoundary U) (bounded : Bornology.IsBounded U)
    (openV : IsOpen V) (inside : closure U ⊆ V) (extension : ContDiffOn ℝ 1 f V)
    (outside : z ∉ closure U) :
    Nonempty (Atlas U V) ∧ ∀ A : Atlas U V,
      martinelliIntegral A z f - (∫ x in U, wedge (fun i => db i f) z x) = 0 := by
  have openU := smooth.1
  refine ⟨atlas_exists openU bounded (graph_of_smooth smooth) openV inside,fun A => ?_⟩
  obtain ⟨r,positive,disjoint⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds outside)
  let cutoff : ContDiffBump z := ⟨r/2,r,half_pos positive,half_lt_self positive⟩
  let F (x : E n) := (1 - (cutoff x : ℂ)) * f x
  have regular : ContDiffOn ℝ 1 F V :=
    (contDiffOn_const.sub (ofRealCLM.contDiff.comp cutoff.contDiff).contDiffOn).mul extension
  have vanishes : F =ᶠ[𝓝 z] 0 := by
    filter_upwards [closedBall_mem_nhds z cutoff.rIn_pos] with x hx
    simp [F,cutoff.one_of_mem_closedBall hx]
  have agrees (x) (hx : x ∈ closure U) : F =ᶠ[𝓝 x] f := by
    have away : x ∉ tsupport cutoff := by
      rw [cutoff.tsupport_eq]
      exact fun h => disjoint h hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp away] with y hy
    simp [F,hy]
  have sameBoundary : martinelliIntegral A z F = martinelliIntegral A z f := by
    unfold martinelliIntegral
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply barred_trace A openU
    intro x hx
    exact congrArg (· * raw 0 z i x) (agrees x hx.1).eq_of_nhds
  have sameBulk : EqOn (wedge (fun i => db i F) z) (wedge (fun i => db i f) z) U := by
    intro x hx
    simp only [wedge,db,Chapter04.barred,(agrees x (subset_closure hx)).fderiv_eq]
  rw [← sameBoundary,← setIntegral_congr_fun openU.measurableSet sameBulk,
    ← geometric_action A openU bounded openV inside regular (g := 0)
      contDiff_const (by simp) vanishes]
  exact exercise_5_1_3_current openU (regular.mono (subset_closure.trans inside)) outside
abbrev ExteriorMartinelliFormula := @exercise_5_1_3

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
