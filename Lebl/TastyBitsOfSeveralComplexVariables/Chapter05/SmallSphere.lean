import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Flux
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Complex MeasureTheory Set Filter Metric
open scoped ComplexConjugate ContDiff Real Topology
variable {n : ℕ} [NeZero n] {U V : Set (E n)} {f : E n → ℂ} {z : E n} {r R : ℝ}

theorem p158_l52 (D : FluxData U) (o : IsOpen U) (b : Bornology.IsBounded U)
    (v : IsOpen V) (s : closure U ⊆ V) (h : ContDiffOn ℝ 1 f V)
    (p : 0 < r) (t : ball z r ⊆ U) (B : FluxData (ball z r)) :
    boundaryFlux D z f - boundaryFlux B z f =
      ∫ x in U \ ball z r, wedge (fun i => db i f) z x := by
  have j := exercise_5_1_1 o b (differential_cont v s h) z
  rw [setIntegral_sdiff measurableSet_ball j t]
  have a := theorem_5_1_1_gauss D o b v s h (t (mem_ball_self p))
  have e := theorem_5_1_1_gauss B isOpen_ball isBounded_ball v ((closure_mono t).trans s)
    h (mem_ball_self p)
  linear_combination e - a
abbrev AnnularFluxDifference := @p158_l52

theorem p159_l05 (p : 0 < r) (B : FluxData (ball z r)) :
    boundaryFlux B z (fun _ => 1) = 1 :=
  (p157_l28_gauss B isOpen_ball isBounded_ball isOpen_univ (subset_univ _) contDiffOn_const
    (mem_ball_self p) (differentiableOn_const 1)).symm
abbrev SphereUnitMass := @p159_l05

theorem p158_l70 (p : 0 < r) (B : FluxData (ball z r)) (v : IsOpen V)
    (s : closedBall z r ⊆ V) (h : ContDiffOn ℝ 1 f V) :
    boundaryFlux B z f = f z + boundaryFlux B z (fun x => f x - f z) := by
  have t := closure_ball_subset_closedBall.trans s
  have e := theorem_5_1_1_gauss B isOpen_ball isBounded_ball v t h (mem_ball_self p)
  have a := theorem_5_1_1_gauss B isOpen_ball isBounded_ball v t
    (h.sub (contDiffOn_const (c := f z))) (mem_ball_self p)
  have eq (i : Fin n) : db i (fun x => f x - f z) = db i f := by
    funext x; simp [db,Chapter04.barred,fderiv_sub_const]
  simp only [sub_self,eq] at a e
  linear_combination a - e
abbrev SphereConstantAndError := @p158_l70

theorem p159_l86 (p : 0 < R) (v : IsOpen V) (s : closedBall z R ⊆ V)
    (h : ContDiffOn ℝ 1 f V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBall z R,
      ‖f x-f z‖ ≤ M * ‖x-z‖ ∧ ∀ i, ‖db i f x * conj (x i-z i)‖ ≤ M * ‖x-z‖ := by
  have k := isCompact_closedBall z R
  obtain ⟨L,l⟩ := (h.mono s).exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) k
  have c : ContinuousOn (fun x => fun i => db i f x) (closedBall z R) := by
    apply continuousOn_pi.mpr
    intro i
    exact (differential_cont (U := closedBall z R) v
      (by rwa [isClosed_closedBall.closure_eq]) h i).mono subset_closure
  obtain ⟨A,a⟩ := k.exists_bound_of_continuousOn c
  refine ⟨max L.val A,(show 0 ≤ L.val from L.property).trans (le_max_left _ _),fun x hx => ⟨?_,?_⟩⟩
  · have e := l.dist_le_mul x hx z (mem_closedBall_self p.le)
    rw [dist_eq_norm_sub,dist_eq_norm_sub] at e
    exact e.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  intro i
  have d := (norm_le_pi_norm (fun j => db j f x) i).trans (a x hx)
  rw [norm_mul,norm_conj]
  exact mul_le_mul (d.trans (le_max_right _ _)) (PiLp.norm_apply_le (x-z) i)
    (norm_nonneg _) (L.property.trans (le_max_left _ _))
abbrev UniformLocalSphereBounds := @p159_l86

theorem p159_l119 (p : 0 < R) (v : IsOpen V) (s : closedBall z R ⊆ V)
    (h : ContDiffOn ℝ 1 f V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r, 0 < r → r ≤ R → ∀ B : FluxData (ball z r),
      ‖boundaryFlux B z (fun x => f x-f z)‖ ≤ 2*M*r := by
  obtain ⟨M,m,b⟩ := p159_l86 p v s h
  refine ⟨M,m,fun r q t B => ?_⟩
  rw [p159_l08 q B v ((closedBall_subset_closedBall t).trans s) (h.sub contDiffOn_const)]
  have d (i) (x) : db i (fun y => f y-f z) x = db i f x := by
    simp only [db,Chapter04.barred,fderiv_sub_const]
  simp only [d,norm_mul,norm_div,norm_pow,norm_real,Real.norm_of_nonneg q.le,
    Real.norm_of_nonneg (show 0 ≤ scale n by unfold scale; positivity)]
  have a (x) (hx : x ∈ ball z r) :
      ‖(n:ℂ)*(f x-f z) + ∑ i, db i f x * conj (x i-z i)‖ ≤ 2*n*(M*r) := by
    have y := b x (closedBall_subset_closedBall t (ball_subset_closedBall hx))
    have e := mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp hx).le m
    have u := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (y.2 i).trans e)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at u
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_natCast]
    linarith [(norm_sum_le _ _).trans u,
      mul_le_mul_of_nonneg_left (y.1.trans e) (Nat.cast_nonneg (α := ℝ) n)]
  apply (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const
    measure_ball_lt_top a) (by unfold scale; positivity)).trans_eq
  linear_combination 2*M*r * p159_l53 z q
abbrev SphereErrorRate := @p159_l119

theorem p159_l147 (p : 0 < R) (v : IsOpen V) (s : closedBall z R ⊆ V)
    (h : ContDiffOn ℝ 1 f V) (B : ∀ r, FluxData (ball z r)) :
    Tendsto (fun r => boundaryFlux (B r) z f) (𝓝[>] 0) (𝓝 (f z)) := by
  obtain ⟨M,_,b⟩ := p159_l119 p v s h
  rw [Metric.tendsto_nhds]
  intro ε he
  have lim : Tendsto (fun r : ℝ => 2*M*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).const_mul (2*M)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p),
    lim.eventually (gt_mem_nhds he)] with r hr hr' t
  have u : r ≤ R := (show r < R from hr').le
  rw [dist_eq_norm_sub,p158_l70 hr (B r) v ((closedBall_subset_closedBall u).trans s) h,
    add_sub_cancel_left]
  exact (b r hr u (B r)).trans_lt t
abbrev ShrinkingSphereFlux := @p159_l147

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
