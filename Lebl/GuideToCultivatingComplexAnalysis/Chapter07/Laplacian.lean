import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Envelopes
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.Spectrum

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Complex InnerProductSpace Laplacian
open scoped Topology ContDiff
variable {u : ℂ → ℝ} {p : ℂ} {U : Set ℂ} {r : ℝ}

theorem p177_l04 {f : ℝ → ℝ} (h : Differentiable ℝ f) (d : Differentiable ℝ (deriv f)) :
    (∀ x, deriv (deriv f) x = 0) ↔ ∃ A B, ∀ x, f x = A*x+B := by
  constructor
  · intro b
    let A := deriv f 0
    have m : ∀ x, deriv f x = A := fun x => is_const_of_deriv_eq_zero d b x 0
    have l (x) : HasDerivAt (fun t => f t-A*t) 0 x := by
      simpa [m x,Pi.sub_def] using! (h x).hasDerivAt.sub ((hasDerivAt_id' x).const_mul A)
    refine ⟨A,f 0,fun x => ?_⟩
    have e := is_const_of_deriv_eq_zero (fun y => (l y).differentiableAt)
      (fun y => (l y).deriv) x 0
    linarith
  rintro ⟨A,B,h⟩ x
  have e : deriv f = fun _ => A := by
    rw [funext h]
    exact funext fun y => by
      simpa using (((hasDerivAt_id' y).const_mul A).add_const B).deriv
  rw [e,deriv_const]
abbrev HarmonicLine := @p177_l04

theorem p191_l33 {f : ℝ → ℝ} (d : Differentiable ℝ f) (g : Differentiable ℝ (deriv f)) :
    ConvexOn ℝ univ f ↔ ∀ x, 0 ≤ deriv (deriv f) x := by
  refine ⟨fun h x => (g x).hasDerivAt.nonneg_of_monotone ?_,
    fun h => convexOn_univ_of_deriv2_nonneg d g h⟩
  exact fun a b l => h.monotoneOn_deriv (fun y _ => d y) trivial trivial l
abbrev ConvexLineCriterion := @p191_l33

lemma hessianDirection (h : ContDiffAt ℝ 2 u p) (v : ℂ) :
    HasLineDerivAt ℝ (fun z => fderiv ℝ u z v)
      (fderiv ℝ (fderiv ℝ u) p v v) p v := by
  have d := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  simpa using (d.hasFDerivAt.clm_apply (hasFDerivAt_const v p)).hasLineDerivAt v

lemma maxDiagonal (h : ContDiffAt ℝ 2 u p) (m : IsLocalMax u p) (v : ℂ) :
    fderiv ℝ (fderiv ℝ u) p v v ≤ 0 := by
  by_contra! b
  let x := fun t : ℝ => p + t • v
  let g := fun t => fderiv ℝ u (x t) v
  have t : Tendsto x (𝓝[>] 0) (𝓝 p) := by
    simpa [x] using ((show Continuous x by unfold x; fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have q : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < g s ∧ u (x s) ≤ u p ∧ ContDiffAt ℝ 2 u (x s) := by
    filter_upwards [(hessianDirection h v).tendsto_slope_zero_right.eventually (lt_mem_nhds b),
      self_mem_nhdsWithin,t.eventually m,t.eventually (h.eventually (by simp))]
      with s j a k l
    simp only [m.fderiv_eq_zero,ContinuousLinearMap.zero_apply,sub_zero,smul_eq_mul] at j
    exact ⟨pos_of_mul_pos_right j (inv_nonneg.mpr (le_of_lt a)),k,l⟩
  obtain ⟨R,a,l⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp q
  obtain ⟨b,b₁,b₂⟩ := exists_between a
  have D (s) (hs : s ∈ Icc 0 b) : HasDerivAt (u ∘ x) (g s) s := by
    have j : ContDiffAt ℝ 2 u (x s) := by
      rcases hs.1.eq_or_lt with e|e
      · simpa [x,← e] using h
      exact (l (show s ∈ Ioo 0 R from ⟨e,hs.2.trans_lt b₂⟩)).2.2
    have k : HasDerivAt x v s := by
      simpa [x] using ((hasDerivAt_id' s).smul_const v).const_add p
    exact (j.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt s k
  obtain ⟨y,hy,e⟩ := exists_hasDerivAt_eq_slope (u ∘ x) g b₁
    (fun s hs => (D s hs).continuousAt.continuousWithinAt)
    (fun s hs => D s (Ioo_subset_Icc_self hs))
  have n := (l (show y ∈ Ioo 0 R from ⟨hy.1,hy.2.trans b₂⟩)).1
  have w := (l (show b ∈ Ioo 0 R from ⟨b₁,b₂⟩)).2.1
  rw [e,Function.comp_apply,Function.comp_apply,show x 0 = p by simp [x],sub_zero] at n
  exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr w) b₁.le).not_gt n

theorem p192_l03 (h : ContDiffAt ℝ 2 u p) (m : IsLocalMax u p) : Δ u p ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simpa [iteratedFDeriv_two_apply] using add_nonpos (maxDiagonal h m 1) (maxDiagonal h m I)
abbrev LaplacianAtMaximum := @p192_l03

abbrev p192_l04 := @Matrix.IsHermitian.trace_eq_sum_eigenvalues
abbrev TraceByEigenvalues := @p192_l04

theorem p192_l05 (h : ContDiffAt ℝ 2 u p) (m : IsLocalMax u p) {lam : ℝ}
    {v : ℂ} (n : v ≠ 0)
    (e : ∀ w, fderiv ℝ (fderiv ℝ u) p v w = lam * inner ℝ v w) : lam ≤ 0 := by
  have l := maxDiagonal h m v
  rw [e,real_inner_self_eq_norm_sq] at l
  exact nonpos_of_mul_nonpos_left l (sq_pos_of_pos (norm_pos_iff.mpr n))
abbrev HessianEigenvalueAtMaximum := @p192_l05

lemma strictComparison (a : 0 < r) (c : ContinuousOn u (closedBall p r))
    (d : ∀ z ∈ ball p r, ContDiffAt ℝ 2 u z)
    (h : ∀ z ∈ ball p r, 0 < Δ u z) {M : ℝ} (b : ∀ z ∈ sphere p r, u z ≤ M) :
    ∀ z ∈ closedBall p r, u z ≤ M := by
  obtain ⟨q,j,m⟩ := (isCompact_closedBall p r).exists_isMaxOn ⟨p,mem_closedBall_self a.le⟩ c
  rcases (mem_closedBall.mp j).eq_or_lt with e|e
  · exact fun _ hz => (m hz).trans (b _ (mem_sphere.mpr e))
  have t : q ∈ ball p r := mem_ball.mpr e
  have l : IsLocalMax u q := by
    filter_upwards [isOpen_ball.mem_nhds t] with z hz
    exact m (ball_subset_closedBall hz)
  exact ((p192_l03 (d _ t) l).not_gt (h _ t)).elim

private def squareRe (z : ℂ) := z.re*z.re

private lemma squareTrace (z : ℂ) : Δ squareRe z = 2 := by
  have E : fderiv ℝ squareRe = fun w => w.re • reCLM + w.re • reCLM :=
    funext fun _ => (reCLM.hasFDerivAt.mul reCLM.hasFDerivAt).fderiv
  have d := (reCLM.hasFDerivAt (x := z)).smul_const reCLM
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,E]
  erw [(d.add d).fderiv]
  norm_num

lemma weakComparison (a : 0 < r) (c : ContinuousOn u (closedBall p r))
    (d : ∀ z ∈ ball p r, ContDiffAt ℝ 2 u z)
    (h : ∀ z ∈ ball p r, 0 ≤ Δ u z) (b : ∀ z ∈ sphere p r, u z ≤ 0) :
    ∀ z ∈ closedBall p r, u z ≤ 0 := by
  have Q : ContDiff ℝ 2 squareRe := reCLM.contDiff.mul reCLM.contDiff
  obtain ⟨M,m⟩ := (isCompact_closedBall p r).bddAbove_image Q.continuous.continuousOn
  intro z hz
  have g (ε : ℝ) (e : 0 < ε) : u z + ε*squareRe z ≤ ε*M := by
    apply strictComparison (u := u + ε • squareRe) a
      (c.add (Q.continuous.continuousOn.const_smul ε))
      (fun w hw => (d w hw).add (Q.contDiffAt.const_smul ε)) _ _ _ hz
    · intro w hw
      have t : ContDiffAt ℝ 2 (ε • squareRe) w := Q.contDiffAt.const_smul ε
      rw [(d w hw).laplacian_add t,laplacian_smul ε Q.contDiffAt,squareTrace,smul_eq_mul]
      linarith [h w hw]
    intro w hw
    change u w + ε*squareRe w ≤ ε*M
    exact (add_le_of_nonpos_left (b w hw)).trans
      (mul_le_mul_of_nonneg_left (m (mem_image_of_mem _ (sphere_subset_closedBall hw))) e.le)
  have T : Tendsto (fun ε : ℝ => u z + ε*squareRe z - ε*M) (𝓝[>] 0) (𝓝 (u z)) := by
    simpa using ((show Continuous (fun ε : ℝ => u z + ε*squareRe z - ε*M) by
      fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact le_of_tendsto T (eventually_mem_nhdsWithin.mono fun ε hε => sub_nonpos.mpr (g ε hε))

theorem exercise_7_4_10 (o : IsOpen U) (k : ContDiffOn ℝ 2 u U)
    (h : Subharmonic (fun z => ↑(u z)) U) (p) (hp : p ∈ U) : 0 ≤ Δ u p := by
  by_contra! b
  have L := (((k.contDiffAt (o.mem_nhds hp)).fderiv_right (m := 1)
    (by norm_num)).fderiv_right (m := 0) (by norm_num))
  have C : ContinuousAt (Δ u) p := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply]
    exact ((L.clm_apply contDiffAt_const).clm_apply contDiffAt_const).continuousAt.add
      ((L.clm_apply contDiffAt_const).clm_apply contDiffAt_const).continuousAt
  obtain ⟨r,a,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (o.mem_nhds hp) (C.eventually (gt_mem_nhds b)))
  have j : closedBall p r ⊆ U := s.trans inter_subset_left
  have c := k.continuousOn.mono j
  obtain ⟨g,d,e⟩ := corollary_7_2_4 a (c.mono sphere_subset_closedBall)
  have y := h.2 p r a j _ d g (fun w hw => by rw [e hw])
  have H (z) (hz : z ∈ ball p r) : ContDiffAt ℝ 2 u z :=
    k.contDiffAt (o.mem_nhds (j (ball_subset_closedBall hz)))
  have T (z) (hz : z ∈ ball p r) : 0 < Δ (extension p r u-u) z := by
    rw [(g z hz).1.laplacian_sub (H z hz),(g z hz).2.eq_of_nhds,Pi.zero_apply,zero_sub]
    exact neg_pos.mpr (s (ball_subset_closedBall hz)).2
  have w := strictComparison a (d.sub c) (fun z hz => (g z hz).1.sub (H z hz))
    T (M := 0) (fun z hz => sub_nonpos.mpr (e hz).le)
  have M : IsLocalMax (extension p r u-u) p := by
    filter_upwards [ball_mem_nhds p a] with z hz
    exact (w _ (ball_subset_closedBall hz)).trans
      (sub_nonneg.mpr (WithBot.coe_le_coe.mp (y p (mem_closedBall_self a.le))))
  have P := mem_ball_self (x := p) a
  exact (p192_l03 ((g _ P).1.sub (H _ P)) M).not_gt (T _ P)
abbrev SubharmonicTraceNonnegative := @exercise_7_4_10

theorem proposition_7_4_6 (o : IsOpen U) (k : ContDiffOn ℝ 2 u U) :
    Subharmonic (fun z => ↑(u z)) U ↔ ∀ z ∈ U, 0 ≤ Δ u z := by
  refine ⟨exercise_7_4_10 o k,fun l =>
    ⟨finiteUSC k.continuousOn.upperSemicontinuousOn,fun p r a s g c d b z hz => ?_⟩⟩
  have h (w) (hw : w ∈ ball p r) := k.contDiffAt (o.mem_nhds (s (ball_subset_closedBall hw)))
  apply WithBot.coe_le_coe.mpr
  apply sub_nonpos.mp
  apply weakComparison a ((k.continuousOn.mono s).sub c) (fun w hw => (h w hw).sub (d w hw).1)
    _ (fun w hw => sub_nonpos.mpr (WithBot.coe_le_coe.mp (b w hw))) z hz
  intro w hw
  rw [(h w hw).laplacian_sub (d w hw).1,(d w hw).2.eq_of_nhds,Pi.zero_apply,sub_zero]
  exact l _ (s (ball_subset_closedBall hw))
abbrev SmoothSubharmonicCriterion := @proposition_7_4_6

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
