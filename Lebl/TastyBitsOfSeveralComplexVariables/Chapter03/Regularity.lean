import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.AnalyticData
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Cartan
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Taylor
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Filter Metric Set Chapter01 Chapter02 InnerProductSpace
open scoped Topology ContDiff NNReal
variable {n : ℕ} {U : Set (Space n)}

-- Index the multilinear slots of a monomial by the occurrences of its variables.
private lemma monomial_form (m : ℕ) (α : MultiIndex n) (h : Degree α = m) :
    ∃ B : ContinuousMultilinearMap ℂ (fun _ : Fin m => Space n) ℂ, ‖B‖ ≤ 1 ∧
      ∀ z, B (fun _ => z) = Monomial z α := by
  classical
  let e : Fin m ≃ (Σ i, Fin (α i)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma,← h,Degree,p018_l79])
  let P (j : Fin m) : Space n →L[ℂ] ℂ := ContinuousLinearMap.proj (e j).1
  let B := ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ
  refine ⟨B.compContinuousLinearMap P, (B.norm_compContinuousLinearMap_le P).trans ?_,fun z => ?_⟩
  · rw [show ‖B‖ = 1 from ContinuousMultilinearMap.norm_mkPiAlgebra,one_mul]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ =>
      (P i).opNorm_le_bound zero_le_one fun x => by
        rw [one_mul]; exact norm_le_pi_norm x _
  · change (∏ j, z (e j).1) = _
    rw [Fintype.prod_equiv e _ (fun i => z i.1) (fun _ => rfl),Fintype.prod_sigma]
    simp [Monomial,p018_l35]

-- A scalar Taylor series on a box gives a norm-convergent Fréchet series
-- on a smaller ball. A single real radial argument controls every degree.
theorem p106_l38 (o : IsOpen U) {f : Space n → ℂ} (d : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  classical
  intro a ha
  obtain ⟨R,hR,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds ha)
  let r : Radius n := ⟨fun _ => R,fun _ => hR⟩
  have s : closure (Polydisc a r) ⊆ U := by
    apply Subset.trans _ b
    apply closure_minimal _ isClosed_closedBall
    exact fun x hx => mem_closedBall.mpr ((dist_pi_le_iff hR.le).mpr fun i => (mem_ball.mp (hx i)).le)
  let c := TaylorCoefficient f a
  have sum : ∀ x ∈ Polydisc a r, PowerSum c a x (f x) :=
    (theorem_1_2_1 (a := a) (r := r) (d.continuousOn.mono s)
      (of_joint (box_open _ _) (d.mono (subset_closure.trans s)))).1
  let ρ : ℝ≥0 := ⟨R/2,(half_pos hR).le⟩
  let w : Space n := fun _ => (ρ:ℝ)
  have t := sum (a+w) (fun i => by
    rw [mem_ball,dist_eq_norm_sub,Pi.add_apply,add_sub_cancel_left]
    rw [show w i = ((R/2:ℝ) : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hR)]
    exact half_lt_self hR)
  let D (m : ℕ) := (p018_l79 (n := n)) ⁻¹' {m}
  haveI (m : ℕ) : Fintype (D m) := ((p037_l28 t).2 m).1.fintype
  choose B normB evalB using fun m (α : D m) => monomial_form m α.val α.property
  let p : FormalMultilinearSeries ℂ (Space n) ℂ := fun m => ∑ α : D m, c α.val • B m α
  refine ⟨p,ρ,?_,by exact_mod_cast (show 0 < ρ from half_pos hR),?_⟩
  · have u := (HasSum.tsum_fiberwise t.summable.norm.hasSum p018_l79).summable
    apply p.le_radius_of_summable
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ u
    intro m
    change ‖∑ α : D m, c α.val • B m α‖ * (ρ:ℝ)^m ≤
      ∑' α : D m, ‖p019_l30 c a (a+w) α.val‖
    apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ (ρ:ℝ)^m)).trans
    rw [Finset.sum_mul,tsum_fintype]
    apply Finset.sum_le_sum
    intro α _
    have deg : ∑ i, α.val i = m := α.property
    simp only [p019_l30,add_sub_cancel_left,norm_mul,p018_l40,w,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg ρ.coe_nonneg,Finset.prod_pow_eq_pow_sum,deg,norm_smul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (normB m α))
      (by positivity)
  · intro y hy
    rw [Metric.eball_coe,mem_ball,dist_zero_right] at hy
    have v : a+y ∈ Polydisc a r := by
      intro i
      rw [mem_ball,dist_eq_norm_sub,Pi.add_apply,add_sub_cancel_left]
      exact (norm_le_pi_norm y i).trans_lt (hy.trans (half_lt_self hR))
    convert! (p037_l28 (sum _ v)).1 using 1
    funext m
    change (∑ α : D m, c α.val • B m α) (fun _ => y) =
      ∑' α : D m, c α.val * p018_l35 (a+y-a) α.val
    rw [ContinuousMultilinearMap.sum_apply,tsum_fintype,add_sub_cancel_left]
    simp [evalB,Monomial]
abbrev JointTaylorAnalytic := @p106_l38

theorem p106_l38_real (o : IsOpen U) {f : Space n → ℂ} (d : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℝ f U := (p106_l38 o d).restrictScalars (𝕜 := ℝ)
abbrev HolomorphicRealAnalytic := @p106_l38_real

private lemma line_trace (o : IsOpen U) {u : Space n → ℝ} (h : Pluriharmonic U u)
    {x : Space n} (hx : x ∈ U) (v : Space n) :
    Hessian u x v v + Hessian u x (I • v) (I • v) = 0 := by
  let L := Chapter02.line x v
  let A : ℂ →L[ℝ] Space n := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
  have dl (z) : HasFDerivAt L A z := A.hasFDerivAt.const_add x
  have z : L 0 = x := by simp [L,Chapter02.line]
  have e : fderiv ℝ (u ∘ L) =ᶠ[𝓝 0] fun y => (fderiv ℝ u (L y)).comp A := by
    filter_upwards [(dl 0).continuousAt.preimage_mem_nhds (o.mem_nhds (z.symm ▸ hx))] with y hy
    exact (((h.1.contDiffAt (o.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.comp y
      (dl y)).fderiv
  let C := (ContinuousLinearMap.compL ℝ ℂ (Space n) ℝ).flip A
  have d : DifferentiableAt ℝ (fderiv ℝ u) (L 0) :=
    ((h.1.contDiffAt (o.mem_nhds (show L 0 ∈ U by rwa [z]))).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have eq := ((C.hasFDerivAt.comp 0 (d.hasFDerivAt.comp 0 (dl 0))).congr_of_eventuallyEq e).fderiv
  have t := (h.2 x v 0 (show L 0 ∈ U by rwa [z])).2.self_of_nhds
  change Laplacian.laplacian (u ∘ L) 0 = 0 at t
  rw [laplacian_eq_iteratedFDeriv_complexPlane] at t
  simp only [iteratedFDeriv_two_apply,eq,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at t
  change Hessian u (L 0) ((1:ℂ) • v) ((1:ℂ) • v) +
    Hessian u (L 0) (I • v) (I • v) = 0 at t
  simpa [z] using t

-- Polarize the zero trace to obtain a closed conjugate differential. The
-- primitive is taken on a ball, not on the possibly multiply connected U.
theorem exercise_3_1_4 (o : IsOpen U) {u : Space n → ℝ} (h : Pluriharmonic U u) :
    AnalyticOnNhd ℝ u U := by
  intro x hx
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds hx)
  let J : Space n →L[ℝ] Space n := (I • ContinuousLinearMap.id ℂ (Space n)).restrictScalars ℝ
  let C := (ContinuousLinearMap.compL ℝ (Space n) (Space n) ℝ).flip J
  let A (y) := C (fderiv ℝ u y)
  have da (y) (hy : y ∈ ball x r) : HasFDerivAt A (C.comp (Hessian u y)) y :=
    C.hasFDerivAt.comp y (((h.1.contDiffAt (o.mem_nhds (s hy))).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have sym (y) (hy : y ∈ ball x r) (v w : Space n) :
      fderiv ℝ A y v w = fderiv ℝ A y w v := by
    rw [(da y hy).fderiv]
    change Hessian u y v (I • w) = Hessian u y w (I • v)
    have k : ∀ a b, Hessian u y a b = Hessian u y b a :=
      (h.1.contDiffAt (o.mem_nhds (s hy))).isSymmSndFDerivAt (by simp)
    have q := line_trace o h (s hy) (v + I • w)
    rw [smul_add,J_sq] at q
    simp only [map_add,map_neg,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
      k (I • w) v,k (I • v) w] at q
    linarith [line_trace o h (s hy) v,line_trace o h (s hy) w]
  obtain ⟨g,dg⟩ := (convex_ball x r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_ball (fun y hy => (da y hy).differentiableAt.differentiableWithinAt) sym
  let F (y) := (u y:ℂ) - I * (g y:ℂ)
  have holo : DifferentiableOn ℂ F (ball x r) := by
    intro y hy
    have du := (h.1.contDiffAt (o.mem_nhds (s hy))).differentiableAt (by simp)
    have df := (ofRealCLM.hasFDerivAt.comp y du.hasFDerivAt).sub
      ((ofRealCLM.hasFDerivAt.comp y (dg y hy)).const_smul I)
    apply DifferentiableAt.differentiableWithinAt
    apply (p063_l57 (show DifferentiableAt ℝ F y from df.differentiableAt)).mpr
    intro v
    rw [show fderiv ℝ F y = _ from df.fderiv]
    change (fderiv ℝ u y v : ℂ) - I * (fderiv ℝ u y (I • v) : ℂ) +
      I * ((fderiv ℝ u y (I • v) : ℂ) - I * (fderiv ℝ u y (I • I • v) : ℂ)) = 0
    rw [J_sq,map_neg,ofReal_neg]
    linear_combination (fderiv ℝ u y v : ℂ) * I_sq
  have eq : reCLM ∘ F = u := by funext y; simp [F]
  exact eq ▸ (reCLM.analyticAt _).comp (p106_l38_real isOpen_ball holo x (mem_ball_self hr))
abbrev RealAnalyticPluriharmonic := @exercise_3_1_4

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
