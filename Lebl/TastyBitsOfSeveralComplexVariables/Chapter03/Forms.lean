import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Traces
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.MatrixMass
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Chapter01 Chapter02 Complex
open scoped ContDiff

-- Remove a multiple of the real conormal so that the resulting ambient
-- covector is complex linear. Its values on tangent vectors are unchanged.
private lemma correct_covector {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℝ] ℂ) (D : E →L[ℝ] ℝ) (hD : D ≠ 0)
    (h : ∀ v, D v = 0 → D (I • v) = 0 → A v + I * A (I • v) = 0) :
    ∃ T : E →L[ℂ] ℂ, ∀ v, D v = 0 → T v = A v := by
  have hn : D.toLinearMap ≠ 0 := fun e => hD (ContinuousLinearMap.ext fun x => DFunLike.congr_fun e x)
  obtain ⟨x,hx⟩ := LinearMap.surjective hn 1
  change D x = 1 at hx
  let b := D (I • x)
  let u := (1+b^2)⁻¹ • (x + b • I • x)
  have du : D u = 1 := by
    simp only [u,map_smul,map_add,hx,smul_eq_mul]
    change (1+b^2)⁻¹ * (1 + b*b) = 1
    rw [← sq,inv_mul_cancel₀ (by positivity)]
  have di : D (I • u) = 0 := by
    unfold u
    rw [smul_comm I (1+b^2)⁻¹,smul_add,smul_comm I b,J_sq]
    simp [hx,b]
  let c := A u + I * A (I • u)
  let B := A - c • (ofRealCLM.comp D)
  have e (v : E) : B (I • v) = I • B v := by
    let w := v - D v • u + D (I • v) • I • u
    have iw : I • w = I • v - D v • I • u - D (I • v) • u := by
      unfold w
      rw [smul_add,smul_sub,smul_comm I (D v),smul_comm I (D (I • v)),J_sq,smul_neg,sub_eq_add_neg]
      simp [sub_eq_add_neg]
    have a := h w (by simp [w,du,di]) (by rw [iw]; simp [du,di])
    rw [iw] at a
    simp only [w,map_add,map_sub,map_smul,Complex.real_smul] at a
    simp only [B,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply,ofRealCLM_apply,smul_eq_mul,c]
    have q := congrArg (fun z => I*z) a
    simp only [mul_add,mul_sub,← mul_assoc,I_mul_I,neg_one_mul,mul_zero] at q
    linear_combination -q + (A (I • u) * D v) * I_sq
  let T : E →L[ℂ] ℂ :=
    { toFun := B
      map_add' := map_add B
      map_smul' := by
        intro z v
        change B (z • v) = z • B v
        conv_lhs => rw [← re_add_im z,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
        rw [map_add,map_smul,map_smul,e,← Complex.coe_smul,← Complex.coe_smul,
          ← mul_smul,← add_smul,re_add_im]
      cont := B.continuous }
  exact ⟨T,fun v hv => show B v = A v by simp [B,hv]⟩

variable {n : ℕ} {M : Set (Space n)} {p : Space n} {r : Space n → ℝ}
  {f F : Space n → ℂ}

theorem lemma_3_3_5 (h : SmoothCR M f) (d : DefiningFunction ∞ M p r)
    (a : germTrace ∞ M f p F) :
    ∃ c : Fin n → ℂ, ∀ v ∈ TangentKernel r p, fderiv ℝ F p v = ∑ j, c j * v j := by
  obtain ⟨G,⟨⟨V,hV,_,dg⟩,eg⟩,cr⟩ := h.2 p d.1
  obtain ⟨T,t⟩ := correct_covector (fderiv ℝ G p) (fderiv ℝ r p) (local_data d).2.1
    (fun v hv hi => cr r d v ⟨hv,hi⟩)
  refine ⟨fun j => T (Pi.single j 1),fun v hv => ?_⟩
  obtain ⟨⟨U,hU,_,df⟩,ef⟩ := a
  rw [exercise_3_2_3 d hv ((df.contDiffAt hU).differentiableAt (by simp))
    ((dg.contDiffAt hV).differentiableAt (by simp))
    ((ef.and eg).mono fun _ e m => (e.1 m).trans (e.2 m).symm),← t v hv]
  have s : (∑ j, v j • (Pi.single j 1 : Space n)) = v := by
    funext i; simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← s,map_sum]
  simp [mul_comm]
abbrev TangentialHolomorphicCoframe := @lemma_3_3_5

-- Evaluation of df ∧ dz on n+1 real tangent vectors.
theorem p119_l47 (h : SmoothCR M f) (d : DefiningFunction ∞ M p r)
    (a : germTrace ∞ M f p F) (v : Fin (n+1) → Space n)
    (hv : ∀ j, v j ∈ TangentKernel r p) :
    let A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
      Matrix.of (Fin.cons (fun j => fderiv ℝ F p (v j)) (fun i j => v j i))
    A.det = 0 := by
  intro A
  obtain ⟨c,hc⟩ := lemma_3_3_5 h d a
  let b : Fin (n+1) → ℂ := Fin.cons 0 c
  have s : (∑ i, b i • A i) = A 0 := by
    funext j
    simp [Fin.sum_univ_succ,Finset.sum_apply,A,b,hc _ (hv j)]
  have z := Matrix.det_updateRow_sum A 0 b
  rw [s,Matrix.updateRow_eq_self] at z
  simpa [b] using z
abbrev ClosedTangentialForm := @p119_l47

def p121_l11 (v : Fin n → Space n) (g F P : Space n → ℂ) (p : Space n) :=
  g p * F p * P p * Matrix.det (Matrix.of (fun i j => v j i))
abbrev WeightedHolomorphicVolume := @p121_l11

-- Use the first row for the differential of the coefficient. The
-- derivative of the holomorphic weight, like that of the trace, is a
-- linear combination of the remaining rows when evaluated on tangents.
theorem claim_3_3_6_differential (h : SmoothCR M f) (d : DefiningFunction ∞ M p r)
    (a : germTrace ∞ M f p F) {P g : Space n → ℂ}
    (b : DifferentiableAt ℂ P p) (c : DifferentiableAt ℝ g p)
    (v : Fin (n+1) → Space n) (hv : ∀ j, v j ∈ TangentKernel r p) :
    let A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
      Matrix.of (Fin.cons (fun j => fderiv ℝ F p (v j)) (fun i j => v j i))
    (A.updateRow 0 (fun j => fderiv ℝ (g * (F * P)) p (v j))).det =
      (F p * P p) * (A.updateRow 0 (fun j => fderiv ℝ g p (v j))).det := by
  intro A
  let W (j) := fderiv ℝ P p (v j)
  let u : Fin (n+1) → ℂ := Fin.cons 0 (fun i => fderiv ℂ P p (Pi.single i 1))
  have ew : W = ∑ i, u i • A i := by
    funext j
    have s : (∑ i, v j i • (Pi.single i 1 : Space n)) = v j := by
      funext i; simp [Finset.sum_apply,Pi.single_apply]
    change fderiv ℝ P p (v j) = _
    rw [b.fderiv_restrictScalars ℝ]
    change fderiv ℂ P p (v j) = _
    conv_lhs => rw [← s,map_sum]
    simp [u,A,Fin.sum_univ_succ,Finset.sum_apply,mul_comm]
  have dw : (A.updateRow 0 W).det = 0 := by rw [ew,Matrix.det_updateRow_sum]; simp [u]
  have da : A.det = 0 := p119_l47 h d a v hv
  obtain ⟨⟨V,t,_,q⟩,_⟩ := a
  have df := (q.contDiffAt t).differentiableAt (by simp)
  have eq : (fun j => fderiv ℝ (g * (F * P)) p (v j)) =
      g p • (F p • W + P p • A 0) + (F p * P p) • (fun j => fderiv ℝ g p (v j)) := by
    funext j
    rw [(c.hasFDerivAt.mul (df.hasFDerivAt.mul (b.restrictScalars ℝ).hasFDerivAt)).fderiv]
    simp [A,W]
  rw [eq,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.det_updateRow_add,
    Matrix.det_updateRow_smul,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self,dw,da,
    Matrix.det_updateRow_smul]
  ring
abbrev CutoffDerivativeOnly := @claim_3_3_6_differential

section CylinderStokes

open Set Filter Metric MeasureTheory
open scoped Topology

-- The segment parameter comes first, followed by x₁,…,xₙ. With this
-- convention, restriction to the top contributes with positive sign.
abbrev CylinderPoint (n : ℕ) := Column n × ℝ
abbrev CylinderForm (n : ℕ) :=
  CylinderPoint n → (CylinderPoint n) [⋀^Fin n]→L[ℝ] ℂ

def horizontalFrame (j : Fin n) : CylinderPoint n := (EuclideanSpace.single j 1,0)

def cylinderFrame (n : ℕ) : Fin (n+1) → CylinderPoint n :=
  Fin.cons (0,1) horizontalFrame

private lemma horizontalIntegral {R : ℝ} (positive : 0 < R)
    (f : Column n → ℂ) (smooth : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ 1 f x)
    (off : ∀ x, R ≤ ‖x‖ → f x = 0) (v : Column n) :
    ∫ x in ball (0 : Column n) R, fderiv ℝ f x v = 0 := by
  have outside (x) (hx : R < ‖x‖) : f =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono fun y h => off y h.le
  have regular : ContDiff ℝ 1 f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    rcases le_or_gt ‖x‖ R with h|h
    · exact smooth _ (mem_closedBall_zero_iff.mpr h)
    exact contDiffAt_const.congr_of_eventuallyEq (outside x h)
  have compact : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Column n) R)
    exact fun x hx => off x (le_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h)))
  have i : Integrable f := regular.continuous.integrable_of_hasCompactSupport compact
  have j : Integrable (fun x => fderiv ℝ f x v) :=
    ((regular.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (compact.fderiv_apply ℝ v)
  have zero : ∫ x, fderiv ℝ f x v = 0 := by
    have z := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ => (1 : ℂ)) (g := f) (v := v)
      (by simp) (by simpa using j) (by simpa using i)
      (fun _ _ => differentiableAt_const _) (fun x _ => regular.differentiable one_ne_zero x)
    simpa using z
  rw [← zero]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere_of_ne_zero volume (0 : Column n) positive.ne')]
    with x hx out
  have ne : ‖x‖ ≠ R := by simpa [mem_sphere] using hx
  have large : R < ‖x‖ := lt_of_le_of_ne (not_lt.mp (mt mem_ball_zero_iff.mpr out)) ne.symm
  rw [(outside x large).fderiv_eq]
  simp

private lemma cylinderPartial_integrable {R : ℝ} {f : CylinderPoint n → ℂ}
    (sm : ∀ u ∈ closedBall 0 R ×ˢ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f u)
    (v : CylinderPoint n) :
    IntegrableOn (fun u => fderiv ℝ f u v) (ball 0 R ×ˢ Ioo (0 : ℝ) 1) := by
  have c : ContinuousOn (fun u => fderiv ℝ f u v) (closedBall 0 R ×ˢ Icc (0 : ℝ) 1) :=
    fun u hu => ((sm u hu).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const |>.continuousWithinAt
  exact (c.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
    (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self)

-- For each time, integration by parts against 1 kills a spatial
-- derivative. The support condition is exactly the vanishing cutoff.
private lemma cylinderHorizontal {R : ℝ} (positive : 0 < R) {f : CylinderPoint n → ℂ}
    (sm : ∀ u ∈ closedBall 0 R ×ˢ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f u)
    (off : ∀ u, R ≤ ‖u.1‖ → f u = 0) (v : Column n) :
    ∫ u in ball (0 : Column n) R ×ˢ Ioo (0 : ℝ) 1, fderiv ℝ f u (v,0) = 0 := by
  have int := cylinderPartial_integrable sm (v,0)
  rw [Measure.volume_eq_prod] at int ⊢
  unfold IntegrableOn at int
  rw [← Measure.prod_restrict] at int ⊢
  rw [integral_prod_symm _ int]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  let g (x : Column n) := f (x,t)
  have reg (x) (hx : x ∈ closedBall (0 : Column n) R) : ContDiffAt ℝ 1 g x :=
    (sm (x,t) ⟨hx,Ioo_subset_Icc_self ht⟩).comp x (contDiffAt_id.prodMk contDiffAt_const)
  rw [← horizontalIntegral positive g reg (fun x hx => off (x,t) hx) v]
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  have along := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
  have eq := ((sm (x,t) ⟨ball_subset_closedBall hx,Ioo_subset_Icc_self ht⟩).differentiableAt_one
    |>.hasFDerivAt.comp x along).fderiv
  exact (congrArg (fun A : Column n →L[ℝ] ℂ => A v) eq).symm

-- The time derivative contributes the upper and lower values with
-- opposite signs. The cutoff permits integrating either face over all x.
private lemma cylinderVertical {R : ℝ} {f : CylinderPoint n → ℂ}
    (sm : ∀ u ∈ closedBall 0 R ×ˢ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f u)
    (off : ∀ u, R ≤ ‖u.1‖ → f u = 0) :
    (∫ u in ball (0 : Column n) R ×ˢ Ioo (0 : ℝ) 1, fderiv ℝ f u (0,1)) =
      (∫ x, f (x,1)) - ∫ x, f (x,0) := by
  have integral (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      IntegrableOn (fun x => f (x,t)) (ball (0 : Column n) R) := by
    have c : ContinuousOn (fun x => f (x,t)) (closedBall (0 : Column n) R) := by
      intro x hx
      have path : ContinuousAt (fun y : Column n => (y,t)) x := by fun_prop
      exact ((sm (x,t) ⟨hx,ht⟩).continuousAt.comp (f := fun y => (y,t)) (x := x) path).continuousWithinAt
    exact (c.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have face (t : ℝ) : (∫ x, f (x,t)) = ∫ x in ball (0 : Column n) R, f (x,t) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact off (x,t) (not_lt.mp (mt mem_ball_zero_iff.mpr hx))
  have int := cylinderPartial_integrable sm (0,1)
  rw [Measure.volume_eq_prod] at int ⊢
  rw [setIntegral_prod _ int,face 1,face 0,← integral_sub
    (integral 1 (right_mem_Icc.mpr zero_le_one)) (integral 0 (left_mem_Icc.mpr zero_le_one))]
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  let g (t : ℝ) := f (x,t)
  let dg (t : ℝ) := fderiv ℝ f (x,t) (0,1)
  have first (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (dg t) t := by
    have path := (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
    exact ((sm (x,t) ⟨ball_subset_closedBall hx,ht⟩).differentiableAt_one.hasFDerivAt
      |>.comp_hasDerivAt t path)
  have c : ContinuousOn dg (Icc (0 : ℝ) 1) := by
    intro t ht
    have path : ContinuousAt (fun s : ℝ => (x,s)) t := by fun_prop
    exact (((sm (x,t) ⟨ball_subset_closedBall hx,ht⟩).continuousAt_fderiv one_ne_zero).comp
      path |>.clm_apply continuousAt_const).continuousWithinAt
  change (∫ t in Ioo (0 : ℝ) 1, dg t) = g 1 - g 0
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun t ht => (first t ht).continuousAt.continuousWithinAt)
    (fun t ht => first t (Ioo_subset_Icc_self ht))
    (c.intervalIntegrable_of_Icc zero_le_one)

-- Stokes on the parameter cylinder, for forms vanishing at and beyond
-- the wall, as on pp. 121–122. The form is already pulled back by
-- (x,t) ↦ (x,t • y'). Only regularity on the closed cylinder is needed.
theorem p121_l45 {R : ℝ} (positive : 0 < R) {form : CylinderForm n}
    (sm : ∀ u ∈ closedBall 0 R ×ˢ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 form u)
    (off : ∀ u, R ≤ ‖u.1‖ → form u = 0) :
    (∫ u in ball (0 : Column n) R ×ˢ Ioo (0 : ℝ) 1, extDeriv form u (cylinderFrame n)) =
      (∫ x, form (x,1) horizontalFrame) - ∫ x, form (x,0) horizontalFrame := by
  let D := ball (0 : Column n) R ×ˢ Ioo (0 : ℝ) 1
  let v := cylinderFrame n
  let f (j : Fin (n+1)) (u : CylinderPoint n) := form u (j.removeNth v)
  have regular (j) (u) (hu : u ∈ closedBall 0 R ×ˢ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 1 (f j) u :=
    (ContinuousAlternatingMap.apply ℝ (CylinderPoint n) ℂ
      (j.removeNth v)).contDiff.contDiffAt.comp u (sm u hu)
  have vanishes (j) (u : CylinderPoint n) (hu : R ≤ ‖u.1‖) : f j u = 0 := by
    simp [f,off u hu]
  let term (j : Fin (n+1)) (u : CylinderPoint n) :=
    (-1 : ℤ) ^ j.val • fderiv ℝ (f j) u (v j)
  have eq : (∫ u in D, extDeriv form u v) = ∫ u in D, ∑ j, term j u := by
    apply setIntegral_congr_fun (measurableSet_ball.prod measurableSet_Ioo)
    intro u hu
    exact extDeriv_apply (sm u ⟨ball_subset_closedBall hu.1,
      Ioo_subset_Icc_self hu.2⟩).differentiableAt_one v
  have integrable (j : Fin (n+1)) : IntegrableOn (term j) D :=
    (cylinderPartial_integrable (regular j) (v j)).smul ((-1 : ℤ)^j.val)
  rw [eq,integral_finsetSum _ (fun j _ => integrable j),Fin.sum_univ_succ]
  have side (j : Fin n) : (∫ u in D, term j.succ u) = 0 := by
    unfold term
    rw [(cylinderPartial_integrable (regular j.succ) (v j.succ)).integral_smul]
    have z : (∫ u in D, fderiv ℝ (f j.succ) u (v j.succ)) = 0 :=
      cylinderHorizontal positive (regular j.succ) (vanishes j.succ) (EuclideanSpace.single j 1)
    rw [z,smul_zero]
  rw [Finset.sum_eq_zero (fun j _ => side j),add_zero]
  have frame : (0 : Fin (n+1)).removeNth v = horizontalFrame := by
    funext j
    simp [v,cylinderFrame]
  have vertical := cylinderVertical (regular 0) (vanishes 0)
  simpa [D,term,f,frame,show v 0 = (0,1) from rfl] using vertical

abbrev StokesOnCutoffCylinder := @p121_l45

end CylinderStokes

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
