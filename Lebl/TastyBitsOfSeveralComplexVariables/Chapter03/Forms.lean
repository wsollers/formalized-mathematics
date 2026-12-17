import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Traces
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

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
