import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Lifts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Complex InnerProductSpace Laplacian
variable {u : ℂ → ℝ} {z : ℂ}

private abbrev Hess (u : ℂ → ℝ) (z : ℂ) := fderiv ℝ (fderiv ℝ u) z

def mixedPartial (u : ℂ → ℝ) (z : ℂ) (s : ℂ) :=
  ((Hess u z 1 1 : ℂ) - s * Hess u z 1 I +
    s * ((Hess u z I 1 : ℂ) - s * Hess u z I I))/4

theorem p166_l07 (h : ContDiffAt ℝ 2 u z) :
    4*mixedPartial u z I = (Δ u z : ℂ) ∧ 4*mixedPartial u z (-I) = (Δ u z : ℂ) := by
  have m : Hess u z 1 I = Hess u z I 1 := h.isSymmSndFDerivAt (by simp) 1 I
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [mixedPartial,m,iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    ofReal_add]
  unfold Hess
  constructor <;> apply Complex.ext <;> simp [div_re,div_im] <;> ring
abbrev WirtingerFactorization := @p166_l07

def waveOperator (u : ℂ → ℝ) (z : ℂ) := Hess u z I I - Hess u z 1 1
private def right : ℂ := (2:ℝ)⁻¹ • ((1:ℂ)+I)
private def left : ℂ := (2:ℝ)⁻¹ • ((1:ℂ)-I)

theorem remark_7_1_9 (h : ContDiffAt ℝ 2 u z) :
    waveOperator u z = Hess u z (I-1) (I+1) ∧
    waveOperator u z = -4 * Hess u z left right := by
  have m : Hess u z 1 I = Hess u z I 1 := h.isSymmSndFDerivAt (by simp) 1 I
  simp only [waveOperator,right,left,map_sub,map_add,map_smul,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,m]
  constructor <;> ring
abbrev WaveFactorization := @remark_7_1_9

private def coord (a b : ℝ) : ℂ := a • right + b • left

private lemma alongFirst (a b : ℝ) : HasDerivAt (fun x => coord x b) right a := by
  simpa [coord] using ((hasDerivAt_id' a).smul_const right).add_const (b • left)

private lemma alongSecond (a b : ℝ) : HasDerivAt (coord a) left b := by
  unfold coord; simpa using! ((hasDerivAt_id' b).smul_const left).const_add (a • right)

theorem p169_l42 (h : ContDiff ℝ 2 u) (e : ∀ z, waveOperator u z = 0) :
    ∃ A B : ℝ → ℝ, ContDiff ℝ 2 A ∧ ContDiff ℝ 2 B ∧
      ∀ z : ℂ, u z = A (z.re+z.im) + B (z.re-z.im) := by
  let d := fun z => fderiv ℝ u z right
  have j (a b : ℝ) : HasDerivAt (d ∘ coord a) 0 b := by
    let p := coord a b
    have H : ContDiffAt ℝ 2 u p := h.contDiffAt
    have k := (H.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
    have L : Hess u p left right = 0 := by
      linarith [(remark_7_1_9 H).2,e p]
    have T := (k.hasFDerivAt.clm_apply (hasFDerivAt_const right p)).comp_hasDerivAt b
      (alongSecond a b)
    simpa [d,Hess,p] using (show HasDerivAt (d ∘ coord a) 0 b by
      rw [← L]; simpa [d,Hess,p] using T)
  have J (a b) : d (coord a b) = d (coord a 0) :=
    is_const_of_deriv_eq_zero (fun x => (j a x).differentiableAt) (fun x => (j a x).deriv) b 0
  have H (a b) : HasDerivAt (fun t => u (coord t b)) (d (coord a b)) a :=
    (h.differentiable two_ne_zero _).hasFDerivAt.comp_hasDerivAt a (alongFirst a b)
  have V (b a) : HasDerivAt (fun x => u (coord x b)-u (coord x 0)) 0 a := by
    simpa [J a b] using! (H a b).sub (H a 0)
  refine ⟨fun a => u (coord a 0),fun b => u (coord 0 b) - u (coord 0 0),
    h.comp (by unfold coord; fun_prop), (h.comp (by unfold coord; fun_prop)).sub contDiff_const,
    fun z => ?_⟩
  have T := is_const_of_deriv_eq_zero (fun x => (V (z.re-z.im) x).differentiableAt)
    (fun x => (V (z.re-z.im) x).deriv) (z.re+z.im) 0
  have C : coord (z.re+z.im) (z.re-z.im) = z := by
    apply Complex.ext <;> simp [coord,left,right,real_smul] <;> ring
  rw [C] at T
  linarith
abbrev TravelingWaveProfiles := @p169_l42

private lemma profileHessian {A : ℝ → ℝ} (L : ℂ →L[ℝ] ℝ) (a : Differentiable ℝ A)
    (b : Differentiable ℝ (deriv A)) (z : ℂ) :
    HasFDerivAt (fderiv ℝ (A ∘ L)) ((deriv (deriv A) (L z) • L).smulRight L) z := by
  have e : fderiv ℝ (A ∘ L) = fun x => deriv A (L x) • L := funext fun x =>
    ((a (L x)).hasDerivAt.comp_hasFDerivAt x L.hasFDerivAt).fderiv
  rw [e]
  exact ((b (L z)).hasDerivAt.comp_hasFDerivAt z L.hasFDerivAt).smul_const L

theorem p169_l44 {A B : ℝ → ℝ} (a : Differentiable ℝ A) (a' : Differentiable ℝ (deriv A))
    (b : Differentiable ℝ B) (b' : Differentiable ℝ (deriv B)) (z : ℂ) :
    waveOperator (fun z => A (z.re+z.im) + B (z.re-z.im)) z = 0 := by
  let P := reCLM + imCLM
  let Q := reCLM - imCLM
  change waveOperator ((A ∘ P)+(B ∘ Q)) z = 0
  have E : fderiv ℝ ((A ∘ P)+(B ∘ Q)) = fderiv ℝ (A ∘ P) + fderiv ℝ (B ∘ Q) :=
    funext fun x => fderiv_add ((a.comp P.differentiable) x) ((b.comp Q.differentiable) x)
  unfold waveOperator Hess
  rw [E,((profileHessian P a a' z).add (profileHessian Q b b' z)).fderiv]
  simp [P,Q]
abbrev TwoOpposingWaves := @p169_l44

theorem p178_l12 :
    ∃ F : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ 2 (F n)) ∧
      TendstoUniformly F (fun _ => 0) Filter.atTop ∧ ∀ n, Δ (F n) 0 = -1 := by
  let a := fun n : ℕ => (n:ℝ)+1
  let A := fun (n : ℕ) (x : ℝ) => Real.cos (a n*x)/(a n)^2
  have j (n) : 0 < a n := by unfold a; positivity
  have d (n) (x : ℝ) : HasDerivAt (A n) (-Real.sin (a n*x)*a n/(a n)^2) x :=
    by simpa using! (((hasDerivAt_id' x).const_mul (a n)).cos.div_const ((a n)^2))
  have D (n) (x : ℝ) : HasDerivAt (deriv (A n)) (-(Real.cos (a n*x)*a n)*a n/(a n)^2) x := by
    rw [show deriv (A n) = _ from funext (fun x => (d n x).deriv)]
    simpa using! ((((hasDerivAt_id' x).const_mul (a n)).sin.neg.mul_const (a n)).div_const ((a n)^2))
  refine ⟨fun n => A n ∘ reCLM,fun n => by unfold A; fun_prop,?_,fun n => ?_⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε h
    have l := Filter.tendsto_atTop_add_const_right Filter.atTop 1
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [l.eventually (Filter.eventually_gt_atTop (1/ε))] with n hn
    intro z
    have b : 1/ε < a n := hn
    simp only [Function.comp_apply,A,Real.dist_eq,zero_sub,abs_neg,abs_div,abs_of_pos
      (sq_pos_of_pos (j n)),div_lt_iff₀ (sq_pos_of_pos (j n))]
    have w : 1 ≤ a n := by unfold a; simp
    exact (Real.abs_cos_le_one _).trans_lt (by
      nlinarith [(div_lt_iff₀ h).mp b,mul_le_mul_of_nonneg_left
        (show a n ≤ a n ^ 2 by nlinarith) h.le])
  have L := profileHessian reCLM (fun x => (d n x).differentiableAt)
    (fun x => (D n x).differentiableAt) 0
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply,L.fderiv,(D n 0).deriv]
  field_simp [(j n).ne']
  <;> ring
abbrev UniformLimitLosesTrace := p178_l12

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
