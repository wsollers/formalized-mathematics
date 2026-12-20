import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.MatrixMass
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Filter Set Complex MeasureTheory Asymptotics
open scoped Topology Uniformity Real

-- Both arguments move. A derivative at a fixed base point alone would
-- not justify taking the limit along the compact parameter set.
theorem p125_l75 {E F α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {D : E →L[ℝ] F}
    {p : E} (d : HasStrictFDerivAt φ D p) {l : Filter α} {q : α → E} {s : α → ℝ}
    (t : Tendsto q l (𝓝 p)) (u : Tendsto s l (𝓝 0)) (v : ∀ᶠ i in l, s i ≠ 0) (x : E) :
    Tendsto (fun i => (s i)⁻¹ • (φ (q i + s i • x) - φ (q i))) l (𝓝 (D x)) := by
  let y (i : α) := q i + s i • x
  have r : Tendsto y l (𝓝 p) := by simpa [y] using t.add (u.smul (tendsto_const_nhds (x := x)))
  have b : (fun i => y i - q i) =O[l] s :=
    isBigO_iff.mpr ⟨‖x‖,Eventually.of_forall fun i => by simp [y,norm_smul,mul_comm]⟩
  have a := ((d.isLittleO.comp_tendsto (r.prodMk_nhds t)).trans_isBigO b).tendsto_inv_smul_nhds_zero
  rw [← tendsto_sub_nhds_zero_iff]
  refine a.congr' ?_
  filter_upwards [v] with i hi
  simp [Function.comp_def,y,smul_sub,inv_smul_smul₀ hi]
abbrev MovingDifferenceQuotient := @p125_l75

variable {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set (Column n × X)} {φ : Column n × X → Column n}

def sliceExp (x y : Column n) :=
  exp (-p118_l25 (fun i => (x i:ℂ) + I * (y i:ℂ)))

private lemma norm_sliceExp (x y : Column n) :
    ‖sliceExp x y‖ = Real.exp (-‖x‖^2 + ‖y‖^2) := by
  rw [sliceExp,norm_exp,neg_re,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  congr 1
  rw [p118_l25,re_sum]
  simp only [sq,add_re,mul_re,add_im,mul_im,ofReal_re,ofReal_im,I_re,I_im]
  simp [Finset.sum_sub_distrib]; ring

private def shifted (p : Column n × X) (s : ℝ) (x : Column n) := p + s • (x,(0:X))

def p124_l32 (φ : Column n × X → Column n) (a : Column n × X → ℂ)
    (j : ℕ) (p : Column n × X) :=
  let s := (Real.sqrt j)⁻¹
  ∫ x : Column n, sliceExp x (s⁻¹ • (φ (shifted p s x) - φ p)) * a (shifted p s x)
abbrev RescaledTopIntegral := @p124_l32

theorem exercise_3_3_8 (k : IsCompact K) (c : Continuous φ)
    (d : ∀ p ∈ K, HasStrictFDerivAt φ (fderiv ℝ φ p) p)
    {a : Column n × X → ℂ} (ca : Continuous a) {C : ℝ} (bd : ∀ p, ‖a p‖ ≤ C)
    (small : ∀ p ∈ K, ∀ x, a (p + (x,0)) ≠ 0 →
      ‖φ (p + (x,0)) - φ p‖ ≤ ‖x‖/4) :
    TendstoUniformlyOn (p124_l32 φ a)
      (fun p => ∫ x : Column n, sliceExp x (fderiv ℝ φ p (x,0)) * a p) atTop K := by
  let s (j : ℕ) := (Real.sqrt j)⁻¹
  have ts : Tendsto s atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  let G (i : ℕ × (Column n × X)) (x : Column n) :=
    sliceExp x ((s i.1)⁻¹ • (φ (shifted i.2 (s i.1) x) - φ i.2)) * a (shifted i.2 (s i.1) x)
  let g (x : Column n) := Real.exp (-(15/16) * ‖x‖^2) * C
  have i := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < (((15/16:ℝ):ℂ)).re by norm_num) 0 (0 : Column n)).norm
  have ig : Integrable g := by
    simpa [g,norm_exp,← ofReal_pow] using i.mul_const C
  have b (i : ℕ × (Column n × X)) (hi : i.2 ∈ K) (x : Column n) : ‖G i x‖ ≤ g x := by
    let q := shifted i.2 (s i.1) x
    have nn : 0 ≤ C := (norm_nonneg _).trans (bd q)
    by_cases e : a q = 0
    · change ‖_ * a q‖ ≤ _
      rw [e,mul_zero,norm_zero]; unfold g; positivity
    have h : ‖φ q - φ i.2‖ ≤ ‖s i.1‖*‖x‖/4 := by
      have eq : q = i.2 + (s i.1 • x,0) := by simp [q,shifted]
      rw [eq,← norm_smul]
      exact small _ hi _ (by rwa [← eq])
    have y : ‖(s i.1)⁻¹ • (φ q - φ i.2)‖ ≤ ‖x‖/4 := by
      rw [norm_smul,norm_inv]
      by_cases z : s i.1 = 0
      · simp [z]; positivity
      rw [inv_mul_le_iff₀ (norm_pos_iff.mpr z),← mul_div_assoc]
      exact h
    unfold G g
    rw [norm_mul,norm_sliceExp]
    exact mul_le_mul (Real.exp_le_exp.mpr (by
      change -‖x‖^2 + ‖(s i.1)⁻¹ • (φ q - φ i.2)‖^2 ≤ _
      nlinarith [norm_nonneg ((s i.1)⁻¹ • (φ q - φ i.2))])) (bd q) (norm_nonneg _) (Real.exp_pos _).le
  let F (p : Column n × X) := ∫ x : Column n, sliceExp x (fderiv ℝ φ p (x,0)) * a p
  have lim (p) (hp : p ∈ K) :
      Tendsto (fun i : ℕ × (Column n × X) => p124_l32 φ a i.1 i.2)
        (atTop ×ˢ 𝓝[K] p) (𝓝 (F p)) := by
    apply tendsto_integral_filter_of_dominated_convergence (F := G) g
    · exact Eventually.of_forall fun i =>
        (show Continuous (G i) by unfold G sliceExp shifted p118_l25; fun_prop).aestronglyMeasurable
    · filter_upwards [tendsto_snd.eventually eventually_mem_nhdsWithin] with i hi
      exact Eventually.of_forall (b i hi)
    · exact ig
    · refine Eventually.of_forall fun x => ?_
      have u : Tendsto (fun i : ℕ × (Column n × X) => s i.1) (atTop ×ˢ 𝓝[K] p) (𝓝 0) :=
        ts.comp tendsto_fst
      have t : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝[K] p) (𝓝 p) :=
        tendsto_snd.mono_right nhdsWithin_le_nhds
      have v := p125_l75 (d p hp) t u
        (tendsto_fst.eventually ((eventually_gt_atTop (0:ℕ)).mono fun j hj =>
          (show s j ≠ 0 by unfold s; positivity))) (x,0)
      have q : Tendsto (fun i : ℕ × (Column n × X) => shifted i.2 (s i.1) x)
          (atTop ×ˢ 𝓝[K] p) (𝓝 p) := by
        simpa [shifted] using t.add (u.smul (tendsto_const_nhds (x := (x,(0:X)))))
      exact ((show Continuous (sliceExp x) by unfold sliceExp p118_l25; fun_prop).continuousAt.tendsto.comp
        v).mul ((ca.tendsto p).comp q)
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact k).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro p hp
  have cont : ContinuousWithinAt F K p := by
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨T,hT,V,hV,v⟩ := mem_prod_iff.mp
      ((lim p hp).eventually (Metric.closedBall_mem_nhds _ (half_pos hε)))
    obtain ⟨δ,hδ,w⟩ := Metric.mem_nhdsWithin_iff.mp hV
    refine ⟨δ,hδ,fun y hy dy => ?_⟩
    have t : Tendsto (fun j : ℕ => (j,y)) atTop (atTop ×ˢ 𝓝[K] y) :=
      tendsto_id.prodMk (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_const_nhds,Eventually.of_forall fun _ => hy⟩)
    have m : F y ∈ Metric.closedBall (F p) (ε/2) :=
      Metric.isClosed_closedBall.mem_of_tendsto ((lim y hy).comp t)
        ((show ∀ᶠ j in atTop, j ∈ T from hT).mono fun j hj =>
          v (show (j,y) ∈ T ×ˢ V from ⟨hj,w ⟨dy,hy⟩⟩))
    exact (Metric.mem_closedBall.mp m).trans_lt (half_lt_self hε)
  exact ((cont.tendsto.comp tendsto_snd).prodMk_nhds (lim p hp)).mono_right (nhds_le_uniformity _)
abbrev UniformTopSliceLimit := @exercise_3_3_8

theorem p125_l82 (B : Column n →L[ℝ] Column n) (h : ‖B‖ < 1) (f : ℂ) :
    let A := coords (ContinuousLinearMap.id ℝ (Column n)) + I • coords B
    (∫ x : Column n, sliceExp x (B x) * (Matrix.det (Matrix.of A) * f)) =
      (π:ℂ)^((n:ℂ)/2) * f := by
  intro A
  have e (x : Column n) : sliceExp x (B x) * Matrix.det (Matrix.of A) = matrixKernel A x := by
    simp only [A,matrixKernel,sliceExp,squareImage,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,coords_mul,
      ContinuousLinearMap.id_apply]
  simp_rw [← mul_assoc,e]
  rw [integral_mul_const,lemma_3_3_4 _ _ (exercise_3_3_6 B h)]
abbrev NormalizeSliceMass := @p125_l82

-- Work in displacement coordinates x − p.1. The real translation is
-- absorbed in the amplitude and graph; only the dilation has a Jacobian.
def p124_l10 (φ : Column n × X → Column n) (a : Column n × X → ℂ)
    (j : ℕ) (p : Column n × X) : ℂ :=
  let R := Real.sqrt j
  ((π:ℂ)^((n:ℂ)/2))⁻¹ * (R^n •
    ∫ x : Column n, sliceExp (R • x) (R • (φ (p + (x,0)) - φ p)) * a (p + (x,0)))
abbrev NormalizedTopIntegral := @p124_l10

theorem p124_l17 (a : Column n × X → ℂ) (p : Column n × X) {j : ℕ} (hj : 0 < j) :
    p124_l10 φ a j p = ((π:ℂ)^((n:ℂ)/2))⁻¹ * p124_l32 φ a j p := by
  let R := Real.sqrt j
  let G (x : Column n) :=
    sliceExp (R • x) (R • (φ (p + (x,0)) - φ p)) * a (p + (x,0))
  have r : 0 < R := by unfold R; positivity
  have eq : p124_l32 φ a j p = ∫ x : Column n, G (R⁻¹ • x) := by
    simp only [p124_l32,G,shifted,Prod.smul_mk,smul_zero,inv_inv,R,smul_inv_smul₀ r.ne']
  rw [eq,Measure.integral_comp_inv_smul_of_nonneg volume G r.le]
  simp [p124_l10,G,R,Column]
abbrev TopIntegralChangeOfVariables := @p124_l17

-- The amplitude incorporates the cutoff, the trace and the Jacobian.
-- Only on K do we replace the cutoff by one. Its values away from the
-- patch need not agree with any extension of the CR data.
theorem claim_3_3_7 (k : IsCompact K) (c : Continuous φ)
    (d : ∀ p ∈ K, HasStrictFDerivAt φ (fderiv ℝ φ p) p)
    {a f : Column n × X → ℂ} (ca : Continuous a) {C : ℝ} (bd : ∀ p, ‖a p‖ ≤ C)
    (small : ∀ p ∈ K, ∀ x, a (p + (x,0)) ≠ 0 →
      ‖φ (p + (x,0)) - φ p‖ ≤ ‖x‖/4)
    (jac : ∀ p ∈ K, ∃ B : Column n →L[ℝ] Column n, ‖B‖ < 1 ∧
      (∀ x, fderiv ℝ φ p (x,0) = B x) ∧
      a p = Matrix.det (Matrix.of (coords (ContinuousLinearMap.id ℝ _) + I • coords B)) * f p) :
    TendstoUniformlyOn (p124_l10 φ a) f atTop K := by
  let m : ℂ := (π:ℂ)^((n:ℂ)/2)
  have nz : m ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr Real.pi_pos.ne'))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (exercise_3_3_8 k c d ca bd small)
    (‖m‖ * ε) (mul_pos (norm_pos_iff.mpr nz) he),eventually_gt_atTop 0] with j hj jp p hp
  obtain ⟨B,hb,q,e⟩ := jac p hp
  have b := hj p hp
  simp_rw [q,e,p125_l82 B hb] at b
  rw [p124_l17 a p jp,dist_eq_norm_sub]
  have eq : f p - m⁻¹ * p124_l32 φ a j p =
      m⁻¹ * (m * f p - p124_l32 φ a j p) := by rw [mul_sub,inv_mul_cancel_left₀ nz]
  rw [eq,norm_mul,norm_inv,inv_mul_lt_iff₀ (norm_pos_iff.mpr nz),← dist_eq_norm_sub]
  exact b
abbrev UniformTopIntegral := @claim_3_3_7

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
