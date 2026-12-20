import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Traces
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Metric Filter Set InnerProductSpace MeasureTheory Chapter01
open scoped Topology ContDiff
variable {n : ℕ}

def p118_l25 (v : Space n) := ∑ j, (v j)^2
abbrev BilinearSquare := @p118_l25

section Matrices
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
abbrev Parts (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  (E →L[ℝ] E) × (E →L[ℝ] E)

-- A pair specifies all the entries of a complex matrix by its action on
-- real columns. Positivity here is positivity of the real quadratic form.
def p118_l32 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {A : Parts E | ∀ x ≠ 0, 0 < inner ℝ x (A.1 x) ∧ ‖A.2 x‖ < ‖A.1 x‖}
abbrev GaussianDomain := p118_l32

private lemma unit_ne {x : E} (hx : x ∈ sphere 0 1) : x ≠ 0 := by
  rintro rfl; simp [mem_sphere] at hx

private lemma rescale {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere 0 1 := by
  simp [mem_sphere,norm_smul,abs_of_pos (norm_pos_iff.mpr hx),hx]

theorem exercise_3_3_2 {A : Parts E} (h : A ∈ p118_l32 E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ‖A.2 x‖^2 ≤ (1-ε^2)*‖A.1 x‖^2 := by
  have u : ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ sphere (0:E) 1, ‖A.2 v‖^2 < (1-t^2)*‖A.1 v‖^2 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have b := (h v (unit_ne hv)).2
    exact (isOpen_lt (show Continuous (fun p : ℝ × E => ‖A.2 p.2‖^2) by fun_prop)
      (show Continuous (fun p : ℝ × E => (1-p.1^2)*‖A.1 p.2‖^2) by fun_prop)).mem_nhds
        (show ‖A.2 v‖^2 < (1-(0:ℝ)^2)*‖A.1 v‖^2 by nlinarith [norm_nonneg (A.2 v)])
  obtain ⟨ε,hε,q⟩ := (eventually_mem_nhdsWithin.and
    (u.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  refine ⟨ε,hε,fun x => ?_⟩
  by_cases e : x = 0
  · simp [e]
  have b := q _ (rescale e)
  have p := norm_pos_iff.mpr e
  rw [map_smul,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    mul_pow,mul_pow,mul_left_comm (1-ε^2)] at b
  exact (lt_of_mul_lt_mul_left b (by positivity)).le
abbrev UniformGaussianMargin := @exercise_3_3_2

theorem exercise_3_3_6 (B : E →L[ℝ] E) (b : ‖B‖ < 1) :
    (ContinuousLinearMap.id ℝ E,B) ∈ p118_l32 E := by
  intro x hx
  refine ⟨real_inner_self_pos.mpr hx,(B.le_opNorm x).trans_lt ?_⟩
  simpa using mul_lt_mul_of_pos_right b (norm_pos_iff.mpr hx)
abbrev SmallImaginaryPerturbation := @exercise_3_3_6

theorem exercise_3_3_3 : Chapter00.Domain (p118_l32 E) := by
  let J := ContinuousLinearMap.id ℝ E
  refine ⟨isOpen_iff_mem_nhds.mpr (fun A h => ?_),
    ⟨⟨(J,0),exercise_3_3_6 _ (by simp)⟩,isPreconnected_of_forall (J,0) ?_⟩⟩
  · have u : ∀ᶠ B in 𝓝 A, ∀ v ∈ sphere (0:E) 1,
        0 < inner ℝ v (B.1 v) ∧ ‖B.2 v‖ < ‖B.1 v‖ := by
      apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      intro v hv
      have d : Continuous (fun p : Parts E × E => p.1.1 p.2) :=
        continuous_fst.fst.clm_apply continuous_snd
      have e : Continuous (fun p : Parts E × E => p.1.2 p.2) :=
        continuous_fst.snd.clm_apply continuous_snd
      exact ((isOpen_lt (continuous_const (y := (0:ℝ))) (continuous_snd.inner (𝕜 := ℝ) d)).inter
        (isOpen_lt e.norm d.norm)).mem_nhds (x := (A,v)) (h v (unit_ne hv))
    filter_upwards [u] with B b
    intro x hx
    obtain ⟨p,q⟩ := b _ (rescale hx)
    have t := norm_pos_iff.mpr hx
    rw [map_smul,real_inner_smul_left,real_inner_smul_right] at p
    rw [map_smul,map_smul,norm_smul,norm_smul] at q
    exact ⟨pos_of_mul_pos_right (pos_of_mul_pos_right p (by positivity)) (by positivity),
      lt_of_mul_lt_mul_left q (norm_nonneg _)⟩
  · rintro ⟨R,B⟩ h
    let f (t : ℝ) : Parts E := ((1-t) • J + t • R,0)
    let g (t : ℝ) : Parts E := (R,t • B)
    let T := Icc (0:ℝ) 1
    have f0 : (J,0) ∈ f '' T := ⟨0,left_mem_Icc.mpr zero_le_one,by simp [f]⟩
    have f1 : (R,0) ∈ f '' T := ⟨1,right_mem_Icc.mpr zero_le_one,by simp [f]⟩
    have g0 : (R,0) ∈ g '' T := ⟨0,left_mem_Icc.mpr zero_le_one,by simp [g]⟩
    have g1 : (R,B) ∈ g '' T := ⟨1,right_mem_Icc.mpr zero_le_one,by simp [g]⟩
    refine ⟨f '' T ∪ g '' T,union_subset ?_ ?_,Or.inl f0,Or.inr g1,
      IsPreconnected.union _ f1 g0 (isPreconnected_Icc.image _ (by unfold f; fun_prop))
        (isPreconnected_Icc.image _ (by unfold g; fun_prop))⟩
    · rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩ x hx
      have a : 0 < inner ℝ x (R x) := (h x hx).1
      have q : 0 < inner ℝ x ((f t).1 x) := by
        simp only [f,J,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.id_apply,inner_add_right,real_inner_smul_right]
        rcases ht.eq_or_lt with rfl | p
        · simpa using real_inner_self_pos.mpr hx
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr ht') (real_inner_self_pos.mpr hx).le) (mul_pos p a)
      refine ⟨q,show ‖(0:E)‖ < ‖(f t).1 x‖ from ?_⟩
      rw [norm_zero,norm_pos_iff]
      intro e; simp [e] at q
    · rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩ x hx
      refine ⟨(h x hx).1,lt_of_le_of_lt ?_ (h x hx).2⟩
      change ‖t • B x‖ ≤ ‖B x‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
      exact mul_le_of_le_one_left (norm_nonneg _) ht'
abbrev GaussianDomainConnected := @exercise_3_3_3
end Matrices

-- Determine the sign of the square root by moving inside the right-hand
-- sector. Outside the two sectors there is no Lebesgue integral.
def scalarMass (a : ℂ) := a * ∫ t : ℝ, exp (-(a^2) * (t:ℂ)^2)

private lemma positive_mass {a : ℂ} (ha : |a.im| < a.re) :
    scalarMass a = (Real.sqrt Real.pi : ℂ) := by
  let S := {z : ℂ | |z.im| < z.re}
  have cv : Convex ℝ S := by
    intro x hx y hy s t hs ht e
    change |x.im| < x.re at hx
    change |y.im| < y.re at hy
    change |(s • x + t • y).im| < (s • x + t • y).re
    simp only [Complex.real_smul,add_im,add_re,im_ofReal_mul,re_ofReal_mul]
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg ht]
    rcases hs.eq_or_lt with rfl | p
    · have : t = 1 := by linarith
      simpa [this] using hy
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx p) (mul_le_mul_of_nonneg_left hy.le ht)
  have positive (z) (hz : z ∈ S) : 0 < (z^2).re := by
    change |z.im| < z.re at hz
    rw [sq,mul_re]
    nlinarith [abs_nonneg z.im,sq_abs z.im]
  have sqmass : EqOn (scalarMass ^ 2) ((fun _ : ℂ => (Real.sqrt Real.pi : ℂ)) ^ 2) S := by
    intro z hz
    have nz : z^2 ≠ 0 := by intro e; simpa [e] using positive z hz
    rw [Pi.pow_apply,Pi.pow_apply,scalarMass,mul_pow,integral_gaussian_sq_complex (positive z hz),
      ← ofReal_pow,Real.sq_sqrt Real.pi_pos.le]
    field_simp [show z ≠ 0 from fun h => nz (by rw [h]; simp)]
  have one : scalarMass 1 = (Real.sqrt Real.pi : ℂ) := by
    have e : (fun t : ℝ => exp (-((1:ℂ)^2) * (t:ℂ)^2)) =
        fun t : ℝ => (Real.exp (-(1:ℝ)*t^2) : ℂ) := by ext; simp [ofReal_exp]
    rw [scalarMass,e,one_mul,integral_complex_ofReal (f := fun t : ℝ => Real.exp (-1*t^2)),integral_gaussian,div_one]
  refine cv.isPreconnected.eq_of_sq_eq ?_ continuousOn_const sqmass
    (fun _ => ofReal_ne_zero.mpr (Real.sqrt_pos.2 Real.pi_pos).ne')
    (show (1:ℂ) ∈ S by simp [S]) one ha
  exact continuousOn_of_forall_continuousAt fun z hz =>
    continuousAt_id.mul ((continuousAt_gaussian_integral _ (positive z hz)).comp (x := z) (f := fun w : ℂ => w^2)
      (continuousAt_id.pow 2))

theorem exercise_3_3_5 (a : ℂ) : scalarMass a = (Real.sqrt Real.pi : ℂ) ↔ |a.im| < a.re := by
  refine ⟨fun e => ?_,positive_mass⟩
  have nz : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.2 Real.pi_pos).ne'
  have i : Integrable (fun t : ℝ => exp (-(a^2)*(t:ℂ)^2)) := by
    by_contra h
    apply nz
    rw [← e,scalarMass,integral_undef h,mul_zero]
  have h := i.norm
  simp_rw [norm_cexp_neg_mul_sq] at h
  have p := integrable_exp_neg_mul_sq_iff.mp h
  rw [sq,mul_re] at p
  by_contra q
  have r : |(-a).im| < (-a).re := by
    rw [neg_im,neg_re,abs_neg]
    nlinarith [abs_nonneg a.im,sq_abs a.im]
  have b := positive_mass r
  rw [scalarMass,neg_sq,neg_mul,← scalarMass,e] at b
  exact nz (by linear_combination -b / 2)
abbrev ExactGaussianSector := exercise_3_3_5

theorem exercise_3_3_7 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (h : 0 < r) :
    let g := fun x : E => Real.smoothTransition ((r^2-‖x‖^2)/(3*r^2/4))
    ContDiff ℝ ∞ g ∧ (∀ x, g x ∈ Icc (0:ℝ) 1) ∧
      (∀ x, ‖x‖ ≤ r/2 → g x = 1) ∧ (∀ x, r ≤ ‖x‖ → g x = 0) := by
  refine ⟨Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ (E := E))).div_const _),
    fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
    fun x hx => Real.smoothTransition.one_of_one_le ?_,
    fun x hx => Real.smoothTransition.zero_of_nonpos ?_⟩
  · rw [le_div_iff₀ (by positivity)]; nlinarith [norm_nonneg x]
  · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
abbrev ExplicitRadialCutoff := @exercise_3_3_7

theorem p123_l67 {d a b s r A : ℝ} (hr : 0 < r) (hd : r/4 ≤ d) (ha : a ≤ 1/4)
    (hb : 0 ≤ b) (h : b ≤ a*d + A*s) (hs : A*s ≤ r/16) :
    -d^2 + b^2 ≤ -r^2/64 := by
  have : b ≤ d/2 := by nlinarith
  nlinarith
abbrev AnnularDecay := @p123_l67

theorem p123_l97 {r : ℝ} (hr : 0 < r) (C : ℝ) (n : ℕ) :
    Tendsto (fun l : ℕ => C * ((l:ℝ)^((n:ℝ)/2) * Real.exp (-(r^2/64)*l))) atTop (𝓝 0) := by
  simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n:ℝ)/2)
    (r^2/64) (by positivity)).comp tendsto_natCast_atTop_atTop).const_mul C
abbrev NormalizedDecay := @p123_l97

theorem p125_l03 {x b l : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hl : 0 < l)
    (h : b ≤ x/(4*Real.sqrt l)) :
    Real.exp (-x^2 + l*b^2) ≤ Real.exp (-(15/16)*x^2) := by
  have t := (le_div_iff₀ (by positivity)).mp h
  have q := pow_le_pow_left₀ (by positivity) t 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hl.le] at q
  exact Real.exp_le_exp.mpr (by nlinarith)
abbrev RescaledGaussianBound := @p125_l03

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
