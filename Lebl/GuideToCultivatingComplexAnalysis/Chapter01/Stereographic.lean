import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Infinity
import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Polar

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter01
open Complex Set Filter OnePoint Bornology
open scoped ComplexConjugate Topology Real

abbrev p019_l07 := {p : ℂ × ℝ // normSq p.1 + p.2 ^ 2 = 1}
abbrev RoundSphere := p019_l07
def north : RoundSphere := ⟨(0,1), by simp [p019_l07]⟩

private theorem pole (p : RoundSphere) (h : p.val.2 = 1) : p = north := by
  have i : normSq p.val.1 + p.val.2 ^ 2 = 1 := p.property
  rw [h] at i
  exact Subtype.ext (Prod.ext (normSq_eq_zero.mp (by linarith : normSq p.val.1 = 0)) h)

theorem p019_l11 (p : RoundSphere) (h : p ≠ north) :
    p.val.2 ≠ 1 ∧ ∃! t : ℝ, 1 + t * (p.val.2 - 1) = 0 := by
  have k : 1 - p.val.2 ≠ 0 := sub_ne_zero.mpr (fun e => h (pole p e.symm))
  refine ⟨fun e => h (pole p e), (1 - p.val.2)⁻¹, ?_, ?_⟩
  · field_simp; ring
  · intro t ht
    rw [← one_div, eq_div_iff k]
    linarith
abbrev UniqueEquatorPlaneIntersection := p019_l11

def p019_l16 (p : RoundSphere) : RiemannSphere :=
  if p.val.2 = 1 then ∞ else finPt (p.val.1 / ↑(1 - p.val.2))
abbrev Stereo := p019_l16

def liftPlane (z : ℂ) : RoundSphere :=
  ⟨(2*z / ↑(normSq z + 1), (normSq z - 1)/(normSq z + 1)), by
    change normSq (2*z / ↑(normSq z + 1)) + ((normSq z - 1)/(normSq z + 1))^2 = 1
    rw [normSq_div, normSq_ofReal, normSq_mul, show normSq 2 = 4 by norm_num [normSq_apply]]
    have h := normSq_nonneg z
    field_simp
    <;> ring⟩

def liftSphere (z : RiemannSphere) := z.elim north liftPlane

private theorem upDown (z : RiemannSphere) : Stereo (liftSphere z) = z := by
  cases z using OnePoint.rec with
  | infty => exact if_pos (show north.val.2 = 1 from rfl)
  | coe z =>
    have d : 0 < normSq z + 1 := by linarith [normSq_nonneg z]
    have h : (normSq z - 1)/(normSq z + 1) ≠ 1 := by
      intro e; linarith [(div_eq_iff d.ne').mp e]
    change Stereo (liftPlane z) = finPt z
    simp only [Stereo, p019_l16, liftPlane, if_neg h]
    apply congrArg finPt
    rw [show 1 - (normSq z - 1)/(normSq z + 1) = 2/(normSq z+1) by field_simp; ring]
    have k : (↑(normSq z + 1) : ℂ) ≠ 0 := by exact_mod_cast d.ne'
    rw [ofReal_div, ofReal_ofNat]
    field_simp

private theorem downUp (p : RoundSphere) : liftSphere (Stereo p) = p := by
  by_cases h : p.val.2 = 1
  · rw [pole p h]
    simp [Stereo, p019_l16, north, liftSphere]
  have d := sub_ne_zero.mpr (Ne.symm h)
  have e : normSq p.val.1 + p.val.2 ^ 2 = 1 := p.property
  have m : normSq (p.val.1 / ↑(1 - p.val.2)) = (1+p.val.2)/(1-p.val.2) := by
    rw [normSq_div, normSq_ofReal]
    field_simp
    <;> nlinarith
  have k : (1+p.val.2)/(1-p.val.2) + 1 = 2/(1-p.val.2) := by field_simp; ring
  have j : (↑(1 - p.val.2) : ℂ) ≠ 0 := by exact_mod_cast d
  unfold Stereo p019_l16
  rw [if_neg h]
  apply Subtype.ext
  change (liftPlane _).val = p.val
  apply Prod.ext <;> simp only [liftPlane, m, k]
  · rw [ofReal_div, ofReal_ofNat]; field_simp
  · field_simp; ring

theorem exercise_1_3_1 : Function.Bijective Stereo :=
  ⟨(show Function.LeftInverse liftSphere Stereo from downUp).injective,
    (show Function.RightInverse liftSphere Stereo from upDown).surjective⟩
abbrev StereographicBijection := exercise_1_3_1

private theorem liftContinuous : Continuous liftPlane := by
  have nz (z : ℂ) : normSq z + 1 ≠ 0 := by linarith [normSq_nonneg z]
  have nc (z : ℂ) : (↑(normSq z + 1) : ℂ) ≠ 0 := by exact_mod_cast nz z
  unfold liftPlane
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply Continuous.div₀ <;> first | exact nc | fun_prop
  · apply Continuous.div₀ <;> first | exact nz | fun_prop

private theorem liftContinuousAtInfinity :
    Tendsto liftPlane (cobounded ℂ) (𝓝 north) := by
  let reflect (p : RoundSphere) := (conj p.val.1, -p.val.2)
  have c : Continuous reflect := by unfold reflect; fun_prop
  have k := ((c.comp liftContinuous).tendsto 0).comp
    (tendsto_inv₀_cobounded (α := ℂ))
  rw [tendsto_subtype_rng]
  have n : reflect (liftPlane 0) = north.val := by simp [reflect, liftPlane, north]
  rw [← n]
  refine k.congr' ?_
  filter_upwards [finiteEventuallyNonzero] with z hz
  have h := normSq_pos.mpr hz
  have j := show conj z ≠ 0 by simpa using hz
  change reflect (liftPlane z⁻¹) = (liftPlane z).val
  apply Prod.ext
  · have d : (↑(normSq z) : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show normSq z + 1 ≠ 0 by linarith)
    have i : (↑(normSq z) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    change conj (2 * z⁻¹ / ↑(normSq z⁻¹ + 1)) = 2*z / ↑(normSq z + 1)
    rw [normSq_inv, map_div₀, map_mul, map_ofNat, conj_ofReal, map_inv₀,
      ofReal_add, ofReal_inv, ofReal_one, ofReal_add, ofReal_one]
    rw [show (↑(normSq z) : ℂ)⁻¹ + 1 = (↑(normSq z) + 1)/(↑(normSq z) : ℂ)
      by field_simp; ring]
    field_simp
    <;> rw [← mul_conj]
    <;> ring
  · simp only [reflect, liftPlane, normSq_inv]
    rw [show (normSq z)⁻¹ + 1 = (normSq z + 1)/normSq z by field_simp; ring]
    field_simp
    <;> ring

def sphereChart : RiemannSphere ≃ₜ RoundSphere :=
  let e : RiemannSphere ≃ RoundSphere := ⟨liftSphere, Stereo, upDown, downUp⟩
  have h : Continuous e := by
    change Continuous liftSphere
    rw [OnePoint.continuous_iff, atInfinity]
    exact ⟨liftContinuousAtInfinity, liftContinuous⟩
  h.homeoOfEquivCompactToT2

def spherical (φ θ : ℝ) : RoundSphere :=
  ⟨(polar (Real.sin φ) θ, Real.cos φ), by
    change normSq (polar (Real.sin φ) θ) + Real.cos φ ^ 2 = 1
    rw [normSq_eq_norm_sq, polar, norm_mul, norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]⟩

theorem exercise_1_3_2 (φ θ : ℝ) (hφ : φ ∈ Icc 0 π) (_hθ : θ ∈ Ioc (-π) π) :
    Stereo (spherical φ θ) =
      if φ = 0 then ∞ else finPt (polar (Real.cos (φ/2) / Real.sin (φ/2)) θ) := by
  by_cases h : φ = 0
  · subst φ; simp [Stereo, p019_l16, spherical]
  have u := Real.sin_pos_of_pos_of_lt_pi (show 0 < φ/2 by linarith [hφ.1, lt_of_le_of_ne hφ.1 (Ne.symm h)])
    (by linarith [hφ.2, Real.pi_pos])
  have i : Real.cos φ = 1 - 2 * Real.sin (φ/2)^2 := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.cos_two_mul_eq_one_sub (φ/2)
  have j : Real.sin φ = 2 * Real.sin (φ/2) * Real.cos (φ/2) := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.sin_two_mul (φ/2)
  have k : Real.cos φ ≠ 1 := by nlinarith [sq_pos_of_pos u]
  simp only [Stereo, p019_l16, spherical, if_neg k, if_neg h]
  apply congrArg finPt
  have e : Real.sin φ / (1-Real.cos φ) = Real.cos (φ/2)/Real.sin (φ/2) := by
    rw [j,i,sub_sub_cancel]
    field_simp
  rw [← e, polar, polar, ofReal_div]
  ring
abbrev HalfAngleProjection := exercise_1_3_2

theorem exercise_1_3_3 (U : Set ℂ) : IsOpen U ↔ IsOpen (liftPlane '' U) := by
  have h : liftPlane '' U = sphereChart '' (finPt '' U) := by rw [image_image]; rfl
  rw [h, sphereChart.isOpen_image, OnePoint.isOpen_image_coe]
abbrev StereographicOpenSets := exercise_1_3_3

def p019_l22 (p q : RoundSphere) : ℝ :=
  Real.sqrt (‖p.val.1 - q.val.1‖ ^ 2 + (p.val.2 - q.val.2)^2)
abbrev Chord := p019_l22

def p019_l23 (p q : RoundSphere) : ℝ := 2 * Real.arcsin (Chord p q / 2)
abbrev GreatArc := p019_l23

theorem p019_l25 {X : Type*} {l : Filter X} (u : X → RoundSphere) (q : RoundSphere) :
    (Tendsto u l (𝓝 q) ↔ Tendsto (fun x => Chord (u x) q) l (𝓝 0)) ∧
    (Tendsto u l (𝓝 q) ↔ Tendsto (fun x => GreatArc (u x) q) l (𝓝 0)) := by
  have a (p : RoundSphere) : 0 ≤ Chord p q := Real.sqrt_nonneg _
  have b (p : RoundSphere) : Chord p q ^ 2 =
      ‖p.val.1 - q.val.1‖^2 + (p.val.2 - q.val.2)^2 := Real.sq_sqrt (by positivity)
  have i : Tendsto u l (𝓝 q) ↔ Tendsto (fun x => Chord (u x) q) l (𝓝 0) := by
    constructor
    · intro h
      have c : Continuous (fun p => Chord p q) := by unfold Chord p019_l22; fun_prop
      simpa [Chord, p019_l22, Function.comp_def] using (c.tendsto q).comp h
    · intro h
      rw [tendsto_iff_dist_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun _ => dist_nonneg) fun x => ?_
      change dist (u x).val q.val ≤ _
      rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq]
      apply max_le
      · nlinarith [a (u x), b (u x), sq_nonneg ((u x).val.2 - q.val.2)]
      · nlinarith [a (u x), b (u x), sq_abs ((u x).val.2 - q.val.2),
          sq_nonneg ‖(u x).val.1 - q.val.1‖]
  refine ⟨i, i.trans ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa [GreatArc, p019_l23, Function.comp_def] using
      ((Real.continuous_arcsin.tendsto (0 / 2)).comp (h.div_const 2)).const_mul 2
  · have e (p : RoundSphere) : Chord p q ≤ 2 := by
      have s : ‖p.val.1‖^2 + p.val.2 ^ 2 = 1 := by rw [← normSq_eq_norm_sq]; exact p.property
      have t : ‖q.val.1‖^2 + q.val.2 ^ 2 = 1 := by rw [← normSq_eq_norm_sq]; exact q.property
      nlinarith [b p, sq_nonneg (p.val.2 + q.val.2), sq_nonneg (‖p.val.1‖ - ‖q.val.1‖),
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le p.val.1 q.val.1) 2]
    have inv (p : RoundSphere) : 2 * Real.sin (GreatArc p q / 2) = Chord p q := by
      unfold GreatArc p019_l23
      rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
        Real.sin_arcsin (by linarith [a p]) (by linarith [e p])]
      ring
    simpa only [Function.comp_def, inv, zero_div, Real.sin_zero, mul_zero] using
      ((Real.continuous_sin.tendsto (0 / 2)).comp (h.div_const 2)).const_mul 2
abbrev EquivalentSphericalLimits := @p019_l25
end Lebl.GuideToCultivatingComplexAnalysis.Chapter01
