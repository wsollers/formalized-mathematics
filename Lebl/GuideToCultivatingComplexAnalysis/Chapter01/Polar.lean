import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Plane
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter01
open Complex Set InnerProductGeometry
open scoped ComplexConjugate Real Topology

theorem p014_l23 (z : ℂ) :
    exp z = ↑(Real.exp z.re * Real.cos z.im) + I * ↑(Real.exp z.re * Real.sin z.im) := by
  rw [← exp_re, ← exp_im, p009_l31]
abbrev ExponentialCoordinates := p014_l23

theorem p015_l03 (x : ℝ) : exp (x : ℂ) = Real.exp x := (ofReal_exp x).symm
abbrev ExtendRealExponential := p015_l03

theorem p015_l05 (z : ℂ) :
    exp (conj z) = ↑(Real.exp z.re * Real.cos z.im) - I * ↑(Real.exp z.re * Real.sin z.im) ∧
    exp (conj z) = conj (exp z) := by
  refine ⟨?_, exp_conj _⟩
  rw [exp_conj, p009_l41, exp_re, exp_im]
abbrev ExponentialConjugation := p015_l05

theorem p015_l07 (z : ℂ) : ‖exp z‖ = Real.exp z.re := norm_exp _
abbrev ExponentialRadius := p015_l07

theorem exercise_1_2_1 (z w : ℂ) : exp (z + w) = exp z * exp w := by
  apply Complex.ext <;>
    simp only [mul_re, mul_im, exp_re, exp_im, add_re, add_im, Real.exp_add,
      Real.cos_add, Real.sin_add] <;> ring
abbrev AdditionByTrigonometry := exercise_1_2_1

theorem proposition_1_2_1 (z w : ℂ) : exp (z + w) = exp z * exp w := exercise_1_2_1 z w
abbrev ExponentialAddition := proposition_1_2_1

theorem p015_l14 (t : ℝ) : exp (t * I) = Real.cos t + Real.sin t * I :=
  exp_ofReal_mul_I t
abbrev EulerFormula := p015_l14

theorem p015_l16 : range (fun t : ℝ => exp (t * I)) = Metric.sphere (0 : ℂ) 1 := by
  ext z
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨t,rfl⟩; exact norm_exp_ofReal_mul_I t
  · exact fun h => ⟨arg z, by simpa [h] using norm_mul_exp_arg_mul_I z⟩
abbrev ParametrizeUnitCircle := p015_l16

theorem p015_l23 (z : ℂ) : cos z = (exp (z * I) + exp (-(z * I)))/2 ∧
    sin z = (exp (z * I) - exp (-(z * I)))/(2 * I) := by
  constructor
  · simp only [cos, neg_mul]
  · simp only [sin, neg_mul, div_eq_mul_inv, mul_inv_rev, inv_I]
    ring
abbrev ComplexTrigonometry := p015_l23

theorem p015_l17 (t : ℝ) :
    (exp (t * I)).re = Real.cos t ∧ (exp (t * I)).im = Real.sin t ∧
    (Real.cos t : ℂ) = (exp (t * I) + exp (-(t * I)))/2 ∧
    (Real.sin t : ℂ) = (exp (t * I) - exp (-(t * I)))/(2 * I) :=
  ⟨exp_ofReal_mul_I_re t, exp_ofReal_mul_I_im t, by
    rw [ofReal_cos, ofReal_sin]; exact p015_l23 t⟩
abbrev RecoverRealTrigonometry := p015_l17

def polar (r t : ℝ) : ℂ := r * exp (t * I)

theorem p015_l36 (z : ℂ) : polar ‖z‖ z.arg = z ∧
    ‖z‖ * Real.cos z.arg = z.re ∧ ‖z‖ * Real.sin z.arg = z.im :=
  ⟨norm_mul_exp_arg_mul_I z, norm_mul_cos_arg z, norm_mul_sin_arg z⟩
abbrev PolarDecomposition := p015_l36

theorem p016_l07 (r s t u : ℝ) :
    polar r t * polar s u = polar (r*s) (t+u) := by
  simp only [polar, ofReal_mul, ofReal_add, add_mul, exp_add]
  ring
abbrev PolarProduct := p016_l07

theorem p016_l10 (r t : ℝ) (hr : r ≠ 0) :
    polar r t ≠ 0 ∧ 1 / polar r t = polar (1/r) (-t) := by
  simp [polar, hr, exp_ne_zero, exp_neg, mul_comm]
abbrev PolarReciprocal := p016_l10

theorem p016_l15 (r t : ℝ) (n : ℕ) :
    polar r t ^ n = polar (r^n) (n*t) := by
  simp only [polar, mul_pow, ofReal_pow, ofReal_mul, ofReal_natCast, mul_assoc, exp_nat_mul]
abbrev PolarPowers := p016_l15

theorem p016_l17 (z : ℂ) : exp (π / 2 * I) = I ∧ (I*z).re = -z.im ∧ (I*z).im = z.re := by
  refine ⟨exp_pi_div_two_mul_I, ?_⟩
  simp [mul_re, mul_im]
abbrev TurnByRightAngle := p016_l17

theorem exercise_1_2_2 (z w : ℂ) :
    (z * conj w).re = ‖z‖ * ‖w‖ * Real.cos (angle z w) := by
  rw [← Complex.inner, ← cos_angle_mul_norm_mul_norm, angle_comm w z]
  ring
abbrev RayAngleDotProduct := exercise_1_2_2

def p016_l34 (z : ℂ) : Set ℝ := {t | z ≠ 0 ∧ polar ‖z‖ t = z}
abbrev Arguments := p016_l34

theorem p016_l37 (t : ℝ) : polar 0 t = 0 ∧ Arguments 0 = ∅ := by
  simp [polar, Arguments, p016_l34]
abbrev NoArgumentAtZero := p016_l37

abbrev p017_l04 (z : {z : ℂ // z ≠ 0}) := Complex.arg z.val
abbrev PrincipalArgument := p017_l04

theorem p017_l08 (z : ℂ) (hz : z ≠ 0) :
    ∀ t, t ∈ Arguments z ∩ Ioc (-π) π ↔ t = z.arg := by
  intro t
  constructor
  · rintro ⟨⟨_,e⟩, ht⟩
    have k := mul_left_cancel₀ (show (↑‖z‖ : ℂ) ≠ 0 by exact_mod_cast (norm_ne_zero_iff.mpr hz))
      (show (‖z‖ : ℂ) * exp (t*I) = ‖z‖ * exp (z.arg*I) from
        e.trans (norm_mul_exp_arg_mul_I z).symm)
    have g := exp_inj_of_neg_pi_lt_of_le_pi (x := t*I) (y := z.arg*I)
      (by simpa using ht.1) (by simpa using ht.2)
      (by simpa using neg_pi_lt_arg z) (by simpa using arg_le_pi z) k
    simpa using congrArg Complex.im g
  · rintro rfl
    exact ⟨⟨hz, (p015_l36 z).1⟩, arg_mem_Ioc z⟩
abbrev UniquePrincipalRepresentative := p017_l08

theorem p017_l10 {x : ℝ} (hx : x < 0) : ¬ ContinuousAt arg (x : ℂ) := by
  intro h
  obtain ⟨δ,hδ,k⟩ := Metric.continuousAt_iff.mp h π Real.pi_pos
  let w := (x : ℂ) - (↑(δ/2) : ℂ) * I
  have l : dist w (x : ℂ) < δ := by
    rw [dist_eq_norm, show w - x = -(↑(δ/2) * I) by dsimp [w]; ring]
    simp [Complex.norm_real, abs_of_pos (half_pos hδ), abs_of_pos hδ]
    <;> linarith
  have m := k l
  rw [arg_ofReal_of_neg hx, Real.dist_eq] at m
  have n : arg w < 0 := arg_neg_iff.mpr (by simp [w]; linarith)
  linarith [(abs_lt.mp m).1]
abbrev NegativeAxisJump := @p017_l10

theorem exercise_1_2_3 : ¬ ContinuousOn arg ({0}ᶜ : Set ℂ) := by
  intro h
  have e : ((-1 : ℝ) : ℂ) ∈ ({0}ᶜ : Set ℂ) := by simp
  exact p017_l10 (by norm_num : (-1 : ℝ) < 0)
    ((h _ e).continuousAt (isClosed_singleton.isOpen_compl.mem_nhds e))
abbrev PrincipalBranchDiscontinuity := exercise_1_2_3

theorem exercise_1_2_5 (f : ℂ → ℂ) (h : ∀ z w, f (z+w) = f z * f w)
    (e : f 0 = 1) (z : ℂ) : f z ≠ 0 := by
  intro h0
  have k := h z (-z)
  rw [add_neg_cancel, e, h0, zero_mul] at k
  exact one_ne_zero k
abbrev ExponentialLawForbidsZeros := exercise_1_2_5

theorem p017_l20 (z : ℂ) : exp z ≠ 0 := exercise_1_2_5 exp exp_add exp_zero z
abbrev ExponentialNonzero := p017_l20

theorem p017_l22 : range exp = ({0}ᶜ : Set ℂ) := by
  ext z
  exact ⟨by rintro ⟨x,rfl⟩; exact p017_l20 x, fun h => ⟨log z, exp_log h⟩⟩
abbrev ExponentialRange := p017_l22

def turn (k : ℤ) : ℂ := k * (2 * π * I)

theorem p017_l24 (z : ℂ) (k : ℤ) : exp (z + turn k) = exp z := by
  rw [exp_add, turn, exp_int_mul_two_pi_mul_I, mul_one]
abbrev FullTurns := p017_l24

theorem p017_l23 (z : ℂ) : Set.Infinite {w : ℂ | exp w = exp z} := by
  have inj : Function.Injective (fun n : ℤ => z + turn n) := by
    intro n m h
    have hn : (2 * π * I : ℂ) ≠ 0 := by exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    exact_mod_cast (mul_right_cancel₀ hn (add_left_cancel h) : (n : ℂ) = (m : ℂ))
  exact (Set.infinite_range_of_injective inj).mono (by
    rintro _ ⟨n,rfl⟩; exact p017_l24 _ _)
abbrev InfiniteExponentialFibers := p017_l23

def strip (a : ℝ) : Set ℂ := {z | z.im ∈ Ioc a (a + 2*π)}

theorem exercise_1_2_4_strip (a : ℝ) : InjOn exp (strip a) := by
  intro x hx y hy e
  let c := (↑(a + π) : ℂ) * I
  have m : c.im = a + π := by simp [c]
  have h (z : ℂ) (hz : z ∈ strip a) : (z - c).im ∈ Ioc (-π) π := by
    rw [sub_im, m]
    constructor <;> linarith [hz.1, hz.2]
  exact sub_left_injective (b := c) (exp_inj_of_neg_pi_lt_of_le_pi
    (h x hx).1 (h x hx).2 (h y hy).1 (h y hy).2 (by rw [exp_sub, exp_sub, e]))
abbrev InjectivityInOneStrip := exercise_1_2_4_strip

private theorem liftToStrip (z : ℂ) (a : ℝ) : ∃ n : ℤ, z + turn n ∈ strip a := by
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos z.im a
  refine ⟨n, ?_⟩
  change (z + turn n).im ∈ Ioc a (a + 2*π)
  simpa [turn, mul_im, zsmul_eq_mul] using hn

theorem exercise_1_2_4 (z w : ℂ) :
    exp z = exp w ↔ ∃ n : ℤ, z = w + turn n := by
  constructor
  · intro e
    obtain ⟨n, hn⟩ := liftToStrip w (z.im - π)
    have hz : z ∈ strip (z.im - π) := by constructor <;> linarith [Real.pi_pos]
    exact ⟨n, exercise_1_2_4_strip _ hz hn (e.trans (p017_l24 _ _).symm)⟩
  · rintro ⟨n, rfl⟩; exact p017_l24 _ _
abbrev ExponentialFiberClassification := exercise_1_2_4

theorem p016_l30 {z : ℂ} {t : ℝ} (ht : t ∈ Arguments z) (u : ℝ) :
    u ∈ Arguments z ↔ ∃ n : ℤ, u = t + n * (2*π) := by
  have h : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr ht.1)
  constructor
  · intro hu
    have e : exp (u * I) = exp (t * I) := mul_left_cancel₀ h (hu.2.trans ht.2.symm)
    obtain ⟨n,i⟩ := (exercise_1_2_4 _ _).mp e
    exact ⟨n, by simpa [turn, mul_im] using congrArg Complex.im i⟩
  · rintro ⟨n,rfl⟩
    refine ⟨ht.1, ?_⟩
    unfold polar
    rw [show (↑(t + n * (2*π)) : ℂ) * I = t * I + turn n by unfold turn; push_cast; ring,
      p017_l24]
    exact ht.2
abbrev AllArguments := @p016_l30

theorem p017_l13 {z : ℂ} (h : z ≠ 0) : ∃! t, t ∈ Arguments z ∩ Ico 0 (2*π) := by
  have k : z.arg ∈ Arguments z := ⟨h,(p015_l36 z).1⟩
  obtain ⟨n,i,j⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos z.arg 0
  simp only [zero_add, zsmul_eq_mul] at i j
  refine ⟨_, ⟨(p016_l30 k _).mpr ⟨n,rfl⟩,i⟩, ?_⟩
  rintro t ⟨ht,he⟩
  obtain ⟨m,rfl⟩ := (p016_l30 k t).mp ht
  rw [j m he]
abbrev AlternateAngleInterval := @p017_l13

theorem p018_l04 (z : ℂ) : exp z = polar (Real.exp z.re) z.im := by
  rw [polar, ofReal_exp, ← exp_add, re_add_im]
abbrev SplitExponent := p018_l04

theorem p018_l05 (c : ℝ) :
    exp '' {z | z.re = c} = Metric.sphere (0 : ℂ) (Real.exp c) := by
  ext w
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨z,h,rfl⟩; exact (norm_exp z).trans (congrArg Real.exp h)
  · intro e
    have hw : w ≠ 0 := norm_pos_iff.mp (e.symm ▸ Real.exp_pos c)
    exact ⟨log w, Real.exp_injective (by rw [← norm_exp, exp_log hw, e]), exp_log hw⟩
abbrev VerticalLineImage := p018_l05

theorem p018_l06 (a b : ℝ) :
    exp '' {z | z.re ∈ Ioo a b} = {w | ‖w‖ ∈ Ioo (Real.exp a) (Real.exp b)} := by
  ext w
  constructor
  · rintro ⟨z,h,rfl⟩
    simpa [norm_exp] using show Real.exp a < Real.exp z.re ∧ Real.exp z.re < Real.exp b from
      ⟨Real.exp_lt_exp.mpr h.1, Real.exp_lt_exp.mpr h.2⟩
  · intro e
    have hw := norm_pos_iff.mp ((Real.exp_pos a).trans e.1)
    refine ⟨log w, ⟨Real.exp_lt_exp.mp ?_, Real.exp_lt_exp.mp ?_⟩, exp_log hw⟩
    · rw [← norm_exp (log w), exp_log hw]; exact e.1
    · rw [← norm_exp (log w), exp_log hw]; exact e.2
abbrev VerticalStripImage := p018_l06

theorem p018_l10 (t : ℝ) :
    exp '' {z | z.im = t} = {w | t ∈ Arguments w} := by
  ext w
  constructor
  · rintro ⟨z,h,rfl⟩
    change z.im = t at h
    exact ⟨exp_ne_zero _, by rw [norm_exp, ← h]; exact (p018_l04 z).symm⟩
  · rintro ⟨h,k⟩
    refine ⟨(Real.log ‖w‖ : ℂ) + t * I, by simp, ?_⟩
    rw [exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.mpr h)]
    exact k
abbrev HorizontalLineImage := p018_l10

theorem p018_l13 (a b : ℝ) :
    exp '' {z | z.im ∈ Ioo a b} = {w | ∃ t ∈ Arguments w, t ∈ Ioo a b} := by
  ext w
  constructor
  · rintro ⟨z,h,rfl⟩
    exact ⟨z.im, show exp z ∈ {v | z.im ∈ Arguments v} by
      rw [← p018_l10]; exact ⟨z,rfl,rfl⟩, h⟩
  · rintro ⟨t,h,k⟩
    change w ∈ {v | t ∈ Arguments v} at h
    rw [← p018_l10] at h
    obtain ⟨z,e,rfl⟩ := h
    exact ⟨z, show z.im ∈ Ioo a b by rw [show z.im = t from e]; exact k, rfl⟩
abbrev HorizontalStripImage := p018_l13

theorem p018_l19 (a : ℝ) : BijOn exp (strip a) ({0}ᶜ : Set ℂ) := by
  refine ⟨fun _ _ => exp_ne_zero _, exercise_1_2_4_strip a, ?_⟩
  intro w hw
  obtain ⟨n,h⟩ := liftToStrip (log w) a
  exact ⟨_,h,(p017_l24 _ _).trans (exp_log hw)⟩
abbrev StripBijection := p018_l19

end Lebl.GuideToCultivatingComplexAnalysis.Chapter01
