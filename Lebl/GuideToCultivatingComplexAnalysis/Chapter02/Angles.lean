import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Wirtinger
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Inverse

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Set
open scoped ComplexConjugate

variable {f : ℂ → ℂ} {U V : Set ℂ} {p : ℂ}

theorem exercise_2_2_21_b (h : DifferentiableAt ℝ f p) :
    (Jacobian f p).det = ‖Dz f p‖^2 - ‖Dbar f p‖^2 := by
  apply Chapter01.exercise_1_1_8_b
  intro z
  rw [← splitD h]
  have e : z = z.re • (1:ℂ) + z.im • I := by simp [real_smul,re_add_im]
  have d := congrArg (fderiv ℝ f p) e
  rw [map_add,map_smul,map_smul] at d
  rw [d]
  funext i
  fin_cases i <;> simp [Jacobian,p027_l46,Matrix.mulVec,dotProduct,Fin.sum_univ_two,real_smul]
    <;> ring
abbrev JacobianDifferenceOfSquares := @exercise_2_2_21_b

theorem exercise_2_2_21_a (h : DifferentiableAt ℝ f p) (e : Dz f p = 0) :
    (Jacobian f p).det = -‖Dbar f p‖^2 ∧ (Jacobian f p).det ≤ 0 ∧
      ((Jacobian f p).det < 0 ↔ Dbar f p ≠ 0) := by
  rw [exercise_2_2_21_b h,e]; simp [sq_nonneg,sq_pos_iff]
abbrev AntiholomorphicJacobian := @exercise_2_2_21_a

theorem p036_l03 (h : DifferentiableAt ℂ f p) :
    (Jacobian f p).det = ‖deriv f p‖^2 ∧ 0 ≤ (Jacobian f p).det ∧
    (0 < (Jacobian f p).det ↔ deriv f p ≠ 0) := by
  rw [exercise_2_2_21_b h.real_of_complex,(p033_l03 h).1,(p033_l03 h).2.1]
  simp [sq_nonneg,sq_pos_iff]
abbrev HolomorphicAreaFactor := @p036_l03

def p039_l05 (z w : ℂ) := z*conj w / ((‖z‖:ℂ)*‖w‖)
abbrev SignedAngle := p039_l05

theorem p039_l05_phase {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    SignedAngle z w = exp (((z.arg - w.arg : ℝ):ℂ)*I) := by
  have n : (‖z‖:ℂ) * ‖w‖ ≠ 0 := by simp [hz,hw]
  rw [SignedAngle,p039_l05,div_eq_iff n,ofReal_sub,sub_mul,sub_eq_add_neg,exp_add]
  have e : (‖w‖:ℂ) * exp (-(w.arg*I)) = conj w := by
    simpa only [map_mul, ← exp_conj, conj_ofReal, conj_I, mul_neg] using congrArg (conj : ℂ → ℂ) (norm_mul_exp_arg_mul_I w)
  rw [show exp (z.arg*I) * exp (-(w.arg*I)) * ((‖z‖:ℂ)*‖w‖) =
    ((‖z‖:ℂ)*exp (z.arg*I)) * ((‖w‖:ℂ)*exp (-(w.arg*I))) by ring,
    norm_mul_exp_arg_mul_I,e]
abbrev SignedAnglePhase := @p039_l05_phase

def p038_l08 (L : ℂ →L[ℝ] ℂ) :=
  ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → (SignedAngle (L z) (L w)).re = (SignedAngle z w).re
abbrev KeepsAngles := p038_l08

def area (L : ℂ →L[ℝ] ℂ) := (L 1).re * (L I).im - (L I).re * (L 1).im

theorem p039_l08 {a : ℂ} (ha : a ≠ 0) (z w : ℂ) :
    SignedAngle (a*z) (a*w) = SignedAngle z w := by
  unfold SignedAngle p039_l05
  rw [map_mul,norm_mul,norm_mul,ofReal_mul,ofReal_mul]
  have e : a*z*(conj a * conj w) = (‖a‖:ℂ)^2 * (z*conj w) := by
    rw [← mul_conj']; ring
  rw [e,show (‖a‖:ℂ)*‖z‖*((‖a‖:ℂ)*‖w‖) = (‖a‖:ℂ)^2*((‖z‖:ℂ)*‖w‖) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)))
abbrev SignedAngleCancellation := @p039_l08

private lemma basis (L : ℂ →L[ℝ] ℂ) (h : L I = I * L 1) (z : ℂ) : L z = L 1 * z := by
  have e : z = z.re • (1:ℂ) + z.im • I := by simp [real_smul,re_add_im]
  calc
    _ = L (z.re • (1:ℂ) + z.im • I) := congrArg L e
    _ = L 1 * (z.re • (1:ℂ) + z.im • I) := by rw [map_add,map_smul,map_smul,h]; simp only [real_smul]; ring
    _ = _ := by rw [← e]

private lemma orthogonal (L : ℂ →L[ℝ] ℂ) (k : KeepsAngles L)
    (v w : ℂ) (hv : v ≠ 0) (hw : w ≠ 0) (e : v.re*w.re+v.im*w.im = 0) :
    (L v).re*(L w).re+(L v).im*(L w).im = 0 := by
  by_cases a : L v = 0
  · simp [a]
  by_cases b : L w = 0
  · simp [b]
  have u (x y : ℂ) : (SignedAngle x y).re =
      (x.re*y.re+x.im*y.im)/(‖x‖*‖y‖) := by
    rw [SignedAngle,p039_l05,← ofReal_mul,div_ofReal_re]; simp [mul_re]
  have t := k v w hv hw
  rw [u,u,e,zero_div] at t
  exact (div_eq_zero_iff.mp t).resolve_right (mul_ne_zero
    (norm_ne_zero_iff.mpr a) (norm_ne_zero_iff.mpr b))

theorem proposition_2_2_9 (L : ℂ →L[ℝ] ℂ) :
    (0 < area L ∧ KeepsAngles L) ↔ ∃ a : ℂ, a ≠ 0 ∧ ∀ z, L z = a*z := by
  constructor
  · rintro ⟨h,k⟩
    have n : L 1 ≠ 0 := fun e => by simp [area,e] at h
    refine ⟨L 1,n,basis L ?_⟩
    have a := orthogonal L k 1 I one_ne_zero I_ne_zero (by simp)
    have b := orthogonal L k (1+I) (1-I)
      (fun e => by have := congrArg re e; norm_num at this)
      (fun e => by have := congrArg re e; norm_num at this) (by simp)
    simp only [map_add,map_sub,add_re,add_im,sub_re,sub_im] at b
    have eq : (L I).re^2+(L I).im^2 = (L 1).re^2+(L 1).im^2 := by linarith
    have det : area L = (L 1).re^2+(L 1).im^2 := by
      have sqe : area L ^2 = ((L 1).re^2+(L 1).im^2)^2 := by
        unfold area
        linear_combination ((L 1).re^2+(L 1).im^2)*eq -
          ((L 1).re*(L I).re+(L 1).im*(L I).im)*a
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqe with u|u
      · exact u
      · nlinarith
    unfold area at det
    have r : ((L I).re+(L 1).im)^2+((L I).im-(L 1).re)^2 = 0 := by
      linear_combination eq - 2*det
    apply Complex.ext <;> simp <;> nlinarith [sq_nonneg ((L I).re+(L 1).im),
      sq_nonneg ((L I).im-(L 1).re)]
  · rintro ⟨a,ha,e⟩
    refine ⟨?_,fun z w _ _ => by rw [e,e,p039_l08 ha]⟩
    have n := normSq_pos.mpr ha
    simp [area,e,normSq_apply] at n ⊢; nlinarith
abbrev DirectSimilarities := proposition_2_2_9

private lemma reverse (L : ℂ →L[ℝ] ℂ) :
    area (conjCLE.toContinuousLinearMap.comp L) = -area L ∧
    (KeepsAngles (conjCLE.toContinuousLinearMap.comp L) ↔ KeepsAngles L) := by
  have a (z w : ℂ) : SignedAngle (conj z) (conj w) = conj (SignedAngle z w) := by
    simp [SignedAngle,p039_l05]
  constructor
  · simp [area]; ring
  · simp [KeepsAngles,p038_l08,a]

theorem exercise_2_2_22 (L : ℂ →L[ℝ] ℂ) :
    (area L < 0 ∧ KeepsAngles L) ↔ ∃ a : ℂ, a ≠ 0 ∧ ∀ z, L z = a*conj z := by
  have k := proposition_2_2_9 (conjCLE.toContinuousLinearMap.comp L)
  rw [(reverse L).1,(reverse L).2,neg_pos] at k
  rw [k]
  constructor <;> rintro ⟨a,n,e⟩ <;> refine ⟨conj a,by simpa using n,fun z => ?_⟩
  · simpa using congrArg (conj : ℂ → ℂ) (e z)
  · simp [e]
abbrev ReflectedSimilarities := exercise_2_2_22

theorem corollary_2_2_10 (h : ∀ z ∈ U, DifferentiableAt ℝ f z) :
    (∀ z ∈ U, 0 < area (fderiv ℝ f z) ∧ KeepsAngles (fderiv ℝ f z)) ↔
      Holomorphic f U ∧ ∀ z ∈ U, deriv f z ≠ 0 := by
  constructor
  · intro e
    have k (z) (hz : z ∈ U) : DifferentiableAt ℂ f z ∧ deriv f z ≠ 0 := by
      obtain ⟨a,n,r⟩ := (proposition_2_2_9 _).mp (e z hz)
      have u : fderiv ℝ f z I = I • fderiv ℝ f z 1 := by simp [r,mul_comm]
      exact ⟨differentiableAt_complex_iff_differentiableAt_real.mpr ⟨h z hz,u⟩,
        by rw [complexOfReal_deriv (h z hz) u,r,mul_one]; exact n⟩
    exact ⟨fun z hz => (k z hz).1,fun z hz => (k z hz).2⟩
  · rintro ⟨a,n⟩ z hz
    exact (proposition_2_2_9 _).mpr ⟨_,n z hz,fun w => by
      rw [(a z hz).hasDerivAt.complexToReal_fderiv.fderiv]; rfl⟩
abbrev PositiveConformality := @corollary_2_2_10

theorem exercise_2_2_23 (h : ∀ z ∈ U, DifferentiableAt ℝ f z) :
    (∀ z ∈ U, area (fderiv ℝ f z) < 0 ∧ KeepsAngles (fderiv ℝ f z)) ↔
      Holomorphic (conj ∘ f) U ∧ ∀ z ∈ U, deriv (conj ∘ f) z ≠ 0 := by
  have d (z) (hz : z ∈ U) := conjCLE.toContinuousLinearMap.hasFDerivAt.comp z (h z hz).hasFDerivAt
  rw [← corollary_2_2_10 (f := conj ∘ f) (fun z hz => (d z hz).differentiableAt)]
  change _ ↔ ∀ z ∈ U, 0 < area (fderiv ℝ (conjCLE.toContinuousLinearMap ∘ f) z) ∧ KeepsAngles (fderiv ℝ (conjCLE.toContinuousLinearMap ∘ f) z)
  apply forall_congr'; intro z; apply forall_congr'; intro hz
  rw [(d z hz).fderiv,(reverse _).1,(reverse _).2,neg_pos]
abbrev NegativeConformality := @exercise_2_2_23

def p037_l72 (f : ℂ → ℂ) (U V : Set ℂ) :=
  BijOn f U V ∧ (∀ z ∈ U, DifferentiableAt ℝ f z) ∧
    ∀ z ∈ U, 0 < area (fderiv ℝ f z) ∧ KeepsAngles (fderiv ℝ f z)
abbrev ConformalBijection := p037_l72

theorem p039_l24 (o : IsOpen U) : ConformalBijection f U V ↔ Biholomorphism f U V := by
  constructor
  · rintro ⟨b,h,e⟩
    obtain ⟨a,n⟩ := (corollary_2_2_10 h).mp e
    exact bioOfRegular o b a n
  · rintro ⟨b,h,g,e,k⟩
    have d := fun z hz => (h z hz).real_of_complex
    exact ⟨b,d,(corollary_2_2_10 d).mpr ⟨h,fun _ hz => (p035_l26 o h k b.mapsTo e.1 hz).2.1⟩⟩
abbrev ConformalBijectionsAreBiholomorphic := @p039_l24

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02
