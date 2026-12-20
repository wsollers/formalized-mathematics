import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Fractional

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter01
open OnePoint Complex Set Filter
open scoped ComplexConjugate Topology

def example_1_4_1 := Fractional 1 (-I) 1 I (by
  intro h; have k := congrArg Complex.im h; norm_num at k)
abbrev Cayley := example_1_4_1

theorem p024_l20 (z : ℂ) :
    Cayley • finPt z = ratio (z-I) (z+I) ∧ Cayley • (∞ : RiemannSphere) = finPt 1 := by
  rw [p021_l20, smul_infty_eq_ite]
  change ratio (1*z + -I) (1*z + I) = _ ∧ ratio 1 1 = _
  simp [ratio, sub_eq_add_neg]
abbrev CayleyValues := p024_l20

theorem p024_l38 (z : ℂ) : ‖z-I‖ < ‖z+I‖ ↔ 0 < z.im := by
  have k : ‖z+I‖^2 - ‖z-I‖^2 = 4*z.im := by
    simp [← normSq_eq_norm_sq, normSq_apply]; ring
  constructor
  · intro h; nlinarith [norm_nonneg (z-I)]
  · intro h; nlinarith [norm_nonneg (z+I)]
abbrev ImaginaryAxisBisectorTest := p024_l38

theorem p024_l23 (z : ℂ) : Cayley • finPt z ∈ finPt '' UnitDisc ↔ z ∈ UpperPlane := by
  rw [(p024_l20 z).1]
  change ratio (z-I) (z+I) ∈ finPt '' UnitDisc ↔ 0 < z.im
  rw [← p024_l38, ratio]
  by_cases h : z+I = 0
  · simp [h, finPt, norm_nonneg]
  · rw [if_neg h, (show Function.Injective finPt from OnePoint.coe_injective).mem_set_image,
      Metric.mem_ball, dist_zero_right, norm_div, div_lt_iff₀ (norm_pos_iff.mpr h), one_mul]
abbrev DiscMembershipUnderCayley := p024_l23

theorem p024_l22 :
    BijOn (fun p : RiemannSphere => Cayley • p) (finPt '' UpperPlane) (finPt '' UnitDisc) := by
  refine ⟨?_,(exercise_1_4_1 Cayley).1.injOn,?_⟩
  · rintro _ ⟨z,h,rfl⟩; exact (p024_l23 z).mpr h
  · intro p hp
    obtain ⟨x,rfl⟩ := (exercise_1_4_1 Cayley).2 p
    cases x using OnePoint.rec with
    | infty =>
      change Cayley • (∞ : RiemannSphere) ∈ _ at hp
      rw [(p024_l20 0).2, (show Function.Injective finPt from OnePoint.coe_injective).mem_set_image,
        Metric.mem_ball, dist_zero_right, norm_one] at hp
      exact (lt_irrefl _ hp).elim
    | coe z => exact ⟨finPt z, ⟨z,(p024_l23 z).mp hp,rfl⟩,rfl⟩
abbrev CayleyBijection := p024_l22

theorem exercise_1_4_6 :
    (∀ z : ℂ, Cayley⁻¹ • finPt z = ratio (I*(z+1)) (1-z)) ∧
      Cayley⁻¹ • (∞ : RiemannSphere) = finPt (-I) := by
  obtain ⟨h,k⟩ := exercise_1_4_7 1 (-I) 1 I (by
    intro e; have i := congrArg Complex.im e; norm_num at i)
  unfold Cayley example_1_4_1
  constructor
  · intro z
    rw [← k, p021_l20]
    change ratio (I*z + - -I) (-1*z + 1) = _
    simp [mul_add, sub_eq_add_neg, add_comm]
  · rw [← k, smul_infty_eq_ite]
    change ratio I (-1) = _
    simp [ratio, div_neg]
abbrev CayleyInverse := exercise_1_4_6

def realAxis : Set RiemannSphere := {p | p.elim True (fun z => z.im = 0)}

theorem ratioReal (n d : ℂ) : ratio n d ∈ realAxis ↔ (n * conj d).im = 0 := by
  by_cases h : d = 0
  · simp [ratio, h, realAxis]
  rw [ratio, if_neg h]
  change (n/d).im = 0 ↔ _
  rw [div_im, ← sub_div, div_eq_zero_iff, or_iff_left (normSq_pos.mpr h).ne']
  simp [mul_im, sub_eq_add_neg, add_comm]

def p022_l28 (S : Set RiemannSphere) : Prop :=
  (∃ u : ℂ, u ≠ 0 ∧ ∃ b : ℝ, S = {p | p.elim True (fun z => (u*z).im + b = 0)}) ∨
  (∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ S = finPt '' Metric.sphere c r)
abbrev GeneralizedCircle := p022_l28

theorem p022_l30 (z : ℂ) (r : ℝ) (hr : 0 < r) :
    z ∈ Metric.sphere (r*I) r ↔ z.im = normSq z / (2*r) := by
  have e : ‖z - r*I‖^2 = normSq z - 2*r*z.im + r^2 := by
    simp [← normSq_eq_norm_sq, normSq_apply, mul_re, mul_im]
    <;> ring
  rw [Metric.mem_sphere, dist_eq_norm, eq_div_iff (by positivity : 2*r ≠ 0)]
  constructor <;> intro k <;> nlinarith [norm_nonneg (z-r*I)]
abbrev TangentCircleEquation := p022_l30

theorem p022_l29 (z : ℂ) :
    Tendsto (fun r : ℝ => z.im - normSq z / (2*r)) atTop (𝓝 z.im) := by
  have h := (tendsto_const_nhds (x := normSq z / 2)).div_atTop
    (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop)
  simpa only [div_div, sub_zero, id_eq] using h.const_sub z.im
abbrev TangentCircleLimitEquation := p022_l29

theorem exercise_1_4_4 (S : Set RiemannSphere) (h : GeneralizedCircle S) :
    ∃ g : LFT, (fun p => g • p) '' S = realAxis ∧ S = {p | g • p ∈ realAxis} := by
  suffices ∃ g : LFT, S = {p | g • p ∈ realAxis} by
    obtain ⟨g,e⟩ := this
    refine ⟨g,?_,e⟩
    rw [e]
    exact image_preimage_eq _ (exercise_1_4_1 g).2
  rcases h with ⟨u,hu,b,rfl⟩ | ⟨c,r,hr,rfl⟩
  · refine ⟨Translation (b*I) * Dilation u hu, ?_⟩
    ext p
    rw [mem_setOf, mem_setOf, mul_smul]
    cases p using OnePoint.rec with
    | infty => rw [dilateInf, translateInf]; rfl
    | coe z =>
      rw [dilateFin, translateFin]
      change (u*z).im + b = 0 ↔ (u*z+b*I).im = 0
      simp
  · have h : I * (r+c) ≠ (I*(r-c)) * (-1) := by
      intro e
      have i : 2 * (r : ℂ) * I = 0 := by linear_combination e
      exact (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hr.ne')) I_ne_zero) i
    refine ⟨Fractional I (I*(r-c)) (-1) (r+c) h, ?_⟩
    ext p
    cases p using OnePoint.rec with
    | infty =>
      rw [mem_setOf, smul_infty_eq_ite]
      change _ ↔ ratio I (-1) ∈ realAxis
      simp [ratioReal,finPt]
    | coe z =>
      change finPt z ∈ _ ↔ _
      rw [(show Function.Injective finPt from OnePoint.coe_injective).mem_set_image,
        Metric.mem_sphere, dist_eq_norm, mem_setOf, p021_l20]
      change _ ↔ ratio (I*z+I*(r-c)) (-1*z+(r+c)) ∈ realAxis
      rw [ratioReal]
      have e : ((I*z+I*(r-c))*conj (-1*z+(r+c))).im = r^2 - ‖z-c‖^2 := by
        simp [← normSq_eq_norm_sq, normSq_apply, mul_re, mul_im]
        <;> ring
      rw [e]
      constructor <;> intro k <;> nlinarith [norm_nonneg (z-c)]
abbrev StraightenCircleOrLine := exercise_1_4_4

private theorem classify (A B C D : ℝ) (h : 0 < B^2+C^2-4*A*D) :
    GeneralizedCircle {p | p.elim (A = 0) (fun z =>
      A*normSq z + B*z.re + C*z.im + D = 0)} := by
  by_cases ha : A = 0
  · left
    refine ⟨⟨C,B⟩, ?_, D, ?_⟩
    · intro e
      have b : B = 0 := congrArg Complex.im e
      have c : C = 0 := congrArg Complex.re e
      simp [ha,b,c] at h
    · ext p
      cases p <;> simp [ha, mul_im, add_comm]
  · right
    let c : ℂ := ⟨-B/(2*A), -C/(2*A)⟩
    let r := (B^2+C^2-4*A*D)/(4*A^2)
    have hr : 0 < r := div_pos h (by positivity)
    refine ⟨c,Real.sqrt r,Real.sqrt_pos.mpr hr,?_⟩
    ext p
    cases p using OnePoint.rec with
    | infty => simp [ha,finPt]
    | coe z =>
      change A*normSq z + B*z.re + C*z.im + D = 0 ↔ finPt z ∈ _
      rw [(show Function.Injective finPt from OnePoint.coe_injective).mem_set_image,
        Metric.mem_sphere, dist_eq_norm, eq_comm (a := ‖z-c‖),
        Real.sqrt_eq_iff_eq_sq hr.le (norm_nonneg _), eq_comm (a := r)]
      have e : ‖z-c‖^2 - r = (A*normSq z + B*z.re + C*z.im + D)/A := by
        rw [← normSq_eq_norm_sq]
        simp only [normSq_apply, sub_re, sub_im, c, r]
        field_simp
        <;> ring
      rw [← sub_eq_zero (a := ‖z-c‖^2), e, div_eq_zero_iff, or_iff_left ha]

def preReal (g : LFT) : Set RiemannSphere := {p | g • p ∈ realAxis}

theorem p025_l56 (g : LFT) : GeneralizedCircle (preReal g) := by
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  let A := (a * conj c).im
  let B := (a * conj d + b * conj c).im
  let C := (a * conj d - b * conj c).re
  let D := (b * conj d).im
  have determinant : a*d-b*c ≠ 0 := by
    simpa only [Matrix.det_fin_two] using g.det_ne_zero
  have h : 0 < B^2+C^2-4*A*D := by
    rw [show B^2+C^2-4*A*D = normSq (a*d-b*c) by
      simp [A,B,C,D,normSq_apply,mul_re,mul_im]; ring]
    exact normSq_pos.mpr determinant
  have e : preReal g = {p : RiemannSphere | p.elim (A = 0) (fun z =>
      A*normSq z + B*z.re + C*z.im + D = 0)} := by
    ext p
    change g • p ∈ realAxis ↔ _
    cases p using OnePoint.rec with
    | infty =>
      rw [smul_infty_eq_ite]
      exact ratioReal a c
    | coe z =>
      rw [p021_l20, ratioReal]
      change ((a*z+b)*conj (c*z+d)).im = 0 ↔ A*normSq z + B*z.re + C*z.im + D = 0
      rw [show ((a*z+b)*conj (c*z+d)).im = A*normSq z + B*z.re + C*z.im + D by
        simp [A,B,C,D,normSq_apply,mul_re,mul_im]
        <;> ring]
  rw [e]
  exact classify A B C D h
abbrev RealAxisPullback := p025_l56

theorem exercise_1_4_3 (g : LFT) (S : Set RiemannSphere) (h : GeneralizedCircle S) :
    GeneralizedCircle ((fun p => g • p) '' S) := by
  obtain ⟨k,_,e⟩ := exercise_1_4_4 S h
  have m : (fun p => g • p) '' S = preReal (k*g⁻¹) := by
    rw [e]; ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      change (k*g⁻¹) • (g • q) ∈ realAxis
      rw [mul_smul, inv_smul_smul]; exact hq
    · intro hp
      change (k*g⁻¹) • p ∈ realAxis at hp
      rw [mul_smul] at hp
      exact ⟨g⁻¹ • p, hp, smul_inv_smul _ _⟩
  rw [m]; exact p025_l56 _
abbrev FractionalCirclePreservation := exercise_1_4_3
end Lebl.GuideToCultivatingComplexAnalysis.Chapter01
