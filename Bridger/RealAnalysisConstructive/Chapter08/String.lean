import Bridger.RealAnalysisConstructive.Chapter07.Periods
import Bridger.RealAnalysisConstructive.Chapter07.PowerDerivatives
import Mathlib.Analysis.Calculus.Deriv.Abs

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real Filter Topology Finset Chapter07

abbrev p288_l20 := not_differentiableAt_abs_zero

def C (n : ℕ) (x : ℝ) := cos (n*x)
def S (n : ℕ) (x : ℝ) := sin (n*x)
def term (a b : ℕ → ℝ) (k : ℕ) (x : ℝ) := a k*C k x + b k*S k x
def trigPrefix (a b : ℕ → ℝ) (N : ℕ) (x : ℝ) := ∑ k ∈ range (N+1), term a b k x

def p288_l21 (f : ℝ → ℝ) (a b : ℕ → ℝ) :=
  ∀ x, Tendsto (fun N => trigPrefix a b N x) atTop (𝓝 (f x))

theorem p288_l30 {f a b} (h : p288_l21 f a b) : Function.Periodic f (2*π) := by
  intro x
  apply tendsto_nhds_unique (h _)
  apply (h x).congr'
  exact Eventually.of_forall fun N => by
    simp [trigPrefix,term,C,S,mul_add,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]

abbrev FieldOnString := ℝ → ℝ → ℝ

def p289_l12 (c : ℝ) (u : FieldOnString) :=
  ∃ X T XX TT : FieldOnString, ∀ x t,
    HasDerivAt (fun y => u y t) (X x t) x ∧ HasDerivAt (u x) (T x t) t ∧
    HasDerivAt (fun y => X y t) (XX x t) x ∧ HasDerivAt (T x) (TT x t) t ∧
    TT x t = c^2*XX x t

def p289_l26 (L c : ℝ) (k : ℕ) (x t : ℝ) :=
  sin (k*π/L*x) * cos (c*(k*π/L)*t)

theorem p289_l27 (L c : ℝ) (k : ℕ) : p289_l12 c (p289_l26 L c k) := by
  let a := k*π/L
  let b := c*a
  refine ⟨fun x t => cos (a*x)*a*cos (b*t), fun x t => sin (a*x)*(-sin (b*t)*b),
    fun x t => -sin (a*x)*a*a*cos (b*t), fun x t => sin (a*x)*(- (cos (b*t)*b)*b), ?_⟩
  intro x t
  have h := (hasDerivAt_id' x).const_mul a
  have j := (hasDerivAt_id' t).const_mul b
  simp only [mul_one] at h j
  exact ⟨h.sin.mul_const _,j.cos.const_mul _,(h.cos.mul_const a).mul_const _,
    (j.sin.neg.mul_const b).const_mul _,by dsimp [a,b]; ring⟩

theorem p289_l46 {c : ℝ} (u : ℕ → FieldOnString) (h : ∀ k, p289_l12 c (u k))
    (w : ℕ → ℝ) (N : ℕ) :
    p289_l12 c (fun x t => ∑ k ∈ Icc 1 N, w k*u k x t) := by
  unfold p289_l12 at h
  choose X T XX TT H using h
  refine ⟨fun x t => ∑ k ∈ Icc 1 N, w k*X k x t, fun x t => ∑ k ∈ Icc 1 N, w k*T k x t,
    fun x t => ∑ k ∈ Icc 1 N, w k*XX k x t, fun x t => ∑ k ∈ Icc 1 N, w k*TT k x t, ?_⟩
  intro x t
  refine ⟨HasDerivAt.fun_sum fun k _ => (H k x t).1.const_mul _,
    HasDerivAt.fun_sum fun k _ => (H k x t).2.1.const_mul _,
    HasDerivAt.fun_sum fun k _ => (H k x t).2.2.1.const_mul _,
    HasDerivAt.fun_sum fun k _ => (H k x t).2.2.2.1.const_mul _,?_⟩
  rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [(H k x t).2.2.2.2]; ring

theorem p289_l23 {L c : ℝ} (l : 0 < L) (p : 0 < c) (w : ℕ → ℝ) (N : ℕ) (x t : ℝ) :
    let u := fun x t => ∑ k ∈ Icc 1 N, w k*p289_l26 L c k x t
    0 < 2*L/c ∧ Function.Periodic (u x) (2*L/c) ∧ u 0 t = 0 ∧ u L t = 0 ∧
    u x 0 = ∑ k ∈ Icc 1 N, w k*sin (k*π/L*x) := by
  refine ⟨by positivity,?_,by simp [p289_l26],by simp [p289_l26,div_mul_cancel₀ _ l.ne',sin_nat_mul_pi],
    by simp [p289_l26]⟩
  intro y
  apply sum_congr rfl; intro k _
  unfold p289_l26
  rw [mul_add,show c*(k*π/L)*(2*L/c) = k*(2*π) by field_simp <;> ring,cos_add_nat_mul_two_pi]

theorem p289_l39 (L c : ℝ) (k : ℕ) (x : ℝ) :
    p289_l26 L c k x 0 = sin (k*π/L*x) := by simp [p289_l26]

theorem p289_l53 (L c : ℝ) (w : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    (∑ k ∈ Icc 1 N, w k*p289_l26 L c k x 0) =
    ∑ k ∈ Icc 1 N, w k*sin (k*π/L*x) := by simp [p289_l39]

theorem p290_l03 :
    let v := fun x t : ℝ => sin x*sin t
    p289_l12 1 v ∧ (∀ t, v 0 t = 0 ∧ v π t = 0) ∧
    ¬∃ w : ℕ → ℝ, ∀ x t, Tendsto (fun N => ∑ k ∈ Icc 1 N, w k*p289_l26 π 1 k x t)
      atTop (𝓝 (v x t)) := by
  dsimp only
  refine ⟨⟨fun x t => cos x*sin t,fun x t => sin x*cos t,
    fun x t => -sin x*sin t,fun x t => sin x*(-sin t),fun x t =>
      ⟨(hasDerivAt_sin x).mul_const _,(hasDerivAt_sin t).const_mul _,
        (hasDerivAt_cos x).mul_const _,(hasDerivAt_cos t).const_mul _,by ring⟩⟩,
    fun _ => by simp,?_⟩
  rintro ⟨w,h⟩
  have e := h (π/2) (-(π/2))
  simp only [p289_l26,mul_neg,cos_neg,sin_neg,sin_pi_div_two,mul_neg,one_mul] at e
  have i := h (π/2) (π/2)
  simp only [p289_l26,sin_pi_div_two,one_mul] at i
  exact (by norm_num : (-1:ℝ) ≠ 1) (tendsto_nhds_unique e i)

theorem p290_l07 {L : ℝ} (l : 0 < L) (w : ℕ → ℝ) (f : ℝ → ℝ)
    (h : ∀ x, Tendsto (fun N => ∑ k ∈ Icc 1 N, w k*sin (k*π/L*x)) atTop (𝓝 (f x))) :
    (∀ x, f (-x) = -f x) ∧ f 0 = 0 ∧ f L = 0 ∧ f ≠ fun _ => 1 := by
  have z : f 0 = 0 := tendsto_nhds_unique (h 0) (by simp)
  exact ⟨fun x => tendsto_nhds_unique (h _) (by simpa [mul_neg,sin_neg,sum_neg_distrib] using
    (h x).neg),z,tendsto_nhds_unique (h L) (by
      simp [div_mul_cancel₀ _ l.ne',sin_nat_mul_pi]),fun e => zero_ne_one (z.symm.trans (congrFun e 0))⟩

def p290_l23 (c : ℝ) (u : FieldOnString) :=
  ∃ X XX : FieldOnString, ∀ x t, HasDerivAt (fun y => u y t) (X x t) x ∧
    HasDerivAt (fun y => X y t) (XX x t) x ∧ HasDerivAt (u x) (c^2*XX x t) t

theorem p290_l30 (a : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    (∑ k ∈ Icc 1 N, a k*cos (k*π*(-x))) = ∑ k ∈ Icc 1 N, a k*cos (k*π*x) := by
  simp [mul_neg]

abbrev exercise_8_0_1 := p289_l27

abbrev CornerExcludesTaylor := @p288_l20
abbrev TrigExpansion := @p288_l21
abbrev TrigPeriodicity := @p288_l30
abbrev WaveLaw := @p289_l12
abbrev StandingMode := @p289_l26
abbrev ModeSolvesWave := @p289_l27
abbrev WaveSuperposition := @p289_l46
abbrev FixedStringData := @p289_l23
abbrev InitialMode := @p289_l39
abbrev InitialSinePolynomial := @p289_l53
abbrev SineRestrictions := @p290_l07
abbrev HeatLaw := @p290_l23
abbrev CosineParity := @p290_l30
abbrev VerifyWave := @exercise_8_0_1

abbrev MissingInitialVelocity := @p290_l03

end
end Bridger.RealAnalysisConstructive.Chapter08
