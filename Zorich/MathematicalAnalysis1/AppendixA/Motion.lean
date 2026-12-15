import Zorich.MathematicalAnalysis1.AppendixA.Growth
import Zorich.MathematicalAnalysis1.Chapter06.Fundamental
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace Zorich.MathematicalAnalysis1.AppendixA
noncomputable section
open Set Filter Topology Real MeasureTheory

-- Differentiating once is not, by itself, a license to differentiate again.
theorem p582_l05_obstruction :
    ∃ x : ℝ → ℝ, Differentiable ℝ x ∧ ¬ DifferentiableAt ℝ (deriv x) 0 := by
  let x := Chapter06.p380_l77 (abs : ℝ → ℝ) 0
  have c : Continuous (abs : ℝ → ℝ) := continuous_abs
  have h (t : ℝ) : HasDerivAt x |t| t :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
      ⟨univ, univ_mem, c.aestronglyMeasurable⟩ c.continuousAt
  refine ⟨x, fun t => (h t).differentiableAt, ?_⟩
  rw [show deriv x = abs from funext fun t => (h t).deriv]
  exact not_differentiableAt_abs_zero
abbrev PrimitiveWithCornerVelocity := @p582_l05_obstruction

theorem p582_l05_corrected (n : ℕ) {x : ℝ → ℝ} (h : ContDiff ℝ (n+1) x) (t : ℝ) :
    HasDerivAt (iteratedDeriv n x) (iteratedDeriv (n+1) x t) t := by
  rw [iteratedDeriv_succ]
  exact (h.differentiable_iteratedDeriv' n t).hasDerivAt
abbrev IteratingWithRegularity := @p582_l05_corrected

-- (A.3) In one coordinate velocity and acceleration are signed scalars.
theorem example_a_3_3 {x v a : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (F : ℝ → ℝ)
    (hv : ∀ t, HasDerivAt x (v t) t) (ha : ∀ t, HasDerivAt v (a t) t) :
    deriv x = v ∧ deriv (deriv x) = a ∧
    ((∀ t, m*a t = F t) ↔ ∀ t, HasDerivAt (deriv x) (F t/m) t) := by
  have e : deriv x = v := funext fun t => (hv t).deriv
  refine ⟨e, by rw [e]; exact funext fun t => (ha t).deriv, ?_⟩
  rw [e]
  constructor
  · intro h t
    rw [← h t, mul_div_cancel_left₀ _ hm.ne']
    exact ha t
  · intro h t
    rw [mul_comm]
    exact (eq_div_iff hm.ne').mp ((ha t).unique (h t))
abbrev NewtonInOneCoordinate := @example_a_3_3

theorem p582_l19 (g v₀ x₀ : ℝ) {m : ℝ} (hm : 0 < m) :
    let X := fun t : ℝ => g*t^2/2 + v₀*t + x₀
    X 0 = x₀ ∧ deriv X 0 = v₀ ∧
      (∀ t, HasDerivAt X (g*t+v₀) t ∧ HasDerivAt (deriv X) (m*g/m) t) ∧
      ∀ (x v : ℝ → ℝ) (t : ℝ), 0 ≤ t → x 0 = x₀ → v 0 = v₀ →
        (∀ u ∈ Icc 0 t, HasDerivAt x (v u) u ∧ HasDerivAt v g u) → x t = X t := by
  intro X
  have dx (t) : HasDerivAt X (g*t+v₀) t := by
    have d := hasDerivAt_id' t
    convert ((((d.pow 2).const_mul g).div_const 2).add (d.const_mul v₀)).add_const x₀ using 1 <;> try rfl
    norm_num <;> ring
  have dv (t : ℝ) : HasDerivAt (fun u => g*u+v₀) g t := by
    simpa using ((hasDerivAt_id' t).const_mul g).add_const v₀
  refine ⟨by simp [X], by rw [(dx 0).deriv]; ring, fun t => ⟨dx t, ?_⟩,
    fun x v t ht hx hv h => ?_⟩
  · rw [show deriv X = fun u => g*u+v₀ from funext fun u => (dx u).deriv,
      mul_div_cancel_left₀ _ hm.ne']
    exact dv t
  · have speed (u) (hu : u ∈ Icc 0 t) : v u = g*u+v₀ := by
      have e := Chapter05.constantOnSegment (fun z => v z - (g*z+v₀)) (a := 0) (b := u)
        (fun z hz => by
          simpa [Pi.sub_def] using (h z ⟨hz.1, hz.2.trans hu.2⟩).2.sub (dv z)) hu.1
      simpa [hv, sub_eq_zero] using e
    have e := Chapter05.constantOnSegment (fun z => x z-X z) (a := 0) (b := t)
      (fun z hz => by simpa [speed z hz,Pi.sub_def] using (h z hz).1.sub (dx z)) ht
    simpa [hx, show X 0 = x₀ by simp [X], sub_eq_zero] using e
abbrev UniformGravityTrajectory := @p582_l19

variable {x v : ℝ → ℝ} {m g k : ℝ}

-- Problem 3. Positive direction is down. With linear resistance the limiting
-- speed is finite for every launch, including launches faster than equilibrium.
theorem problem_a_3_3_linear (hm : 0 < m) (hk : 0 < k) (hg : 0 < g)
    (dx : ∀ t, HasDerivAt x (v t) t)
    (h : ∀ t, 0 ≤ t → ∃ a, HasDerivAt v a t ∧ m*a = m*g-k*v t) :
    (∀ t, 0 ≤ t → HasDerivAt (deriv x) ((m*g-k*deriv x t)/m) t) ∧
      Tendsto (fun t => |v t|) atTop (𝓝 (m/k*g)) := by
  have e : deriv x = v := funext fun t => (dx t).deriv
  have law (t) (ht : 0 ≤ t) : HasDerivAt v ((m*g-k*v t)/m) t := by
    obtain ⟨a, ha, f⟩ := h t ht
    rw [← f, mul_div_cancel_left₀ _ hm.ne']
    exact ha
  refine ⟨by rw [e]; exact law, ?_⟩
  have lim : Tendsto v atTop (𝓝 (m/k*g)) := by
    apply (Chapter05.p316_l04 hm hk (v 0) g).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (Chapter05.p315_l19 (V := v) (g := g) hm hk ht (fun u hu => law u hu.1)).symm
  simpa [abs_of_pos (mul_pos (div_pos hm hk) hg)] using lim.abs
abbrev LinearResistanceLimit := @problem_a_3_3_linear

-- Literal second time derivative as the quantity resisted: m=k=1, g=2.
theorem problem_a_3_3_second_obstruction :
    ∃ x v : ℝ → ℝ, x 0 = 0 ∧ v 0 = 0 ∧
      (∀ t, HasDerivAt x (v t) t ∧ ∃ a, HasDerivAt v a t ∧ 1*a = 1*2-1*a) ∧
      Tendsto v atTop atTop := by
  refine ⟨fun t => t^2/2, fun t => t, by norm_num, rfl,
    fun t => ⟨?_, 1, hasDerivAt_id' t, by norm_num⟩, tendsto_id⟩
  convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1 <;> try rfl
  norm_num <;> ring
abbrev AccelerationDragUnbounded := @problem_a_3_3_second_obstruction

private lemma signedSquareMono : Monotone (fun z : ℝ => z*|z|) := by
  intro a b hab
  change a*|a| ≤ b*|b|
  rcases le_total 0 a with ha | ha
  · simpa [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)] using
      mul_self_le_mul_self ha hab
  rcases le_total 0 b with hb | hb
  · exact (mul_nonpos_of_nonpos_of_nonneg ha (abs_nonneg a)).trans
      (mul_nonneg hb (abs_nonneg b))
  rw [abs_of_nonpos ha, abs_of_nonpos hb]
  nlinarith [mul_self_le_mul_self (neg_nonneg.mpr hb) (neg_le_neg hab)]

-- Reading “second” as power of speed, with force opposing the velocity.
theorem problem_a_3_3_second_corrected (hm : 0 < m) (hk : 0 < k) (hg : 0 < g)
    (dx : ∀ t, HasDerivAt x (v t) t)
    (h : ∀ t, 0 ≤ t → ∃ a, HasDerivAt v a t ∧ m*a = m*g-k*(v t*|v t|)) :
    let c := Real.sqrt (m*g/k)
    ∀ t, 0 ≤ t →
      HasDerivAt (deriv x) ((m*g-k*(deriv x t*|deriv x t|))/m) t ∧
      |v t| ≤ |v 0-c| + c := by
  intro c t ht
  let d := fun u => (m*g-k*(v u*|v u|))/m
  have law (u) (hu : 0 ≤ u) : HasDerivAt v (d u) u := by
    obtain ⟨a, ha, f⟩ := h u hu
    unfold d
    rw [← f, mul_div_cancel_left₀ _ hm.ne']
    exact ha
  refine ⟨by rw [show deriv x = v from funext fun u => (dx u).deriv]; exact law t ht, ?_⟩
  have hc : 0 ≤ c := sqrt_nonneg _
  have eq : m*g = k*(c*|c|) := by
    rw [abs_of_nonneg hc, ← sq, sq_sqrt (div_pos (mul_pos hm hg) hk).le,
      mul_div_cancel₀ _ hk.ne']
  have bound : |v t-c| ≤ |v 0-c| :=
    decreasingMagnitude (w := fun u => v u-c) (d := d) ht
      (fun u hu => (law u hu.1).sub_const c) (by
        intro u _
        dsimp [d]
        rw [eq]
        rcases le_total (v u) c with he | he
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he)
            (div_nonneg (sub_nonneg.mpr
              (mul_le_mul_of_nonneg_left (signedSquareMono he) hk.le)) hm.le)
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he)
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
            (mul_le_mul_of_nonneg_left (signedSquareMono he) hk.le)) hm.le))
  calc
    |v t| = |v t-c+c| := by rw [sub_add_cancel]
    _ ≤ |v t-c| + |c| := abs_add_le _ _
    _ ≤ |v 0-c| + c := by rw [abs_of_nonneg hc]; exact add_le_add bound le_rfl
abbrev QuadraticResistanceBound := @problem_a_3_3_second_corrected

end
end Zorich.MathematicalAnalysis1.AppendixA
