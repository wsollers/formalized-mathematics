import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Oscillations
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Gauge
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.CosineSeries
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.PSeries

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Set Real Filter MeasureTheory
open scoped Topology

theorem p061_l65 : ∃ F : ℝ → ℝ, Differentiable ℝ F ∧
    Gauge.HasIntegral (deriv F) 0 1 (F 1 - F 0) ∧ ¬IntervalIntegrable (deriv F) volume 0 1 := by
  let F := fun x : ℝ => x^2 * sin (π/x^2 + π/2)
  have d : Differentiable ℝ F := by
    intro x
    by_cases e : x = 0
    · subst x; exact (sineSqueeze (fun x => π/x^2 + π/2)).differentiableAt
    unfold F
    fun_prop (disch := positivity)
  refine ⟨F,d,Gauge.fundamental zero_le_one (fun x _ => (d x).hasDerivAt.hasDerivWithinAt),?_⟩
  intro h
  let a := fun n : ℕ => 1/((n:ℝ)+1)
  let x := fun n => √(a n)
  have pos (n) : 0 < a n := by unfold a; positivity
  have m (n) : x n ∈ Icc (0:ℝ) 1 := by
    refine ⟨sqrt_nonneg _,sqrt_le_one.mpr ?_⟩
    unfold a; rw [div_le_iff₀ (by positivity)]; simp
  have dec (n) : x (n+1) ≤ x n := by
    apply Real.sqrt_le_sqrt
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have value (n) : F (x n) = a n * (-1)^(n+1) := by
    unfold F x
    rw [sq_sqrt (pos n).le,sin_add_pi_div_two,
      show π / a n = ((n+1:ℕ):ℝ)*π by unfold a; push_cast; field_simp,cos_nat_mul_pi]
  have I (i j : ℕ) : IntervalIntegrable (deriv F) volume (x i) (x j) :=
    h.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc (m i) (m j))
  let A := fun n => ∫ t in x n..x 0, ‖deriv F t‖
  have step (n : ℕ) : A n + a n ≤ A (n+1) := by
    have s := intervalIntegral.integral_add_adjacent_intervals (I (n+1) n).norm (I n 0).norm
    have l := intervalIntegral.norm_integral_le_integral_norm (f := deriv F) (μ := volume) (dec n)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (dec n) d.continuous.continuousOn
      (fun t _ => (d t).hasDerivAt) (I (n+1) n),value,value,pow_succ (-1:ℝ) (n+1),
      show a n * (-1)^(n+1) - a (n+1) * ((-1)^(n+1)*(-1)) =
        (a n + a (n+1)) * (-1)^(n+1) by ring,Real.norm_eq_abs,abs_mul,abs_pow,
      abs_neg,abs_one,one_pow,mul_one,abs_of_pos (add_pos (pos _) (pos _))] at l
    unfold A
    linarith [pos (n+1)]
  have lower (n) : ∑ i ∈ Finset.range n, a i ≤ A n := by
    induction n with
    | zero => simp [A]
    | succ n ih => rw [Finset.sum_range_succ]; exact (add_le_add ih le_rfl).trans (step n)
  have L : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop atTop :=
    tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n,hn⟩ := (L.eventually (eventually_gt_atTop (∫ t in (0:ℝ)..1, ‖deriv F t‖))).exists
  have i : IntervalIntegrable (deriv F) volume 0 (x n) :=
    h.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc (by simp) (m n))
  have s := intervalIntegral.integral_add_adjacent_intervals i.norm (I n 0).norm
  have z : x 0 = 1 := by simp [x,a]
  have u := lower n
  unfold A at u
  rw [z] at s u
  linarith [intervalIntegral.integral_nonneg_of_forall (μ := volume) (m n).1 (fun t => norm_nonneg (deriv F t))]
abbrev GaugeButNotLebesgue := p061_l65

/-- The same derivative also answers the Riemann part of Lebl's
footnote. Any Darboux enclosure would bound its absolute value by the
sum of the absolute values of two step functions. As the derivative
is measurable, this would force absolute integrability on [0,1]. -/
theorem p061_l64 : ∃ (a b : ℝ) (F f : ℝ → ℝ), a < b ∧
    (∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x) ∧
    Gauge.HasIntegral f a b (F b - F a) ∧ ¬Chapter01.Riemann.Integrable f a b := by
  obtain ⟨F, diff, gauge, divergent⟩ := p061_l65
  refine ⟨0, 1, F, deriv F, zero_lt_one,
    fun x _ => (diff x).hasDerivAt.hasDerivWithinAt, gauge, fun ri => divergent ?_⟩
  obtain ⟨l, u, _, _, low, high, bounds, _⟩ := ri 1 one_pos
  apply (low.value.1.norm.add high.value.1.norm).mono_fun' (aestronglyMeasurable_deriv F _)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le zero_le_one] at hx
  obtain ⟨left, right⟩ := bounds x ⟨hx.1.le, hx.2⟩
  simp only [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_le_abs (l x), abs_nonneg (u x)]
  · linarith [abs_nonneg (l x), le_abs_self (u x)]
abbrev GaugeButNotRiemann := p061_l64

theorem p074_l23 {a b c : ℝ} {g : ℝ → ℝ} (k : ContinuousOn g (Ioo a b))
    (hc : c ∈ Ioo a b) (x : ℝ) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y => ∫ t in c..y, g t) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (k.mono (ordConnected_Ioo.uIcc_subset hc hx)).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo k x hx)
    (k.continuousAt (isOpen_Ioo.mem_nhds hx))
abbrev RealContinuousPrimitive := @p074_l23

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
