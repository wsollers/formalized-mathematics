import Hunter.AnIntroductionToRealAnalysis.Chapter02.Bounds
import Hunter.AnIntroductionToRealAnalysis.Chapter04.Sides
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter05

open Filter Topology Set Chapter01 Chapter02
open scoped Real

abbrev definition_5_1 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (A : Set ℝ) :=
  ∀ x ∈ A, Tendsto (fun n => F n x) atTop (𝓝 (f x))

abbrev PointwiseOn := definition_5_1

theorem p061_l14 (F : ℕ → ℝ → ℝ) (A : Set ℝ) :
    (∃ f, PointwiseOn F f A) ↔ ∀ x ∈ A, ∃ y, Tendsto (fun n => F n x) atTop (𝓝 y) := by
  refine ⟨fun ⟨f, h⟩ x hx => ⟨f x, h x hx⟩, fun h => ?_⟩
  classical
  exact ⟨fun x => if hx : x ∈ A then (h x hx).choose else 0,
    fun x hx => by simpa only [dif_pos hx] using (h x hx).choose_spec⟩

abbrev AssemblePointwiseLimit := p061_l14

lemma posCount (i : ℕ) : 0 < counting i := zero_lt_one.trans_le (one_le_counting i)

def regularized (i : ℕ) (x : ℝ) := counting i / (counting i * x + 1)

theorem p061_l25 (i : ℕ) {x : ℝ} (hx : 0 < x) :
    regularized i x = 1 / (x + reciprocal i) ∧ |regularized i x| < counting i := by
  have hi := posCount i
  have hd : 0 < counting i * x + 1 := by positivity
  constructor
  · unfold regularized reciprocal
    field_simp
    <;> ring
  · unfold regularized
    rw [abs_of_pos (div_pos hi hd), div_lt_iff₀ hd]
    nlinarith [mul_pos hi (mul_pos hi hx)]

abbrev ShiftedReciprocalBound := @p061_l25

theorem example_5_2 :
    PointwiseOn regularized (fun x => 1 / x) (Ioo 0 1) ∧
    (∀ i, BoundedOnDomain (regularized i) (Ioo 0 1)) ∧
    ¬ BoundedOnDomain (fun x => 1 / x) (Ioo 0 1) := by
  refine ⟨fun x hx => ?_, fun i => ⟨counting i, (posCount i).le,
    fun x hx => (p061_l25 i hx.1).2.le⟩, ?_⟩
  · have h : Tendsto (fun i => x + reciprocal i) atTop (𝓝 x) := by
      simpa using reciprocal_tendsto.const_add x
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    exact (hc.div h hx.1.ne').congr fun i => (p061_l25 i hx.1).1.symm
  · rintro ⟨K, hk, h⟩
    have hp : 0 < K + 2 := by linarith
    have hb := h (1 / (K + 2)) ⟨one_div_pos.mpr hp,
      (div_lt_iff₀ hp).mpr (by linarith)⟩
    dsimp only at hb
    rw [one_div_one_div, abs_of_pos hp] at hb
    linarith

abbrev BoundedTermsUnboundedLimit := example_5_2

def powers (i : ℕ) (x : ℝ) := x ^ (i + 1)
def spike (a x : ℝ) : ℝ := if x = a then 1 else 0

lemma spike_jump {a : ℝ} {A : Set ℝ} {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hm : ∀ i, u i ∈ A) (hne : ∀ i, u i ≠ a) :
    ¬ ContinuousWithinAt (spike a) A a := by
  intro h
  have ht : Tendsto u atTop (𝓝[A] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall hm⟩
  have hlim : Tendsto (spike a ∘ u) atTop (𝓝 0) := by
    simp [Function.comp_def, spike, hne, tendsto_const_nhds]
  have := tendsto_nhds_unique (h.tendsto.comp ht) hlim
  simp [spike] at this

theorem example_5_3 :
    PointwiseOn powers (spike 1) (Icc 0 1) ∧
    (∀ i, ContinuousOn (powers i) (Icc 0 1)) ∧
    ¬ ContinuousWithinAt (spike 1) (Icc 0 1) 1 := by
  refine ⟨fun x hx => ?_, fun i => (continuous_id.pow (i + 1)).continuousOn, ?_⟩
  · rcases hx.2.eq_or_lt with rfl | h
    · simp [powers, spike, tendsto_const_nhds]
    · rw [spike, if_neg h.ne]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 h).comp (tendsto_add_atTop_nat 1)
  · apply spike_jump (u := fun i => 1 - reciprocal i)
    · simpa using reciprocal_tendsto.const_sub 1
    · exact fun i => ⟨sub_nonneg.mpr (reciprocal_le_one i), sub_le_self _ (reciprocal_pos i).le⟩
    · exact fun i => (sub_lt_self _ (reciprocal_pos i)).ne

abbrev PowersLoseContinuity := example_5_3

def tent (i : ℕ) (x : ℝ) := 2 * counting i ^ 2 * max 0 (min x (reciprocal i - x))

theorem p062_l21 (i : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    tent i x = if x ≤ 1 / (2 * counting i) then 2 * counting i ^ 2 * x
      else if x < reciprocal i then 2 * counting i ^ 2 * (reciprocal i - x) else 0 := by
  have e : 1 / (2 * counting i) = reciprocal i / 2 := by unfold reciprocal; ring
  rw [tent, e]
  split_ifs with h k
  · rw [min_eq_left (by linarith), max_eq_right hx.1]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]

abbrev TentBranches := @p062_l21

theorem p062_l33 (i : ℕ) (x : ℝ) (h : x = 0 ∨ 0 < x ∧ 1 / x ≤ counting i) :
    tent i x = 0 := by
  rcases h with rfl | ⟨hx, hi⟩
  · simp [tent, (reciprocal_pos i).le]
  · have hr : reciprocal i ≤ x := by
      rw [reciprocal, div_le_iff₀ (posCount i), mul_comm]
      exact (div_le_iff₀ hx).mp hi
    rw [tent, max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hr)), mul_zero]

abbrev TentEventuallyVanishes := p062_l33

theorem p062_l35 (i : ℕ) :
    reciprocal i / 2 ∈ Icc (0 : ℝ) 1 ∧ tent i (reciprocal i / 2) = counting i ∧
    IsGreatest (tent i '' Icc 0 1) (counting i) := by
  have hr := reciprocal_pos i
  have hi := posCount i
  have hm : reciprocal i / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith [reciprocal_le_one i]⟩
  have e : 2 * counting i ^ 2 * (reciprocal i / 2) = counting i := by
    unfold reciprocal
    field_simp
    <;> ring
  have ht : tent i (reciprocal i / 2) = counting i := by
    rw [tent, min_eq_left (by linarith), max_eq_right hm.1, e]
  refine ⟨hm, ht, ⟨⟨_, hm, ht⟩, ?_⟩⟩
  rintro _ ⟨x, _, rfl⟩
  unfold tent
  refine le_trans ?_ e.le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply max_le hm.1
  by_cases h : x ≤ reciprocal i / 2
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

abbrev MovingPeak := p062_l35

theorem example_5_4 :
    PointwiseOn tent (fun _ => 0) (Icc 0 1) ∧
    (∀ i, IsGreatest (tent i '' Icc 0 1) (counting i)) ∧
    Tendsto counting atTop atTop ∧ ¬ ∃ K, ∀ i, ∀ x ∈ Icc 0 1, |tent i x| ≤ K := by
  refine ⟨fun x hx => ?_, fun i => (p062_l35 i).2.2, counting_tendsto, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [counting_tendsto.eventually_ge_atTop (1 / x)] with i hi
    exact (p062_l33 i x (hx.1.eq_or_lt.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr ⟨h, hi⟩))).symm
  · rintro ⟨K, h⟩
    obtain ⟨i, hi⟩ := (counting_tendsto.eventually_gt_atTop K).exists
    have hb := h i _ (p062_l35 i).1
    rw [(p062_l35 i).2.1, abs_of_pos (posCount i)] at hb
    exact hi.not_ge hb

abbrev UnboundedMovingTents := example_5_4

def vibration (i : ℕ) (x : ℝ) := Real.sin (counting i * x) / counting i
def speed (i : ℕ) (x : ℝ) := Real.cos (counting i * x)

theorem p062_l45 :
    (∀ i, speed i π = (-1 : ℝ) ^ (i + 1)) ∧
    ¬ ∃ y, Tendsto (fun i => speed i π) atTop (𝓝 y) := by
  have e (i : ℕ) : speed i π = (-1 : ℝ) ^ (i + 1) := by
    simpa [speed, counting] using Real.cos_nat_mul_pi (i + 1)
  refine ⟨e, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq 1 zero_lt_one
  have h := hn (n + 1) (Nat.le_succ n) n le_rfl
  rw [Real.dist_eq, e, e, pow_succ _ (n + 1),
    show (-1 : ℝ) ^ (n + 1) * -1 - (-1) ^ (n + 1) = -2 * (-1) ^ (n + 1) by ring,
    abs_mul, abs_pow] at h
  norm_num at h

abbrev OscillatingDerivativeAtPi := p062_l45

lemma vibration_bound (i : ℕ) (x : ℝ) : |vibration i x| ≤ reciprocal i := by
  rw [vibration, abs_div, abs_of_pos (posCount i), reciprocal]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (posCount i).le

theorem example_5_5 :
    PointwiseOn vibration (fun _ => 0) univ ∧
    (∀ i x, HasDerivAt (vibration i) (speed i x) x) ∧
    ¬ ∃ g, PointwiseOn speed g univ := by
  refine ⟨fun x _ => ?_, fun i x => ?_, fun ⟨g, h⟩ =>
    p062_l45.2 ⟨g π, h π (mem_univ _)⟩⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun i => dist_nonneg)
      (fun i => by simpa [Real.dist_eq] using vibration_bound i x) reciprocal_tendsto
  · unfold vibration
    simpa [speed, (posCount i).ne'] using
      (((hasDerivAt_id' x).const_mul (counting i)).sin.div_const (counting i))

abbrev VanishingWavesDivergentSpeeds := example_5_5

def rounded (i : ℕ) (x : ℝ) := x ^ 2 / Real.sqrt (x ^ 2 + reciprocal i)

theorem p062_l56 (i : ℕ) (x : ℝ) : |abs x - rounded i x| ≤ Real.sqrt (reciprocal i) := by
  let s := Real.sqrt (x ^ 2 + reciprocal i)
  have hp := reciprocal_pos i
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs' : s ^ 2 = x ^ 2 + reciprocal i := Real.sq_sqrt (by positivity)
  have hx : |x| ≤ s := Real.abs_le_sqrt (by linarith)
  have ht := Real.sq_sqrt hp.le
  have ht' := Real.sqrt_nonneg (reciprocal i)
  have h : Real.sqrt (reciprocal i) ≤ s :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg x))
  change |abs x - x ^ 2 / s| ≤ _
  have h₁ : x ^ 2 / s ≤ |x| := (div_le_iff₀ hs).mpr (by
    nlinarith [sq_abs x, mul_le_mul_of_nonneg_left hx (abs_nonneg x)])
  have h₂ : |x| - Real.sqrt (reciprocal i) ≤ x ^ 2 / s := (le_div_iff₀ hs).mpr (by
    nlinarith [mul_le_mul_of_nonneg_right hx hs.le, mul_le_mul_of_nonneg_left h ht'])
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith

abbrev RoundingError := p062_l56

theorem example_5_6 :
    PointwiseOn rounded abs univ ∧ (∀ i, rounded i 0 = 0) ∧
    (∀ i, Differentiable ℝ (rounded i)) ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  refine ⟨fun x _ => ?_, fun i => by simp [rounded], fun i x => ?_,
    Chapter04.example_4_15.2.2⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have ht : Tendsto (fun i => Real.sqrt (reciprocal i)) atTop (𝓝 0) := by
      simpa using reciprocal_tendsto.sqrt
    exact squeeze_zero (fun i => dist_nonneg)
      (fun i => by rw [dist_comm, Real.dist_eq]; exact p062_l56 i x) ht
  · have h : 0 < x ^ 2 + reciprocal i := add_pos_of_nonneg_of_pos (sq_nonneg _) (reciprocal_pos _)
    have hd : DifferentiableAt ℝ (fun y : ℝ => y ^ 2) x := differentiableAt_id.pow 2
    exact hd.div ((hd.add_const _).sqrt h.ne') (Real.sqrt_pos.mpr h).ne'

abbrev SmoothApproximationsToCorner := example_5_6

theorem example_5_7 :
    PointwiseOn (fun i x => (1 + x / counting i) ^ (i + 1)) Real.exp univ := by
  intro x _
  simpa [Function.comp_def, counting] using
    (Real.tendsto_one_add_div_pow_exp x).comp (tendsto_add_atTop_nat 1)

abbrev BinomialExponentialLimit := example_5_7

end Hunter.AnIntroductionToRealAnalysis.Chapter05
