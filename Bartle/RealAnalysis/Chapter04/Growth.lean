import Bartle.RealAnalysis.Chapter04.Tails
import Mathlib.Analysis.Polynomial.Basic

/-! §§4.3.15–16. Signed asymptotic comparisons and the degree of a polynomial. -/
namespace Bartle.RealAnalysis.Chapter04
noncomputable section
open Filter Set Topology Polynomial
variable {A : Set ℝ} {a L x : ℝ} {f g : ℝ → ℝ} {F : Filter ℝ}

theorem p129_l29 (e : ∀ x > a, 0 < g x) (p : Tendsto (fun x => f x/g x) atTop (𝓝 L))
    (h : 0 < L) : ∃ K > a, ∀ x > K, 0 < L/2 ∧ L/2 < f x/g x ∧ f x/g x < 3*L/2 ∧
      L/2*g x < f x ∧ f x < 3*L/2*g x := by
  obtain ⟨K,hK,H⟩ := (definition_4_3_10 (subset_univ (Ioi a))).mp p _ (half_pos h)
  refine ⟨K,hK,fun x hx => ?_⟩
  obtain ⟨l,u⟩ := abs_lt.mp (H x hx)
  have hl : L/2 < f x/g x := by linarith
  have hu : f x/g x < 3*L/2 := by linarith
  exact ⟨half_pos h,hl,hu,(lt_div_iff₀ (e x (hK.trans hx))).mp hl,
    (div_lt_iff₀ (e x (hK.trans hx))).mp hu⟩

theorem ratioPositive (e : ∀ᶠ x in F, 0 < g x) (p : Tendsto (fun x => f x/g x) F (𝓝 L))
    (h : 0 < L) : Tendsto f F atTop ↔ Tendsto g F atTop := by
  constructor
  · intro t
    apply ((p.inv₀ h.ne').pos_mul_atTop (inv_pos.mpr h) t).congr'
    filter_upwards [t.eventually (eventually_gt_atTop 0),e] with x hf hg
    field_simp
  · intro t
    exact (p.pos_mul_atTop h t).congr' (e.mono fun _ hx => div_mul_cancel₀ _ hx.ne')

theorem ratioNegative (e : ∀ᶠ x in F, 0 < g x) (p : Tendsto (fun x => f x/g x) F (𝓝 L))
    (h : L < 0) : Tendsto f F atBot ↔ Tendsto g F atTop := by
  constructor
  · intro t
    apply ((p.inv₀ h.ne).neg_mul_atBot (inv_lt_zero.mpr h) t).congr'
    filter_upwards [t.eventually (eventually_lt_atBot 0),e] with x hf hg
    have hn : f x ≠ 0 := ne_of_lt hf
    field_simp
  · intro t
    exact (p.neg_mul_atTop h t).congr' (e.mono fun _ hx => div_mul_cancel₀ _ hx.ne')

theorem theorem_4_3_15_i (_s : Ioi a ⊆ A) (e : ∀ x > a, 0 < g x)
    (p : Tendsto (fun x => f x/g x) atTop (𝓝 L)) (h : 0 < L) :
    Tendsto f atTop atTop ↔ Tendsto g atTop atTop :=
  ratioPositive ((eventually_gt_atTop a).mono e) p h

theorem theorem_4_3_15_ii (_s : Ioi a ⊆ A) (e : ∀ x > a, 0 < g x)
    (p : Tendsto (fun x => f x/g x) atTop (𝓝 L)) (h : L < 0) :
    Tendsto f atTop atBot ↔ Tendsto g atTop atTop :=
  ratioNegative ((eventually_gt_atTop a).mono e) p h

theorem p129_l41 (_s : Iio a ⊆ A) (e : ∀ x < a, 0 < g x)
    (p : Tendsto (fun x => f x/g x) atBot (𝓝 L)) (_h : L ≠ 0) :
    (0 < L → (Tendsto f atBot atTop ↔ Tendsto g atBot atTop)) ∧
    (L < 0 → (Tendsto f atBot atBot ↔ Tendsto g atBot atTop)) :=
  ⟨ratioPositive ((eventually_lt_atBot a).mono e) p,ratioNegative ((eventually_lt_atBot a).mono e) p⟩

theorem p129_l47 {n : ℕ} (hn : 1 ≤ n) (h : max 1 a < x) : a < x ∧ x ≤ x^n := by
  obtain ⟨l,u⟩ := max_lt_iff.mp h
  exact ⟨u,by simpa using pow_le_pow_right₀ l.le hn⟩

theorem example_4_3_16_a {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ => x^n) atTop atTop :=
  aboveAll.mpr fun b => (eventually_gt_atTop (max 1 b)).mono fun _ h =>
    (p129_l47 hn h).1.trans_le (p129_l47 hn h).2

theorem p129_l56 (k : ℕ) (h : x < min a (-1)) :
    1 ≤ (x^2)^k ∧ x^(2*k+1) = (x^2)^k*x ∧ x^(2*k+1) ≤ x ∧ x < a := by
  obtain ⟨l,u⟩ := lt_min_iff.mp h
  have e : 1 ≤ (x^2)^k := one_le_pow₀ (by nlinarith)
  rw [pow_succ x (2*k),pow_mul]
  exact ⟨e,rfl,by nlinarith,l⟩

theorem example_4_3_16_b {n : ℕ} (hn : 1 ≤ n) :
    (Even n → Tendsto (fun x : ℝ => x^n) atBot atTop) ∧
    (Odd n → Tendsto (fun x : ℝ => x^n) atBot atBot) := by
  constructor
  · intro e
    simpa only [Function.comp_def,e.neg_pow] using
      (example_4_3_16_a hn).comp
        (show Tendsto (fun x : ℝ => -x) atBot atTop from tendsto_neg_atBot_atTop)
  · rintro ⟨k,rfl⟩
    apply belowAll.mpr
    intro b
    filter_upwards [eventually_lt_atBot (min b (-1))] with x h
    obtain ⟨_,_,l,u⟩ := p129_l56 k h
    exact l.trans_lt u

theorem p129_l70 (p : Polynomial ℝ) (hx : x ≠ 0) :
    p.eval x / x^p.natDegree =
      ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * (1/x)^(p.natDegree-i) := by
  rw [eval_eq_sum_range,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [one_div,inv_pow_sub₀ hx (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),div_eq_mul_inv]
  ring

theorem p129_l73 (p : Polynomial ℝ) (hn : 0 < p.natDegree) :
    Tendsto (fun x => p.eval x / x^p.natDegree) atTop (𝓝 p.leadingCoeff) := by
  have hp : p ≠ 0 := by rintro rfl; simp at hn
  have e : p.degree = ((X : Polynomial ℝ)^p.natDegree).degree := by
    rw [degree_X_pow,degree_eq_natDegree hp]
  simpa using p.div_tendsto_atTop_leadingCoeff_div_of_degree_eq (X^p.natDegree) e

theorem example_4_3_16_c (p : Polynomial ℝ) (hn : 0 < p.natDegree) :
    (0 < p.leadingCoeff → Tendsto p.eval atTop atTop) ∧
    (p.leadingCoeff < 0 → Tendsto p.eval atTop atBot) := by
  have eg (x : ℝ) (hx : 0 < x) : 0 < x^p.natDegree := pow_pos hx _
  have t := example_4_3_16_a hn
  exact ⟨fun h => (theorem_4_3_15_i (subset_univ (Ioi 0)) eg (p129_l73 p hn) h).mpr t,
    fun h => (theorem_4_3_15_ii (subset_univ (Ioi 0)) eg (p129_l73 p hn) h).mpr t⟩

theorem example_4_3_16_d (p : Polynomial ℝ) (hn : 0 < p.natDegree)
    (h : 0 < p.leadingCoeff) :
    (Even p.natDegree → Tendsto p.eval atBot atTop) ∧
    (Odd p.natDegree → Tendsto p.eval atBot atBot) :=
  ⟨fun he => p.isEquivalent_atBot_lead.symm.tendsto_atTop
    (tendsto_const_nhds.pos_mul_atTop h ((example_4_3_16_b hn).1 he)),
    fun ho => p.isEquivalent_atBot_lead.symm.tendsto_atBot
    (tendsto_const_nhds.pos_mul_atBot h ((example_4_3_16_b hn).2 ho))⟩

abbrev RatioWindow := @p129_l29
abbrev PositiveRatioComparison := @theorem_4_3_15_i
abbrev NegativeRatioComparison := @theorem_4_3_15_ii
abbrev LeftTailRatioComparison := @p129_l41
abbrev PowerThreshold := @p129_l47
abbrev PowerAtPositiveInfinity := @example_4_3_16_a
abbrev OddPowerThreshold := @p129_l56
abbrev PowerAtNegativeInfinity := @example_4_3_16_b
abbrev NormalizeByLeadingPower := @p129_l70
abbrev LeadingCoefficientLimit := @p129_l73
abbrev PositiveTailPolynomial := @example_4_3_16_c
abbrev NegativeTailPolynomial := @example_4_3_16_d

end
end Bartle.RealAnalysis.Chapter04
