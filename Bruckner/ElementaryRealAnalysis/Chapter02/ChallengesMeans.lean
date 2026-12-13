import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.MonotoneConvergence

/-! §2.14, problems 1–6 (PDF 117–118). Index zero denotes the first term. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Finset
open scoped Topology

theorem exercise_2_14_1 (α β : ℝ) (ha : 0 < α) (hb : 0 < β) :
    Tendsto (fun n : ℕ => (α ^ (n + 1) + β ^ (n + 1)) ^ ((↑(n + 1) : ℝ)⁻¹))
      atTop (𝓝 (max α β)) := by
  have hm : 0 ≤ max α β := ha.le.trans (le_max_left _ _)
  have h : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((↑(n + 1) : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (2 : ℝ))).rpow
        (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)) (Or.inl (by norm_num))
  have hu := h.mul_const (max α β)
  rw [one_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · intro n
    have hl : max α β ^ (n + 1) ≤ α ^ (n + 1) + β ^ (n + 1) := by
      rcases le_total α β with hab | hab
      · rw [max_eq_right hab]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left hab]
        exact le_add_of_nonneg_right (by positivity)
    calc
      max α β = (max α β ^ (n + 1)) ^ ((↑(n + 1) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast hm (Nat.succ_ne_zero n)).symm
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hm _) hl (by positivity)
  · intro n
    have hs : α ^ (n + 1) + β ^ (n + 1) ≤ 2 * max α β ^ (n + 1) := by
      rw [two_mul]
      exact add_le_add (pow_le_pow_left₀ ha.le (le_max_left _ _) _)
        (pow_le_pow_left₀ hb.le (le_max_right _ _) _)
    calc
      _ ≤ (2 * max α β ^ (n + 1)) ^ ((↑(n + 1) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hs (by positivity)
      _ = _ := by rw [Real.mul_rpow (by norm_num) (pow_nonneg hm _),
        Real.pow_rpow_inv_natCast hm (Nat.succ_ne_zero n)]

abbrev RootOfSumOfPowers := exercise_2_14_1

theorem exercise_2_14_2 (a : ℕ → ℝ) (L : ℝ) (h : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range (n + 1), a i) / (↑(n + 1) : ℝ)) atTop (𝓝 L) := by
  simpa only [Function.comp_def, div_eq_inv_mul] using h.cesaro.comp (tendsto_add_atTop_nat 1)

abbrev ArithmeticMeansPreserveLimits := exercise_2_14_2

theorem exercise_2_14_2_example :
    ∃ a : ℕ → ℝ, (∀ i, -1 ≤ a i) ∧ (¬ ∃ L, Tendsto a atTop (𝓝 L)) ∧
      Tendsto (fun n : ℕ => (∑ i ∈ range (n + 1), a i) / (↑(n + 1) : ℝ)) atTop (𝓝 0) := by
  refine ⟨fun i => (-1 : ℝ) ^ i, ?_, ?_, ?_⟩
  · intro i
    exact (abs_le.mp (show |(-1 : ℝ) ^ i| ≤ 1 by simp [abs_pow])).1
  · rintro ⟨L, h⟩
    have h' : Tendsto (fun i : ℕ => -((-1 : ℝ) ^ i)) atTop (𝓝 L) := by
      simpa only [Function.comp_def, pow_succ, mul_neg_one] using h.comp (tendsto_add_atTop_nat 1)
    have hL := tendsto_nhds_unique h' h.neg
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 |L|) := by
      simpa [abs_pow] using h.abs
    have h2 := tendsto_const_nhds_iff.mp h1
    rw [show L = 0 by linarith, abs_zero] at h2
    norm_num at h2
  · have hs (n : ℕ) : 2 * (∑ i ∈ range n, (-1 : ℝ) ^ i) = 1 - (-1 : ℝ) ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, pow_succ]; linarith
    have hb (n : ℕ) : (∑ i ∈ range n, (-1 : ℝ) ^ i) ∈ Set.Icc (0 : ℝ) 1 := by
      have hp : |(-1 : ℝ) ^ n| ≤ 1 := by simp [abs_pow]
      constructor <;> linarith [(abs_le.mp hp).1, (abs_le.mp hp).2, hs n]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)) ?_ ?_
    · exact fun n => div_nonneg (hb (n + 1)).1 (by positivity)
    · exact fun n => div_le_div_of_nonneg_right (hb (n + 1)).2 (by positivity)

abbrev AlternationHasArithmeticMean := exercise_2_14_2_example

theorem exercise_2_14_3 (a : ℕ → ℝ) (h₀ : a 0 = 1)
    (h : ∀ n, a (n + 1) = Real.sqrt (∑ i ∈ range (n + 1), a i)) :
    Tendsto (fun n : ℕ => a n / (↑(n + 1) : ℝ)) atTop (𝓝 (1 / 2)) := by
  have ha (n : ℕ) : 1 ≤ a n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => exact h₀.ge
      | succ n =>
        rw [h]
        apply Real.one_le_sqrt.mpr
        calc
          (1 : ℝ) ≤ ∑ _i ∈ range (n + 1), (1 : ℝ) := by simp
          _ ≤ _ := sum_le_sum fun i hi => ih i (mem_range.mp hi)
  have hsum (n : ℕ) : (↑(n + 1) : ℝ) ≤ ∑ i ∈ range (n + 1), a i := by
    simpa using sum_le_sum (s := range (n + 1)) (f := fun _ => (1 : ℝ)) (g := a)
      (fun i _ => ha i)
  have hsq (n : ℕ) : a (n + 1) ^ 2 = ∑ i ∈ range (n + 1), a i := by
    rw [h, Real.sq_sqrt ((Nat.cast_nonneg _).trans (hsum n))]
  have htop : Tendsto (fun n => a (n + 1)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    change Real.sqrt (↑(n + 1) : ℝ) ≤ a (n + 1)
    rw [h]
    exact Real.sqrt_le_sqrt (hsum n)
  let d : ℕ → ℝ := fun n => a n - if n = 0 then 0 else a (n - 1)
  have ht : Tendsto (fun n => (a (n + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  have hd : Tendsto d atTop (𝓝 (1 / 2)) := by
    apply (tendsto_add_atTop_iff_nat 2).mp
    have hl' := (ht.const_sub 1).div_const 2
    rw [sub_zero] at hl'
    have hb (n : ℕ) : (1 - (a (n + 1))⁻¹) / 2 ≤ d (n + 2) ∧ d (n + 2) ≤ 1 / 2 := by
      have hx := ha (n + 1)
      have hy := ha (n + 2)
      have he : a (n + 2) ^ 2 = a (n + 1) ^ 2 + a (n + 1) := by
        rw [hsq (n + 1), sum_range_succ, hsq n]
      have hd' : d (n + 2) = a (n + 2) - a (n + 1) := by
        unfold d
        rw [if_neg (by omega : n + 2 ≠ 0), show n + 2 - 1 = n + 1 by omega]
      have he' : 2 * a (n + 1) * d (n + 2) + d (n + 2) ^ 2 = a (n + 1) := by
        rw [hd']
        nlinarith
      have hu : d (n + 2) ≤ 1 / 2 := by
        apply le_of_mul_le_mul_left _ (show 0 < a (n + 1) by linarith)
        nlinarith [sq_nonneg (d (n + 2))]
      have hz : 0 ≤ d (n + 2) := by
        rw [hd']
        nlinarith
      refine ⟨?_, hu⟩
      have hp : 0 < a (n + 1) := by linarith
      field_simp
      nlinarith [mul_nonneg hz (show 0 ≤ 1 / 2 - d (n + 2) by linarith)]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl' tendsto_const_nhds
      (fun n => (hb n).1) (fun n => (hb n).2)
  have htel (n : ℕ) : (∑ i ∈ range (n + 1), d i) = a n := by
    induction n with
    | zero => simp [d]
    | succ n ih =>
      rw [sum_range_succ, ih]
      unfold d
      rw [if_neg (by omega : n + 1 ≠ 0), Nat.add_sub_cancel]
      ring
  simpa only [htel] using exercise_2_14_2 d _ hd

abbrev RootOfPartialSumsAsymptotic := exercise_2_14_3

theorem exercise_2_14_4 (θ : ℝ) :
    (∃ x : ℕ → ℝ, x 0 = θ ∧ (∀ n, 1 + x n / 2 ≠ 0 ∧
      x (n + 1) = x n / (1 + x n / 2)) ∧ Tendsto x atTop (𝓝 0)) ↔
      ∀ n : ℕ, 2 + (↑(n + 1) : ℝ) * θ ≠ 0 := by
  constructor
  · rintro ⟨x, h₀, h, -⟩
    have he (n : ℕ) : (2 + (n : ℝ) * θ) * x n = 2 * θ := by
      induction n with
      | zero => simp [h₀]
      | succ n ih =>
        rw [(h n).2, ← mul_div_assoc, div_eq_iff (h n).1, Nat.cast_succ]
        linarith
    intro n hzero
    have hn := he (n + 1)
    rw [hzero, zero_mul] at hn
    rw [show θ = 0 by linarith] at hzero
    norm_num at hzero
  · intro h
    have hn (n : ℕ) : 2 + (n : ℝ) * θ ≠ 0 := by
      cases n with
      | zero => norm_num
      | succ n => exact h n
    refine ⟨fun n => 2 * θ / (2 + (n : ℝ) * θ), by norm_num, ?_, ?_⟩
    · intro n
      have hd : 1 + 2 * θ / (2 + (n : ℝ) * θ) / 2 =
          (2 + (↑(n + 1) : ℝ) * θ) / (2 + (n : ℝ) * θ) := by
        rw [Nat.cast_add, Nat.cast_one]
        apply (eq_div_iff (hn n)).2
        rw [add_mul, one_mul, div_right_comm, div_mul_cancel₀ _ (hn n)]
        ring
      rw [hd]
      exact ⟨div_ne_zero (h n) (hn n), (div_div_div_cancel_right₀ (hn n) _ _).symm⟩
    · by_cases ht : θ = 0
      · simp [ht]
      have ht' := (tendsto_mul_add_inv_atTop_nhds_zero θ 2 ht).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero, zero_mul, mul_comm, add_comm]
        using ht'.const_mul (2 * θ)

abbrev FractionalRecursionAdmissibleStarts := exercise_2_14_4

theorem exercise_2_14_5 (a : ℕ → ℝ) (ha : ∀ n, a n ∈ Set.Ioo (0 : ℝ) 1)
    (h : ∀ n, a (n + 1) < (a n + a (n + 2)) / 2) :
    ∃ L, Tendsto a atTop (𝓝 L) := by
  by_cases hu : ∃ k, a k ≤ a (k + 1)
  · obtain ⟨k, hk⟩ := hu
    have hm : Monotone (fun n => a (n + k)) := by
      apply monotone_nat_of_le_succ
      intro n
      induction n with
      | zero => simpa [Nat.add_comm] using hk
      | succ n ih =>
        have hshift (i : ℕ) : i + 1 + k = i + k + 1 := by omega
        change a (n + k) ≤ a (n + 1 + k) at ih
        change a (n + 1 + k) ≤ a (n + 1 + 1 + k)
        rw [hshift] at ih
        rw [hshift n, hshift (n + 1), hshift n]
        linarith [h (n + k)]
    exact ⟨_, (tendsto_add_atTop_iff_nat (f := a) k).mp
      (tendsto_atTop_ciSup hm ⟨1, by rintro _ ⟨i, rfl⟩; exact (ha _).2.le⟩)⟩
  · have hm := antitone_nat_of_succ_le (f := a) fun n => le_of_not_ge (fun hn => hu ⟨n, hn⟩)
    exact ⟨_, tendsto_atTop_ciInf hm ⟨0, by rintro _ ⟨i, rfl⟩; exact (ha _).1.le⟩⟩

abbrev BoundedStrictMidpointSequenceConverges := exercise_2_14_5

theorem exercise_2_14_6_counterexample :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 1) ∧
      ∀ n : ℕ, (∏ i ∈ range (n + 1), a i) ^ ((↑(n + 1) : ℝ)⁻¹) = 0 := by
  refine ⟨fun i => if i = 0 then 0 else 1, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn => (if_neg hn.ne').symm)
  · intro n
    rw [prod_eq_zero (f := fun i : ℕ => if i = 0 then (0 : ℝ) else 1)
      (mem_range.mpr (Nat.zero_lt_succ n)) (if_pos rfl),
      Real.zero_rpow (by positivity)]

abbrev ZeroFactorDestroysGeometricMeanLimit := exercise_2_14_6_counterexample

theorem exercise_2_14_6_positive (a : ℕ → ℝ) (L : ℝ) (ha : ∀ n, 0 < a n)
    (h : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∏ i ∈ range (n + 1), a i) ^ ((↑(n + 1) : ℝ)⁻¹))
      atTop (𝓝 L) := by
  have hp (n : ℕ) := prod_pos (s := range (n + 1)) (fun i _ => ha i)
  rcases (ge_of_tendsto h (Eventually.of_forall fun n => (ha n).le)).eq_or_lt with hL | hL
  · subst L
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (exercise_2_14_2 _ _ h) (fun n => Real.rpow_nonneg (hp n).le _) ?_
    intro n
    simpa using Real.geom_mean_le_arith_mean (range (n + 1)) (fun _ => 1) a
      (fun _ _ => zero_le_one) (by simp; positivity) (fun i _ => (ha i).le)
  · have ht := (exercise_2_14_2 _ _ (h.log hL.ne')).rexp
    rw [Real.exp_log hL] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [Real.rpow_def_of_pos (hp n), Real.log_prod (fun i _ => (ha i).ne'), div_eq_mul_inv]

abbrev PositiveGeometricMeansPreserveLimits := exercise_2_14_6_positive

theorem exercise_2_14_6_example :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ (¬ ∃ L, Tendsto a atTop (𝓝 L)) ∧
      Tendsto (fun n : ℕ => (∏ i ∈ range (n + 1), a i) ^ ((↑(n + 1) : ℝ)⁻¹))
        atTop (𝓝 1) := by
  obtain ⟨b, hb, hd, ht⟩ := exercise_2_14_2_example
  refine ⟨fun i => Real.exp (b i), fun _ => Real.exp_pos _, ?_, ?_⟩
  · rintro ⟨L, h⟩
    have hL : Real.exp (-1) ≤ L :=
      ge_of_tendsto h (Eventually.of_forall fun n => Real.exp_le_exp.mpr (hb n))
    have hp := (Real.exp_pos (-1)).trans_le hL
    exact hd ⟨Real.log L, by simpa only [Real.log_exp] using h.log hp.ne'⟩
  · have hs := ht.rexp
    rw [Real.exp_zero] at hs
    refine hs.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [← Real.exp_sum, div_eq_mul_inv, Real.exp_mul]

abbrev PositiveDivergentTermsWithGeometricMean := exercise_2_14_6_example

end Bruckner.ElementaryRealAnalysis.Chapter02
