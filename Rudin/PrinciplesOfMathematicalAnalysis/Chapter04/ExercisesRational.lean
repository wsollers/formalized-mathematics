import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.ExercisesReal

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

open scoped Classical

noncomputable def exercise_4_18 (x : ℝ) : ℝ :=
  if h : x ∈ range ((↑) : ℚ → ℝ) then 1 / (h.choose.den : ℝ) else 0
noncomputable abbrev ReciprocalDenominatorFunction := @exercise_4_18

theorem exercise_4_18_rat (q : ℚ) : exercise_4_18 q = 1 / (q.den : ℝ) := by
  have h : (q : ℝ) ∈ range ((↑) : ℚ → ℝ) := ⟨q,rfl⟩
  rw [exercise_4_18, dif_pos h, show h.choose = q from Rat.cast_injective h.choose_spec]
abbrev ValueAtReducedRational := @exercise_4_18_rat

theorem helper_avoid_denominator (x : ℝ) (n : ℕ) :
    ∀ᶠ y in 𝓝[≠] x, ∀ q : ℚ, (q : ℝ) = y → q.den ≠ n := by
  let S := {m : ℤ | (m : ℝ) ≠ x * n}
  have hc : IsClosed (((↑) : ℤ → ℝ) '' S) :=
    Int.isClosedEmbedding_coe_real.isClosedMap S (isClosed_discrete _)
  have hn : x*n ∉ ((↑) : ℤ → ℝ) '' S := by
    rintro ⟨m, hm, e⟩
    exact hm e
  have he := ((continuous_id.mul (continuous_const (y := (n : ℝ)))).tendsto x).eventually
    (hc.isOpen_compl.eventually_mem hn)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
  rintro q rfl rfl
  have hp : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have e : (q : ℝ) * q.den = q.num := by rw [Rat.cast_def, div_mul_cancel₀ _ hp]
  apply hy
  refine ⟨q.num, ?_, e.symm⟩
  exact fun h => (show (q : ℝ) ≠ x from hy') (mul_right_cancel₀ hp (e.trans h))
abbrev FixedDenominatorLatticeLocallyAvoided := @helper_avoid_denominator

theorem exercise_4_18_limit (x : ℝ) : Tendsto exercise_4_18 (𝓝[≠] x) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / ε)
  have H : ∀ᶠ y in 𝓝[≠] x, ∀ n ∈ Finset.range N, ∀ q : ℚ, (q : ℝ) = y → q.den ≠ n :=
    (eventually_all_finset _).mpr fun n _ => helper_avoid_denominator x n
  filter_upwards [H] with y hy
  rw [Real.dist_eq, sub_zero]
  by_cases h : y ∈ range ((↑) : ℚ → ℝ)
  · obtain ⟨q,rfl⟩ := h
    have hk : N ≤ q.den := le_of_not_gt fun hq => hy _ (Finset.mem_range.mpr hq) q rfl rfl
    have hp : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
    rw [exercise_4_18_rat, abs_of_pos (by positivity), div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ he).mp (hN.trans_le (by exact_mod_cast hk))
  simpa only [exercise_4_18, dif_neg h, abs_zero] using he
abbrev DenominatorFunctionHasZeroPuncturedLimit := @exercise_4_18_limit

theorem exercise_4_18_classification (x : ℝ) :
    (Irrational x → exercise_4_18 x = 0 ∧ ContinuousAt exercise_4_18 x) ∧
    (¬Irrational x → definition_4_26 exercise_4_18 x) := by
  have H := exercise_4_18_limit x
  rw [← nhdsLT_sup_nhdsGT, tendsto_sup] at H
  constructor
  · intro h
    have e : exercise_4_18 x = 0 := dif_neg h
    refine ⟨e, continuousAt_iff_continuous_left'_right'.mpr ?_⟩
    unfold ContinuousWithinAt
    rw [e]
    exact H
  intro h
  obtain ⟨q,rfl⟩ := not_not.mp (show ¬¬ x ∈ range ((↑) : ℚ → ℝ) from h)
  refine ⟨fun hc => ?_, ⟨_, H.1⟩, ⟨_, H.2⟩⟩
  have he := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) H.1
  rw [exercise_4_18_rat] at he
  have hp : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  exact (ne_of_gt (by positivity : 0 < 1 / (q.den : ℝ))) he
abbrev IrrationalContinuityAndRationalRemovableJumps := @exercise_4_18_classification

theorem exercise_4_19 {f : ℝ → ℝ}
    (hi : ∀ a b c, f a < c → c < f b → ∃ t ∈ uIcc a b, f t = c)
    (hc : ∀ r : ℚ, IsClosed {t | f t = r}) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have avoid (r : ℚ) (hr : f x ≠ r) :
      ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc x y, f t ≠ r := by
    obtain ⟨δ, hd, h⟩ := Metric.isOpen_iff.mp (hc r).isOpen_compl x hr
    filter_upwards [Metric.ball_mem_nhds x hd] with y hy
    intro t ht
    apply h
    have H := Metric.mem_ball.mp hy
    rw [Real.dist_eq, abs_lt] at H
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    rcases mem_uIcc.mp ht with h' | h' <;> constructor <;> linarith [h'.1,h'.2]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,har,hr⟩ := exists_rat_btwn ha
    filter_upwards [avoid r hr.ne'] with y hy
    by_contra! h
    obtain ⟨t,ht,he⟩ := hi y x r (h.trans_lt har) hr
    exact hy t (uIcc_comm x y ▸ ht) he
  intro b hb
  obtain ⟨r,hr,hrb⟩ := exists_rat_btwn hb
  filter_upwards [avoid r hr.ne] with y hy
  by_contra! h
  obtain ⟨t,ht,he⟩ := hi x y r hr (hrb.trans_le h)
  exact hy t ht he
abbrev IntermediateValuesAndClosedRationalFibers := @exercise_4_19

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
