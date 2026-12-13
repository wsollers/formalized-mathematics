import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §2.9 · Monotone sequences (PDF 88–94). Index zero denotes the first term. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology Set

noncomputable section

abbrev definition_2_24 (s : ℕ → ℝ) := StrictMono s
abbrev IncreasingRealSequence := definition_2_24

abbrev definition_2_25 (s : ℕ → ℝ) := StrictAnti s
abbrev DecreasingRealSequence := definition_2_25

abbrev definition_2_26 (s : ℕ → ℝ) := Monotone s
abbrev NondecreasingRealSequence := definition_2_26

abbrev definition_2_27 (s : ℕ → ℝ) := Antitone s
abbrev NonincreasingRealSequence := definition_2_27

theorem p088_l43 (s : ℕ → ℝ) :
    (definition_2_24 s ↔ ∀ n, s n < s (n + 1)) ∧
    (definition_2_25 s ↔ ∀ n, s (n + 1) < s n) ∧
    (definition_2_26 s ↔ ∀ n, s n ≤ s (n + 1)) ∧
    (definition_2_27 s ↔ ∀ n, s (n + 1) ≤ s n) := by
  exact ⟨⟨fun h n => h (Nat.lt_succ_self n), strictMono_nat_of_lt_succ⟩,
    ⟨fun h n => h (Nat.lt_succ_self n), strictAnti_nat_of_succ_lt⟩,
    ⟨fun h n => h (Nat.le_succ n), monotone_nat_of_le_succ⟩,
    ⟨fun h n => h (Nat.le_succ n), antitone_nat_of_succ_le⟩⟩

abbrev SuccessiveTermTests := p088_l43

theorem p089_l12 :
    (∀ s : ℕ → ℝ, StrictMono s → Monotone s) ∧
    ∃ s : ℕ → ℝ, Monotone s ∧ ¬ StrictMono s := by
  refine ⟨fun _ h => h.monotone, fun _ => 0, fun _ _ _ => le_rfl, ?_⟩
  exact fun h => lt_irrefl (0 : ℝ) (h (Nat.lt_succ_self 0))

abbrev StrictIncreaseIsStronger := p089_l12

abbrev p089_l13 (s : ℕ → ℝ) := Monotone s ∨ Antitone s
abbrev MonotonicRealSequence := p089_l13

theorem p089_l13_iff (s : ℕ → ℝ) :
    p089_l13 s ↔ StrictMono s ∨ StrictAnti s ∨ Monotone s ∨ Antitone s := by
  refine ⟨fun h => .inr (.inr h), ?_⟩
  rintro (h | h | h)
  · exact .inl h.monotone
  · exact .inr h.antitone
  · exact h

abbrev MonotonicFourCases := p089_l13_iff

theorem p090_l11 (s : ℕ → ℝ) (h : ¬ Bornology.IsBounded (range s)) :
    ¬ ∃ L : ℝ, Tendsto s atTop (𝓝 L) := by
  rintro ⟨_, hL⟩
  exact h (hL.bddBelow_range.isBounded hL.bddAbove_range)

abbrev UnboundedSequenceHasNoFiniteLimit := p090_l11

theorem theorem_2_28 (s : ℕ → ℝ) (hs : p089_l13 s) :
    (∃ L : ℝ, Tendsto s atTop (𝓝 L)) ↔ Bornology.IsBounded (range s) := by
  rw [isBounded_iff_bddBelow_bddAbove]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨h.bddBelow_range, h.bddAbove_range⟩
  · rintro ⟨hl, hu⟩
    rcases hs with h | h
    · exact ⟨_, tendsto_atTop_ciSup h hu⟩
    · exact ⟨_, tendsto_atTop_ciInf h hl⟩

abbrev MonotoneConvergenceCriterion := theorem_2_28

theorem theorem_2_28_1 (s : ℕ → ℝ) (hs : Monotone s) :
    (BddAbove (range s) ∧ BddBelow (range s) ∧ IsLUB (range s) (sSup (range s)) ∧
      Tendsto s atTop (𝓝 (sSup (range s)))) ∨
    (¬ BddAbove (range s) ∧ Tendsto s atTop atTop) := by
  by_cases h : BddAbove (range s)
  · have hL := isLUB_csSup (range_nonempty s) h
    exact .inl ⟨h, ⟨s 0, forall_mem_range.mpr fun n => hs (Nat.zero_le n)⟩,
      hL, tendsto_atTop_isLUB hs hL⟩
  · exact .inr ⟨h, tendsto_atTop_atTop_of_monotone' hs h⟩

abbrev NondecreasingLimitDichotomy := theorem_2_28_1

theorem theorem_2_28_2 (s : ℕ → ℝ) (hs : Antitone s) :
    (BddAbove (range s) ∧ BddBelow (range s) ∧ IsGLB (range s) (sInf (range s)) ∧
      Tendsto s atTop (𝓝 (sInf (range s)))) ∨
    (¬ BddBelow (range s) ∧ Tendsto s atTop atBot) := by
  by_cases h : BddBelow (range s)
  · have hL := isGLB_csInf (range_nonempty s) h
    exact .inl ⟨⟨s 0, forall_mem_range.mpr fun n => hs (Nat.zero_le n)⟩, h,
      hL, tendsto_atTop_isGLB hs hL⟩
  · exact .inr ⟨h, tendsto_atTop_atTop_of_monotone' hs.dual_right h⟩

abbrev NonincreasingLimitDichotomy := theorem_2_28_2

theorem p089_l15 (s : ℕ → ℝ) (hs : StrictMono s) :
    (∃ L : ℝ, Tendsto s atTop (𝓝 L)) ∨ Tendsto s atTop atTop := by
  exact (tendsto_atTop_of_monotone hs.monotone).symm

abbrev IncreasingSequenceAlternatives := p089_l15

theorem p090_l18 (s : ℕ → ℝ) (hs : Monotone s) (hu : BddAbove (range s))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ n ≥ m, sSup (range s) - ε < s m ∧ s m ≤ s n ∧
      s n ≤ sSup (range s) ∧ |s n - sSup (range s)| < ε := by
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_lt_of_lt_csSup (range_nonempty s)
    (sub_lt_self (sSup (range s)) hε)
  refine ⟨m, fun n hn => ?_⟩
  have h₁ := hs hn
  have h₂ := le_csSup hu (mem_range_self n)
  exact ⟨hm, h₁, h₂, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

abbrev SupremumTailEstimate := p090_l18

theorem p090_l27 (s : ℕ → ℝ) (hs : Monotone s) (M : ℝ) (hM : ∀ n, s n ≤ M) :
    ∃ L : ℝ, Tendsto s atTop (𝓝 L) := by
  exact ⟨_, tendsto_atTop_ciSup hs ⟨M, forall_mem_range.mpr hM⟩⟩

abbrev SingleUpperBoundSuffices := p090_l27

theorem example_2_29 :
    let s := fun n : ℕ => 1 / Real.sqrt ((n : ℝ) + 1)
    StrictAnti s ∧ (∀ n, 0 < s n) ∧ Tendsto s atTop (𝓝 0) := by
  refine ⟨?_, fun n => by positivity, ?_⟩
  · intro m n h
    have h' : (m : ℝ) < n := Nat.cast_lt.mpr h
    exact one_div_lt_one_div_of_lt (by positivity)
      (Real.sqrt_lt_sqrt (by positivity) (by linarith))
  · have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [one_div, Pi.inv_def, Function.comp_def] using (Real.tendsto_sqrt_atTop.comp h).inv_tendsto_atTop

abbrev ReciprocalSquareRootsDecreaseToZero := example_2_29

theorem example_2_30 :
    let s := fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (1 / (i + 1) : ℝ)
    StrictMono s ∧ ¬ BddAbove (range s) ∧ Tendsto s atTop atTop := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 1)
  refine ⟨strictMono_nat_of_lt_succ ?_, not_bddAbove_of_tendsto_atTop h, h⟩
  intro n
  simp only [Finset.sum_range_succ _ (n + 1), lt_add_iff_pos_right]
  positivity

abbrev HarmonicPartialSumsIncreaseWithoutBound := example_2_30

def nestedRadical (c : ℝ) : ℕ → ℝ
  | 0 => Real.sqrt c
  | n + 1 => Real.sqrt (c + nestedRadical c n)

private theorem radicalLimit (c : ℝ) (hc : 0 < c) (hc' : c ≤ 2) :
    StrictMono (nestedRadical c) ∧ (∀ n, 0 < nestedRadical c n ∧ nestedRadical c n < 10) ∧
    ∃ L : ℝ, Tendsto (nestedRadical c) atTop (𝓝 L) ∧ 0 ≤ L ∧ L ^ 2 = c + L := by
  have hb (n : ℕ) : 0 < nestedRadical c n ∧ nestedRadical c n < 10 := by
    induction n with
    | zero =>
      rw [nestedRadical]
      exact ⟨Real.sqrt_pos.mpr hc, (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩
    | succ n ih =>
      rw [nestedRadical]
      exact ⟨Real.sqrt_pos.mpr (add_pos hc ih.1),
        (Real.sqrt_lt' (by norm_num)).mpr (by linarith [ih.2])⟩
  have hm : StrictMono (nestedRadical c) := by
    apply strictMono_nat_of_lt_succ
    intro n
    induction n with
    | zero =>
      change Real.sqrt c < Real.sqrt (c + Real.sqrt c)
      exact Real.sqrt_lt_sqrt hc.le (lt_add_of_pos_right _ (Real.sqrt_pos.mpr hc))
    | succ n ih =>
      change Real.sqrt (c + nestedRadical c n) < Real.sqrt (c + nestedRadical c (n + 1))
      exact Real.sqrt_lt_sqrt (add_pos hc (hb n).1).le (by linarith)
  obtain ⟨L, hL⟩ := p090_l27 _ hm.monotone 10 (fun n => (hb n).2.le)
  refine ⟨hm, hb, L, hL, ge_of_tendsto' hL (fun n => (hb n).1.le), ?_⟩
  have hshift := (tendsto_add_atTop_iff_nat 1).mpr hL
  apply tendsto_nhds_unique (hshift.pow 2)
  refine (hL.const_add c).congr (fun n => ?_)
  exact (Real.sq_sqrt (add_pos hc (hb n).1).le).symm

theorem p092_l27 (L : ℝ) (h : L ^ 2 = 2 + L) : L = -1 ∨ L = 2 := by
  have hf : (L + 1) * (L - 2) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with h₁ | h₂
  · exact .inl (by linarith)
  · exact .inr (sub_eq_zero.mp h₂)

abbrev NestedTwoFixedPointAlternatives := p092_l27

theorem example_2_31 :
    StrictMono (nestedRadical 2) ∧ (∀ n, 0 < nestedRadical 2 n ∧ nestedRadical 2 n < 10) ∧
    Tendsto (nestedRadical 2) atTop (𝓝 2) := by
  obtain ⟨hm, hb, L, hL, hn, he⟩ := radicalLimit 2 (by norm_num) le_rfl
  have h₂ := (p092_l27 L he).resolve_left (by linarith)
  exact ⟨hm, hb, h₂ ▸ hL⟩

abbrev NestedTwosIncreaseToTwo := example_2_31

def exercise_2_9_1 (α β : ℝ) : ℕ → ℝ
  | 0 => α
  | n + 1 => (exercise_2_9_1 α β n ^ 2 + β) / (2 * exercise_2_9_1 α β n)

abbrev SquareRootIteration := exercise_2_9_1

section Newton

variable {α β : ℝ}

private theorem iteratePos (ha : 0 < α) (hb : 0 < β) (n : ℕ) :
    0 < exercise_2_9_1 α β n := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [exercise_2_9_1]
    exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hb) (mul_pos zero_lt_two ih)

-- In (a) the printed subtraction uses β, not its square root.
theorem exercise_2_9_1_a_counterexample :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      (exercise_2_9_1 α β 0 - Real.sqrt β) ^ 2 / (2 * exercise_2_9_1 α β 0) ≠
        exercise_2_9_1 α β 1 - β := by
  refine ⟨2, 4, by norm_num, by norm_num, ?_⟩
  have h : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    (by norm_num)
  norm_num [exercise_2_9_1, h]

abbrev PrintedNewtonIdentityFails := exercise_2_9_1_a_counterexample

theorem exercise_2_9_1_a_corrected (ha : 0 < α) (hb : 0 < β) (n : ℕ) :
    (exercise_2_9_1 α β n - Real.sqrt β) ^ 2 / (2 * exercise_2_9_1 α β n) =
      exercise_2_9_1 α β (n + 1) - Real.sqrt β := by
  have hp := (iteratePos ha hb n).ne'
  rw [exercise_2_9_1, sub_sq, Real.sq_sqrt hb.le]
  field_simp; ring

abbrev ExactNewtonSquareRootError := @exercise_2_9_1_a_corrected

theorem exercise_2_9_1_b (ha : 0 < α) (hb : 0 < β) :
    (α ≠ Real.sqrt β → ∀ n, Real.sqrt β < exercise_2_9_1 α β (n + 1)) ∧
    (α = Real.sqrt β → ∀ n, exercise_2_9_1 α β n = Real.sqrt β) := by
  constructor
  · intro h
    have step (n : ℕ) (hn : exercise_2_9_1 α β n ≠ Real.sqrt β) :
        Real.sqrt β < exercise_2_9_1 α β (n + 1) := by
      rw [← sub_pos, ← exercise_2_9_1_a_corrected ha hb]
      exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
        (mul_pos zero_lt_two (iteratePos ha hb n))
    intro n
    induction n with
    | zero => exact step 0 h
    | succ n ih => exact step _ ih.ne'
  · intro h n
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [← sub_eq_zero, ← exercise_2_9_1_a_corrected ha hb, ih]
      simp

abbrev NewtonOvershootOrFixedPoint := @exercise_2_9_1_b

theorem exercise_2_9_1_c (ha : 0 < α) (hb : 0 < β) (h : α ≠ Real.sqrt β) :
    StrictAnti (fun n => exercise_2_9_1 α β (n + 1)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have hn := (exercise_2_9_1_b ha hb).1 h n
  have hs := mul_pos (sub_pos.mpr hn)
    (add_pos (iteratePos ha hb (n + 1)) (Real.sqrt_pos.mpr hb))
  change (exercise_2_9_1 α β (n + 1) ^ 2 + β) / (2 * exercise_2_9_1 α β (n + 1)) <
    exercise_2_9_1 α β (n + 1)
  rw [div_lt_iff₀ (mul_pos zero_lt_two (iteratePos ha hb (n + 1)))]
  nlinarith [Real.sq_sqrt hb.le]

abbrev NewtonTailStrictlyDecreases := @exercise_2_9_1_c

theorem exercise_2_9_1_d (ha : 0 < α) (hb : 0 < β) :
    Tendsto (exercise_2_9_1 α β) atTop (𝓝 (Real.sqrt β)) := by
  by_cases h : α = Real.sqrt β
  · exact tendsto_const_nhds.congr (fun n => ((exercise_2_9_1_b ha hb).2 h n).symm)
  have ht := tendsto_atTop_ciInf (exercise_2_9_1_c ha hb h).antitone
    ⟨0, forall_mem_range.mpr fun n => (iteratePos ha hb (n + 1)).le⟩
  let L := ⨅ n, exercise_2_9_1 α β (n + 1)
  have hL : Tendsto (exercise_2_9_1 α β) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).mp ht
  have hn : 0 ≤ L := ge_of_tendsto' hL fun n => (iteratePos ha hb n).le
  have he : L * (2 * L) = L ^ 2 + β := by
    apply tendsto_nhds_unique (ht.mul (hL.const_mul 2))
    refine ((hL.pow 2).add_const β).congr (fun n => ?_)
    exact (div_mul_cancel₀ _ (mul_pos zero_lt_two (iteratePos ha hb n)).ne').symm
  have hl : Real.sqrt β = L := (Real.sqrt_eq_iff_eq_sq hb.le hn).mpr (by nlinarith)
  rw [hl]
  exact hL

abbrev NewtonConvergesToPositiveRoot := @exercise_2_9_1_d

theorem exercise_2_9_1_e (ha : 0 < α) (hb : 0 < β) (n : ℕ) :
    let x := exercise_2_9_1 α β n
    exercise_2_9_1 α β (n + 1) = x - (x ^ 2 - β) / (2 * x) := by
  have hp := (iteratePos ha hb n).ne'
  dsimp only
  rw [exercise_2_9_1]
  field_simp; ring

abbrev NewtonUpdateForArbitraryRadicand := @exercise_2_9_1_e

theorem exercise_2_9_1_e_specialization (s : ℕ → ℝ) (h₀ : s 0 = 1)
    (hs : ∀ n, s (n + 1) = s n - (s n ^ 2 - 2) / (2 * s n)) :
    s = exercise_2_9_1 1 2 := by
  funext n
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [hs, ih]
    exact (exercise_2_9_1_e (α := 1) (β := 2) zero_lt_one zero_lt_two n).symm

abbrev NewtonIntroductorySequenceRecovered := exercise_2_9_1_e_specialization

end Newton

theorem exercise_2_9_2 :
    nestedRadical 1 0 = 1 ∧ (∀ n, nestedRadical 1 (n + 1) = Real.sqrt (nestedRadical 1 n + 1)) ∧
    Tendsto (nestedRadical 1) atTop (𝓝 ((1 + Real.sqrt 5) / 2)) := by
  obtain ⟨hm, _, L, hL, _, he⟩ := radicalLimit 1 (by norm_num) (by norm_num)
  have h₀ : nestedRadical 1 0 = 1 := Real.sqrt_one
  have h₁ : 1 ≤ L := ge_of_tendsto' hL fun n => h₀.ge.trans (hm.monotone (Nat.zero_le n))
  have h : Real.sqrt 5 = 2 * L - 1 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by linarith)).mpr (by nlinarith)
  refine ⟨h₀, fun n => ?_, ?_⟩
  · rw [nestedRadical, add_comm]
  · rw [show (1 + Real.sqrt 5) / 2 = L by linarith]
    exact hL

abbrev NestedOnesConvergeToGoldenRatio := exercise_2_9_2

def inverseSquareIterate : ℕ → ℝ
  | 0 => 1
  | n + 1 => 2 / inverseSquareIterate n ^ 2

private theorem inverseSquarePos (n : ℕ) : 0 < inverseSquareIterate n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact div_pos zero_lt_two (pow_pos ih 2)

theorem p093_l21 (L : ℝ) (h : Tendsto inverseSquareIterate atTop (𝓝 L)) : L ^ 3 = 2 := by
  have h' := (tendsto_add_atTop_iff_nat 1).mpr h
  rw [show L ^ 3 = L * L ^ 2 by ring]
  apply tendsto_nhds_unique (h'.mul (h.pow 2))
  exact tendsto_const_nhds.congr (fun n =>
    (div_mul_cancel₀ (2 : ℝ) (pow_pos (inverseSquarePos n) 2).ne').symm)

abbrev InverseSquareNecessaryLimitEquation := p093_l21

theorem exercise_2_9_3 :
    (∀ n : ℕ, inverseSquareIterate (2 * n) ≤ 1 ∧ 2 ≤ inverseSquareIterate (2 * n + 1)) ∧
    ¬ ∃ L : ℝ, Tendsto inverseSquareIterate atTop (𝓝 L) := by
  have bound (n : ℕ) : inverseSquareIterate (2 * n) ≤ 1 ∧
      2 ≤ inverseSquareIterate (2 * n + 1) := by
    have step (k : ℕ) (hk : inverseSquareIterate k ≤ 1) :
        2 ≤ inverseSquareIterate (k + 1) := by
      rw [inverseSquareIterate, le_div_iff₀ (pow_pos (inverseSquarePos k) 2)]
      nlinarith [inverseSquarePos k]
    induction n with
    | zero => exact ⟨le_rfl, step 0 le_rfl⟩
    | succ n ih =>
      have h : inverseSquareIterate (2 * (n + 1)) ≤ 1 := by
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, inverseSquareIterate,
          div_le_iff₀ (pow_pos (inverseSquarePos (2 * n + 1)) 2)]
        nlinarith [ih.2]
      exact ⟨h, step _ h⟩
  refine ⟨bound, ?_⟩
  rintro ⟨L, hL⟩
  have he : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  have ho : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id
  have h₁ : L ≤ 1 := le_of_tendsto' (hL.comp he) fun n => (bound n).1
  have h₂ : 2 ≤ L := ge_of_tendsto' (hL.comp ho) fun n => (bound n).2
  linarith

abbrev InverseSquareIterationDiverges := exercise_2_9_3

-- The empty product at k = 0 is used only to start the estimates.
private def oddEven (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 2)

private theorem oddEvenBounds (k : ℕ) :
    1 / ((k : ℝ) + 1) ≤ oddEven k ∧ oddEven k ^ 2 ≤ 1 / ((k : ℝ) + 1) := by
  induction k with
  | zero => norm_num [oddEven]
  | succ k ih =>
    have step : oddEven (k + 1) = oddEven k * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := by
      unfold oddEven
      rw [Finset.prod_range_succ]
    rw [step, Nat.cast_succ, mul_pow]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ih.1 (by positivity))
      field_simp; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · apply le_trans (mul_le_mul_of_nonneg_right ih.2 (sq_nonneg _))
      field_simp; nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem exercise_2_9_4 :
    Tendsto (fun n : ℕ => ∏ i ∈ Finset.range (n + 1),
      (2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 2)) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat (f := oddEven) 1).mpr
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h' : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (0 : ℝ)).comp h
  refine squeeze_zero ?_ ?_ h'
  · exact fun n => le_trans (by positivity) (oddEvenBounds n).1
  · intro n
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    exact (oddEvenBounds n).2

abbrev OddOverEvenProductsVanish := exercise_2_9_4

theorem exercise_2_9_5 :
    Tendsto (fun n : ℕ => (∏ i ∈ Finset.range (n + 1),
      (2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 1)) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  refine squeeze_zero ?_ ?_ h
  · intro n
    exact div_nonneg (Finset.prod_pos fun i _ => by positivity).le (sq_nonneg _)
  · intro n
    have hinv : (∏ i ∈ Finset.range (n + 1),
        (2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 1)) = (oddEven (n + 1))⁻¹ := by
      unfold oddEven
      rw [← Finset.prod_inv_distrib]
      simp only [inv_div]
    have hb := (oddEvenBounds (n + 1)).1
    rw [Nat.cast_succ] at hb
    rw [hinv]
    apply le_trans (div_le_div_of_nonneg_right (inv_anti₀ (by positivity) hb) (sq_nonneg _))
    rw [inv_div, div_one]
    field_simp; linarith [Nat.cast_nonneg (α := ℝ) n]

abbrev ScaledEvenOverOddProductsVanish := exercise_2_9_5

theorem exercise_2_9_6 (a b : ℕ → ℝ) (hab : ∀ n, a n ≤ b n)
    (hn : Antitone fun n => Icc (a n) (b n))
    (hl : Tendsto (fun n => b n - a n) atTop (𝓝 0)) :
    ∃! x : ℝ, ∀ n, x ∈ Icc (a n) (b n) := by
  have hx := mem_iInter.mp (ciSup_mem_iInter_Icc_of_antitone_Icc hn hab)
  refine ⟨⨆ n, a n, hx, ?_⟩
  intro y hy
  have h : |y - ⨆ n, a n| ≤ 0 := by
    apply ge_of_tendsto' hl
    intro n
    rw [abs_le]
    constructor <;> linarith [(hx n).1, (hx n).2, (hy n).1, (hy n).2]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

abbrev ShrinkingNestedClosedIntervals := exercise_2_9_6

theorem exercise_2_9_6_open :
    ∃ a b : ℕ → ℝ, (∀ n, a n < b n) ∧ StrictAnti (fun n => Ioo (a n) (b n)) ∧
      Tendsto (fun n => b n - a n) atTop (𝓝 0) ∧ ¬ ∃ x, ∀ n, x ∈ Ioo (a n) (b n) := by
  let b := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < b n := by unfold b; positivity
  refine ⟨fun _ => 0, b, hp, ?_, by simpa only [sub_zero] using hb, ?_⟩
  · intro m n h
    have h' : b n < b m := by
      have hmn : (m : ℝ) < n := Nat.cast_lt.mpr h
      unfold b
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    refine lt_of_le_not_ge (Ioo_subset_Ioo le_rfl h'.le) ?_
    exact fun hsub => lt_irrefl _ (hsub (show b n ∈ Ioo 0 (b m) from ⟨hp n, h'⟩)).2
  · rintro ⟨x, hx⟩
    exact (hx 0).1.not_ge (ge_of_tendsto' hb fun n => (hx n).2.le)

abbrev ShrinkingOpenIntervalsMayMiss := exercise_2_9_6_open

end

end Bruckner.ElementaryRealAnalysis.Chapter02
