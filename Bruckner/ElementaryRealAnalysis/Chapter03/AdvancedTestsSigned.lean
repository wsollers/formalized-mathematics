import Bruckner.ElementaryRealAnalysis.Chapter03.AdvancedTests
import Bruckner.ElementaryRealAnalysis.Chapter03.Finite
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-! §§3.6.12–14. Arguments for signed terms use only the indicated order of summation. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset Advanced
open scoped Topology

theorem p184_l13 {a : ℕ → ℝ} (h : ∃ x, OrderedSum (fun n => |a n|) x) :
    ∃ y, OrderedSum a y := by
  exact theorem_3_14 h

abbrev AbsoluteImpliesOrderedConvergence := @p184_l13

namespace Advanced

noncomputable abbrev alternating (a : ℕ → ℝ) (n : ℕ) : ℝ := (-1) ^ n * a n
noncomputable abbrev altPrefix (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, alternating a i

lemma altBlock {a : ℕ → ℝ} (ha : Antitone a) (h0 : Tendsto a atTop (𝓝 0))
    (m n : ℕ) : 0 ≤ altPrefix (fun i => a (m + i)) n ∧
      altPrefix (fun i => a (m + i)) n ≤ a m := by
  induction n generalizing m with
  | zero => simpa [altPrefix] using ha.le_of_tendsto h0 m
  | succ n ih =>
    have he : altPrefix (fun i => a (m + i)) (n + 1) =
        a m - altPrefix (fun i => a (m + 1 + i)) n := by
      unfold altPrefix alternating
      rw [sum_range_succ', sub_eq_neg_add, ← sum_neg_distrib]
      simp only [pow_zero, one_mul, Nat.add_zero, pow_succ, mul_neg_one, neg_mul]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [show m + (i + 1) = m + 1 + i by omega]
    rw [he]
    exact ⟨sub_nonneg.mpr ((ih (m + 1)).2.trans (ha (Nat.le_succ _))),
      sub_le_self _ (ih (m + 1)).1⟩

lemma alternating_cauchy {a : ℕ → ℝ} (ha : Antitone a) (h0 : Tendsto a atTop (𝓝 0)) :
    CauchySeq (altPrefix a) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := (h0.eventually_lt_const hε).exists
  refine ⟨N, ?_⟩
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have he : altPrefix a (N + k) - altPrefix a N =
      (-1 : ℝ) ^ N * altPrefix (fun i => a (N + i)) k := by
    simp only [altPrefix, alternating, sum_range_add, add_sub_cancel_left, pow_add,
      mul_assoc, mul_sum]
  have hb := altBlock ha h0 N k
  rw [Real.dist_eq, he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hb.1]
  exact lt_of_le_of_lt hb.2 hN

end Advanced

theorem exercise_3_6_17 {a : ℕ → ℝ} (ha : Antitone a) (h0 : Tendsto a atTop (𝓝 0)) :
    CauchySeq (altPrefix a) ∧ ∃ s, OrderedSum (alternating a) s := by
  have h := alternating_cauchy ha h0
  exact ⟨h, cauchySeq_tendsto_of_complete h⟩

abbrev AlternatingTestByCauchy := @exercise_3_6_17

theorem p185_l15 {a : ℕ → ℝ} (ha : Antitone a) :
    Monotone (fun n => altPrefix a (2 * n)) ∧ Antitone (fun n => altPrefix a (2 * n + 1)) := by
  constructor
  · apply monotone_nat_of_le_succ
    intro n
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [altPrefix, alternating, sum_range_succ, pow_succ, show (-1 : ℝ) ^ (2 * n) = 1 by simp]
    linarith [ha (Nat.le_succ (2 * n))]
  · apply antitone_nat_of_succ_le
    intro n
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [altPrefix, alternating, sum_range_succ, pow_succ, show (-1 : ℝ) ^ (2 * n) = 1 by simp]
    linarith [ha (Nat.le_succ (2 * n + 1))]

abbrev AlternatingPrefixMonotonicity := @p185_l15

theorem p184_l19 :
    let a := fun n => 1 / index n
    Monotone (fun n => altPrefix a (2 * n)) ∧ Antitone (fun n => altPrefix a (2 * n + 1)) ∧
    ∃ s, OrderedSum (alternating a) s := by
  intro a
  have ha : Antitone a := by
    intro m n h
    apply one_div_le_one_div_of_le (index_pos _)
    exact add_le_add (Nat.cast_le.mpr h) le_rfl
  exact ⟨(p185_l15 ha).1, (p185_l15 ha).2,
    (exercise_3_6_17 ha tendsto_one_div_add_atTop_nhds_zero_nat).2⟩

abbrev AlternatingHarmonicPrefixes := p184_l19

theorem theorem_3_43 {a : ℕ → ℝ} (ha : Antitone a) (h0 : Tendsto a atTop (𝓝 0)) :
    ∃ s, OrderedSum (alternating a) s ∧ ∀ n, s ∈ Set.uIcc (altPrefix a n) (altPrefix a (n + 1)) := by
  obtain ⟨s, hs⟩ := (exercise_3_6_17 ha h0).2
  refine ⟨s, hs, fun n => ?_⟩
  rw [Set.mem_uIcc]
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp h
    exact .inl ⟨ha.alternating_series_le_tendsto hs k, ha.tendsto_le_alternating_series hs k⟩
  · obtain ⟨k, rfl⟩ := odd_iff_exists_bit1.mp h
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    exact .inr ⟨ha.alternating_series_le_tendsto hs (k + 1), ha.tendsto_le_alternating_series hs k⟩

abbrev AlternatingSeriesTestAndBrackets := @theorem_3_43

theorem p185_l30 (a b : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), a i * b i =
      (∑ i ∈ range n, (∑ j ∈ range (i + 1), a j) * (b i - b (i + 1))) +
        (∑ j ∈ range (n + 1), a j) * b n := by
  exact p130_l35 a b n

abbrev DirichletSummationIdentity := p185_l30

theorem p186_l38 {a b : ℕ → ℝ} {M : ℝ} (hb : Antitone b)
    (h0 : Tendsto b atTop (𝓝 0)) (ha : ∀ n, |∑ i ∈ range n, a i| ≤ M) (n j : ℕ) :
    |∑ i ∈ range (j + 1), a (n + i) * b (n + i)| ≤ 2 * M * b n := by
  let u (i : ℕ) := a (n + i)
  let w (i : ℕ) := b (n + i)
  have hu (k : ℕ) : |∑ i ∈ range k, u i| ≤ 2 * M := by
    have he : (∑ i ∈ range k, u i) = (∑ i ∈ range (n + k), a i) - ∑ i ∈ range n, a i := by
      rw [sum_range_add, add_sub_cancel_left]
    rw [he, two_mul]
    exact (abs_sub _ _).trans (add_le_add (ha (n + k)) (ha n))
  have hw : Antitone w := fun _ _ h => hb (Nat.add_le_add_left h n)
  change |∑ i ∈ range (j + 1), u i * w i| ≤ _
  rw [p185_l30]
  apply (abs_add_le _ _).trans
  calc
    _ ≤ (∑ i ∈ range j, 2 * M * (w i - w (i + 1))) + 2 * M * w j := by
      apply add_le_add
      · apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro i _
        have hd := sub_nonneg.mpr (hw (Nat.le_succ i))
        rw [abs_mul, abs_of_nonneg hd]
        exact mul_le_mul_of_nonneg_right (hu _) hd
      · have hj : 0 ≤ w j := hb.le_of_tendsto h0 (n + j)
        rw [abs_mul, abs_of_nonneg hj]
        exact mul_le_mul_of_nonneg_right (hu _) hj
    _ = _ := by rw [← mul_sum, sum_range_sub' w, show w 0 = b n by simp [w]]; ring

abbrev DirichletFiniteTailBound := @p186_l38

theorem theorem_3_44 {a b : ℕ → ℝ} {M : ℝ} (hb : Antitone b)
    (h0 : Tendsto b atTop (𝓝 0)) (ha : ∀ n, |∑ i ∈ range n, a i| ≤ M) :
    ∃ s, OrderedSum (fun i => a i * b i) s := by
  have h : CauchySeq (fun n => ∑ i ∈ range n, b i • a i) :=
    hb.cauchySeq_series_mul_of_tendsto_zero_of_bounded h0 (b := M)
      (fun n => by simpa only [Real.norm_eq_abs] using ha n)
  apply cauchySeq_tendsto_of_complete
  simpa only [smul_eq_mul, mul_comm] using h

abbrev DirichletSeriesTest := @theorem_3_44

theorem example_3_45 {a : ℕ → ℝ} {M : ℝ} (ha : ∀ n, |∑ i ∈ range n, a i| ≤ M) :
    ∃ s, OrderedSum (fun n => a n / index n) s := by
  have hb : Antitone (fun n => 1 / index n) := by
    intro m n h
    exact one_div_le_one_div_of_le (index_pos _) (add_le_add (Nat.cast_le.mpr h) le_rfl)
  simpa only [div_eq_mul_inv, one_mul] using
    theorem_3_44 hb tendsto_one_div_add_atTop_nhds_zero_nat ha

abbrev BoundedSignHarmonicSeries := @example_3_45

namespace Advanced

noncomputable abbrev signSix (n : ℕ) : ℝ := if n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 3 then 1 else -1

end Advanced

theorem p187_l23 :
    (∀ n, signSix n = 1 ∨ signSix n = -1) ∧ signSix 2 = signSix 3 ∧
    (∀ n, |∑ i ∈ range n, signSix i| ≤ 2) ∧ ∃ s, OrderedSum (fun n => signSix n / index n) s := by
  let b (n : ℕ) : ℝ :=
    if n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 then 1 else if n % 6 = 4 then 2 else 0
  have step (n : ℕ) : b n + signSix n = b (n + 1) := by
    have hn := Nat.mod_lt n (by decide : 0 < 6)
    have hm : (n + 1) % 6 = (n % 6 + 1) % 6 := by omega
    unfold signSix b
    rw [hm]
    interval_cases h : n % 6 <;> norm_num
  have hsum (n : ℕ) : ∑ i ∈ range n, signSix i = b n := by
    induction n with
    | zero => norm_num [b]
    | succ n ih => rw [sum_range_succ, ih, step]
  have bound (n : ℕ) : |∑ i ∈ range n, signSix i| ≤ 2 := by
    rw [hsum]
    unfold b
    split_ifs <;> norm_num
  refine ⟨fun n => ?_, by norm_num [signSix], bound, example_3_45 bound⟩
  unfold signSix
  split <;> simp

abbrev RepeatedSixSignHarmonicExample := p187_l23

theorem p188_l09 {a : ℕ → ℝ} {x : ℝ} (h : OrderedSum a x) :
    ∃ M, ∀ n, |∑ i ∈ range n, a i| ≤ M := by
  unfold OrderedSum definition_3_6 at h
  obtain ⟨M, hM⟩ := Metric.isBounded_range_iff.mp h.cauchySeq.isBounded_range
  exact ⟨M, fun n => by simpa [Real.dist_eq] using hM n 0⟩

abbrev OrderedConvergenceBoundsPrefixes := @p188_l09

theorem theorem_3_46 {a b : ℕ → ℝ} {x y : ℝ} (ha : OrderedSum a x)
    (hb : Monotone b ∨ Antitone b) (hy : Tendsto b atTop (𝓝 y)) :
    ∃ s, OrderedSum (fun n => a n * b n) s := by
  obtain ⟨M, hM⟩ := p188_l09 ha
  rcases hb with hb | hb
  · have hm : Antitone (fun n => y - b n) := fun _ _ h => sub_le_sub_left (hb h) _
    have ht : Tendsto (fun n => y - b n) atTop (𝓝 0) := by simpa using hy.const_sub y
    obtain ⟨s, hs⟩ := theorem_3_44 hm ht hM
    refine ⟨y * x + -1 * s, ?_⟩
    have he (n : ℕ) : y * a n + -1 * (a n * (y - b n)) = a n * b n := by ring
    simpa only [he] using theorem_3_8 (theorem_3_9 ha y) (theorem_3_9 hs (-1))
  · have hm : Antitone (fun n => b n - y) := fun _ _ h => sub_le_sub_right (hb h) _
    have ht : Tendsto (fun n => b n - y) atTop (𝓝 0) := by simpa using hy.sub_const y
    obtain ⟨s, hs⟩ := theorem_3_44 hm ht hM
    refine ⟨s + y * x, ?_⟩
    have he (n : ℕ) : a n * (b n - y) + y * a n = a n * b n := by ring
    simpa only [he] using theorem_3_8 hs (theorem_3_9 ha y)

abbrev AbelSeriesTest := @theorem_3_46

theorem exercise_3_6_18 (p : ℝ) :
    let a := alternating (fun n => 1 / index n ^ p)
    ((∃ s, OrderedSum (fun n => |a n|) s) ↔ 1 < p) ∧
    ((∃ s, OrderedSum a s) ↔ 0 < p) ∧
    (((∃ s, OrderedSum a s) ∧ ¬ ∃ t, OrderedSum (fun n => |a n|) t) ↔ 0 < p ∧ p ≤ 1) := by
  intro a
  have habs (n : ℕ) : |a n| = 1 / index n ^ p := by
    have hp := Real.rpow_pos_of_pos (index_pos n) p
    simp only [a, alternating, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (one_div_pos.mpr hp)]
  have H : (∃ s, OrderedSum (fun n => |a n|) s) ↔ 1 < p := by
    rw [nonneg_iff (fun n => abs_nonneg (a n))]
    simpa only [habs, index, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ p) 1).trans
        Real.summable_one_div_nat_rpow
  have K : (∃ s, OrderedSum a s) ↔ 0 < p := by
    constructor
    · rintro ⟨s, hs⟩
      by_contra! hp
      have h1 : (1 : ℝ) ≤ |(0 : ℝ)| := by
        apply ge_of_tendsto' (p149_l27 hs).abs
        intro n
        rw [habs, le_div_iff₀ (Real.rpow_pos_of_pos (index_pos n) p), one_mul]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by unfold index; simp) hp
      norm_num at h1
    · intro hp
      have hm : Antitone (fun n => 1 / index n ^ p) := by
        intro i j hij
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (index_pos i) p)
          (Real.rpow_le_rpow (index_pos i).le (add_le_add (Nat.cast_le.mpr hij) le_rfl) hp.le)
      refine (exercise_3_6_17 hm ?_).2
      simpa only [one_div, Function.comp_def, Pi.inv_def] using
        ((tendsto_rpow_atTop hp).comp index_top).inv_tendsto_atTop
  exact ⟨H, K, by rw [K, H, not_lt]⟩

abbrev AlternatingPowerSeriesClassification := exercise_3_6_18

theorem exercise_3_6_19 :
    let a := fun n => 1 / index n ^ 2
    ∃ s, OrderedSum (alternating a) s ∧
      ∀ n ≥ 100000, |s - altPrefix a n| < 1 / (10 : ℝ) ^ 10 := by
  intro a
  have hm : Antitone a := by
    intro i j hij
    have hi := index_pos i
    have hj : index i ≤ index j := add_le_add (Nat.cast_le.mpr hij) le_rfl
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hs : Summable a := by
    simpa only [a, index, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num))
  refine ⟨_, hs.tendsto_alternating_series_tsum, fun n hn => ?_⟩
  exact lt_of_le_of_lt ((alternating_series_error_bound a hm hs n).trans (hm hn))
    (by norm_num [a, index])

abbrev AlternatingSquareSufficientTermCount := exercise_3_6_19

namespace Advanced

noncomputable abbrev squareTerm (n : ℕ) := 1 / index n ^ 2

noncomputable abbrev squareBound (n : ℕ) :=
  (1 / index n ^ 2 + 1 / index n ^ 3) / 2

noncomputable abbrev squareDefect (n : ℕ) :=
  1 / (2 * index n ^ 2 * (index n + 1) ^ 3) +
    1 / (2 * index n ^ 3 * (index n + 1) ^ 2)

lemma squareBound_step (n : ℕ) :
    squareBound n + squareBound (n + 1) - squareTerm n = squareDefect n := by
  have hp := index_pos n
  simp only [squareBound, squareTerm, squareDefect, index_succ]
  field_simp
  ring

lemma squareBound_zero : Tendsto squareBound atTop (𝓝 0) := by
  have h2 := ((tendsto_pow_atTop (α := ℝ) (by decide : (2 : ℕ) ≠ 0)).comp index_top).const_div_atTop 1
  have h3 := ((tendsto_pow_atTop (α := ℝ) (by decide : (3 : ℕ) ≠ 0)).comp index_top).const_div_atTop 1
  unfold squareBound
  simpa [Function.comp_def] using (h2.add h3).div_const 2

lemma squareDefect_mono : Antitone squareDefect := by
  intro i j hij
  have hi := index_pos i
  have hj := index_pos j
  have h : index i ≤ index j := add_le_add (Nat.cast_le.mpr hij) le_rfl
  unfold squareDefect
  gcongr

end Advanced

/-- For the actual error, compare its two-step recurrence with a rational upper bound.
The defect of the bound is decreasing, so its excess over the error tends to zero
from above on each parity. -/
theorem exercise_3_6_19_minimum :
    ∃ s, OrderedSum (alternating squareTerm) s ∧
      ∀ n, |s - altPrefix squareTerm n| < 1 / (10 : ℝ) ^ 10 ↔ 70711 ≤ n := by
  obtain ⟨s, hs, _⟩ := exercise_3_6_19
  change OrderedSum (alternating squareTerm) s at hs
  let r (n : ℕ) := (-1 : ℝ) ^ n * (s - altPrefix squareTerm n)
  let d (n : ℕ) := squareBound n - r n
  have step (n : ℕ) : r n + r (n + 1) = squareTerm n := by
    have he : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm]; simp
    unfold r altPrefix alternating
    rw [sum_range_succ, pow_succ]
    linear_combination squareTerm n * he
  have err (n : ℕ) : d n + d (n + 1) = squareDefect n := by
    unfold d
    linarith [step n, squareBound_step n]
  have h0 : Tendsto d atTop (𝓝 0) := by
    have h : Tendsto (fun n => s - altPrefix squareTerm n) atTop (𝓝 0) := by
      change Tendsto (altPrefix squareTerm) atTop (𝓝 s) at hs
      simpa using hs.const_sub s
    have hr : Tendsto r atTop (𝓝 0) :=
      bdd_le_mul_tendsto_zero' 1 (f := fun n : ℕ => (-1 : ℝ) ^ n)
        (Eventually.of_forall fun n => by simp [abs_pow]) h
    simpa only [sub_zero] using squareBound_zero.sub hr
  have hu (n : ℕ) : r n ≤ squareBound n := by
    have ht : Tendsto (fun j : ℕ => n + 2 * j) atTop atTop :=
      tendsto_atTop_mono (fun j => by dsimp; omega) tendsto_id
    apply sub_nonneg.mp
    change 0 ≤ d n
    apply le_of_tendsto' (h0.comp ht)
    intro j
    change d (n + 2 * j) ≤ d n
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show n + 2 * (j + 1) = n + 2 * j + 1 + 1 by omega]
      linarith [err (n + 2 * j), err (n + 2 * j + 1),
        squareDefect_mono (Nat.le_succ (n + 2 * j))]
  have hhalf (n : ℕ) : r (n + 1) ≤ squareTerm n / 2 := by
    apply (hu (n + 1)).trans
    have hp := index_pos n
    simp only [squareTerm, squareBound, index_succ]
    field_simp
    nlinarith [sq_nonneg (index n)]
  have hm : Antitone r := antitone_nat_of_succ_le fun n => by linarith [step n, hhalf n]
  have he (n : ℕ) : |s - altPrefix squareTerm n| = r n := by
    have hn : 0 ≤ r n := by
      have hp : 0 < squareTerm n := one_div_pos.mpr (pow_pos (index_pos n) 2)
      linarith [step n, hhalf n]
    calc
      _ = |r n| := by simp [r, abs_mul, abs_pow]
      _ = _ := abs_of_nonneg hn
  refine ⟨s, hs, fun n => ?_⟩
  rw [he]
  constructor
  · intro h
    by_contra! hn
    have hq : 1 / (10 : ℝ) ^ 10 < squareTerm 70710 - squareBound 70711 := by
      norm_num [squareTerm, squareBound, index]
    have hs' : r 70710 + r 70711 = squareTerm 70710 := step 70710
    have hle : r 70710 ≤ r n := hm (show n ≤ 70710 by omega)
    have hb : squareTerm 70710 - squareBound 70711 ≤ r 70710 := by
      rw [← hs', sub_le_iff_le_add]
      exact add_le_add le_rfl (hu 70711)
    exact (hq.trans_le (hb.trans hle)).asymm h
  · intro hn
    exact lt_of_le_of_lt ((hm hn).trans (hu 70711)) (by norm_num [squareBound, index])

abbrev AlternatingSquareExactTermThreshold := exercise_3_6_19_minimum

theorem exercise_3_6_20 {x : ℕ → ℝ} (hm : Antitone x) (h0 : Tendsto x atTop (𝓝 0)) :
    ∃ s, OrderedSum (alternating (fun n => (∑ i ∈ range (n + 1), x i) / index n)) s := by
  have ha : Antitone (fun n => (∑ i ∈ range (n + 1), x i) / index n) := by
    apply antitone_nat_of_succ_le
    intro n
    have hle : index n * x (n + 1) ≤ ∑ i ∈ range (n + 1), x i := by
      have h := sum_le_sum (s := range (n + 1)) (f := fun _ => x (n + 1)) (g := x)
        (fun i hi => hm (mem_range.mp hi).le)
      simpa only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, index] using h
    rw [div_le_div_iff₀ (index_pos _) (index_pos _), index_succ, sum_range_succ _ (n + 1)]
    linarith
  refine (exercise_3_6_17 ha ?_).2
  simpa only [Nat.cast_add, Nat.cast_one, index, div_eq_inv_mul] using
    (tendsto_add_atTop_iff_nat 1).mpr h0.cesaro

abbrev AlternatingCesaroMeans := @exercise_3_6_20

end Bruckner.ElementaryRealAnalysis.Chapter03
