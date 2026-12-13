import Bruckner.ElementaryRealAnalysis.Chapter02.Subsequences
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-! # §2.11 · Binary and oscillating examples (PDF 103–105) -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology Set

noncomputable def alternatingBinary (n : ℕ) : ℝ := if n % 2 = 0 then 1 else 0

theorem exercise_2_11_9 (t : ℕ → ℝ) :
    definition_2_37 alternatingBinary t ↔ ∀ i, t i = 0 ∨ t i = 1 := by
  constructor
  · rintro ⟨φ, _, rfl⟩ i
    simp only [Function.comp_apply, alternatingBinary]
    split <;> simp
  · intro ht
    let φ (i : ℕ) := if t i = 1 then 2 * i else 2 * i + 1
    refine ⟨φ, ?_, ?_⟩
    · intro i j hij
      unfold φ
      split <;> split <;> omega
    · funext i
      rcases ht i with h | h
      · simp [φ, alternatingBinary, h]
      · simp [φ, alternatingBinary, h]

abbrev BinarySubsequenceClassification := exercise_2_11_9

theorem exercise_2_11_9_convergent (t : ℕ → ℝ) (ht : definition_2_37 alternatingBinary t) :
    (∃ l, Tendsto t atTop (𝓝 l)) ↔ ∃ c, (c = 0 ∨ c = 1) ∧ ∀ᶠ i in atTop, t i = c := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq 1 zero_lt_one
    have h := (exercise_2_11_9 t).mp ht
    refine ⟨t N, h N, eventually_atTop.mpr ⟨N, ?_⟩⟩
    intro n hn
    have hd := hN n hn N le_rfl
    rcases h n with ha | ha <;> rcases h N with hb | hb <;>
      simp_all [Real.dist_eq]
  · rintro ⟨c, _, hc⟩
    exact ⟨c, tendsto_nhds_of_eventually_eq hc⟩

abbrev BinaryConvergenceIsEventualConstancy := exercise_2_11_9_convergent

theorem exercise_2_11_9_monotonic (t : ℕ → ℝ) (ht : definition_2_37 alternatingBinary t) :
    (Monotone t ∨ Antitone t) ↔
      (∀ i j, i ≤ j → t i = 1 → t j = 1) ∨ (∀ i j, i ≤ j → t i = 0 → t j = 0) := by
  have h := (exercise_2_11_9 t).mp ht
  constructor
  · rintro (hm | ha)
    · left
      intro i j hij hi
      rcases h j with hj | hj
      · linarith [hm hij]
      · exact hj
    · right
      intro i j hij hi
      rcases h j with hj | hj
      · exact hj
      · linarith [ha hij]
  · rintro (ho | hz)
    · left
      intro i j hij
      rcases h i with hi | hi
      · rcases h j with hj | hj <;> linarith
      · exact hi.le.trans (ho i j hij hi).ge
    · right
      intro i j hij
      rcases h i with hi | hi
      · exact (hz i j hij hi).le.trans hi.ge
      · rcases h j with hj | hj <;> linarith

abbrev BinaryMonotonicityIsOneWaySwitching := exercise_2_11_9_monotonic

private theorem binaryDiverges : ¬ ∃ l, Tendsto alternatingBinary atTop (𝓝 l) := by
  intro h
  obtain ⟨c, _, hc⟩ :=
    (exercise_2_11_9_convergent _ (exercise_2_11_1 alternatingBinary).1).mp h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  have h₁ := hN (2 * N) (by omega)
  have h₀ := hN (2 * N + 1) (by omega)
  simp only [alternatingBinary, if_pos (show 2 * N % 2 = 0 by omega)] at h₁
  simp only [alternatingBinary, if_neg (show (2 * N + 1) % 2 ≠ 0 by omega)] at h₀
  exact one_ne_zero (h₁.trans h₀.symm)

theorem exercise_2_11_6_d :
    ∃ s : ℕ → ℝ, (¬ ∃ l, Tendsto s atTop (𝓝 l)) ∧
      ∃ t, definition_2_37 s t ∧ ∃ l, Tendsto t atTop (𝓝 l) := by
  exact ⟨alternatingBinary, binaryDiverges, fun _ => 1,
    (exercise_2_11_9 _).mpr (fun _ => .inr rfl), 1, tendsto_const_nhds⟩

abbrev DivergenceNeedNotPassToSubsequences := exercise_2_11_6_d

theorem exercise_2_11_7_b :
    ∃ s : ℕ → ℝ, (∀ t, definition_2_37 s t → (Monotone t ∨ Antitone t) →
      ∃ l, Tendsto t atTop (𝓝 l)) ∧ ¬ ∃ l, Tendsto s atTop (𝓝 l) := by
  refine ⟨alternatingBinary, ?_, binaryDiverges⟩
  intro t ht hm
  have h := (exercise_2_11_9 t).mp ht
  rcases hm with hm | ha
  · refine ⟨_, tendsto_atTop_ciSup hm ⟨1, ?_⟩⟩
    rintro _ ⟨i, rfl⟩
    rcases h i with h0 | h1 <;> linarith
  · refine ⟨_, tendsto_atTop_ciInf ha ⟨0, ?_⟩⟩
    rintro _ ⟨i, rfl⟩
    rcases h i with h0 | h1 <;> linarith

abbrev MonotonicSelectionsCanConvergeWithoutConvergence := exercise_2_11_7_b

theorem exercise_2_11_23 :
    ∃ s : ℕ → ℝ, (¬ ∃ l, Tendsto s atTop (𝓝 l)) ∧
      ¬ ∃ t, definition_2_37 s t ∧ (Monotone t ∨ Antitone t) ∧ ¬ ∃ l, Tendsto t atTop (𝓝 l) := by
  obtain ⟨s, h, hd⟩ := exercise_2_11_7_b
  refine ⟨s, hd, ?_⟩
  rintro ⟨t, ht, hm, hn⟩
  exact hn (h t ht hm)

abbrev DivergenceWithoutDivergentMonotonicSelection := exercise_2_11_23

theorem exercise_2_11_8_a :
    let s (n : ℕ) := (-1 : ℝ) ^ (n + 1) * (n + 1 : ℝ)
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (s ∘ φ)) ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → ¬ ∃ l, Tendsto (s ∘ φ) atTop (𝓝 l) := by
  intro s
  refine ⟨⟨fun n => 2 * n + 1, fun _ _ h => by dsimp only; omega, ?_⟩, ?_⟩
  · intro i j hij
    have even (k : ℕ) : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
      norm_num
    simp only [Function.comp_apply, s, even, one_mul]
    have h : ((2 * i + 1 : ℕ) : ℝ) < ((2 * j + 1 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (by omega)
    linarith
  · rintro φ hφ ⟨l, hl⟩
    have ht : Tendsto (fun n => |s n|) atTop atTop := by
      refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
      intro n
      simp only [s, abs_mul, abs_neg_one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
      linarith
    exact not_tendsto_nhds_of_tendsto_atTop (ht.comp hφ.tendsto_atTop) |l| hl.abs

abbrev AlternatingGrowthHasNoFiniteSubsequenceLimit := exercise_2_11_8_a

private theorem selectConstant (s : ℕ → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (c : ℝ) (hc : ∀ n, s (φ n) = c) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Monotone (s ∘ ψ) ∧ Tendsto (s ∘ ψ) atTop (𝓝 c) := by
  refine ⟨φ, hφ, fun i j _ => (hc i).le.trans (hc j).ge, ?_⟩
  exact tendsto_nhds_of_eventually_eq (Eventually.of_forall hc)

private theorem eighthSineZero (n : ℕ) :
    Real.sin ((((8 * n + 7 : ℕ) : ℝ) + 1) * Real.pi / 8) = 0 := by
  rw [show (((8 * n + 7 : ℕ) : ℝ) + 1) * Real.pi / 8 =
    ((n + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring]
  exact Real.sin_nat_mul_pi _

theorem exercise_2_11_8_b :
    let s (n : ℕ) := Real.sin ((n + 1 : ℝ) * Real.pi / 8)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Monotone (s ∘ φ) ∧ Tendsto (s ∘ φ) atTop (𝓝 0) := by
  intro s
  exact selectConstant s (fun n => 8 * n + 7) (fun _ _ h => by dsimp only; omega) 0 eighthSineZero

abbrev EighthAngleSineSelection := exercise_2_11_8_b

theorem exercise_2_11_8_c :
    let s (n : ℕ) := (n + 1 : ℝ) * Real.sin ((n + 1 : ℝ) * Real.pi / 8)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Monotone (s ∘ φ) ∧ Tendsto (s ∘ φ) atTop (𝓝 0) := by
  intro s
  apply selectConstant s (fun n => 8 * n + 7) (fun _ _ h => by dsimp only; omega) 0
  intro n
  simp only [s, eighthSineZero, mul_zero]

abbrev GrowingSineSelection := exercise_2_11_8_c

theorem exercise_2_11_8_d :
    let s (n : ℕ) := ((n + 1 : ℝ) + 1) / (n + 1 : ℝ) * Real.sin ((n + 1 : ℝ) * Real.pi / 8)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Monotone (s ∘ φ) ∧ Tendsto (s ∘ φ) atTop (𝓝 0) := by
  intro s
  apply selectConstant s (fun n => 8 * n + 7) (fun _ _ h => by dsimp only; omega) 0
  intro n
  simp only [s, eighthSineZero, mul_zero]

abbrev WeightedSineSelection := exercise_2_11_8_d

theorem exercise_2_11_8_e :
    let s (n : ℕ) := 1 + (-1 : ℝ) ^ (n + 1)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Monotone (s ∘ φ) ∧ Tendsto (s ∘ φ) atTop (𝓝 0) := by
  intro s
  apply selectConstant s (fun n => 2 * n) (fun _ _ h => by dsimp only; omega) 0
  intro n
  norm_num [s, pow_succ, pow_mul]

abbrev ShiftedAlternatingSelection := exercise_2_11_8_e

end Bruckner.ElementaryRealAnalysis.Chapter02
