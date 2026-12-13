import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# §2.4 · Real sequence limits (PDF 63–67)

Index `n` represents position `n + 1`. A tail cutoff in the index type is
shifted by the same convention. Finite limits take values in `ℝ`.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology

theorem definition_2_6 (s : ℕ → ℝ) (L : ℝ) :
    Tendsto s atTop (𝓝 L) ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |s n - L| < ε := by
  simp only [Metric.tendsto_atTop, Real.dist_eq]

abbrev EpsilonTailCriterion := definition_2_6

abbrev p064_l26 (s : ℕ → ℝ) := ∃ L : ℝ, Tendsto s atTop (𝓝 L)
abbrev HasRealSequenceLimit := p064_l26

abbrev p064_l26_divergent (s : ℕ → ℝ) := ¬ p064_l26 s
abbrev HasNoRealSequenceLimit := p064_l26_divergent

theorem theorem_2_8 (s : ℕ → ℝ) (L₁ L₂ : ℝ)
    (h₁ : Tendsto s atTop (𝓝 L₁)) (h₂ : Tendsto s atTop (𝓝 L₂)) : L₁ = L₂ := by
  exact tendsto_nhds_unique h₁ h₂

abbrev UniqueRealSequenceLimit := theorem_2_8

theorem p063_l25 :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) ∧
    StrictAnti (fun n : ℕ => |1 / ((n : ℝ) + 1) - 0|) := by
  refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  intro m n h
  simp only [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ)),
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))]
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith [show (m : ℝ) < n by exact_mod_cast h]

abbrev ReciprocalsApproachZeroStrictly := p063_l25

theorem p064_l06 :
    ∃ s : ℕ → ℝ, s 0 = 1 / 10 ∧
      (∀ k : ℕ, s (2 * k + 1) = (1 / 10) ^ (k + 2) ∧
        s (2 * k + 2) = 2 * (1 / 10) ^ (k + 2)) ∧
      Tendsto s atTop (𝓝 0) ∧
      ∀ k : ℕ, |s (2 * k + 1)| < |s (2 * k + 2)| := by
  let b (n : ℕ) := (1 / 10 : ℝ) ^ ((n + 1) / 2 + 1)
  let s (n : ℕ) := if n = 0 ∨ n % 2 = 1 then b n else 2 * b n
  have pair (k : ℕ) : s (2 * k + 1) = (1 / 10) ^ (k + 2) ∧
      s (2 * k + 2) = 2 * (1 / 10) ^ (k + 2) := by
    have h₁ : 2 * k + 1 = 0 ∨ (2 * k + 1) % 2 = 1 := by omega
    have h₂ : ¬ (2 * k + 2 = 0 ∨ (2 * k + 2) % 2 = 1) := by omega
    simp only [s, b, if_pos h₁, if_neg h₂,
      show (2 * k + 1 + 1) / 2 + 1 = k + 2 by omega,
      show (2 * k + 2 + 1) / 2 + 1 = k + 2 by omega, and_self]
  refine ⟨s, by norm_num [s, b], pair, ?_, ?_⟩
  · have hidx : Tendsto (fun n : ℕ => (n + 1) / 2 + 1) atTop atTop := by
      refine tendsto_atTop.mpr fun k => eventually_atTop.mpr ⟨2 * k, ?_⟩
      intro n hn
      omega
    have hb : Tendsto b atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10)
        (by norm_num)).comp hidx
    have hu : Tendsto (fun n => 2 * b n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hb.const_mul 2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hb hu
    · intro n
      have hn : 0 < b n := by unfold b; positivity
      unfold s
      split <;> linarith
    · intro n
      have hn : 0 < b n := by unfold b; positivity
      unfold s
      split <;> linarith
  · intro k
    rw [(pair k).1, (pair k).2, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    linarith [show 0 < (1 / 10 : ℝ) ^ (k + 2) by positivity]

abbrev DecimalBacktrackingStillConverges := p064_l06

theorem p064_l09 :
    let s := fun n : ℕ => (1 - (1 / 10 : ℝ) ^ (n + 1)) / 9
    StrictAnti (fun n => |s n - 1 / 5|) ∧ StrictAnti (fun n => |s n - 1 / 9|) ∧
      Tendsto s atTop (𝓝 (1 / 9)) ∧ ¬ Tendsto s atTop (𝓝 (1 / 5)) := by
  intro s
  have htail : Tendsto (fun n : ℕ => (1 / 10 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ => (1 / 10 : ℝ) ^ n) 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hs : Tendsto s atTop (𝓝 (1 / 9)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub htail).div_const 9
  have ha (a : ℝ) (h : 1 / 9 ≤ a) : StrictAnti (fun n => |s n - a|) := by
    intro m n hmn
    have hn : s n < a := by
      unfold s
      linarith [show 0 < (1 / 10 : ℝ) ^ (n + 1) by positivity]
    have hmn' : s m < s n := by
      unfold s
      have hp := pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 10)
        (by norm_num) (Nat.succ_lt_succ hmn)
      exact div_lt_div_of_pos_right (sub_lt_sub_left hp 1) (by norm_num)
    change |s n - a| < |s m - a|
    rw [abs_of_neg (sub_neg.mpr hn), abs_of_neg (sub_neg.mpr (hmn'.trans hn))]
    linarith
  exact ⟨ha _ (by norm_num), ha _ le_rfl, hs,
    fun ht => (by norm_num : (1 : ℝ) / 9 ≠ 1 / 5) (theorem_2_8 s _ _ hs ht)⟩

abbrev DecimalOnesApproachTwoTargetsButHaveOneLimit := p064_l09

theorem p065_l04 (s : ℕ → ℝ) (L : ℝ) (hs : Tendsto s atTop (𝓝 L)) :
    ∃ N : {ε : ℝ // 0 < ε} → ℕ, ∀ ε, ∀ n ≥ N ε, |s n - L| < ε.val := by
  have h (ε : {ε : ℝ // 0 < ε}) := (definition_2_6 s L).mp hs ε.val ε.property
  exact ⟨fun ε => Classical.choose (h ε), fun ε => Classical.choose_spec (h ε)⟩

abbrev ChooseCutoffForEveryTolerance := p065_l04

theorem p065_l07 (s : ℕ → ℝ) (L ε δ : ℝ) (N M : ℕ)
    (h : ∀ n ≥ N, |s n - L| < ε) (hN : N ≤ M) (he : ε ≤ δ) :
    ∀ n ≥ M, |s n - L| < δ := by
  exact fun n hn => (h n (hN.trans hn)).trans_le he

abbrev LaterCutoffsAndLargerTolerancesWork := p065_l07

theorem p065_l23 :
    (∀ n : ℕ, ((n : ℝ) + 1) ^ 2 / (2 * (n + 1 : ℝ) ^ 2 + 1) =
      1 / (2 + 1 / (n + 1 : ℝ) ^ 2)) ∧
    Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => 2 + 1 / (n + 1 : ℝ) ^ 2) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => 1 / (2 + 1 / (n + 1 : ℝ) ^ 2)) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa only [div_pow, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using p063_l25.1.pow 2
  have h' : Tendsto (fun n : ℕ => 2 + 1 / (n + 1 : ℝ) ^ 2) atTop (𝓝 2) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (2 : ℝ))).add h
  refine ⟨?_, h, h', tendsto_const_nhds.div h' (by norm_num)⟩
  intro n
  field_simp

abbrev NormalizingTheQuadraticQuotient := p065_l23

theorem p066_l06 (x ε : ℝ) (he : 0 < ε) :
    |x ^ 2 / (2 * x ^ 2 + 1) - 1 / 2| < ε ↔ (1 / ε - 2) / 4 < x ^ 2 := by
  have h : x ^ 2 / (2 * x ^ 2 + 1) - 1 / 2 = -(1 / (4 * x ^ 2 + 2)) := by
    field_simp; ring
  rw [h, abs_neg, abs_of_pos (by positivity), one_div_lt (by positivity) he]
  constructor <;> intro h' <;> linarith

abbrev ExactQuadraticErrorCutoff := p066_l06

theorem p066_l19 (x ε : ℝ) (he : 0 < ε) (hx : 1 / (2 * √ε) < x) :
    |x ^ 2 / (2 * x ^ 2 + 1) - 1 / 2| < ε := by
  apply (p066_l06 x ε he).mpr
  have h₁ : 1 < x * (2 * √ε) := (div_lt_iff₀ (by positivity)).mp hx
  have h₂ : 1 < (x * (2 * √ε)) ^ 2 := by nlinarith [sq_nonneg (x * (2 * √ε) - 1)]
  rw [mul_pow, mul_pow, Real.sq_sqrt he.le] at h₂
  have h₃ : 1 / ε < 4 * x ^ 2 := (div_lt_iff₀ he).mpr (by linarith)
  linarith

abbrev ConvenientQuadraticErrorCutoff := p066_l19

theorem example_2_7 :
    Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ 2 / (2 * (n + 1 : ℝ) ^ 2 + 1))
      atTop (𝓝 (1 / 2)) := by
  apply (definition_2_6 _ _).mpr
  intro ε he
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * √ε))
  refine ⟨N, fun n hn => p066_l19 _ ε he ?_⟩
  linarith [show (N : ℝ) ≤ n by exact_mod_cast hn]

abbrev QuadraticQuotientByEpsilon := example_2_7

theorem p067_l15 (s : ℕ → ℝ) (L₁ L₂ ε : ℝ) (N₁ N₂ : ℕ)
    (h₁ : ∀ n ≥ N₁, |s n - L₁| < ε) (h₂ : ∀ n ≥ N₂, |s n - L₂| < ε) :
    |s (max N₁ N₂) - L₁| < ε ∧ |s (max N₁ N₂) - L₂| < ε ∧ |L₁ - L₂| < 2 * ε := by
  have h := h₁ _ (le_max_left N₁ N₂)
  have h' := h₂ _ (le_max_right N₁ N₂)
  refine ⟨h, h', ?_⟩
  have hd := dist_triangle L₁ (s (max N₁ N₂)) L₂
  rw [dist_comm L₁ (s (max N₁ N₂))] at hd
  simp only [Real.dist_eq] at hd
  linarith

abbrev CommonTailControlsDistanceBetweenCandidates := p067_l15

end Bruckner.ElementaryRealAnalysis.Chapter02
