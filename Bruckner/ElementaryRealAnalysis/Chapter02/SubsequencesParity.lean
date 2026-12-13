import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # §2.11 · Parity and successive averages (PDF 104)

The two tails in Exercises 15 and 16 start at positions 2 and 3.
Exercise 17 instead uses positions 2 and 1.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology

private theorem parityLimit (s : ℕ → ℝ) (F : Filter ℝ)
    (he : Tendsto (fun n => s (2 * n + 1)) atTop F)
    (ho : Tendsto (fun n => s (2 * n + 2)) atTop F) : Tendsto s atTop F := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro S hS
  obtain ⟨a, ha⟩ := eventually_atTop.mp (he.eventually_mem hS)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (ho.eventually_mem hS)
  refine eventually_atTop.mpr ⟨2 * (a + b) + 2, ?_⟩
  intro n hn
  by_cases h : n % 2 = 0
  · have hi := hb (n / 2 - 1) (by omega)
    rwa [show 2 * (n / 2 - 1) + 2 = n by omega] at hi
  · have hi := ha (n / 2) (by omega)
    rwa [show 2 * (n / 2) + 1 = n by omega] at hi

theorem exercise_2_11_15 (s : ℕ → ℝ) (l : ℝ)
    (he : Tendsto (fun n => s (2 * n + 1)) atTop (𝓝 l))
    (ho : Tendsto (fun n => s (2 * n + 2)) atTop (𝓝 l)) : Tendsto s atTop (𝓝 l) := by
  exact parityLimit s _ he ho

abbrev CombineFiniteParityLimits := exercise_2_11_15

theorem exercise_2_11_16 (s : ℕ → ℝ)
    (he : Tendsto (fun n => s (2 * n + 1)) atTop atTop)
    (ho : Tendsto (fun n => s (2 * n + 2)) atTop atTop) : Tendsto s atTop atTop := by
  exact parityLimit s _ he ho

abbrev CombineInfiniteParityLimits := exercise_2_11_16

noncomputable def successiveAverages (a b : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | n + 2 => (successiveAverages a b n + successiveAverages a b (n + 1)) / 2

private theorem averageFormula (a b : ℝ) (n : ℕ) :
    successiveAverages a b n =
      (a + 2 * b) / 3 + (2 * (a - b) / 3) * (-1 / 2 : ℝ) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [successiveAverages, pow_zero]; ring
  | one => rw [successiveAverages, pow_one]; ring
  | more n h₀ h₁ =>
    rw [successiveAverages, h₀, h₁]
    simp only [pow_succ]
    ring

private theorem parityAverageMono (l c : ℝ) :
    let u (n : ℕ) := l + c * (1 / 4 : ℝ) ^ n
    Monotone u ∨ Antitone u := by
  intro u
  have hp : Antitone (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
    pow_right_anti₀ (by norm_num) (by norm_num)
  rcases le_total c 0 with hc | hc
  · left
    intro i j hij
    unfold u
    linarith [mul_le_mul_of_nonpos_left (hp hij) hc]
  · right
    intro i j hij
    unfold u
    linarith [mul_le_mul_of_nonneg_left (hp hij) hc]

theorem exercise_2_11_17 (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) :
    let s := successiveAverages a b
    let e (n : ℕ) := s (2 * n + 1)
    let o (n : ℕ) := s (2 * n)
    let l := (a + 2 * b) / 3
    (Monotone e ∨ Antitone e) ∧ (Monotone o ∨ Antitone o) ∧
      Tendsto e atTop (𝓝 l) ∧ Tendsto o atTop (𝓝 l) ∧ Tendsto s atTop (𝓝 l) := by
  intro s e o l
  let c := 2 * (a - b) / 3
  have h : Tendsto s atTop (𝓝 l) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(-1 / 2 : ℝ)| < 1)
    have hs : s = fun n => l + c * (-1 / 2 : ℝ) ^ n := funext (averageFormula a b)
    rw [hs]
    simpa only [mul_zero, add_zero, l, c] using
      (tendsto_const_nhds (x := l)).add (ht.const_mul c)
  have he : StrictMono (fun n : ℕ => 2 * n + 1) := fun _ _ h => by dsimp only; omega
  have ho : StrictMono (fun n : ℕ => 2 * n) := fun _ _ h => by dsimp only; omega
  refine ⟨?_, ?_, h.comp he.tendsto_atTop, h.comp ho.tendsto_atTop, h⟩
  · have heq : e = fun n => l + (c * (-1 / 2)) * (1 / 4 : ℝ) ^ n := by
      funext n
      unfold e s
      rw [averageFormula, pow_succ, pow_mul, show (-1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
      unfold l c
      ring
    rw [heq]
    exact parityAverageMono _ _
  · have heq : o = fun n => l + c * (1 / 4 : ℝ) ^ n := by
      funext n
      unfold o s
      rw [averageFormula, pow_mul, show (-1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    rw [heq]
    exact parityAverageMono _ _

abbrev SuccessiveAveragesParityAndLimit := exercise_2_11_17

end Bruckner.ElementaryRealAnalysis.Chapter02
