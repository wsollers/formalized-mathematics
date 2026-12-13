import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Choose
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! §2.14.11 (PDF 118) and Note 28 (PDF 123).
The right branch of the Newton map has a continuous inverse on the whole line.
For a cycle of length greater than one, exactly one point will lie below 1. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Set Function Filter
open scoped Topology

def p123_l13 (x : ℕ → ℝ) (p : ℕ) : Prop :=
  IsLeast {q : ℕ | 0 < q ∧ ∀ n, x (n + q) = x n} p

abbrev LeastSequencePeriod := p123_l13

theorem note_2_14_11 (x : ℕ → ℝ) (p : ℕ) (h : p123_l13 x p) (n k : ℕ) :
    x (n + k * p) = x n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, h.1.2, ih]

abbrev LeastPeriodRepeatsAtAllMultiples := note_2_14_11

noncomputable section

private def cubic214 (t : ℝ) := t ^ 3 - 3 * t + 3
private def step214 (t : ℝ) := t - cubic214 t / deriv cubic214 t

private theorem cubic214_deriv (t : ℝ) : deriv cubic214 t = 3 * t ^ 2 - 3 := by
  have h := ((hasDerivAt_pow 3 t).sub ((hasDerivAt_id' t).const_mul 3)).add_const 3
  unfold cubic214
  simpa only [Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, mul_one] using h.deriv

private theorem step214_eq (t : ℝ) (ht : 3 * t ^ 2 - 3 ≠ 0) :
    step214 t = (2 * t ^ 3 - 3) / (3 * t ^ 2 - 3) := by
  rw [step214, cubic214_deriv, cubic214]
  apply (eq_div_iff ht).2
  rw [sub_mul, div_mul_cancel₀ _ ht]
  ring

private theorem right214_pos {x : ℝ} (hx : 1 < x) : 0 < 3 * x ^ 2 - 3 := by
  nlinarith

private theorem step214_strict : StrictMonoOn step214 (Ioi (1 : ℝ)) := by
  intro x hx y hy hxy
  have h₁ := right214_pos hx
  have h₂ := right214_pos hy
  rw [step214_eq x h₁.ne', step214_eq y h₂.ne', div_lt_div_iff₀ h₁ h₂, ← sub_pos]
  have hu : 0 < x - 1 := sub_pos.mpr hx
  have hv : 0 < y - 1 := sub_pos.mpr hy
  have hd := sub_pos.mpr hxy
  have he : (2 * y ^ 3 - 3) * (3 * x ^ 2 - 3) - (2 * x ^ 3 - 3) * (3 * y ^ 2 - 3) =
      3 * (y - x) * (2 + (x - 1) + (y - 1) + 6 * (x - 1) * (y - 1) +
        4 * (x - 1) ^ 2 * (y - 1) + 4 * (x - 1) * (y - 1) ^ 2 +
        2 * (x - 1) ^ 2 * (y - 1) ^ 2) := by ring
  rw [he]
  positivity

private theorem step214_surj (y : ℝ) : ∃ t, 1 < t ∧ step214 t = y := by
  let F : ℝ → ℝ := fun t => 2 * t ^ 3 - 3 - y * (3 * t ^ 2 - 3)
  let b := 3 + 2 * |y|
  have hb : 3 ≤ b := by unfold b; linarith [abs_nonneg y]
  have hby : 2 * y ≤ b := by unfold b; linarith [le_abs_self y]
  have hf : 0 ≤ F b := by
    have h₁ : 0 < 3 * b ^ 2 - 3 := right214_pos (by linarith)
    have h₂ := mul_le_mul_of_nonneg_right hby h₁.le
    have h₃ : 0 ≤ b ^ 3 := pow_nonneg (by linarith) _
    unfold F
    linarith
  have hc : Continuous F := by unfold F; fun_prop
  have ha : F 1 < 0 := by norm_num [F]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show 1 ≤ b by linarith)
    hc.continuousOn (show (0 : ℝ) ∈ Icc (F 1) (F b) from ⟨ha.le, hf⟩)
  have hp : 1 < t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith)
  have hn := (right214_pos hp).ne'
  refine ⟨t, hp, ?_⟩
  rw [step214_eq t hn, div_eq_iff hn]
  exact sub_eq_zero.mp he

private theorem step214_inverse :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ y, 1 < g y) ∧ LeftInverse step214 g := by
  choose g hg hi using step214_surj
  have hm : StrictMono g := by
    intro a b hab
    by_contra! h
    have he := step214_strict.monotoneOn (hg b) (hg a) h
    rw [hi, hi] at he
    exact hab.not_ge he
  refine ⟨g, continuous_iff_continuousAt.mpr (fun a => ?_), hg, hi⟩
  apply (hm.strictMonoOn univ).continuousAt_of_image_mem_nhds univ_mem
  refine mem_of_superset (Ioi_mem_nhds (hg a)) ?_
  intro t ht
  exact ⟨step214 t, mem_univ _, step214_strict.injOn (hg (step214 t)) ht (hi (step214 t))⟩

private theorem step214_cycle (p : ℕ) (hp : 0 < p) :
    ∃ θ : ℝ, step214^[p] θ = θ ∧
      (∀ j, 0 < j → j < p → step214^[j] θ ≠ θ) ∧
      (∀ j, j < p → deriv cubic214 (step214^[j] θ) ≠ 0) := by
  match p with
  | 0 => omega
  | 1 =>
    have hc : Continuous cubic214 := by unfold cubic214; fun_prop
    obtain ⟨θ, ht, he⟩ := intermediate_value_Icc (show (-3 : ℝ) ≤ -2 by norm_num)
      hc.continuousOn (show (0 : ℝ) ∈ Icc (cubic214 (-3)) (cubic214 (-2)) by
        constructor <;> norm_num [cubic214])
    refine ⟨θ, by simp [step214, he], by intros; omega, ?_⟩
    intro j hj
    rw [show j = 0 by omega, iterate_zero_apply, cubic214_deriv]
    nlinarith [ht.2]
  | k + 2 =>
    obtain ⟨g, hc, hg, hi⟩ := step214_inverse
    let F : ℝ → ℝ := fun t => 2 * t ^ 3 - 3 - g^[k + 1] t * (3 * t ^ 2 - 3)
    have h₀ : 0 < F 0 := by
      unfold F
      rw [iterate_succ_apply']
      linarith [hg (g^[k] 0)]
    have h₁ : F 1 < 0 := by norm_num [F]
    have hF : Continuous F := by
      have hcont := hc.iterate (k + 1)
      unfold F
      fun_prop
    obtain ⟨θ, ht, he⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
      hF.continuousOn (show (0 : ℝ) ∈ Icc (F 1) (F 0) from ⟨h₁.le, h₀.le⟩)
    have ht' : θ < 1 := lt_of_le_of_ne ht.2 (by rintro rfl; linarith)
    have hn : 3 * θ ^ 2 - 3 ≠ 0 := by nlinarith [ht.1]
    have hθ : step214 θ = g^[k + 1] θ := by
      rw [step214_eq θ hn, div_eq_iff hn]
      exact sub_eq_zero.mp he
    have hlarge (j : ℕ) (hj : 0 < j) (hj' : j < k + 2) : 1 < step214^[j] θ := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [iterate_succ_apply, hθ, show k + 1 = i + (k - i + 1) by omega,
        iterate_add_apply, hi.iterate i _, iterate_succ_apply']
      exact hg _
    refine ⟨θ, ?_, fun j hj hj' => (ht'.trans (hlarge j hj hj')).ne', ?_⟩
    · rw [iterate_succ_apply, hθ]
      exact hi.iterate (k + 1) θ
    · intro j hj
      rw [cubic214_deriv]
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact hn
      · exact (right214_pos (hlarge j hpos hj)).ne'

theorem exercise_2_14_11 (p : ℕ) (hp : 0 < p) :
    let f : ℝ → ℝ := fun t => t ^ 3 - 3 * t + 3
    ∃ θ : ℝ, ∃ x : ℕ → ℝ, x 0 = θ ∧
      (∀ n, deriv f (x n) ≠ 0 ∧ x (n + 1) = x n - f (x n) / deriv f (x n)) ∧
      p123_l13 x p := by
  obtain ⟨θ, he, hmin, hder⟩ := step214_cycle p hp
  let x := fun n : ℕ => step214^[n] θ
  have hper (n : ℕ) : x (n + p) = x n := by
    unfold x
    rw [iterate_add_apply, he]
  refine ⟨θ, x, rfl, fun n => ⟨?_, iterate_succ_apply' step214 n θ⟩, ⟨hp, hper⟩, ?_⟩
  · change deriv cubic214 (x n) ≠ 0
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < p
      · exact hder n hn
      rw [show n = (n - p) + p by omega, hper]
      exact ih (n - p) (by omega)
  · rintro q ⟨hq, h⟩
    by_contra! hlt
    exact hmin q hq hlt (by simpa [x] using h 0)

abbrev CubicNewtonHasEveryLeastPeriod := exercise_2_14_11

end

end Bruckner.ElementaryRealAnalysis.Chapter02
