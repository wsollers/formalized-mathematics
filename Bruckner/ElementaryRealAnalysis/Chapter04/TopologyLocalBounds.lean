import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Ring.Real

/-! ## §4.4 — Prescribing where local bounds fail -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set

/-- Exercise 4.4.8 uses a strict bound on a full interval, including its center. -/
def p260_l32 (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ y ∈ Ioo (x - ε) (x + ε), |f y| < M

abbrev BoundedAtPoint := p260_l32

theorem exercise_4_4_8_open (f : ℝ → ℝ) : IsOpen {x | BoundedAtPoint f x} := by
  apply Metric.isOpen_iff.mpr
  rintro x ⟨ε, hε, M, hM, h⟩
  refine ⟨ε, hε, ?_⟩
  rw [Real.ball_eq_Ioo]
  rintro y ⟨hleft, hright⟩
  obtain ⟨δ, hδ, hsub⟩ :=
    Metric.isOpen_iff.mp (isOpen_Ioo (a := x - ε) (b := x + ε)) y ⟨hleft, hright⟩
  rw [Real.ball_eq_Ioo] at hsub
  exact ⟨δ, hδ, M, hM, fun z hz => h z (hsub hz)⟩

abbrev LocallyBoundedPointsOpen := exercise_4_4_8_open

/-- The rational translates of distinct integer multiples of √2 cannot overlap. -/
private lemma uniqueLayer {n m : ℕ} {p q : ℚ}
    (h : (n : ℝ) * Real.sqrt 2 + p = (m : ℝ) * Real.sqrt 2 + q) : n = m := by
  by_contra hne
  have hnm : (n : ℚ) - m ≠ 0 := sub_ne_zero.mpr (fun e => hne (Nat.cast_injective e))
  apply (irrational_sqrt_two.ratCast_mul hnm).ne_rat (q - p)
  rw [Rat.cast_sub, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast, sub_mul]
  linarith only [h]

/-- Use height `n` on the dense layer `n√2 + ℚ`, but only within `1/(n+1)`
of the given set. High layers therefore vanish locally off the set. -/
theorem exercise_4_4_8 (E : Set ℝ) (hE : IsClosed E) :
    ∃ f : ℝ → ℝ, {x | ¬ BoundedAtPoint f x} = E := by
  classical
  let P (y : ℝ) (n : ℕ) :=
    (∃ q : ℚ, y = (n : ℝ) * Real.sqrt 2 + q) ∧
    ∃ z ∈ E, |y - z| < 1 / ((n : ℝ) + 1)
  let f (y : ℝ) : ℝ := if h : ∃ n, P y n then (h.choose : ℝ) else 0
  have height (y : ℝ) (n : ℕ) (hy : P y n) : f y = n := by
    have hex : ∃ m, P y m := ⟨n, hy⟩
    obtain ⟨p, hp⟩ := hex.choose_spec.1
    obtain ⟨q, hq⟩ := hy.1
    dsimp only [f]
    rw [dif_pos hex, uniqueLayer (hp.symm.trans hq)]
  refine ⟨f, ?_⟩
  ext x
  change (¬ BoundedAtPoint f x) ↔ x ∈ E
  constructor
  · intro h
    by_contra hx
    apply h
    obtain ⟨δ, hδ, hoff⟩ := Metric.isOpen_iff.mp hE.isOpen_compl x hx
    rw [Real.ball_eq_Ioo] at hoff
    have hd : 0 < δ / 2 := by positivity
    refine ⟨δ / 2, hd, 1 / (δ / 2), by positivity, ?_⟩
    rintro y ⟨hl, hr⟩
    dsimp only [f]
    split
    · rename_i hy
      obtain ⟨z, hz, hdist⟩ := hy.choose_spec.2
      have hsep : δ / 2 ≤ |y - z| := by
        apply le_of_not_gt
        intro hclose
        obtain ⟨hl', hr'⟩ := abs_lt.mp hclose
        exact hoff (show z ∈ Ioo (x - δ) (x + δ) from
          ⟨by linarith only [hl, hr'], by linarith only [hr, hl']⟩) hz
      have hu := (lt_one_div hd (show 0 < (hy.choose : ℝ) + 1 by positivity)).mp
        (hsep.trans_lt hdist)
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      linarith only [hu]
    · rw [abs_zero]
      positivity
  · rintro hx ⟨ε, hε, M, _, hb⟩
    obtain ⟨n, hn⟩ := exists_nat_gt M
    let r := min ε (1 / ((n : ℝ) + 1))
    have hr : 0 < r := lt_min hε (by positivity)
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn
      (show x - (n : ℝ) * Real.sqrt 2 < x + r - (n : ℝ) * Real.sqrt 2 by linarith)
    let y := (n : ℝ) * Real.sqrt 2 + (q : ℝ)
    have hl : x < y := by dsimp only [y]; linarith only [hq]
    have hu : y - x < r := by dsimp only [y]; linarith only [hq']
    obtain ⟨hu₁, hu₂⟩ := lt_min_iff.mp hu
    have hy : P y n :=
      ⟨⟨q, rfl⟩, x, hx, by rw [abs_of_pos (sub_pos.mpr hl)]; exact hu₂⟩
    have hb' := hb y ⟨by linarith only [hl, hε], by linarith only [hu₁]⟩
    rw [height y n hy, abs_of_nonneg (Nat.cast_nonneg _)] at hb'
    exact hn.not_ge hb'.le

abbrev ClosedSetIsExactLocalUnboundednessLocus := exercise_4_4_8

end Bruckner.ElementaryRealAnalysis.Chapter04
