import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set

variable {Y : Type*} [NormedAddCommGroup Y] (g : ℝ → Y) (C : ℝ)

-- PDF 91:28–36. Use the real parameter on the straight segment.
-- The lengths of two adjacent parameter intervals add.
theorem p091_l28 {a b c : ℝ}
    (left : ‖g b - g a‖ ≤ C * (b - a)) (right : ‖g c - g b‖ ≤ C * (c - b)) :
    ‖g c - g a‖ ≤ C * (c - a) := by
  calc
    _ ≤ ‖g c - g b‖ + ‖g b - g a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * (c - b) + C * (b - a) := add_le_add right left
    _ = _ := by rw [← mul_add, sub_add_sub_cancel]

-- Keep a failing half at every bisection. The only property needed
-- of the bound is that estimates on adjacent pieces combine. The
-- supremum of the increasing left endpoints lies in every interval.
theorem bisectFailingIncrements (B : ℝ → ℝ → ℝ)
    (join : ∀ l m r, ‖g m - g l‖ ≤ B l m → ‖g r - g m‖ ≤ B m r → ‖g r - g l‖ ≤ B l r)
    {a b : ℝ} (ordered : a ≤ b)
    (failure : B a b < ‖g b - g a‖) :
    ∃ (u v : ℕ → ℝ) (z : ℝ), z ∈ Icc a b ∧
      u 0 = a ∧ v 0 = b ∧ Monotone u ∧ Antitone v ∧
      (∀ n, v n - u n = (b - a) * (1/2 : ℝ) ^ n) ∧
      Tendsto u atTop (𝓝 z) ∧ Tendsto v atTop (𝓝 z) ∧
      ∀ n, u n ≤ z ∧ z ≤ v n ∧ B (u n) (v n) < ‖g (v n) - g (u n)‖ := by
  let Bad := {p : ℝ × ℝ // p.1 ≤ p.2 ∧ B p.1 p.2 < ‖g p.2 - g p.1‖}
  have bisect (p : Bad) : ∃ q : Bad, p.val.1 ≤ q.val.1 ∧ q.val.2 ≤ p.val.2 ∧
      q.val.2 - q.val.1 = (p.val.2 - p.val.1) * (1/2) := by
    obtain ⟨⟨l,r⟩, order, fails⟩ := p
    dsimp only at order fails ⊢
    let m := (l + r) / 2
    have lm : l ≤ m := by
      unfold m
      linarith
    have mr : m ≤ r := by
      unfold m
      linarith
    by_cases left : B l m < ‖g m - g l‖
    · refine ⟨⟨(l,m), lm, left⟩, le_rfl, mr, ?_⟩
      change m - l = _
      unfold m
      ring
    · have right : B m r < ‖g r - g m‖ :=
        lt_of_not_ge fun bound => fails.not_ge (join l m r (le_of_not_gt left) bound)
      refine ⟨⟨(m,r), mr, right⟩, lm, le_rfl, ?_⟩
      change r - m = _
      unfold m
      ring
  choose half nested using bisect
  let intervals : ℕ → Bad := Nat.rec ⟨(a,b), ordered, failure⟩ fun _ p => half p
  let u := fun n => (intervals n).val.1
  let v := fun n => (intervals n).val.2
  have increasing : Monotone u := monotone_nat_of_le_succ fun n => (nested (intervals n)).1
  have decreasing : Antitone v := antitone_nat_of_succ_le fun n => (nested (intervals n)).2.1
  have between (i j : ℕ) : u i ≤ v j := by
    rcases le_total i j with le | ge
    · exact (increasing le).trans (intervals j).property.1
    · exact (intervals i).property.1.trans (decreasing ge)
  let z := sSup (range u)
  have upper (n : ℕ) : z ≤ v n :=
    csSup_le (range_nonempty u) (by rintro _ ⟨i, rfl⟩; exact between i n)
  have bounded : BddAbove (range u) :=
    ⟨v 0, by rintro _ ⟨i, rfl⟩; exact between i 0⟩
  have lower (n : ℕ) : u n ≤ z := le_csSup bounded (mem_range_self n)
  have lengths (n : ℕ) : v n - u n = (b - a) * (1/2 : ℝ) ^ n := by
    induction n with
    | zero =>
      rw [pow_zero, mul_one]
      rfl
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ← ih]
      exact (nested (intervals n)).2.2
  have leftLimit : Tendsto u atTop (𝓝 z) := tendsto_atTop_ciSup increasing bounded
  have shrink : Tendsto (fun n : ℕ => (b - a) * (1/2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul (b-a)
  have rightLimit : Tendsto v atTop (𝓝 z) := by
    have sum := shrink.add leftLimit
    rw [zero_add] at sum
    exact sum.congr fun n => by rw [← lengths, sub_add_cancel]
  exact ⟨u, v, z, ⟨lower 0, upper 0⟩, rfl, rfl, increasing, decreasing, lengths,
    leftLimit, rightLimit,
    fun n => ⟨lower n, upper n, (intervals n).property.2⟩⟩

-- PDF 91:37–40. Keep a failing half at every bisection. The
-- supremum of the increasing left endpoints lies in every interval.
theorem p091_l37 {a b : ℝ} (ordered : a ≤ b)
    (failure : C * (b - a) < ‖g b - g a‖) :
    ∃ (u v : ℕ → ℝ) (z : ℝ), z ∈ Icc a b ∧
      u 0 = a ∧ v 0 = b ∧ Monotone u ∧ Antitone v ∧
      (∀ n, v n - u n = (b - a) * (1/2 : ℝ) ^ n) ∧
      Tendsto u atTop (𝓝 z) ∧ Tendsto v atTop (𝓝 z) ∧
      ∀ n, u n ≤ z ∧ z ≤ v n ∧ C * (v n - u n) < ‖g (v n) - g (u n)‖ := by
  exact bisectFailingIncrements g (fun l r => C * (r - l))
    (fun _ _ _ => p091_l28 g C) ordered failure

-- PDF 91:40–45. Split each interval at z. At least one endpoint
-- still violates the estimate with z as the other endpoint.
theorem formula_10_49 {a b : ℝ} (ordered : a ≤ b)
    (failure : C * (b - a) < ‖g b - g a‖) :
    ∃ z ∈ Icc a b, ∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 z) ∧
      (∀ n, w n ∈ Icc a b) ∧ ∀ n, C * |w n - z| < ‖g (w n) - g z‖ := by
  obtain ⟨u, v, z, inside, first, last, increasing, decreasing, _, leftLimit, rightLimit, intervals⟩ :=
    p091_l37 g C ordered failure
  have endpoint (n : ℕ) : ∃ t ∈ Icc (u n) (v n), C * |t - z| < ‖g t - g z‖ := by
    obtain ⟨left, right, fails⟩ := intervals n
    by_cases first : C * (z - u n) < ‖g z - g (u n)‖
    · refine ⟨u n, left_mem_Icc.mpr (left.trans right), ?_⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr left), norm_sub_rev]
      exact first
    · refine ⟨v n, right_mem_Icc.mpr (left.trans right), ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr right)]
      exact lt_of_not_ge fun bound => fails.not_ge (p091_l28 g C (le_of_not_gt first) bound)
  choose w bounds bad using endpoint
  refine ⟨z, inside, w, tendsto_of_tendsto_of_tendsto_of_le_of_le leftLimit rightLimit
    (fun n => (bounds n).1) (fun n => (bounds n).2), ?_, bad⟩
  intro n
  rw [← first, ← last]
  exact ⟨(increasing (Nat.zero_le n)).trans (bounds n).1,
    (bounds n).2.trans (decreasing (Nat.zero_le n))⟩

abbrev FailingIncrementsAtOnePoint := @formula_10_49
abbrev AdjacentIncrementBounds := @p091_l28
abbrev NestedFailingIntervals := @p091_l37

end
end Zorich.MathematicalAnalysis2.Chapter10
