import Copson.MetricSpaces.Chapter05.Criteria
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

noncomputable section
open Set Filter Topology
namespace Copson.MetricSpaces.Chapter05

open Classical in
def halve (A : Set ℝ) (ends : ℝ × ℝ) : ℝ × ℝ :=
  let middle := (ends.1 + ends.2) / 2
  if middle ∈ A then (middle, ends.2) else (ends.1, middle)

def p073_l31 (A : Set ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 => halve A (p073_l31 A a b n)
abbrev Bisection := p073_l31

variable {a b : ℝ} {A B : Set ℝ}

lemma nestedStep (A : Set ℝ) {ends : ℝ × ℝ} (ordered : ends.1 ≤ ends.2) :
    ends.1 ≤ (halve A ends).1 ∧ (halve A ends).1 ≤ (halve A ends).2 ∧
      (halve A ends).2 ≤ ends.2 := by
  simp only [halve]
  split <;> exact ⟨by linarith, by linarith, by linarith⟩

lemma endsOrdered (A : Set ℝ) (ordered : a ≤ b) (n : ℕ) :
    (Bisection A a b n).1 ≤ (Bisection A a b n).2 := by
  induction n with
  | zero => exact ordered
  | succ n previous => exact (nestedStep A previous).2.1

-- The book says "strictly" when it means it, so "increasing" here is weak.
theorem p074_l04_counterexample :
    ¬ StrictMono (fun n => (Bisection (Iio 0) (-1) 1 n).1) := by
  intro strict
  have first := strict (show (0 : ℕ) < 1 by decide)
  norm_num [Bisection, p073_l31, halve] at first
abbrev LowerEndpointCanRepeat := p074_l04_counterexample

theorem p074_l05_counterexample :
    ¬ StrictAnti (fun n => (Bisection (Iic 0) (-1) 1 n).2) := by
  intro strict
  have first := strict (show (0 : ℕ) < 1 by decide)
  norm_num [Bisection, p073_l31, halve] at first
abbrev UpperEndpointCanRepeat := p074_l05_counterexample

theorem p074_l04 (A : Set ℝ) (ordered : a ≤ b) :
    Monotone (fun n => (Bisection A a b n).1) ∧ ∀ n, (Bisection A a b n).1 ∈ Icc a b := by
  have increasing : Monotone (fun n => (Bisection A a b n).1) :=
    monotone_nat_of_le_succ fun n => (nestedStep A (endsOrdered A ordered n)).1
  have decreasing : Antitone (fun n => (Bisection A a b n).2) :=
    antitone_nat_of_succ_le fun n => (nestedStep A (endsOrdered A ordered n)).2.2
  exact ⟨increasing, fun n => ⟨increasing (Nat.zero_le n),
    (endsOrdered A ordered n).trans (decreasing (Nat.zero_le n))⟩⟩
abbrev LowerEndpointsBoundedNondecreasing := @p074_l04

theorem p074_l05 (A : Set ℝ) (ordered : a ≤ b) :
    Antitone (fun n => (Bisection A a b n).2) ∧ ∀ n, (Bisection A a b n).2 ∈ Icc a b := by
  have decreasing : Antitone (fun n => (Bisection A a b n).2) :=
    antitone_nat_of_succ_le fun n => (nestedStep A (endsOrdered A ordered n)).2.2
  exact ⟨decreasing, fun n => ⟨((p074_l04 A ordered).2 n).1.trans (endsOrdered A ordered n),
    decreasing (Nat.zero_le n)⟩⟩
abbrev UpperEndpointsBoundedNonincreasing := @p074_l05

theorem p074_l06 (A : Set ℝ) (a b : ℝ) (n : ℕ) :
    (Bisection A a b n).2 - (Bisection A a b n).1 = (b - a) / 2 ^ n := by
  induction n with
  | zero => simp [Bisection, p073_l31]
  | succ n previous =>
    rw [pow_succ, div_mul_eq_div_div, ← previous]
    change (halve A (Bisection A a b n)).2 - (halve A (Bisection A a b n)).1 = _
    simp only [halve]
    split <;> ring
abbrev BisectionLength := p074_l06

theorem p074_l07 (cover : (univ : Set ℝ) = A ∪ B) (first : a ∈ A) (second : b ∈ B) (n : ℕ) :
    (Bisection A a b n).1 ∈ A ∧ (Bisection A a b n).2 ∈ B := by
  induction n with
  | zero => exact ⟨first, second⟩
  | succ n previous =>
    change (halve A (Bisection A a b n)).1 ∈ A ∧ (halve A (Bisection A a b n)).2 ∈ B
    simp only [halve]
    split
    · exact ⟨by assumption, previous.2⟩
    · rename_i outside
      exact ⟨previous.1, (show ((Bisection A a b n).1 + (Bisection A a b n).2) / 2 ∈ A ∪ B
        by rw [← cover]; trivial).resolve_left outside⟩
abbrev EndpointMembershipPersists := @p074_l07

theorem p074_l08 (A : Set ℝ) (ordered : a ≤ b) :
    ∃ c, Tendsto (fun n => (Bisection A a b n).1) atTop (𝓝 c) ∧
      Tendsto (fun n => (Bisection A a b n).2) atTop (𝓝 c) := by
  obtain ⟨increasing, bounds⟩ := p074_l04 A ordered
  have converges := tendsto_atTop_ciSup increasing
    (show BddAbove (range fun n => (Bisection A a b n).1) from
      ⟨b, by rintro _ ⟨n, rfl⟩; exact (bounds n).2⟩)
  have shrinking : Tendsto (fun n => (Bisection A a b n).2 - (Bisection A a b n).1)
      atTop (𝓝 0) := by
    simp_rw [p074_l06, div_eq_mul_inv, ← inv_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
      (by norm_num)).const_mul (b - a)
  exact ⟨_, converges, by simpa using shrinking.add converges⟩
abbrev CommonBisectionLimit := @p074_l08

theorem p074_l09 (closedA : IsClosed A) (closedB : IsClosed B) (cover : (univ : Set ℝ) = A ∪ B)
    (first : a ∈ A) (second : b ∈ B) (ordered : a ≤ b) : (A ∩ B).Nonempty := by
  obtain ⟨c, lower, upper⟩ := p074_l08 A ordered
  exact ⟨c, closedA.mem_of_tendsto lower (Eventually.of_forall fun n =>
    (p074_l07 cover first second n).1), closedB.mem_of_tendsto upper (Eventually.of_forall fun n =>
    (p074_l07 cover first second n).2)⟩
abbrev ClosedCoverMeetsAtLimit := @p074_l09

theorem p073_l30 : ConnectedSpace ℝ := by
  apply connectedSpace_iff_univ.mpr
  refine ⟨univ_nonempty, ?_⟩
  by_contra disconnected
  obtain ⟨A, B, first, second, ⟨a, left⟩, ⟨b, right⟩, disjoint, cover⟩ :=
    (p069_l02 ℝ).mp disconnected
  rcases le_total a b with forward | backward
  · exact (p074_l09 first.isClosed second.isClosed cover left right forward).ne_empty disjoint.inter_eq
  · exact (p074_l09 second.isClosed first.isClosed (cover.trans (union_comm _ _)) right left
      backward).ne_empty disjoint.symm.inter_eq
abbrev RealLineConnected := p073_l30

end Copson.MetricSpaces.Chapter05
