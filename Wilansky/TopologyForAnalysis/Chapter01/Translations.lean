import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Wilansky.TopologyForAnalysis.Chapter01.Cardinalities

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter01
open Set

theorem problem_1_2_208_hint {members : Set ℝ} (small : members.Countable) :
    (image2 (· - ·) (range ((↑) : ℚ → ℝ)) members).Countable :=
  (countable_range ((↑) : ℚ → ℝ)).image2 small (· - ·)
abbrev ForbiddenShiftsCountable := @problem_1_2_208_hint

theorem problem_1_2_208 {members : Set ℝ} (small : members.Countable) :
    ∃ shift : ℝ, ∀ x ∈ members, Irrational (x + shift) := by
  let forbidden := image2 (· - ·) (range ((↑) : ℚ → ℝ)) members
  have proper : forbidden ≠ univ := by
    intro all
    have countable : forbidden.Countable := problem_1_2_208_hint small
    rw [all] at countable
    exact Cardinal.not_countable_real countable
  obtain ⟨shift, allowed⟩ := (ne_univ_iff_exists_notMem forbidden).mp proper
  refine ⟨shift, ?_⟩
  rintro x belongs ⟨rational, equal⟩
  exact allowed ⟨(rational : ℝ), ⟨rational, rfl⟩, x, belongs, by rw [equal]; abel⟩
abbrev ShiftIntoIrrationals := @problem_1_2_208

abbrev p027_l21 := ℕ+ → ℝ
abbrev RealSequences := p027_l21
def p027_l21_irrational : Set RealSequences := {seq | ∀ n, seq n ∈ IrrationalNumbers}
abbrev IrrationalSequences := p027_l21_irrational

theorem problem_1_2_209_hint {family : Set RealSequences} (small : family.Countable)
    (n : ℕ+) : ((fun seq : RealSequences => seq n) '' family).Countable :=
  small.image _
abbrev CountableCoordinateValues := @problem_1_2_209_hint

theorem problem_1_2_209 {family : Set RealSequences} (small : family.Countable) :
    ∃ shift : RealSequences, ∀ seq ∈ family, seq + shift ∈ IrrationalSequences := by
  choose shift valid using fun n => problem_1_2_208 (problem_1_2_209_hint small n)
  exact ⟨shift, fun seq belongs n => valid n (seq n) ⟨seq, belongs, rfl⟩⟩
abbrev ShiftSequencesIntoIrrationals := @problem_1_2_209

end Wilansky.TopologyForAnalysis.Chapter01
