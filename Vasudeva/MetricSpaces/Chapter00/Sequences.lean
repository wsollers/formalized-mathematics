import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter00
open Set Filter Topology

-- Lean index n denotes the (n+1)-st term.
abbrev p013_l33 := ℕ → ℝ
abbrev RealSequence := p013_l33

theorem p013_l36 (x : RealSequence) (limit : ℝ) :
    Tendsto x atTop (𝓝 limit) ↔ ∀ ε > 0, ∃ start, ∀ n ≥ start, |x n - limit| < ε := by
  simp only [Metric.tendsto_atTop, Real.dist_eq]
abbrev SequenceLimitCriterion := p013_l36

theorem p013_l38 {x : RealSequence} {first second : ℝ}
    (one : Tendsto x atTop (𝓝 first)) (two : Tendsto x atTop (𝓝 second)) :
    first = second := tendsto_nhds_unique one two
abbrev UniqueSequenceLimit := @p013_l38

def p014_l02 (x : RealSequence) := ∃ limit, Tendsto x atTop (𝓝 limit)
abbrev Converges := p014_l02

theorem p014_l03 (x : RealSequence) :
    (Monotone x ∨ Antitone x) ↔ (∀ n, x n ≤ x (n+1)) ∨ (∀ n, x (n+1) ≤ x n) :=
  or_congr ⟨fun increasing n => increasing (Nat.le_succ n), monotone_nat_of_le_succ⟩
    ⟨fun decreasing n => decreasing (Nat.le_succ n), antitone_nat_of_succ_le⟩
abbrev WeakMonotonicity := p014_l03

def p014_l07 (x : RealSequence) := ∃ M > 0, ∀ n, |x n| ≤ M
abbrev BoundedTerms := p014_l07

private theorem rangeBounds {x : RealSequence} :
    BoundedTerms x ↔ BddAbove (range x) ∧ BddBelow (range x) := by
  constructor
  · rintro ⟨M, _, bound⟩
    refine ⟨⟨M, ?_⟩, ⟨-M, ?_⟩⟩
    · rintro _ ⟨n, rfl⟩
      exact (abs_le.mp (bound n)).2
    · rintro _ ⟨n, rfl⟩
      exact (abs_le.mp (bound n)).1
  · rintro ⟨⟨upper, above⟩, lower, below⟩
    refine ⟨max 1 (max upper (-lower)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro n
    apply abs_le.mpr
    have large := le_max_right (1 : ℝ) (max upper (-lower))
    exact ⟨(neg_le.mpr ((le_max_right upper (-lower)).trans large)).trans
      (below (mem_range_self n)), (above (mem_range_self n)).trans
      ((le_max_left upper (-lower)).trans large)⟩

theorem proposition_0_4_1 {x : RealSequence} (ordered : Monotone x ∨ Antitone x) :
    Converges x ↔ BoundedTerms x := by
  rw [rangeBounds]
  constructor
  · rintro ⟨_, tends⟩
    exact ⟨tends.bddAbove_range, tends.bddBelow_range⟩
  · rintro ⟨above, below⟩
    rcases ordered with increasing | decreasing
    · exact ⟨_, tendsto_atTop_ciSup increasing above⟩
    · exact ⟨_, tendsto_atTop_ciInf decreasing below⟩
abbrev MonotoneConvergenceTest := @proposition_0_4_1

def p014_l12 (x y : RealSequence) := ∃ index : ℕ → ℕ, StrictMono index ∧ y = x ∘ index
abbrev IsSubsequence := p014_l12

theorem proposition_0_4_2 {x : RealSequence} (bounded : BoundedTerms x) :
    ∃ y, IsSubsequence x y ∧ Converges y := by
  obtain ⟨M, _, bound⟩ := bounded
  have inside : ∀ n, x n ∈ Icc (-M) M := fun n => abs_le.mp (bound n)
  obtain ⟨limit, _, index, increasing, tends⟩ := isCompact_Icc.tendsto_subseq inside
  exact ⟨x ∘ index, ⟨index, increasing, rfl⟩, limit, tends⟩
abbrev BoundedSubsequenceLimit := @proposition_0_4_2

theorem p014_l22 (x : RealSequence) : CauchySeq x ↔
    ∀ ε > 0, ∃ start, ∀ n ≥ start, ∀ m ≥ start, |x n - x m| < ε := by
  simp only [Metric.cauchySeq_iff, Real.dist_eq]
abbrev CauchyTailTest := p014_l22

theorem proposition_0_4_3 (x : RealSequence) : Converges x ↔ CauchySeq x :=
  ⟨fun ⟨_, tends⟩ => tends.cauchySeq, cauchySeq_tendsto_of_complete⟩
abbrev RealCauchyCriterion := proposition_0_4_3

private theorem tailSupremum {K : Type*} [ConditionallyCompleteLinearOrder K]
    (x : ℕ → K) (above : BddAbove (range x)) (below : BddBelow (range x)) :
    limsup x atTop = sInf (range fun n => sSup (x '' Ici n)) := by
  let candidates := {a | ∀ᶠ n in atTop, x n ≤ a}
  let peaks := range fun n => sSup (x '' Ici n)
  have peakCandidate : peaks ⊆ candidates := by
    rintro _ ⟨n, rfl⟩
    exact (eventually_ge_atTop n).mono fun k later =>
      le_csSup (above.mono (image_subset_range _ _)) (mem_image_of_mem _ later)
  obtain ⟨lo, lower⟩ := below
  have bounded : BddBelow candidates := by
    refine ⟨lo, fun a bound => ?_⟩
    obtain ⟨n, upper⟩ := (show ∀ᶠ n in atTop, x n ≤ a from bound).exists
    exact (lower (mem_range_self n)).trans upper
  have nonempty : peaks.Nonempty := range_nonempty _
  change sInf candidates = sInf peaks
  refine le_antisymm (le_csInf nonempty fun _ member =>
    csInf_le bounded (peakCandidate member)) ?_
  apply le_csInf (nonempty.mono peakCandidate)
  intro a bound
  obtain ⟨n, later⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, x n ≤ a from bound)
  refine (csInf_le (bounded.mono peakCandidate) (show sSup (x '' Ici n) ∈ peaks from
    mem_range_self n)).trans (csSup_le ⟨x n, mem_image_of_mem x self_mem_Ici⟩ ?_)
  rintro _ ⟨k, after, rfl⟩
  exact later k after

theorem p014_l28 {x : RealSequence} (bounded : BoundedTerms x) :
    limsup x atTop = sInf (range fun n => sSup (x '' Ici n)) ∧
    liminf x atTop = sSup (range fun n => sInf (x '' Ici n)) := by
  obtain ⟨above, below⟩ := rangeBounds.mp bounded
  exact ⟨tailSupremum x above below, tailSupremum (K := ℝᵒᵈ) x below above⟩
abbrev TailExtremaFormulas := @p014_l28

theorem p014_l39 {x : RealSequence} (bounded : BoundedTerms x) :
    Converges x ↔ limsup x atTop = liminf x atTop := by
  obtain ⟨above, below⟩ := rangeBounds.mp bounded
  constructor
  · rintro ⟨_, tends⟩
    exact tends.limsup_eq.trans tends.liminf_eq.symm
  · intro equal
    exact ⟨_, tendsto_of_liminf_eq_limsup rfl equal
      above.isBoundedUnder_of_range below.isBoundedUnder_of_range⟩
abbrev MatchingTailLimits := @p014_l39

def p014_l41 (x : RealSequence) : EReal × EReal := by
  classical
  let extended := fun n => (x n : EReal)
  exact (if BddAbove (range x) then limsup extended atTop else ⊤,
         if BddBelow (range x) then liminf extended atTop else ⊥)
abbrev ExtendedTailLimits := p014_l41

end Vasudeva.MetricSpaces.Chapter00
