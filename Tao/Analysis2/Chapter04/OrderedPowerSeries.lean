import Tao.Analysis2.Chapter04.RootTestConvergence

/-! The sum function of a power series (PDF 80).
Use the limit of the ordered partial sums wherever it exists. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter01 Chapter03 Filter Topology
open scoped ENNReal Classical

variable {a x : ℝ} {c : ℕ → ℝ}

def convergenceInterval (a : ℝ) (c : ℕ → ℝ) := {x : ℝ | ENNReal.ofReal |x-a| < Radius c}

def p080_l47 (a : ℝ) (c : ℕ → ℝ) (x : ℝ) :=
  if h : NumericalSeriesConverges (terms a c x) then h.choose else 0

abbrev PowerSeriesSum := p080_l47

theorem orderedPowerSeriesSum (converges : NumericalSeriesConverges (terms a c x)) :
    NumericalSeriesSumsTo (terms a c x) (PowerSeriesSum a c x) := by
  rw [PowerSeriesSum, p080_l47, dif_pos converges]
  exact converges.choose_spec

theorem sumOfConvergentTerms {L : ℝ} (limit : NumericalSeriesSumsTo (terms a c x) L) :
    PowerSeriesSum a c x = L := by
  have converges : NumericalSeriesConverges (terms a c x) := ⟨L, limit⟩
  exact tendsto_nhds_unique (orderedPowerSeriesSum converges) limit

/-- The absolute size of any finite tail is at most the corresponding
tail of the majorant. Transfer the Cauchy condition and use completeness. -/
theorem orderedSeriesComparison {u v : ℕ → ℝ} (bound : ∀ i, |u i| ≤ v i)
    (majorant : NumericalSeriesConverges v) : NumericalSeriesConverges u := by
  let partialSum (w : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, w i
  have tail {p q : ℕ} (ordered : p ≤ q) :
      |partialSum u q - partialSum u p| ≤ partialSum v q - partialSum v p := by
    induction q, ordered using Nat.le_induction with
    | base => simp
    | succ q _ previous =>
      have step (w : ℕ → ℝ) : partialSum w (q+1) = partialSum w q + w q := Finset.sum_range_succ w q
      rw [step, step, add_sub_right_comm, add_sub_right_comm (partialSum v q)]
      exact (abs_add_le ..).trans (add_le_add previous (bound q))
  obtain ⟨L, limit⟩ := majorant
  have converges : ConvergesIn RealDistance 0 (partialSum v) L := convergenceBridge.mpr limit
  have cauchy := lemma_1_4_7 example_1_1_4 converges
  have controlled : CauchyIn RealDistance (partialSum u) := by
    intro ε positive
    obtain ⟨N, close⟩ := cauchy ε positive
    refine ⟨N, fun p hp q hq => ?_⟩
    rcases le_total q p with before | after
    · exact ((tail before).trans (le_abs_self _)).trans_lt (close p hp q hq)
    · rw [example_1_1_4.symm]
      exact ((tail after).trans (le_abs_self _)).trans_lt (close q hq p hp)
  obtain ⟨value, tends⟩ := example_1_4_11.1 _ controlled
  exact ⟨value, convergenceBridge.mp tends⟩

lemma numericalConvergenceOfAbsolute {u : ℕ → ℝ}
    (absolute : AbsolutelyConvergentNumericalSeries u) : NumericalSeriesConverges u :=
  orderedSeriesComparison (v := fun i => |u i|) (fun _ => le_rfl) absolute

theorem p080_l46 (a : ℝ) (c : ℕ → ℝ) :
    0 < Radius c ↔ ∃ x ≠ a, NumericalSeriesConverges (terms a c x) := by
  constructor
  · intro positive
    -- A finite positive distance can also be chosen when the radius is infinite.
    obtain ⟨r, _, above, below⟩ := ENNReal.lt_iff_exists_real_btwn.mp positive
    have distance := ENNReal.ofReal_pos.mp above
    have inside : ENNReal.ofReal |a+r-a| < Radius c := by
      rwa [add_sub_cancel_left, abs_of_pos distance]
    exact ⟨a+r, (lt_add_of_pos_right a distance).ne',
      numericalConvergenceOfAbsolute (theorem_4_1_6_b inside)⟩
  · rintro ⟨x, different, converges⟩
    have nonzero : 0 < ENNReal.ofReal |x-a| :=
      ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr different))
    have within : ENNReal.ofReal |x-a| ≤ Radius c :=
      le_of_not_gt fun outside => theorem_4_1_6_a outside converges
    exact nonzero.trans_le within

abbrev PositiveRadiusCriterion := p080_l46

theorem p080_l49 (hx : x ∈ convergenceInterval a c) :
    NumericalSeriesSumsTo (terms a c x) (PowerSeriesSum a c x) :=
  orderedPowerSeriesSum (numericalConvergenceOfAbsolute (theorem_4_1_6_b hx))

abbrev OrderedSumInsideRadius := @p080_l49

end

end Tao.Analysis2.Chapter04
