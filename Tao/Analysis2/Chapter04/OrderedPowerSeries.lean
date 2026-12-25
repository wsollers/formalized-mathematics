import Tao.Analysis2.Chapter04.RootTestConvergence

/-! The sum function of a power series (PDF 80).
Use the limit of the ordered partial sums wherever it exists. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter03 Filter Topology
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

end

end Tao.Analysis2.Chapter04
