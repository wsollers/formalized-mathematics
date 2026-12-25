import Tao.Analysis2.Chapter04.OrderedPowerSeries

/-! Definition 4.2.1 (PDF 82). Restrict the power series identity to
the chosen interval in the domain. Its center is automatically interior. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology
open scoped ENNReal

variable {a x r : ℝ} {c : ℕ → ℝ} {E : Set ℝ} {f : ℝ → ℝ}

abbrev centered (a r : ℝ) := Ioo (a-r) (a+r)

theorem memCentered : x ∈ centered a r ↔ |x-a| < r := by
  rw [abs_lt]
  exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

def Expansion (E : Set ℝ) (f : ℝ → ℝ) (a r : ℝ) (c : ℕ → ℝ) :=
  0 < r ∧ centered a r ⊆ E ∧ ENNReal.ofReal r ≤ Radius c ∧
    ∀ x ∈ centered a r, NumericalSeriesSumsTo (terms a c x) (f x)

def definition_4_2_1 (E : Set ℝ) (f : ℝ → ℝ) (a : ℝ) := ∃ r c, Expansion E f a r c

abbrev RealAnalyticAt := definition_4_2_1

def definition_4_2_1_on (E : Set ℝ) (f : ℝ → ℝ) :=
  IsOpen E ∧ ∀ a ∈ E, RealAnalyticAt E f a

abbrev RealAnalyticOn := definition_4_2_1_on

/-- A smaller radius would give a point of divergence in the interval. -/
theorem radiusLowerBound (a : ℝ)
    (converges : ∀ x ∈ centered a r, Chapter03.NumericalSeriesConverges (terms a c x)) :
    ENNReal.ofReal r ≤ Radius c := by
  by_contra! smaller
  obtain ⟨s, nonnegative, above, below⟩ := ENNReal.lt_iff_exists_real_btwn.mp smaller
  have distance : |a+s-a| = s := by rw [add_sub_cancel_left, abs_of_nonneg nonnegative]
  have inside : a+s ∈ centered a r :=
    memCentered.mpr (distance.trans_lt (ENNReal.ofReal_lt_ofReal_iff'.mp below).1)
  exact theorem_4_1_6_a (a := a) (x := a+s) (c := c) (by rwa [distance])
    (converges (a+s) inside)

theorem expansionOfSums (positive : 0 < r) (subset : centered a r ⊆ E)
    (sums : ∀ x ∈ centered a r, NumericalSeriesSumsTo (terms a c x) (f x)) : Expansion E f a r c :=
  ⟨positive, subset, radiusLowerBound a (fun x hx => ⟨_, sums x hx⟩), sums⟩

theorem Expansion.interior (h : Expansion E f a r c) : a ∈ interior E :=
  mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Ioo_mem_nhds (by linarith [h.1] : a-r < a) (by linarith [h.1] : a < a+r)) h.2.1)

theorem Expansion.inside (h : Expansion E f a r c) (hx : x ∈ centered a r) :
    x ∈ convergenceInterval a c :=
  lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff h.1).mpr (memCentered.mp hx)) h.2.2.1

end

end Tao.Analysis2.Chapter04
