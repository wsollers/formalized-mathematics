import Bruckner.ElementaryRealAnalysis.AppendixA.Sets
import Bruckner.ElementaryRealAnalysis.Chapter01.Density
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.DenselyOrdered

/-! §4.2. Centered intervals form a neighborhood basis on the real line.
The isolated points of `E` are exactly `E \ derivedSet E`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set Filter
open scoped Topology

noncomputable section

theorem p240_l20 (p : Polynomial ℝ) (hp : p ≠ 0) :
    {x : ℝ | p.eval x = 0}.Finite := by
  exact Polynomial.finite_setOf_isRoot hp

abbrev FiniteZerosOfNonzeroRealPolynomial := p240_l20

theorem p240_l24 :
    ∃ f : ℝ → ℝ, Continuous f ∧ {x | f x = 0} = Icc (0 : ℝ) 1 ∪ {2} := by
  refine ⟨fun x => (max 0 (-x) + max 0 (x - 1)) * (x - 2), ?_, ?_⟩
  · exact ((continuous_const.max continuous_id.neg).add
      (continuous_const.max (continuous_id.sub continuous_const))).mul
      (continuous_id.sub continuous_const)
  · ext x
    simp only [mem_setOf_eq, mul_eq_zero, sub_eq_zero, mem_union, mem_Icc, mem_singleton_iff]
    refine or_congr ?_ Iff.rfl
    constructor
    · intro h
      constructor <;> linarith [le_max_left (0 : ℝ) (-x), le_max_right (0 : ℝ) (-x),
        le_max_left (0 : ℝ) (x - 1), le_max_right (0 : ℝ) (x - 1)]
    · rintro ⟨h, h'⟩
      rw [max_eq_left (neg_nonpos.mpr h), max_eq_left (sub_nonpos.mpr h'), zero_add]

abbrev ContinuousZerosWithIntervalAndIsolatedPoint := p240_l24

abbrev p241_l11 := AppendixA.p966_l16
abbrev ClosedRealIntervalTest := p241_l11

abbrev p241_l13 := AppendixA.p966_l20
abbrev OpenRealIntervalTest := p241_l13

abbrev p241_l14 : Set ℝ := range fun n : ℕ => (n : ℝ) + 1
abbrev CountingPoints := p241_l14

abbrev p241_l14_rat : Set ℝ := range ((↑) : ℚ → ℝ)
abbrev RationalPoints := p241_l14_rat

theorem p241_l19 {a b x : ℝ} (hx : x ∈ Ioo a b) :
    0 < min (x - a) (b - x) ∧
      ∀ c : ℝ, 0 < c → c ≤ min (x - a) (b - x) → Ioo (x - c) (x + c) ⊆ Ioo a b := by
  refine ⟨lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2), ?_⟩
  intro c _ hc y hy
  obtain ⟨hl, hr⟩ := le_min_iff.mp hc
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

abbrev CenteredSubintervalRadius := @p241_l19

theorem p241_l25 {a b x : ℝ} (hx : x ∈ Ioo a b) :
    Ioo a b ∈ 𝓝 x ∧ Ioo a b \ {x} ∈ 𝓝[≠] x := by
  have h := isOpen_Ioo.mem_nhds hx
  exact ⟨h, sdiff_mem_nhdsWithin_compl h {x}⟩

abbrev OrdinaryAndDeletedIntervalNeighborhoods := @p241_l25

theorem definition_4_1 (E : Set ℝ) (x : ℝ) :
    x ∈ interior E ↔ ∃ c : ℝ, 0 < c ∧ Ioo (x - c) (x + c) ⊆ E := by
  simp only [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff, Real.ball_eq_Ioo]

abbrev InteriorPointByCenteredInterval := definition_4_1

theorem p242_l11 {E : Set ℝ} {x : ℝ} (hx : x ∈ interior E) :
    x ∈ E ∧ ∃ c : ℝ, 0 < c ∧ ∀ y ∉ E, c ≤ dist y x := by
  obtain ⟨c, hc, h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  exact ⟨interior_subset hx, c, hc, fun y hy =>
    le_of_not_gt fun h' => hy (h (Metric.mem_ball.mpr h'))⟩

abbrev InteriorDistanceFromComplement := @p242_l11

theorem p244_l18 (E : Set ℝ) (x : ℝ) :
    x ∈ derivedSet E ↔ ∀ c : ℝ, 0 < c → ∃ y ∈ Ioo (x - c) (x + c) ∩ E, y ≠ x := by
  rw [mem_derivedSet, accPt_iff_nhds]
  simp only [← Real.ball_eq_Ioo]
  constructor
  · exact fun h c hc => h _ (Metric.ball_mem_nhds x hc)
  · intro h U hU
    obtain ⟨c, hc, hsub⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨y, ⟨hy, hyE⟩, hne⟩ := h c hc
    exact ⟨y, ⟨hsub hy, hyE⟩, hne⟩

abbrev AccumulationByOneOtherPoint := p244_l18

theorem definition_4_3 (E : Set ℝ) (x : ℝ) :
    x ∈ E \ derivedSet E ↔ ∃ c : ℝ, 0 < c ∧ Ioo (x - c) (x + c) ∩ E = {x} := by
  constructor
  · rintro ⟨hx, ha⟩
    rw [p244_l18] at ha
    obtain ⟨c, h⟩ := not_forall.mp ha
    obtain ⟨hc, h⟩ := Classical.not_imp.mp h
    refine ⟨c, hc, Subset.antisymm (fun y hy =>
      mem_singleton_iff.mpr (Classical.byContradiction fun hne => h ⟨y, hy, hne⟩)) ?_⟩
    exact singleton_subset_iff.mpr ⟨⟨sub_lt_self x hc, lt_add_of_pos_right x hc⟩, hx⟩
  · rintro ⟨c, hc, he⟩
    have hx : x ∈ Ioo (x - c) (x + c) ∩ E := by rw [he]; exact mem_singleton x
    refine ⟨hx.2, fun ha => ?_⟩
    obtain ⟨y, hy, hne⟩ := (p244_l18 E x).mp ha c hc
    rw [he, mem_singleton_iff] at hy
    exact hne hy

abbrev IsolatedPointByCenteredInterval := definition_4_3

theorem p243_l13 {E : Set ℝ} {x : ℝ} (hx : x ∈ E \ derivedSet E) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ E, y ≠ x → c ≤ dist y x := by
  obtain ⟨c, hc, h⟩ := (definition_4_3 E x).mp hx
  rw [← Real.ball_eq_Ioo] at h
  refine ⟨c, hc, fun y hy hne => le_of_not_gt fun hd => ?_⟩
  have hm : y ∈ Metric.ball x c ∩ E := ⟨Metric.mem_ball.mpr hd, hy⟩
  rw [h, mem_singleton_iff] at hm
  exact hne hm

abbrev IsolatedPointSeparation := @p243_l13

theorem definition_4_5 (E : Set ℝ) (x : ℝ) :
    x ∈ derivedSet E ↔ ∀ c : ℝ, 0 < c → (Ioo (x - c) (x + c) ∩ E).Infinite := by
  constructor
  · intro hx c hc
    rw [← Real.ball_eq_Ioo]
    exact Set.Infinite.of_accPt ((mem_derivedSet.mp hx).nhds_inter (Metric.ball_mem_nhds x hc))
  · exact fun h => (p244_l18 E x).mpr fun c hc => (h c hc).nontrivial.exists_ne x

abbrev AccumulationByInfinitelyManyPoints := definition_4_5

private theorem closureIntervals (E : Set ℝ) (x : ℝ) :
    x ∈ closure E ↔ ∀ c : ℝ, 0 < c → (Ioo (x - c) (x + c) ∩ E).Nonempty := by
  simp only [Metric.mem_closure_iff, ← Real.ball_eq_Ioo, Set.Nonempty, mem_inter_iff,
    Metric.mem_ball', and_comm]

theorem definition_4_7 (E : Set ℝ) (x : ℝ) :
    x ∈ frontier E ↔ ∀ c : ℝ, 0 < c →
      (Ioo (x - c) (x + c) ∩ E).Nonempty ∧ (Ioo (x - c) (x + c) ∩ Eᶜ).Nonempty := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, closureIntervals, closureIntervals]
  exact ⟨fun h c hc => ⟨h.1 c hc, h.2 c hc⟩,
    fun h => ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩⟩

abbrev BoundaryPointByCenteredIntervals := definition_4_7

end

end Bruckner.ElementaryRealAnalysis.Chapter04
