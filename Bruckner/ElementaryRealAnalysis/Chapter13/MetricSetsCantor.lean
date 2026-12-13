import Bruckner.ElementaryRealAnalysis.Chapter04.CantorGaps
import Bruckner.ElementaryRealAnalysis.Chapter06.CantorGeometryMidpoints
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricSets

/-! Example 13.19. Exercise 4.3.23(a) indexed the complementary intervals
by finite left/right words. All topological assertions below are relative
to the real subspace consisting of the Cantor set and those midpoints. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter04 Set Filter
open Chapter06 (CantorGapMidpoint)
open scoped Topology

abbrev p841_l13 := Chapter06.CantorGapMidpoint

abbrev MidpointOfDeletedCantorInterval := p841_l13

abbrev p841_l15 := ↥(cantorSet ∪ range CantorGapMidpoint)

abbrev CantorWithMidpoints := p841_l15

abbrev CantorPart : Set CantorWithMidpoints := Subtype.val ⁻¹' cantorSet
abbrev MidpointPart : Set CantorWithMidpoints := Subtype.val ⁻¹' range CantorGapMidpoint

private theorem gapCenterInside (w : List Bool) : CantorGapMidpoint w ∈ CantorGapInterval w := by
  have h : cantorGapPoint w (1 / 3) < cantorGapPoint w (2 / 3) := by
    induction w with
    | nil => norm_num [cantorGapPoint]
    | cons b w ih => simp only [cantorGapPoint]; linarith
  change cantorGapPoint w (1 / 3) < p841_l13 w ∧ p841_l13 w < cantorGapPoint w (2 / 3)
  simp only [p841_l13, CantorGapMidpoint, Chapter06.p388_l21, Chapter05.cantorLeft,
    Chapter05.cantorRight]
  constructor <;> linarith

private theorem componentAtGap {w : List Bool} {x : ℝ} (hx : x ∈ CantorGapInterval w) :
    connectedComponentIn CantorGapOpenSet x = CantorGapInterval w := by
  have h : CantorGapInterval w ∈ connectedComponentIn CantorGapOpenSet '' CantorGapOpenSet := by
    rw [exercise_4_3_23_a.2]
    exact mem_range_self w
  obtain ⟨z, _, hz⟩ := h
  rw [← hz] at hx ⊢
  exact (connectedComponentIn_eq hx).symm

private theorem gapAvoidsCantor {w : List Bool} {x : ℝ} (hx : x ∈ CantorGapInterval w) :
    x ∉ cantorSet := by
  have hm : x ∈ connectedComponentIn CantorGapOpenSet x := by
    rw [componentAtGap hx]
    exact hx
  exact (connectedComponentIn_subset _ _ hm).2

private theorem midpointSingleton {x : CantorWithMidpoints} (hx : x ∈ MidpointPart) :
    IsOpen ({x} : Set CantorWithMidpoints) := by
  obtain ⟨w, hw⟩ := hx
  have hxw : x.val ∈ CantorGapInterval w := hw ▸ gapCenterInside w
  have he : (Subtype.val : CantorWithMidpoints → ℝ) ⁻¹' CantorGapInterval w = {x} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr hxw)
    intro y hy
    change y.val ∈ CantorGapInterval w at hy
    rcases y.property with hk | ⟨v, hv⟩
    · exact (gapAvoidsCantor hy hk).elim
    have hyv : y.val ∈ CantorGapInterval v := hv ▸ gapCenterInside v
    have hvw := exercise_4_3_23_a.1 ((componentAtGap hyv).symm.trans (componentAtGap hy))
    exact mem_singleton_iff.mpr (Subtype.ext (hv.symm.trans ((congrArg CantorGapMidpoint hvw).trans hw)))
  rw [← he]
  exact isOpen_Ioo.preimage continuous_subtype_val

/-- Pull the approximation back along the branch containing the given
Cantor point. Each branch divides the approximation error by three. -/
private theorem closeGapCenter (n : ℕ) {x : ℝ} (hx : x ∈ cantorSet) :
    ∃ w, |x - CantorGapMidpoint w| ≤ (1 / 3 : ℝ) ^ n := by
  induction n generalizing x with
  | zero =>
    obtain ⟨hl, hr⟩ := cantorSet_subset_unitInterval hx
    refine ⟨[], ?_⟩
    simp only [CantorGapMidpoint, Chapter06.p388_l21, Chapter05.cantorLeft,
      Chapter05.cantorRight, cantorGapPoint, pow_zero, abs_le]
    constructor <;> linarith
  | succ n ih =>
    obtain ⟨b, t, ht, rfl⟩ :
        ∃ (b : Bool) (t : ℝ), t ∈ cantorSet ∧ ((if b then 2 else 0) + t) / 3 = x := by
      rw [cantorSet_eq_union_halves] at hx
      rcases hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact ⟨false, t, ht, by simp⟩
      · exact ⟨true, t, ht, rfl⟩
    obtain ⟨w, hw⟩ := ih ht
    refine ⟨b :: w, ?_⟩
    have hm : CantorGapMidpoint (b :: w) =
        ((if b then 2 else 0) + CantorGapMidpoint w) / 3 := by
      simp only [CantorGapMidpoint, Chapter06.p388_l21, Chapter05.cantorLeft,
        Chapter05.cantorRight, cantorGapPoint]
      ring
    rw [hm, pow_succ, abs_le]
    obtain ⟨hl, hr⟩ := abs_le.mp hw
    constructor <;> linarith

private theorem midpointDense : Dense MidpointPart := by
  intro x
  rcases x.property with hx | hx
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 3 : ℝ) < 1 by norm_num)
    obtain ⟨w, hw⟩ := closeGapCenter n hx
    let y : CantorWithMidpoints := ⟨CantorGapMidpoint w, Or.inr (mem_range_self w)⟩
    refine ⟨y, mem_range_self w, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    exact hw.trans_lt hn
  · exact subset_closure (show x ∈ MidpointPart from hx)

theorem example_13_19_1 :
    (∀ x ∈ MidpointPart, IsolatedIn x univ) ∧
      ∀ x ∈ CantorPart, ¬ IsolatedIn x univ := by
  constructor
  · intro x hx
    exact (p839_l18_iff x univ).mpr
      ⟨{x}, ⟨midpointSingleton hx, mem_singleton _⟩, inter_univ _⟩
  · intro x hx hi
    have hn : x ∉ MidpointPart := by
      rintro ⟨w, hw⟩
      exact gapAvoidsCantor (w := w) (x := x.val) (hw ▸ gapCenterInside w) hx
    have ha := ((p839_l19 x MidpointPart).mp (midpointDense x)).resolve_left hn
    exact hi.2 (ha.mono (Filter.principal_mono.mpr (subset_univ _)))

abbrev MidpointsIsolatedButCantorPointsAreNot := example_13_19_1

theorem example_13_19_2 : IsClosed CantorPart :=
  isClosed_cantorSet.preimage continuous_subtype_val

abbrev CantorPartIsRelativelyClosed := example_13_19_2

theorem example_13_19_3 : IsOpen MidpointPart := by
  have he : MidpointPart = CantorPartᶜ := by
    ext x
    constructor
    · rintro ⟨w, hw⟩
      exact gapAvoidsCantor (w := w) (x := x.val) (hw ▸ gapCenterInside w)
    · intro hx
      exact Or.resolve_left x.property hx
  rw [he]
  exact example_13_19_2.isOpen_compl

abbrev MidpointPartIsRelativelyOpen := example_13_19_3

theorem example_13_19_4 : closure MidpointPart = univ ∧ Dense MidpointPart :=
  ⟨midpointDense.closure_eq, midpointDense⟩

abbrev GapMidpointsAreRelativelyDense := example_13_19_4

theorem example_13_19_5 {A : Set CantorWithMidpoints} (hA : A ⊆ MidpointPart) : IsOpen A := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact Filter.mem_of_superset ((midpointSingleton (hA hx)).mem_nhds (mem_singleton x))
    (singleton_subset_iff.mpr hx)

abbrev EverySubsetOfTheMidpointsIsOpen := @example_13_19_5

end Bruckner.ElementaryRealAnalysis.Chapter13
