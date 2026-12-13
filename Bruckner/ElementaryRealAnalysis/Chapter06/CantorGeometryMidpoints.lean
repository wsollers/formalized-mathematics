import Bruckner.ElementaryRealAnalysis.Chapter06.CantorGeometryStages
import Mathlib.Order.CountableDenseLinearOrder

/-! ## §6.5.1 — Exercise 6.5.3: a dense order of isolated real points

The gap addresses make the definition independent of any enumeration.
The topology for isolation is inherited from the real line, not the order
topology of the midpoint set.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Chapter04 CantorGeometryProof
open Chapter05 (cantorLeft cantorRight)

noncomputable section

abbrev p388_l21 (w : List Bool) : ℝ := (cantorLeft w + cantorRight w) / 2

abbrev CantorGapMidpoint := p388_l21

abbrev exercise_6_5_3_definition : Set ℝ := range CantorGapMidpoint

abbrev CantorMidpointSet := exercise_6_5_3_definition

theorem p388_l22 :
    CantorMidpointSet =
      (fun (J : Set ℝ) => (sInf J + sSup J) / 2) '' ComponentIntervals CantorGapOpenSet := by
  have he (w : List Bool) :
      (sInf (CantorGapInterval w) + sSup (CantorGapInterval w)) / 2 = CantorGapMidpoint w := by
    have h := (gap_bounds w).1
    exact congrArg (fun t : ℝ => t / 2) (congrArg₂ (· + ·) (csInf_Ioo h) (csSup_Ioo h))
  rw [ComponentIntervals, p253_l23, exercise_4_3_23_a.2]
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨CantorGapInterval w, ⟨w, rfl⟩, he w⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, (he w).symm⟩

abbrev GapMidpointsIndependentOfListing := p388_l22

private theorem center_mem (w : List Bool) : CantorGapMidpoint w ∈ CantorGapInterval w := by
  have h := (gap_bounds w).1
  change (cantorLeft w + cantorRight w) / 2 ∈ Ioo (cantorLeft w) (cantorRight w)
  constructor <;> linarith

private theorem center_component {x : ℝ} {w : List Bool} (hx : x ∈ CantorGapInterval w) :
    connectedComponentIn CantorGapOpenSet x = CantorGapInterval w := by
  obtain ⟨y, _, he⟩ := gap_component w
  rw [← he] at hx ⊢
  exact (connectedComponentIn_eq hx).symm

theorem exercise_6_5_3_a :
    ∀ x ∈ CantorMidpointSet, x ∈ CantorMidpointSet \ derivedSet CantorMidpointSet := by
  rintro _ ⟨w, rfl⟩
  refine ⟨mem_range_self w, ?_⟩
  intro h
  have ho : IsOpen (CantorGapInterval w) := isOpen_Ioo
  obtain ⟨y, ⟨hy, hyN⟩, hne⟩ := accPt_iff_nhds.mp (mem_derivedSet.mp h) _
    (ho.mem_nhds (center_mem w))
  obtain ⟨v, rfl⟩ := hyN
  have he := (center_component (center_mem v)).symm.trans (center_component hy)
  exact hne (congrArg CantorGapMidpoint (exercise_4_3_23_a.1 he))

abbrev EveryCantorGapMidpointIsIsolated := exercise_6_5_3_a

private theorem between_midpoints {x y : ℝ} (hx : x ∈ CantorMidpointSet)
    (hy : y ∈ CantorMidpointSet) (hxy : x < y) :
    ∃ z ∈ CantorMidpointSet, z ∈ Ioo x y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  have hne : connectedComponentIn CantorGapOpenSet (CantorGapMidpoint u) ≠
      connectedComponentIn CantorGapOpenSet (CantorGapMidpoint v) := by
    rw [center_component (center_mem u), center_component (center_mem v)]
    exact fun h => hxy.ne (congrArg CantorGapMidpoint (exercise_4_3_23_a.1 h))
  obtain ⟨J, hJ, hs⟩ := (exercise_4_3_23_e ((gap_bounds u).2 (center_mem u))
    ((gap_bounds v).2 (center_mem v)) hxy hne).nonempty
  rw [exercise_4_3_23_a.2] at hJ
  obtain ⟨w, rfl⟩ := hJ
  exact ⟨_, mem_range_self w, hs (center_mem w)⟩

theorem exercise_6_5_3_b {x y : ℝ} (hx : x ∈ CantorMidpointSet)
    (hy : y ∈ CantorMidpointSet) (hne : x ≠ y) :
    ∃ z ∈ CantorMidpointSet, z ∈ uIoo x y := by
  rcases hne.lt_or_gt with h | h
  · rw [uIoo_of_lt h]
    exact between_midpoints hx hy h
  · rw [uIoo_of_gt h]
    exact between_midpoints hy hx h

abbrev AnotherCantorMidpointBetweenAnyTwo := @exercise_6_5_3_b

theorem exercise_6_5_3_c :
    ∃ φ : ↥(Ioo (0 : ℚ) 1) → ↥CantorMidpointSet, StrictMono φ := by
  letI : DenselyOrdered ↥CantorMidpointSet := ⟨by
    intro x y hxy
    obtain ⟨z, hz, hl, hr⟩ := between_midpoints x.property y.property hxy
    exact ⟨⟨z, hz⟩, hl, hr⟩⟩
  letI : Nontrivial ↥CantorMidpointSet := by
    refine ⟨⟨⟨CantorGapMidpoint [], mem_range_self _⟩,
      ⟨CantorGapMidpoint [false], mem_range_self _⟩, ?_⟩⟩
    intro he
    have h := congrArg Subtype.val he
    norm_num [CantorGapMidpoint, p388_l21, cantorLeft, cantorRight, cantorGapPoint] at h
  obtain ⟨φ⟩ := Order.embedding_from_countable_to_dense
    (α := ↥(Ioo (0 : ℚ) 1)) (β := ↥CantorMidpointSet)
  exact ⟨φ, φ.strictMono⟩

abbrev RationalUnitIntervalEmbedsInCantorMidpoints := exercise_6_5_3_c

theorem p388_l28 :
    Preperfect (Ioo (0 : ℝ) 1 ∩ RationalPoints) ∧
      Disjoint CantorMidpointSet (derivedSet CantorMidpointSet) := by
  have hr : Preperfect RationalPoints :=
    preperfect_iff_subset_derivedSet.mpr (sdiff_eq_empty.mp example_4_4_5)
  exact ⟨hr.open_inter isOpen_Ioo, disjoint_left.mpr fun x hx => (exercise_6_5_3_a x hx).2⟩

abbrev NoIsolatedUnitRationalsButOnlyIsolatedMidpoints := p388_l28

end

end Bruckner.ElementaryRealAnalysis.Chapter06
