import Vasudeva.MetricSpaces.Chapter02.Derived
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.Bornology
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set
variable {G F : Set ℝ}

theorem theorem_2_1_11 (opened : IsOpen G) :
    ∃ pieces : Set (Set ℝ), pieces.Countable ∧ pieces.PairwiseDisjoint id ∧
      ⋃₀ pieces = G ∧ ∀ I ∈ pieces, I.Nonempty ∧ IsOpen I ∧ I.OrdConnected ∧
        frontier I ⊆ Gᶜ ∩ closure G := by
  let pieces := connectedComponentIn G '' G
  have structureOf (I : Set ℝ) (member : I ∈ pieces) : I.Nonempty ∧ IsOpen I ∧
      I.OrdConnected ∧ frontier I ⊆ Gᶜ ∩ closure G := by
    obtain ⟨x, belongs, rfl⟩ := member
    refine ⟨⟨x, mem_connectedComponentIn belongs⟩, opened.connectedComponentIn,
      isPreconnected_connectedComponentIn.ordConnected, fun y boundary =>
        ⟨?_, closure_mono (connectedComponentIn_subset G x) (frontier_subset_closure boundary)⟩⟩
    intro inside
    have own := mem_connectedComponentIn inside
    obtain ⟨z, other, same⟩ := mem_closure_iff.mp (frontier_subset_closure boundary)
      (connectedComponentIn G y) opened.connectedComponentIn own
    have equal := (connectedComponentIn_eq same).trans (connectedComponentIn_eq other).symm
    rw [opened.connectedComponentIn.frontier_eq, equal] at boundary
    exact boundary.2 own
  have separate : pieces.PairwiseDisjoint id := by
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ distinct
    exact disjoint_left.mpr fun _ left right =>
      distinct ((connectedComponentIn_eq left).trans (connectedComponentIn_eq right).symm)
  refine ⟨pieces, separate.countable_of_isOpen (fun I member => (structureOf I member).2.1)
    (fun I member => (structureOf I member).1), separate, ?_, structureOf⟩
  ext x
  constructor
  · rintro ⟨_, ⟨y, _, rfl⟩, inside⟩
    exact connectedComponentIn_subset G y inside
  · exact fun member => ⟨_, ⟨x, member, rfl⟩, mem_connectedComponentIn member⟩
abbrev OpenIntervalComponents := @theorem_2_1_11

theorem p075_l38 (I : Set ℝ) (opened : IsOpen I) (inhabited : I.Nonempty) :
    ∃ q : ℚ, (q : ℝ) ∈ I := by
  obtain ⟨x, member⟩ := inhabited
  obtain ⟨_, ⟨inside, ⟨q, rfl⟩⟩, _⟩ := accPt_iff_nhds.mp (mem_derivedSet.mp
    (show x ∈ derivedSet rationalPoints by rw [example_2_1_18_iii]; trivial))
      _ (opened.mem_nhds member)
  exact ⟨q, inside⟩
abbrev OpenSetContainsRational := p075_l38

theorem p082_l15 {ι : Type*} [Finite ι] (a b : ι → ℝ) (F : Set ℝ) (finite : F.Finite) :
    IsClosed (⋃ i, Icc (a i) (b i)) ∧ IsClosed F :=
  ⟨isClosed_iUnion_of_finite fun _ => isClosed_Icc, finite.isClosed⟩
abbrev FiniteRealClosedUnions := @p082_l15

theorem theorem_2_1_36 (inhabited : F.Nonempty) (bounded : Bornology.IsBounded F)
    (closed : IsClosed F) : sInf F ∈ F ∧ sSup F ∈ F :=
  ⟨closed.csInf_mem inhabited bounded.bddBelow, closed.csSup_mem inhabited bounded.bddAbove⟩
abbrev ClosedSetAttainsExtremes := @theorem_2_1_36

def definition_2_1_37 (F : Set ℝ) := Icc (sInf F) (sSup F)
abbrev ClosedIntervalHull := definition_2_1_37

theorem p082_l28 (inhabited : F.Nonempty) (bounded : Bornology.IsBounded F) :
    F ⊆ ClosedIntervalHull F ∧ ∀ a b, F ⊆ Icc a b → ClosedIntervalHull F ⊆ Icc a b :=
  ⟨bounded.subset_Icc_sInf_sSup, fun _ _ covers =>
    Icc_subset_Icc (le_csInf inhabited fun _ member => (covers member).1)
      (csSup_le inhabited fun _ member => (covers member).2)⟩
abbrev IntervalHullMinimal := @p082_l28

theorem theorem_2_1_38 (inhabited : F.Nonempty) (bounded : Bornology.IsBounded F)
    (closed : IsClosed F) : ClosedIntervalHull F \ F = Ioo (sInf F) (sSup F) ∩ Fᶜ ∧
      IsOpen (ClosedIntervalHull F \ F) := by
  obtain ⟨left, right⟩ := theorem_2_1_36 inhabited bounded closed
  have equality : ClosedIntervalHull F \ F = Ioo (sInf F) (sSup F) ∩ Fᶜ := by
    ext x
    constructor
    · rintro ⟨⟨lower, upper⟩, outside⟩
      exact ⟨⟨lower.lt_of_ne fun eq => outside (eq ▸ left),
        upper.lt_of_ne fun eq => outside (eq.symm ▸ right)⟩, outside⟩
    · exact fun member => ⟨Ioo_subset_Icc_self member.1, member.2⟩
  exact ⟨equality, by rw [equality]; exact isOpen_Ioo.inter closed.isOpen_compl⟩
abbrev HullGapsOpen := @theorem_2_1_38

theorem theorem_2_1_39 (inhabited : F.Nonempty) (bounded : Bornology.IsBounded F)
    (closed : IsClosed F) : ∃ holes : Set (Set ℝ), holes.Countable ∧ holes.PairwiseDisjoint id ∧
      F = ClosedIntervalHull F \ ⋃₀ holes ∧
      ∀ I ∈ holes, ∃ a ∈ F, ∃ b ∈ F, a < b ∧ I = Ioo a b := by
  obtain ⟨holes, countable, disjoint, cover, pieces⟩ :=
    theorem_2_1_11 (theorem_2_1_38 inhabited bounded closed).2
  refine ⟨holes, countable, disjoint, ?_, ?_⟩
  · rw [cover]
    have contained := (p082_l28 inhabited bounded).1
    ext x; simp only [mem_sdiff]; grind
  intro I member
  obtain ⟨nonempty, opened, connected, boundary⟩ := pieces I member
  have subset : I ⊆ ClosedIntervalHull F \ F := cover ▸ subset_sUnion_of_mem member
  have within : I ⊆ Icc (sInf F) (sSup F) := fun _ inside => (subset inside).1
  have lower : BddBelow I := ⟨_, fun _ inside => (within inside).1⟩
  have upper : BddAbove I := ⟨_, fun _ inside => (within inside).2⟩
  have strict (x : ℝ) (inside : x ∈ I) : x ∈ Ioo (sInf I) (sSup I) := by
    obtain ⟨r, positive, fits⟩ := Metric.isOpen_iff.mp opened _ inside
    rw [Real.ball_eq_Ioo] at fits
    have left := csInf_le lower (fits (show x-r/2 ∈ Ioo (x-r) (x+r) from ⟨by linarith, by linarith⟩))
    have right := le_csSup upper (fits (show x+r/2 ∈ Ioo (x-r) (x+r) from ⟨by linarith, by linarith⟩))
    exact ⟨by linarith, by linarith⟩
  have endpoint {x} (near : x ∈ closure I) (outside : x ∉ I) : x ∈ F := by
    have edge : x ∈ frontier I := by rw [opened.frontier_eq]; exact ⟨near, outside⟩
    by_contra absent
    exact (boundary edge).1 ⟨closure_minimal within isClosed_Icc near, absent⟩
  obtain ⟨x, inside⟩ := nonempty
  exact ⟨_, endpoint (csInf_mem_closure ⟨x, inside⟩ lower) (fun h => (strict _ h).1.false),
    _, endpoint (csSup_mem_closure ⟨x, inside⟩ upper) (fun h => (strict _ h).2.false),
    (strict x inside).1.trans (strict x inside).2, Subset.antisymm (fun _ => strict _)
      (IsConnected.Ioo_csInf_csSup_subset ⟨⟨x, inside⟩, isPreconnected_iff_ordConnected.mpr connected⟩
        lower upper)⟩
abbrev DeletingDisjointGaps := @theorem_2_1_39

theorem example_2_1_40 :
    cantorSet = ⋂ n, preCantorSet n ∧
    (∀ n, preCantorSet (n+1) = (fun t => t/3) '' preCantorSet n ∪
      (fun t => (2+t)/3) '' preCantorSet n) ∧
    IsClosed cantorSet ∧ IsOpen (Icc (0 : ℝ) 1 \ cantorSet) := by
  have one : (1 : ℝ) ∈ cantorSet := by
    apply mem_iInter.mpr
    intro n
    induction n with
    | zero => simp
    | succ n previous => exact Or.inr ⟨1, previous, by norm_num⟩
  have equality : Icc (0 : ℝ) 1 \ cantorSet = Ioo 0 1 ∩ cantorSetᶜ := by
    ext x
    simp only [mem_sdiff, mem_Icc, mem_inter_iff, mem_Ioo, mem_compl_iff]
    have zero := zero_mem_cantorSet
    grind
  exact ⟨rfl, preCantorSet_succ, isClosed_cantorSet,
    by rw [equality]; exact isOpen_Ioo.inter isClosed_cantorSet.isOpen_compl⟩
abbrev TernaryDeletion := example_2_1_40

end Vasudeva.MetricSpaces.Chapter02
