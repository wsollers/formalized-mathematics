import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.BoundedSets
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA
open Set Metric

/-- The sets in Exercise A.1.5 have a point and a center bound
in the sense of Definition A.1.10. -/
abbrev NonemptyBoundedSet (X : Type*) [MetricSpace X] :=
  {S : Set X // S.Nonempty ∧ BoundedAboutSomePoint S}

variable {X : Type*} [MetricSpace X]

/-- The directed distance on p. 236, lines 3–13. -/
def directedDistance (A B : Set X) : ℝ :=
  ⨆ a : A, infDist a.val B

/-- The symmetric distance on p. 236, lines 14–19. -/
def symmetricDistance (A B : NonemptyBoundedSet X) : ℝ :=
  max (directedDistance A.val B.val) (directedDistance B.val A.val)

private lemma boundedInMetric (A : NonemptyBoundedSet X) : Bornology.IsBounded A.val := by
  obtain ⟨center, radius, bound⟩ := A.property.2
  apply (isBounded_iff_subset_closedBall center).mpr
  refine ⟨radius, ?_⟩
  intro x hx
  rw [mem_closedBall, dist_comm]
  exact bound x hx

lemma finiteHausdorffDistance (A B : NonemptyBoundedSet X) :
    hausdorffEDist A.val B.val ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded A.property.1 B.property.1
    (boundedInMetric A) (boundedInMetric B)

/-- Verify both formulas of Exercise A.1.5. Finiteness ensures
that the real Hausdorff distance bounds every point-to-set
distance. This gives upper bounds for the two directed suprema.
Conversely their maximum bounds the point-to-set distances in
both directions and hence the Hausdorff distance. -/
theorem p236_l03 (A B : NonemptyBoundedSet X) :
    directedDistance A.val B.val = ⨆ a : A.val, ⨅ b : B.val, dist a.val b.val ∧
    symmetricDistance A B = hausdorffDist A.val B.val := by
  have pointBound (S T : NonemptyBoundedSet X) (x : S.val) :
      infDist x.val T.val ≤ hausdorffDist S.val T.val :=
    infDist_le_hausdorffDist_of_mem x.property (finiteHausdorffDistance S T)
  have belowSup (S T : NonemptyBoundedSet X) (x : X) (hx : x ∈ S.val) :
      infDist x T.val ≤ directedDistance S.val T.val := by
    have bounded : BddAbove (range (fun a : S.val => infDist a.val T.val)) := by
      refine ⟨hausdorffDist S.val T.val, ?_⟩
      rintro _ ⟨a, rfl⟩
      exact pointBound S T a
    exact le_ciSup bounded ⟨x, hx⟩
  constructor
  · exact iSup_congr (fun a : A.val => infDist_eq_iInf (x := a.val) (s := B.val))
  · apply le_antisymm
    · apply max_le
      · exact Real.iSup_le (pointBound A B) hausdorffDist_nonneg
      · rw [hausdorffDist_comm]
        exact Real.iSup_le (pointBound B A) hausdorffDist_nonneg
    · apply hausdorffDist_le_of_infDist
      · exact (Real.iSup_nonneg (fun _ : A.val => infDist_nonneg)).trans (le_max_left _ _)
      · exact fun x hx => (belowSup A B x hx).trans (le_max_left _ _)
      · exact fun x hx => (belowSup B A x hx).trans (le_max_right _ _)
abbrev DirectedAndSymmetricDistances := @p236_l03 -- 236:3-19

/-- The extension in the note on p. 236 uses the extended nonnegative
reals. Lebl asks for arbitrary nonempty subsets. The complete lattice
also gives a value to the formula for empty sets. -/
def p236_l20 (A B : Set X) : ENNReal := hausdorffEDist A B
abbrev UnboundedHausdorffDistance := @p236_l20 -- 236:20-20

/-- The directed suprema of infima use the same point distances as
the real formula, now included in the extended nonnegative reals. -/
theorem extendedHausdorffFormula (A B : Set X) :
    UnboundedHausdorffDistance A B =
      max (⨆ a : A, ⨅ b : B, ENNReal.ofReal (dist a.val b.val))
        (⨆ b : B, ⨅ a : A, ENNReal.ofReal (dist b.val a.val)) := by
  have directed (S T : Set X) :
      (⨆ x ∈ S, infEDist x T) =
        ⨆ x : S, ⨅ y : T, ENNReal.ofReal (dist x.val y.val) := by
    rw [iSup_subtype (p := fun x => x ∈ S)]
    exact iSup_congr fun x => iSup_congr fun _ => by
      rw [iInf_subtype]
      exact iInf_congr fun y => iInf_congr fun _ => edist_dist x y
  exact (hausdorffEDist_def A B).trans (congrArg₂ max (directed A B) (directed B A))

/-- On the original domain the extended value is exactly the image
of the real distance, since the extended value is finite. -/
theorem extendedHausdorffAgrees (A B : NonemptyBoundedSet X) :
    ENNReal.ofReal (symmetricDistance A B) = UnboundedHausdorffDistance A.val B.val := by
  rw [(DirectedAndSymmetricDistances A B).2]
  exact ENNReal.ofReal_toReal (finiteHausdorffDistance A B)

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
