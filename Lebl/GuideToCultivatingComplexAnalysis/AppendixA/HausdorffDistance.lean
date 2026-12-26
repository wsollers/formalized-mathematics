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

/-- Supplied solution of Exercise A.1.5(a). For a point in the
first set, choose a point of the middle set within ε of its
distance to that set. No infimum needs to be attained. Repeat
the estimate in the other direction and take the maximum. -/
theorem exercise_A_1_5_a (A B C : NonemptyBoundedSet X) :
    0 ≤ symmetricDistance A B ∧ symmetricDistance A A = 0 ∧
    symmetricDistance A B = symmetricDistance B A ∧
    symmetricDistance A C ≤ symmetricDistance A B + symmetricDistance B C := by
  have nonnegative (S T : NonemptyBoundedSet X) : 0 ≤ symmetricDistance S T :=
    (Real.iSup_nonneg (fun _ : S.val => infDist_nonneg)).trans (le_max_left _ _)
  have symmetry (S T : NonemptyBoundedSet X) :
      symmetricDistance S T = symmetricDistance T S := max_comm _ _
  have pointBound (S T : NonemptyBoundedSet X) {x : X} (hx : x ∈ S.val) :
      infDist x T.val ≤ symmetricDistance S T := by
    rw [(DirectedAndSymmetricDistances S T).2]
    exact infDist_le_hausdorffDist_of_mem hx (finiteHausdorffDistance S T)
  have oneWay (S T U : NonemptyBoundedSet X) :
      directedDistance S.val U.val ≤ symmetricDistance S T + symmetricDistance T U := by
    refine Real.iSup_le ?_ (add_nonneg (nonnegative S T) (nonnegative T U))
    intro x
    apply le_of_forall_pos_le_add
    intro ε positive
    obtain ⟨y, member, near⟩ := (infDist_lt_iff (x := x.val) T.property.1).mp
      (lt_add_of_pos_right _ positive)
    calc
      infDist x.val U.val ≤ infDist y U.val + dist x.val y :=
        infDist_le_infDist_add_dist
      _ ≤ symmetricDistance T U + (symmetricDistance S T + ε) :=
        add_le_add (pointBound T U member)
          (near.le.trans (add_le_add (pointBound S T x.property) le_rfl))
      _ = symmetricDistance S T + symmetricDistance T U + ε := by
        rw [← add_assoc, add_comm (symmetricDistance T U)]
  refine ⟨nonnegative A B, ?_, symmetry A B, ?_⟩
  · have zero : directedDistance A.val A.val ≤ 0 := by
      refine Real.iSup_le ?_ le_rfl
      intro x
      exact (infDist_le_dist_of_mem x.property).trans_eq (dist_self x.val)
    exact le_antisymm (max_le zero zero) (nonnegative A A)
  · apply max_le (oneWay A B C)
    rw [symmetry A B, symmetry B C, add_comm]
    exact oneWay C B A
abbrev HausdorffPseudometricLaws := @exercise_A_1_5_a -- 236:21-26

/-- Supplied example for Exercise A.1.5(b). The singleton {0}
lies in [0,1], whereas 1 has distance one from the singleton. -/
theorem exercise_A_1_5_b :
    ∃ A B : NonemptyBoundedSet ℝ, directedDistance A.val B.val ≠ directedDistance B.val A.val := by
  have unitBound (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : dist x 0 ≤ 1 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2
  have singletonBound : BoundedAboutSomePoint ({0} : Set ℝ) := by
    refine ⟨0, 0, ?_⟩
    simp
  have intervalBound : BoundedAboutSomePoint (Icc (0 : ℝ) 1) := by
    refine ⟨0, 1, fun x hx => ?_⟩
    rw [dist_comm]
    exact unitBound x hx
  refine ⟨⟨{0}, singleton_nonempty _, singletonBound⟩,
    ⟨Icc 0 1, ⟨0, le_rfl, zero_le_one⟩, intervalBound⟩, ?_⟩
  have forward : directedDistance {0} (Icc (0 : ℝ) 1) = 0 := by
    refine le_antisymm (Real.iSup_le ?_ le_rfl) (Real.iSup_nonneg fun _ => infDist_nonneg)
    intro x
    apply (infDist_zero_of_mem _).le
    rw [mem_singleton_iff.mp x.property]
    exact ⟨le_rfl, zero_le_one⟩
  have bound (x : Icc (0 : ℝ) 1) : infDist x.val {0} ≤ 1 := by
    rw [infDist_singleton]
    exact unitBound x.val x.property
  have reverse : directedDistance (Icc (0 : ℝ) 1) {0} = 1 := by
    refine le_antisymm (Real.iSup_le bound zero_le_one) ?_
    have bounded : BddAbove (range (fun x : Icc (0 : ℝ) 1 => infDist x.val {0})) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact bound x
    have endpoint := le_ciSup bounded ⟨1, zero_le_one, le_rfl⟩
    simpa only [directedDistance, infDist_singleton, Real.dist_eq, sub_zero, abs_one]
      using endpoint
  exact forward.trans_ne (zero_ne_one.trans_eq reverse.symm)
abbrev DirectedDistancesCanDiffer := @exercise_A_1_5_b -- 236:27-27

/-- Supplied example for Exercise A.1.5(c). Zero distinguishes
the two unit intervals, but the missing endpoints belong to the
closure of the open interval. Both directed distances vanish. -/
theorem exercise_A_1_5_c :
    ∃ A B : NonemptyBoundedSet ℝ, A ≠ B ∧ symmetricDistance A B = 0 := by
  have bound (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : dist 0 x ≤ 1 := by
    rw [dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2
  obtain ⟨middle, left, right⟩ := exists_between (zero_lt_one : (0 : ℝ) < 1)
  let A : NonemptyBoundedSet ℝ :=
    ⟨Ioo 0 1, ⟨middle, left, right⟩, 0, 1, fun x hx => bound x (Ioo_subset_Icc_self hx)⟩
  let B : NonemptyBoundedSet ℝ :=
    ⟨Icc 0 1, ⟨0, le_rfl, zero_le_one⟩, 0, 1, bound⟩
  refine ⟨A, B, ?_, ?_⟩
  · intro same
    have endpoint : (0 : ℝ) ∈ A.val := by
      rw [same]
      exact ⟨le_rfl, zero_le_one⟩
    exact (lt_irrefl (0 : ℝ)) endpoint.1
  · have zero (S T : Set ℝ) (h : ∀ x ∈ S, infDist x T = 0) : directedDistance S T = 0 := by
      exact le_antisymm (Real.iSup_le (fun x : S => (h x.val x.property).le) le_rfl)
        (Real.iSup_nonneg fun _ => infDist_nonneg)
    have forward : directedDistance A.val B.val = 0 :=
      zero _ _ fun _ hx => infDist_zero_of_mem (Ioo_subset_Icc_self hx)
    have reverse : directedDistance B.val A.val = 0 := by
      apply zero
      intro x hx
      apply infDist_zero_of_mem_closure
      change x ∈ closure (Ioo (0 : ℝ) 1)
      rw [closure_Ioo zero_ne_one]
      exact hx
    unfold symmetricDistance
    rw [forward, reverse, max_self]
abbrev DistinctSetsAtZeroDistance := @exercise_A_1_5_c -- 236:28-29

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
