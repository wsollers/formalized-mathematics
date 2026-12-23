import Zorich.MathematicalAnalysis2.Chapter09.Balls
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric Bornology

variable {X : Type*} [MetricSpace X]

-- PDF 26:3–9. For nonempty sets the distances have the lower bound zero.
def p026_l03 (A B : Set X) :=
  sInf {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = r}

theorem p026_l05 (x : X) (B : Set X) (inhabited : B.Nonempty) :
    p026_l03 {x} B = infDist x B ∧ p026_l03 B {x} = infDist x B := by
  have below : BddBelow {r : ℝ | ∃ b ∈ B, dist x b = r} := by
    refine ⟨0, ?_⟩
    rintro r ⟨b, _, rfl⟩
    exact dist_nonneg
  have identity : sInf {r : ℝ | ∃ b ∈ B, dist x b = r} = infDist x B := by
    apply le_antisymm
    · exact (le_infDist inhabited).mpr fun b member => csInf_le below ⟨b, member, rfl⟩
    obtain ⟨b, member⟩ := inhabited
    refine le_csInf ⟨dist x b, b, member, rfl⟩ ?_
    rintro r ⟨y, inside, rfl⟩
    exact infDist_le_dist_of_mem inside
  unfold p026_l03
  simp only [mem_singleton_iff, exists_eq_left, dist_comm _ x]
  exact ⟨identity, identity⟩

theorem exercise_9_1_5_a :
    ∃ A B : Set ℝ, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ p026_l03 A B = 0 := by
  have ray : (Ioi (0:ℝ)).Nonempty := ⟨1, by norm_num⟩
  refine ⟨{0}, Ioi 0, singleton_nonempty _, ray, by simp, ?_⟩
  rw [(p026_l05 _ _ ray).1, ← mem_closure_iff_infDist_zero ray, closure_Ioi]
  exact self_mem_Ici

-- PDF 26:10–16. The formula needs a real supremum in both directions.
def p026_l13 (A B : Set X) := sSup ((fun a => infDist a B) '' A)

def p026_l10 (A B : Set X) := max (p026_l13 A B) (p026_l13 B A)

-- A singleton and the whole line are closed, but one of these suprema
-- has no finite upper bound. An empty target has no real infimum either.
theorem exercise_9_1_5_b_obstruction :
    IsClosed (univ : Set ℝ) ∧ IsClosed ({0} : Set ℝ) ∧
      ¬ BddAbove ((fun x : ℝ => infDist x {0}) '' univ) ∧
      ¬ ∃ r : ℝ, IsGLB ((fun x : ℝ => dist 0 x) '' ∅) r := by
  refine ⟨isClosed_univ, isClosed_singleton, ?_, ?_⟩
  · rintro ⟨M, bound⟩
    have below : infDist (M+1) {0} ≤ M := bound ⟨M+1, mem_univ _, rfl⟩
    rw [infDist_singleton, Real.dist_eq, sub_zero] at below
    linarith [le_abs_self (M+1)]
  rintro ⟨r, greatest⟩
  have tooLarge : r + 1 ≤ r := greatest.2 (by simp)
  linarith

abbrev ClosedBody (X : Type*) [MetricSpace X] :=
  {A : Set X // A.Nonempty ∧ IsClosed A ∧ IsBounded A}

namespace ClosedBody
variable {A B C : ClosedBody X}

private theorem bounded (A B : ClosedBody X) :
    BddAbove ((fun x : X => infDist x B.val) '' A.val) := by
  obtain ⟨b, member⟩ := B.property.1
  obtain ⟨r, inside⟩ := (isBounded_iff_subset_closedBall b).mp A.property.2.2
  refine ⟨r, ?_⟩
  rintro _ ⟨x, belongs, rfl⟩
  exact (infDist_le_dist_of_mem member).trans (mem_closedBall.mp (inside belongs))

private theorem directedBound (B : ClosedBody X) {x : X} (member : x ∈ A.val) :
    infDist x B.val ≤ p026_l13 A.val B.val :=
  le_csSup (bounded A B) ⟨x, member, rfl⟩

private theorem directedLe {M : ℝ} (bound : ∀ x ∈ A.val, infDist x B.val ≤ M) :
    p026_l13 A.val B.val ≤ M := by
  apply csSup_le (A.property.1.image _)
  rintro _ ⟨x, member, rfl⟩
  exact bound x member

private theorem directedTriangle (A B C : ClosedBody X) :
    p026_l13 A.val C.val ≤ p026_l13 A.val B.val + p026_l13 B.val C.val := by
  apply directedLe
  intro x member
  refine le_trans ?_ (add_le_add_left (directedBound B (A := A) member) _)
  rw [← sub_le_iff_le_add]
  apply (le_infDist B.property.1).mpr
  intro y inside
  have estimate : infDist x C.val ≤ infDist y C.val + dist x y :=
    infDist_le_infDist_add_dist
  linarith [directedBound C (A := B) inside]

private theorem contained (small : p026_l13 A.val B.val ≤ 0) : A.val ⊆ B.val := by
  intro x member
  have zero := le_antisymm ((directedBound B (A := A) member).trans small) infDist_nonneg
  exact B.property.2.1.closure_subset ((mem_closure_iff_infDist_zero B.property.1).mpr zero)

private theorem directedSelf (A : ClosedBody X) : p026_l13 A.val A.val = 0 := by
  obtain ⟨x, member⟩ := A.property.1
  exact le_antisymm (directedLe (fun _ h => (infDist_zero_of_mem h).le))
    (infDist_nonneg.trans (directedBound A (A := A) member))

end ClosedBody

open ClosedBody

theorem exercise_9_1_5_b_corrected (X : Type*) [MetricSpace X] :
    definition_9_1_1 (fun A B : ClosedBody X => p026_l10 A.val B.val) := by
  refine ⟨?_, fun _ _ => max_comm _ _, ?_⟩
  · intro A B
    constructor
    · intro same
      have small := max_le_iff.mp same.le
      exact Subtype.ext (Subset.antisymm (contained small.1) (contained small.2))
    rintro rfl
    rw [p026_l10, max_self, directedSelf]
  intro A B C
  unfold p026_l10
  apply max_le
  · exact (directedTriangle A B C).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  rw [add_comm]
  exact (directedTriangle C B A).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

abbrev SetDistance := @p026_l03
abbrev PointSetDistance := @p026_l05
abbrev DisjointWithZeroDistance := @exercise_9_1_5_a
abbrev DirectedDistance := @p026_l13
abbrev SymmetricSetDistance := @p026_l10
abbrev InfiniteSeparation := @exercise_9_1_5_b_obstruction
abbrev HausdorffMetric := @exercise_9_1_5_b_corrected

end
end Zorich.MathematicalAnalysis2.Chapter09
