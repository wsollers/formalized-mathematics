import Wilansky.TopologyForAnalysis.Chapter02.Semimetrics
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Ring

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Metric
variable {X : Type*}

theorem problem_2_2_1_a (X : Type*) : IsMetric (discreteDistance (X := X)) := example_2_2_1 X
abbrev VerifyDiscreteDistance := problem_2_2_1_a

theorem problem_2_2_1_b (X : Type*) : IsSemimetric (fun _ _ : X => 0) := example_2_2_2 X
abbrev VerifyZeroDistance := problem_2_2_1_b

section
variable [PseudoMetricSpace X]

theorem problem_2_2_2 (x y a : X) : |dist x a - dist y a| ≤ dist x y := abs_dist_sub_le _ _ _
abbrev FixedEndpointEstimate := @problem_2_2_2

theorem problem_2_2_3 (x y a b : X) : |dist x a - dist y b| ≤ dist x y + dist a b := by
  have left := abs_le.mp (problem_2_2_2 x y a)
  have right := abs_le.mp (problem_2_2_2 a b y)
  rw [dist_comm a y, dist_comm b y] at right
  exact abs_le.mpr ⟨by linarith, by linarith⟩
abbrev TwoEndpointEstimate := @problem_2_2_3

theorem problem_2_2_5_a (unit : ∀ x y : X, dist x y = discreteDistance x y) (a : X) :
    ball a (1/2) = {a} := by
  ext x; by_cases same : x = a <;> norm_num [mem_ball,unit,discreteDistance,same]
abbrev DiscreteHalfCell := @problem_2_2_5_a

theorem problem_2_2_5_b (unit : ∀ x y : X, dist x y = discreteDistance x y) (a : X) :
    closedBall a 1 = univ := by
  ext x; by_cases same : x = a <;> norm_num [mem_closedBall,unit,discreteDistance,same]
abbrev DiscreteUnitDisc := @problem_2_2_5_b

theorem problem_2_2_5_c (unit : ∀ x y : X, dist x y = discreteDistance x y) (a : X) :
    sphere a 1 = {a}ᶜ := by
  ext x; by_cases same : x = a <;> norm_num [mem_sphere,unit,discreteDistance,same]
abbrev DiscreteUnitSphere := @problem_2_2_5_c

theorem problem_2_2_6 (x : X) (S : Set X) : infDist x S = SetDistance {x} S := by
  rw [infDist_eq_iInf]
  change sInf (range _) = sInf (range _)
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨(⟨x,rfl⟩,y),rfl⟩
  · rintro ⟨⟨⟨point,equal⟩,y⟩,rfl⟩
    change point = x at equal
    subst point
    exact ⟨y,rfl⟩
abbrev SingletonSetDistance := @problem_2_2_6

theorem problem_2_2_7 (A B : Set X) : SetDistance A B = ⨅ a : A, infDist a.val B := by
  simp only [infDist_eq_iInf]
  exact ciInf_prod (f := fun pair : A × B => dist pair.1.val pair.2.val)
    ⟨0, forall_mem_range.2 fun _ => dist_nonneg⟩
abbrev IteratedSetDistance := @problem_2_2_7

theorem problem_2_2_8 (A B : Set X) : SetDistance A B = SetDistance B A := by
  change sInf (range _) = sInf (range _)
  apply congrArg sInf
  ext r
  constructor <;> rintro ⟨⟨a,b⟩,rfl⟩ <;> exact ⟨(b,a),dist_comm _ _⟩
abbrev SetDistanceSymmetry := @problem_2_2_8

theorem problem_2_2_9 (A : Set X) (center : X) :
    ediam A ≠ ⊤ ↔ ∃ radius, A ⊆ ball center radius :=
  (p033_l57 A).symm.trans (isBounded_iff_subset_ball center)
abbrev ArbitraryCenterBound := @problem_2_2_9

end

theorem problem_2_2_101 (u : X → X → ℝ) (zeros : ∀ x y, u x y = 0 ↔ x = y)
    (bound : ∀ x y z, u x y ≤ u x z + u y z) : IsMetric u := by
  have diagonal (x) := (zeros x x).2 rfl
  have swap (x y) : u x y ≤ u y x := by simpa [diagonal] using bound x y x
  have symmetry (x y) := le_antisymm (swap x y) (swap y x)
  have nonnegative (x y) : 0 ≤ u x y := by linarith [diagonal x, bound x x y]
  refine ⟨⟨nonnegative, symmetry, diagonal, fun x y z => ?_⟩,
    fun x y different => lt_of_le_of_ne (nonnegative x y) (Ne.symm (mt (zeros x y).1 different))⟩
  rw [symmetry y z]
  exact bound x z y
abbrev CommonEndpointMetricTest := @problem_2_2_101

def discreteSpace (X : Type*) : MetricSpace X where
  toPseudoMetricSpace := asSpace (example_2_2_1 X).1
  eq_of_dist_eq_zero := fun {x y} zero => by
    by_contra different
    exact ((example_2_2_1 X).2 x y different).ne' zero

theorem problem_2_2_102 :
    letI := discreteSpace Bool
    (closedBall true (1/2)).Nonempty ∧ diam (closedBall true (1/2)) < 1/2 := by
  letI := discreteSpace Bool
  rw [(p033_l48 (X := Bool) (fun _ _ => rfl) true).2.1, diam_singleton]
  exact ⟨singleton_nonempty _, by norm_num⟩
abbrev DiscSmallerThanRadius := problem_2_2_102

theorem problem_2_2_103 :
    letI := discreteSpace Bool
    ∀ center : Bool, ∀ r : ℝ, ∃ other : Bool, other ≠ center ∧ ∃ s, sphere center r = sphere other s := by
  letI := discreteSpace Bool
  intro center r
  refine ⟨!center, by cases center <;> decide, ?_⟩
  have unit (x y : Bool) : dist x y = discreteDistance x y := rfl
  by_cases zero : r = 0
  · refine ⟨1, ?_⟩
    ext x; cases x <;> cases center <;> norm_num [mem_sphere, unit, discreteDistance, zero]
  by_cases one : r = 1
  · refine ⟨0, ?_⟩
    ext x; cases x <;> cases center <;> norm_num [mem_sphere, unit, discreteDistance, one]
  refine ⟨r, ?_⟩
  ext x; cases x <;> cases center <;>
    simp [mem_sphere, unit, discreteDistance, Ne.symm zero, Ne.symm one]
abbrev EverySphereHasAnotherCenter := problem_2_2_103

abbrev Ray := ↥(Ici (0 : ℝ))
abbrev ExtendedRay := ↥(insert (-1 : ℝ) (Ici 0))

theorem problem_2_2_104_forward :
    ∃ embedding : Ray → ExtendedRay, IsometryInto embedding := by
  refine ⟨fun x => ⟨x.val, .inr x.property⟩, problem_2_2_10 _ (fun _ _ => rfl)⟩
abbrev RayInclusion := problem_2_2_104_forward

theorem problem_2_2_104_reverse :
    ∃ embedding : ExtendedRay → Ray, IsometryInto embedding := by
  have positive (x : ExtendedRay) : 0 ≤ x.val + 1 := by
    rcases x.property with equal | above
    · change x.val = -1 at equal; linarith
    · change 0 ≤ x.val at above; linarith
  refine ⟨fun x => ⟨x.val+1, positive x⟩, problem_2_2_10 _ ?_⟩
  intro x y
  change dist (x.val+1) (y.val+1) = dist x.val y.val
  simp [Real.dist_eq]
abbrev ShiftExtendedRay := problem_2_2_104_reverse

theorem problem_2_2_104 : ¬ AreIsometric Ray ExtendedRay := by
  rintro ⟨mapping, ⟨_,preserves⟩, onto⟩
  obtain ⟨x,atIsolated⟩ := onto ⟨-1,.inl rfl⟩
  have halfNonnegative : (0 : ℝ) ≤ 1/2 := by norm_num
  let next : Ray := ⟨x.val+1/2, mem_Ici.mpr (add_nonneg (mem_Ici.mp x.property) halfNonnegative)⟩
  have half : dist next x = 1/2 := by
    change dist (x.val+1/2) x.val = _
    norm_num [Real.dist_eq]
  rw [← preserves.dist_eq, atIsolated] at half
  change dist (mapping next).val (-1 : ℝ) = 1/2 at half
  rw [Real.dist_eq] at half
  rcases (mapping next).property with equal | above
  · change (mapping next).val = -1 at equal
    norm_num [equal] at half
  · change 0 ≤ (mapping next).val at above
    linarith [le_abs_self ((mapping next).val - (-1))]
abbrev MutualEmbeddingsWithoutIsometry := problem_2_2_104

end Wilansky.TopologyForAnalysis.Chapter02
