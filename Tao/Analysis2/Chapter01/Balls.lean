import Tao.Analysis2.Chapter01.FiniteMetrics
import Mathlib.Algebra.BigOperators.Fin

/-! §1.2. Balls, types of points, and closure (PDF 24–25). -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Set Topology
open scoped Classical

variable {X : Type*} {d : X → X → ℝ}

def definition_1_2_1 (d : X → X → ℝ) (x : X) (r : ℝ) := {y | d y x < r}

abbrev OpenBall := @definition_1_2_1

lemma ballBridge [PseudoMetricSpace X] (x : X) (r : ℝ) :
    OpenBall dist x r = Metric.ball x r := rfl

lemma unitDiscreteBall (x : X) : OpenBall discreteDistance x 1 = {x} := by
  ext y
  by_cases h : y = x <;> simp [OpenBall, definition_1_2_1, discreteDistance, h]

theorem example_1_2_2 :
    OpenBall euclideanDistance (0 : Coordinates 2) 1 = {p | p 0 ^ 2 + p 1 ^ 2 < 1} ∧
    OpenBall taxicabDistance (0 : Coordinates 2) 1 = {p | |p 0| + |p 1| < 1} ∧
    OpenBall discreteDistance (0 : Coordinates 2) 1 = {0} ∧
    ∀ r : ℝ, 1 < r → OpenBall discreteDistance (0 : Coordinates 2) r = univ := by
  refine ⟨?_, ?_, unitDiscreteBall _, fun r hr => ?_⟩
  · ext p
    simp [OpenBall, definition_1_2_1, euclideanDistance, Fin.sum_univ_two,
      Real.sqrt_lt' zero_lt_one]
  · ext p
    simp [OpenBall, definition_1_2_1, taxicabDistance, Fin.sum_univ_two]
  · ext p
    simp only [OpenBall, definition_1_2_1, mem_setOf_eq, discreteDistance, mem_univ, iff_true]
    split <;> linarith

abbrev UnitBallShapes := example_1_2_2

theorem example_1_2_3 : OpenBall RealDistance 5 2 = Ioo 3 7 := by
  ext x
  change |x - 5| < 2 ↔ 3 < x ∧ x < 7
  rw [abs_lt]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

abbrev IntervalAsBall := example_1_2_3

theorem remark_1_2_4 (hd : MetricLaws d) (x : X) :
    (∀ r s : ℝ, r ≤ s → OpenBall d x r ⊆ OpenBall d x s) ∧
    (∀ r : ℝ, 0 < r → x ∈ OpenBall d x r) ∧
    ∀ r : ℝ, r ≤ 0 → OpenBall d x r = ∅ := by
  refine ⟨fun _ _ hrs _ h => lt_of_lt_of_le h hrs, fun _ hr => (hd.self x).trans_lt hr, ?_⟩
  exact fun _ hr => eq_empty_of_forall_notMem fun y => not_lt.mpr (hr.trans (hd.nonneg y x))

abbrev BallRadiusLaws := @remark_1_2_4

def definition_1_2_5_interior (d : X → X → ℝ) (E : Set X) :=
  {x | ∃ r : ℝ, 0 < r ∧ OpenBall d x r ⊆ E}

abbrev InteriorOf := @definition_1_2_5_interior

def definition_1_2_5_exterior (d : X → X → ℝ) (E : Set X) :=
  {x | ∃ r : ℝ, 0 < r ∧ OpenBall d x r ∩ E = ∅}

abbrev ExteriorOf := @definition_1_2_5_exterior

def definition_1_2_5_boundary (d : X → X → ℝ) (E : Set X) :=
  {x | x ∉ InteriorOf d E ∧ x ∉ ExteriorOf d E}

abbrev BoundaryOf := @definition_1_2_5_boundary

theorem remark_1_2_6 (hd : MetricLaws d) (E : Set X) :
    InteriorOf d E ⊆ E ∧ ExteriorOf d E ⊆ Eᶜ ∧ Disjoint (InteriorOf d E) (ExteriorOf d E) := by
  have hi : InteriorOf d E ⊆ E := by
    rintro x ⟨r, hr, h⟩
    exact h ((remark_1_2_4 hd x).2.1 r hr)
  have he : ExteriorOf d E ⊆ Eᶜ := by
    rintro x ⟨r, hr, h⟩ hx
    exact Set.notMem_empty x (h ▸ (show x ∈ OpenBall d x r ∩ E from
      ⟨(remark_1_2_4 hd x).2.1 r hr, hx⟩))
  exact ⟨hi, he, Set.disjoint_left.mpr fun _ h k => he k (hi h)⟩

abbrev InteriorExteriorMembership := @remark_1_2_6

theorem example_1_2_8 (E : Set X) :
    InteriorOf discreteDistance E = E ∧ ExteriorOf discreteDistance E = Eᶜ ∧
      BoundaryOf discreteDistance E = ∅ := by
  have h := remark_1_2_6 (example_1_1_11 X) E
  have hi := Subset.antisymm h.1 (show E ⊆ InteriorOf discreteDistance E from
    fun x hx => ⟨1, zero_lt_one, by rw [unitDiscreteBall]; exact singleton_subset_iff.mpr hx⟩)
  have he := Subset.antisymm h.2.1 (show Eᶜ ⊆ ExteriorOf discreteDistance E from
    fun x hx => ⟨1, zero_lt_one, by rw [unitDiscreteBall]; exact singleton_inter_eq_empty.mpr hx⟩)
  exact ⟨hi, he, by ext; simp [BoundaryOf, definition_1_2_5_boundary, hi, he]⟩

abbrev DiscreteRegions := @example_1_2_8
abbrev exercise_1_2_1 := @example_1_2_8
abbrev VerifyDiscreteRegions := @exercise_1_2_1

def definition_1_2_9 (d : X → X → ℝ) (E : Set X) :=
  {x | ∀ r : ℝ, 0 < r → (OpenBall d x r ∩ E).Nonempty}

abbrev ClosureOf := @definition_1_2_9

lemma closureBridge [PseudoMetricSpace X] (E : Set X) : ClosureOf dist E = closure E := by
  ext x
  rw [Metric.mem_closure_iff]
  constructor
  · intro h r hr
    obtain ⟨y, hy, hE⟩ := h r hr
    exact ⟨y, hE, by rw [dist_comm]; exact hy⟩
  · intro h r hr
    obtain ⟨y, hE, hy⟩ := h r hr
    exact ⟨y, by change dist y x < r; rw [dist_comm]; exact hy, hE⟩

lemma interiorBridge [PseudoMetricSpace X] (E : Set X) : InteriorOf dist E = interior E := by
  ext x
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  rfl

lemma exteriorBridge (d : X → X → ℝ) (E : Set X) : ExteriorOf d E = (ClosureOf d E)ᶜ := by
  ext x
  simp only [ExteriorOf, definition_1_2_5_exterior, mem_setOf_eq, ClosureOf, definition_1_2_9,
    mem_compl_iff, not_forall, not_nonempty_iff_eq_empty, exists_prop]

lemma boundaryBridge [PseudoMetricSpace X] (E : Set X) : BoundaryOf dist E = frontier E := by
  ext x
  simp only [BoundaryOf, definition_1_2_5_boundary, frontier, exteriorBridge, closureBridge,
    interiorBridge, mem_setOf_eq, mem_compl_iff, not_not, mem_sdiff, and_comm]

theorem example_1_2_7 :
    OpenBall RealDistance (3 / 2) (1 / 10) ⊆ Ico 1 2 ∧
    OpenBall RealDistance 3 (1 / 10) ∩ Ico 1 2 = ∅ ∧
    InteriorOf RealDistance (Ico 1 2) = Ioo 1 2 ∧
    ExteriorOf RealDistance (Ico 1 2) = Iio 1 ∪ Ioi 2 ∧
    BoundaryOf RealDistance (Ico 1 2) = {1, 2} ∧
    (1 : ℝ) ∈ Ico 1 2 ∧ (2 : ℝ) ∉ Ico 1 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · intro x hx
    change |x - 3 / 2| < 1 / 10 at hx
    rw [abs_lt] at hx
    constructor <;> linarith
  · apply eq_empty_of_forall_notMem
    rintro x ⟨hx, _, hu⟩
    change |x - 3| < 1 / 10 at hx
    rw [abs_lt] at hx
    linarith
  · exact (interiorBridge _).trans interior_Ico
  · change ExteriorOf dist (Ico (1 : ℝ) 2) = _
    rw [exteriorBridge, closureBridge, closure_Ico (by norm_num)]
    ext x
    change ¬ (1 ≤ x ∧ x ≤ 2) ↔ x < 1 ∨ 2 < x
    rw [not_and_or, not_le, not_le]
  · exact (boundaryBridge _).trans (frontier_Ico (by norm_num))

abbrev HalfOpenIntervalRegions := example_1_2_7

/-- On the line the approximation permits equality at the edge of the tolerance. -/
def RealAdherentTo (E : Set ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y ∈ E, |x - y| ≤ ε

def realClosureByAdherence (E : Set ℝ) : Set ℝ := {x | RealAdherentTo E x}

theorem p025_l40 (E : Set ℝ) (x : ℝ) :
    (x ∈ ClosureOf RealDistance E ↔ RealAdherentTo E x) ∧
      ClosureOf RealDistance E = realClosureByAdherence E := by
  have agreement (center : ℝ) :
      center ∈ ClosureOf RealDistance E ↔ RealAdherentTo E center := by
    constructor
    · intro meetsBall ε positive
      obtain ⟨y, inBall, inSet⟩ := meetsBall ε positive
      change |y - center| < ε at inBall
      exact ⟨y, inSet, by rw [abs_sub_comm]; exact inBall.le⟩
    · intro adherent radius positive
      obtain ⟨y, inSet, close⟩ := adherent (radius / 2) (half_pos positive)
      refine ⟨y, ?_, inSet⟩
      change |y - center| < radius
      rw [abs_sub_comm]
      exact close.trans_lt (half_lt_self positive)
  exact ⟨agreement x, Set.ext agreement⟩

abbrev RealAdherenceAgreement := p025_l40

end
end Tao.Analysis2.Chapter01
