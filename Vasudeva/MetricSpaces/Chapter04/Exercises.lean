import Vasudeva.MetricSpaces.Chapter01.Differentiable
import Vasudeva.MetricSpaces.Chapter04.Components
import Vasudeva.MetricSpaces.Chapter04.Paths

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter04
open Set Chapter01
variable {X : Type*} [MetricSpace X] {A B C : Set X}

def lobes : Set (ℝ × ℝ) := {p | 4 ≤ p.1^2 - p.2^2}

theorem p174_l45 :
    Separation {p : lobes | p.val.1 < -1} {p : lobes | 1 < p.val.1} := by
  apply separationOfOpen
  · exact ⟨⟨(-2,0), by norm_num [lobes]⟩, by norm_num⟩
  · exact ⟨⟨(2,0), by norm_num [lobes]⟩, by norm_num⟩
  · apply eq_univ_of_forall
    intro p
    change p.val.1 < -1 ∨ 1 < p.val.1
    by_contra! between
    have bound : 4 ≤ p.val.1^2 - p.val.2^2 := p.property
    nlinarith [sq_nonneg p.val.2, mul_nonneg (sub_nonneg.mpr between.1)
      (sub_nonneg.mpr between.2)]
  · refine disjoint_left.mpr fun p below above => ?_
    change p.val.1 < -1 at below
    change 1 < p.val.1 at above
    linarith
  · exact isOpen_lt continuous_subtype_val.fst continuous_const
  · exact isOpen_lt continuous_const continuous_subtype_val.fst
abbrev HyperbolicLobeSeparation := p174_l45

theorem exercise_4_4_1 : Disconnected lobes := ⟨_, _, p174_l45⟩
abbrev HyperbolicRegionDisconnected := exercise_4_4_1

theorem p175_l03 (parts : Separation A B) (C : Set X) :
    C = (C ∩ A) ∪ (C ∩ B) ∧ Disjoint (C ∩ A) (closure (C ∩ B)) ∧
      Disjoint (closure (C ∩ A)) (C ∩ B) ∧
      ((C ∩ A).Nonempty → (C ∩ B).Nonempty →
        Separation {p : C | p.val ∈ A} {p : C | p.val ∈ B}) := by
  refine ⟨by rw [← inter_union_distrib_left, parts.2.2.1, inter_univ], ?_, ?_,
    fun first second => parts.restrict first second⟩
  · exact parts.2.2.2.1.mono inter_subset_right (closure_mono inter_subset_right)
  · exact parts.2.2.2.2.mono (closure_mono inter_subset_right) inter_subset_right
abbrev RestrictASeparation := @p175_l03

theorem exercise_4_4_2 (parts : Separation A B) (together : IsConnected C) :
    C ⊆ A ∨ C ⊆ B :=
  together.isPreconnected.subset_or_subset parts.clopen.isOpen parts.symm.clopen.isOpen
    parts.disjoint (by rw [parts.2.2.1]; exact subset_univ _)
abbrev ConnectedSetChoosesOneSide := @exercise_4_4_2

theorem exercise_4_4_3 [Nonempty X]
    (join : ∀ x y : X, ∃ C : Set X, IsConnected C ∧ x ∈ C ∧ y ∈ C) :
    ConnectedSpace X := by
  apply (p164_l02 X).mpr
  rintro ⟨A, B, parts⟩
  obtain ⟨x, left⟩ := parts.1
  obtain ⟨y, right⟩ := parts.2.1
  obtain ⟨C, connected, first, second⟩ := join x y
  rcases exercise_4_4_2 parts connected with inLeft | inRight
  · exact disjoint_left.mp parts.disjoint (inLeft second) right
  · exact disjoint_left.mp parts.disjoint left (inRight first)
abbrev ConnectedWitnessesForPairs := @exercise_4_4_3

theorem p175_l14_counterexample :
    ¬∀ x y : ℚ, ∃ A B : Set ℚ, Separation A B ∧ x ∈ A ∧ y ∈ B := by
  intro allPairs
  obtain ⟨_, _, parts, first, second⟩ := allPairs 0 0
  exact disjoint_left.mp parts.disjoint first second
abbrev CannotSeparateAPointFromItself := p175_l14_counterexample

theorem definition_4_4_4 (X : Type*) [MetricSpace X] :
    TotallySeparatedSpace X ↔ ∀ x y : X, x ≠ y →
      ∃ A B : Set X, Separation A B ∧ x ∈ A ∧ y ∈ B := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  constructor
  · intro separated x y distinct
    obtain ⟨U, clopen, left, right⟩ := separated distinct
    exact ⟨U, Uᶜ, separationOfClosed ⟨x, left⟩ ⟨y, right⟩ (union_compl_self _)
      disjoint_compl_right clopen.isClosed clopen.compl.isClosed, left, right⟩
  · intro separated x y distinct
    obtain ⟨A, B, parts, left, right⟩ := separated x y distinct
    exact ⟨A, parts.clopen, left, disjoint_left.mp parts.disjoint.symm right⟩
abbrev SeparationOfDistinctPoints := @definition_4_4_4

theorem p175_l18 {x y : ℚ} (ordered : x < y) :
    ∃ c : ℝ, Irrational c ∧ (x : ℝ) < c ∧ c < (y : ℝ) ∧
      Separation {r : ℚ | (r : ℝ) < c} {r : ℚ | c < (r : ℝ)} := by
  obtain ⟨c, irrational, lower, upper⟩ := exists_irrational_btwn
    (show (x : ℝ) < (y : ℝ) by exact_mod_cast ordered)
  exact ⟨c, irrational, lower, upper, rationalCut irrational lower upper⟩
abbrev SeparatingIrrationalCut := @p175_l18

-- Separates distinct points only, because of Errata Vasudeva-021.
theorem exercise_4_4_4 : TotallySeparatedSpace ℚ := by
  apply (definition_4_4_4 ℚ).mpr
  intro x y distinct
  rcases lt_or_gt_of_ne distinct with ordered | reversed
  · obtain ⟨_, _, lower, upper, parts⟩ := p175_l18 ordered
    exact ⟨_, _, parts, lower, upper⟩
  · obtain ⟨_, _, lower, upper, parts⟩ := p175_l18 reversed
    exact ⟨_, _, parts.symm, upper, lower⟩
abbrev RationalPairSeparation := exercise_4_4_4

theorem exercise_4_4_5 [TotallySeparatedSpace X] (x : X) : connectedComponent x = {x} :=
  connectedComponent_eq_singleton x
abbrev SeparatedComponentsAreSingletons := @exercise_4_4_5

theorem p175_l35 (f g : UnitCurve) :
    ∃ curve : Path g f, ∀ t, curve t = (t : ℝ) • f + (1 - (t : ℝ)) • g :=
  ⟨Path.segment g f, fun t => by rw [Path.segment_apply, AffineMap.lineMap_apply_module, add_comm]⟩
abbrev AffineCurvePath := p175_l35

theorem exercise_4_4_6 :
    (∀ f g : UnitCurve, dist f g = ⨆ t, |f t - g t|) ∧
    PathConnectedSpace UnitCurve ∧ ConnectedSpace UnitCurve := by
  have paths : PathConnectedSpace UnitCurve := by
    refine ⟨inferInstance, fun f g => ?_⟩
    obtain ⟨curve, _⟩ := p175_l35 g f
    exact ⟨curve⟩
  letI := paths
  exact ⟨fun f g => by simp only [ContinuousMap.dist_eq_iSup, Real.dist_eq],
    paths, theorem_4_3_4⟩
abbrev UniformCurveSpaceConnected := exercise_4_4_6

theorem exercise_4_4_7 (X : Type*) [MetricSpace X] :
    let pieces := range (connectedComponent : X → Set X)
    (∀ C ∈ pieces, C.Nonempty) ∧ ⋃₀ pieces = univ ∧ pieces.PairwiseDisjoint id := by
  intro pieces
  refine ⟨?_, eq_univ_of_forall (fun x => ⟨_, ⟨x, rfl⟩, mem_connectedComponent⟩), ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact connectedComponent_nonempty
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ different
    exact p170_l03 different
abbrev PartitionByComponents := @exercise_4_4_7

end Vasudeva.MetricSpaces.Chapter04
