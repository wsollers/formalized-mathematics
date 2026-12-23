import Zorich.MathematicalAnalysis2.Chapter09.Topologies
import Mathlib.SetTheory.Cardinal.Basic

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric TopologicalSpace Cardinal
open Zorich.MathematicalAnalysis1.Chapter07

universe u
variable {X : Type u} {k : ℕ}

-- PDF 28:3–4. The cardinal minimum exists because all open sets
-- together form a base and cardinal numbers are well ordered.
def baseSizes (X : Type u) [TopologicalSpace X] : Set Cardinal.{u} :=
  {κ | ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B = κ}

def definition_9_2_4 (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sInf (baseSizes X)

theorem p028_l03 (X : Type u) [TopologicalSpace X] :
    IsLeast (baseSizes X) (definition_9_2_4 X) :=
  isLeast_csInf ⟨_, {G : Set X | IsOpen G}, isTopologicalBasis_opens, rfl⟩

-- PDF 28:7–9. Centers are arbitrary k-tuples of rational numbers
-- and radii are strictly positive rationals.
def rationalCenter (q : Fin k → ℚ) : Point k := WithLp.toLp 2 fun i => (q i : ℝ)

def p028_l07 (k : ℕ) : Set (Set (Point k)) :=
  Set.range fun data : (Fin k → ℚ) × {r : ℚ // 0 < r} =>
    ball (rationalCenter data.1) (data.2.val : ℝ)

-- Apply the upper estimate of Volume I (7.2) after approximating
-- each coordinate to within r/√k.
lemma rationalCenterNear (positive : 0 < k) (x : Point k) {r : ℝ} (radius : 0 < r) :
    ∃ q : Fin k → ℚ, dist x (rationalCenter q) < r := by
  have factor : 0 < √(k : ℝ) := by positivity
  have find (i : Fin k) : ∃ q : ℚ, x i < q ∧ (q : ℝ) < x i + r / √(k : ℝ) :=
    exists_rat_btwn (lt_add_of_pos_right _ (div_pos radius factor))
  choose q left right using find
  obtain ⟨_, j, _, bound⟩ := p430_l49 x (rationalCenter q) ⟨0,positive⟩
  refine ⟨q, bound.trans_lt ?_⟩
  rw [mul_comm, ← lt_div_iff₀ factor]
  change |x j - (q j : ℝ)| < _
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (left j))]
  linarith [right j]

-- A rational radius smaller than half the available radius leaves
-- room to move the center by less than that same rational radius.
theorem p028_l09 (positive : 0 < k) :
    (p028_l07 k).Countable ∧ IsTopologicalBasis (p028_l07 k) := by
  refine ⟨countable_range _, isTopologicalBasis_of_isOpen_of_nhds ?_ ?_⟩
  · rintro _ ⟨data,rfl⟩
    exact p022_l29 _ _
  · intro x G member opened
    obtain ⟨r, radius, inside⟩ := (definition_9_1_3 G).mp opened x member
    obtain ⟨s, lower, upper⟩ := exists_rat_btwn (half_pos radius)
    obtain ⟨q, close⟩ := rationalCenterNear positive x lower
    refine ⟨ball (rationalCenter q) s, ⟨(q,⟨s, by exact_mod_cast lower⟩),rfl⟩,
      mem_ball.mpr close, (ball_subset_ball' ?_).trans inside⟩
    rw [dist_comm]
    linarith

-- Points with the same membership in each generator have the same
-- membership in every open set obtained by intersections and unions.
private lemma agreesOnGenerated {B : Set (Set X)} {x y : X}
    (same : ∀ G ∈ B, x ∈ G ↔ y ∈ G) (U : Set X) (generated : GenerateOpen B U) :
    x ∈ U ↔ y ∈ U := by
  induction generated with
  | basic G member => exact same G member
  | univ => simp
  | inter _ _ _ _ first second => exact and_congr first second
  | sUnion A _ family =>
    simp only [mem_sUnion]
    exact exists_congr fun U => and_congr_right fun member => family U member

-- PDF 28:9–12. Any finite list of generators would give only
-- finitely many membership patterns, yet balls separate all points.
theorem p028_l10 (positive : 0 < k) {B : Set (Set (Point k))}
    (generates : inferInstanceAs (TopologicalSpace (Point k)) = generateFrom B) : B.Infinite := by
  intro finite
  haveI := finite.to_subtype
  let point (n : ℕ) : Point k := WithLp.toLp 2 fun _ => (n : ℝ)
  let pattern (n : ℕ) : Set B := {G | point n ∈ G.val}
  apply not_injective_infinite_finite pattern
  intro n m patterns
  have same (G : Set (Point k)) (member : G ∈ B) : point n ∈ G ↔ point m ∈ G :=
    Set.ext_iff.mp patterns ⟨G,member⟩
  have equal : point n = point m := by
    by_contra distinct
    let U := ball (point n) (dist (point m) (point n))
    have opened : IsOpen U := p022_l29 _ _
    have generated : GenerateOpen B U := by
      change @IsOpen _ (generateFrom B) U
      rw [← generates]
      exact opened
    have near := (agreesOnGenerated same U generated).mp (mem_ball_self (dist_pos.mpr (Ne.symm distinct)))
    exact lt_irrefl _ (mem_ball.mp near)
  have coordinate : (n : ℝ) = m := congrArg (fun x : Point k => x ⟨0,positive⟩) equal
  exact_mod_cast coordinate

theorem example_9_2_3 (positive : 0 < k) : definition_9_2_4 (Point k) = ℵ₀ := by
  obtain ⟨countable, basis⟩ := p028_l09 positive
  obtain ⟨⟨smallest, base, size⟩, minimum⟩ := p028_l03 (Point k)
  apply le_antisymm
  · exact (minimum ⟨_, basis, rfl⟩).trans (le_aleph0_iff_set_countable.mpr countable)
  · rw [← size]
    exact aleph0_le_mk_iff.mpr (p028_l10 positive base.eq_generateFrom).to_subtype

section Neighborhoods

variable [TopologicalSpace X]

-- PDF 28:13–16. Here a neighborhood must itself be open.
def definition_9_2_5 (x : X) (U : Set X) : Prop := IsOpen U ∧ x ∈ U

def p028_l15 (x : X) := {U | definition_9_2_5 x U}

-- PDF 28:17–23. Each open set containing x serves as its own
-- neighborhood there. No membership choice is needed for the empty set.
theorem p028_l17 : IsTopologicalBasis (⋃ x : X, p028_l15 x) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · intro U member
    obtain ⟨x, neighborhood⟩ := mem_iUnion.mp member
    exact neighborhood.1
  · intro x U member opened
    exact ⟨U, mem_iUnion.mpr ⟨x, opened, member⟩, member, Subset.rfl⟩

theorem p028_l18 :
    {G : Set X | IsOpen G} = {G | ∃ A ⊆ ⋃ x : X, p028_l15 x, G = ⋃₀ A} :=
  p027_l42 p028_l17

end Neighborhoods

abbrev TopologicalWeight := @definition_9_2_4
abbrev LeastBaseCardinality := @p028_l03
abbrev RationalEuclideanBalls := @p028_l07
abbrev CountableEuclideanBase := @p028_l09
abbrev NoFiniteGenerators := @p028_l10
abbrev EuclideanWeight := @example_9_2_3
abbrev TopologicalNeighborhood := @definition_9_2_5
abbrev NeighborhoodFamily := @p028_l15
abbrev NeighborhoodBase := @p028_l17
abbrev TopologyFromNeighborhoods := @p028_l18

end
end Zorich.MathematicalAnalysis2.Chapter09
