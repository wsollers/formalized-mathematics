import Zorich.MathematicalAnalysis2.Chapter09.MetricProblems
import Zorich.MathematicalAnalysis2.Chapter09.Density
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Data.Nat.GCD.Basic

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric TopologicalSpace

-- PDF 31:4–7. The transformed ball of radius r/(1+r) is exactly
-- the original ball of radius r. In reverse the distance only shrinks.
theorem exercise_9_2_1 {X : Type*} {d : X → X → ℝ} (metric : definition_9_1_1 d) :
    definition_9_1_1 (fun x y => d x y / (1+d x y)) ∧
    metricOpens d = metricOpens (fun x y => d x y / (1+d x y)) := by
  refine ⟨(exercise_9_1_1_b metric).1, ?_⟩
  ext G
  constructor
  · intro opened a member
    obtain ⟨r, positive, inside⟩ := opened a member
    refine ⟨r/(1+r), by positivity, ?_⟩
    intro x near
    apply inside
    have nonnegative := p018_l25 metric x a
    change d x a / (1+d x a) < r/(1+r) at near
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at near
    change d x a < r
    linarith
  · intro opened a member
    obtain ⟨r, positive, inside⟩ := opened a member
    refine ⟨r, positive, ?_⟩
    intro x near
    apply inside
    have nonnegative := p018_l25 metric x a
    exact (div_le_self nonnegative (le_add_of_nonneg_right nonnegative)).trans_lt near

-- PDF 31:8–10. Natural numbers start at one (Volume I §2.2).
-- Arithmetic progressions form a neighborhood base, with a positive
-- common difference and with the given number as the first term.
abbrev PositiveNumber := {n : ℕ // 0 < n}

def p031_l08 (a : PositiveNumber) (d : ℕ) : Set PositiveNumber :=
  {x | ∃ k : ℕ, x.val = a.val + d*k}

def progressionOpens : Set (Set PositiveNumber) :=
  {G | ∀ a ∈ G, ∃ d : ℕ, 0 < d ∧ a.val.Coprime d ∧ p031_l08 a d ⊆ G}

theorem p031_l09 : definition_9_2_1 progressionOpens := by
  refine ⟨fun _ member => member.elim, fun _ _ => ⟨1, by decide, Nat.coprime_one_right _,
    subset_univ _⟩, ?_, ?_⟩
  · intro A sub a member
    obtain ⟨G, belongs, here⟩ := mem_sUnion.mp member
    obtain ⟨d, positive, prime, inside⟩ := sub belongs a here
    exact ⟨d, positive, prime, inside.trans (subset_sUnion_of_mem belongs)⟩
  · intro A sub finite
    induction A, finite using Set.Finite.induction_on with
    | empty =>
      rw [sInter_empty]
      exact fun _ _ => ⟨1, by decide, Nat.coprime_one_right _, subset_univ _⟩
    | @insert G A _ _ previous =>
      rw [sInter_insert]
      intro a member
      obtain ⟨d, positive, prime, first⟩ := sub (mem_insert G A) a member.1
      obtain ⟨e, positive', prime', second⟩ :=
        previous ((subset_insert G A).trans sub) a member.2
      refine ⟨d*e, Nat.mul_pos positive positive', Nat.coprime_mul_iff_right.mpr ⟨prime,prime'⟩, ?_⟩
      rintro x ⟨k, position⟩
      exact ⟨first ⟨e*k, by rw [position, Nat.mul_assoc]⟩,
        second ⟨d*k, by rw [position, Nat.mul_comm d e, Nat.mul_assoc]⟩⟩

theorem p031_l10 (a : PositiveNumber) {d : ℕ} (positive : 0 < d) (prime : a.val.Coprime d) :
    p031_l08 a d ∈ progressionOpens ∧ a ∈ p031_l08 a d := by
  refine ⟨?_, ⟨0,by simp⟩⟩
  rintro x ⟨k, position⟩
  refine ⟨d, positive, ?_, ?_⟩
  · rwa [position, Nat.coprime_add_mul_left_left]
  · rintro y ⟨m, later⟩
    exact ⟨k+m, by rw [later, position, Nat.mul_add, Nat.add_assoc]⟩

-- Choose a common modulus larger than both initial terms and
-- relatively prime to each. Their different residues separate them.
theorem exercise_9_2_2_a : @T2Space PositiveNumber p031_l09.toTopology := by
  refine @T2Space.mk PositiveNumber p031_l09.toTopology ?_
  intro a b different
  let d := a.val*b.val+1
  have positive : 0 < d := Nat.succ_pos _
  have large (m n : PositiveNumber) : m.val < m.val*n.val+1 :=
    Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ n.property)
  have left : a.val < d := large a b
  have right : b.val < d := by unfold d; rw [Nat.mul_comm]; exact large b a
  obtain ⟨opened, member⟩ := p031_l10 a positive
    ((Nat.coprime_mul_left_add_right _ _ _).mpr (Nat.coprime_one_right _))
  obtain ⟨opened', member'⟩ := p031_l10 b positive
    ((Nat.coprime_mul_right_add_right _ _ _).mpr (Nat.coprime_one_right _))
  refine ⟨_, _, opened, opened', member, member', disjoint_left.mpr ?_⟩
  rintro x ⟨k, first⟩ ⟨m, second⟩
  have residue : x.val % d = a.val := by rw [first, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt left]
  rw [second, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt right] at residue
  exact different (Subtype.ext residue.symm)

-- PDF 31:11–12. Open intervals of radius one isolate each integer.
def naturalOpens : Set (Set PositiveNumber) :=
  {U | ∃ G : Set ℝ, IsOpen G ∧ U = (fun n : PositiveNumber => (n.val : ℝ)) ⁻¹' G}

theorem exercise_9_2_2_b : naturalOpens = univ := by
  apply eq_univ_of_forall
  intro U
  refine ⟨⋃ n : U, ball (n.val.val : ℝ) 1, isOpen_iUnion fun _ => p022_l29 _ _, ?_⟩
  ext m
  constructor
  · intro member
    exact mem_iUnion.mpr ⟨⟨m,member⟩,mem_ball_self zero_lt_one⟩
  · intro member
    obtain ⟨n, near⟩ := mem_iUnion.mp member
    change (m.val : ℝ) ∈ ball (n.val.val : ℝ) 1 at near
    rw [mem_ball, Real.dist_eq, abs_lt] at near
    have first : n.val.val < m.val + 1 := by
      exact_mod_cast (show (n.val.val : ℝ) < m.val + 1 by linarith)
    have second : m.val < n.val.val + 1 := by
      exact_mod_cast (show (m.val : ℝ) < n.val.val + 1 by linarith)
    have same : m = n.val := Subtype.ext (by omega)
    exact same.symm ▸ n.property

-- PDF 31:13. The maximal open intervals in an open subset of the
-- line are its connected components. The intervals may be unbounded.
theorem exercise_9_2_2_c (G : Set ℝ) :
    IsOpen G ↔ ∃ A : Set (Set ℝ), A.Countable ∧ A.PairwiseDisjoint id ∧
      (∀ U ∈ A, U.Nonempty ∧ IsOpen U ∧ U.OrdConnected) ∧ G = ⋃₀ A := by
  constructor
  · intro opened
    let A := connectedComponentIn G '' G
    have separated : A.PairwiseDisjoint id := by
      rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ different
      apply disjoint_left.mpr
      intro z first second
      exact different ((connectedComponentIn_eq first).trans (connectedComponentIn_eq second).symm)
    have pieces (U : Set ℝ) (member : U ∈ A) : U.Nonempty ∧ IsOpen U ∧ U.OrdConnected := by
      obtain ⟨x, inside, rfl⟩ := member
      exact ⟨⟨x, mem_connectedComponentIn inside⟩, opened.connectedComponentIn,
        isPreconnected_connectedComponentIn.ordConnected⟩
    -- Give each piece a rational label, different for disjoint pieces.
    have labels (U : A) : ∃ q : ℚ, (q : ℝ) ∈ U.val := by
      obtain ⟨inhabited, openU, _⟩ := pieces U.val U.property
      obtain ⟨_, member, q, rfl⟩ := example_9_2_6.inter_open_nonempty _ openU inhabited
      exact ⟨q, member⟩
    choose label belongs using labels
    have injective : Function.Injective label := by
      intro U V same
      by_contra different
      have disjoint := separated U.property V.property (fun e => different (Subtype.ext e))
      exact disjoint_left.mp disjoint (belongs U) (same.symm ▸ belongs V)
    refine ⟨A, injective.countable, separated, pieces, ?_⟩
    ext x
    constructor
    · intro member
      exact mem_sUnion.mpr ⟨_, ⟨x, member, rfl⟩, mem_connectedComponentIn member⟩
    · rintro ⟨_, ⟨y, _, rfl⟩, inside⟩
      exact connectedComponentIn_subset G y inside
  · rintro ⟨A, _, _, pieces, rfl⟩
    exact isOpen_sUnion fun U member => (pieces U member).2.1

-- PDF 31:14–17. The author uses proper inclusion.
def p031_l14 {X : Type*} (first second : Set (Set X)) := first ⊂ second

theorem exercise_9_2_3_a : p031_l14 progressionOpens naturalOpens := by
  rw [p031_l14, exercise_9_2_2_b]
  refine ⟨subset_univ _, ?_⟩
  intro all
  let a : PositiveNumber := ⟨1,by decide⟩
  obtain ⟨d, positive, _, sub⟩ := all (mem_univ {a}) a rfl
  let b : PositiveNumber := ⟨1+d, by omega⟩
  have member : b ∈ p031_l08 a d := ⟨1, by simp [a,b]⟩
  have same : b = a := sub member
  have : 1 + d = 1 := congrArg Subtype.val same
  omega

abbrev BoundedDistanceTopology := @exercise_9_2_1
abbrev ArithmeticProgression := @p031_l08
abbrev ProgressionTopologyAxioms := @p031_l09
abbrev ProgressionNeighborhood := @p031_l10
abbrev ProgressionsSeparate := @exercise_9_2_2_a
abbrev NaturalSubspaceDiscrete := @exercise_9_2_2_b
abbrev OpenIntervalsOfRealSet := @exercise_9_2_2_c
abbrev StrongerTopology := @p031_l14
abbrev NaturalTopologies := @exercise_9_2_3_a

end
end Zorich.MathematicalAnalysis2.Chapter09
