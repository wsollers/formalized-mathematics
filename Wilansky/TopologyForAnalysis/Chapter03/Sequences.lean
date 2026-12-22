import Wilansky.TopologyForAnalysis.Chapter02.RightHalfOpen
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology Chapter02
variable {X : Type*}

-- Index n represents the positive integer n + 1.
abbrev p046_l04 (X : Type*) := ℕ → X
abbrev Sequence := p046_l04

abbrev p046_l08 [TopologicalSpace X] (u : Sequence X) (x : X) := Tendsto u atTop (𝓝 x)
abbrev SequenceLimit := @p046_l08

theorem p046_l09 (property : ℕ → Prop) :
    (∀ᶠ n in atTop, property n) ↔ ∃ r : ℝ, ∀ n : ℕ, r ≤ n + (1 : ℝ) → property n := by
  constructor
  · intro eventual
    obtain ⟨start,tail⟩ := eventually_atTop.1 eventual
    exact ⟨start + (1 : ℝ), fun n large => tail n (by exact_mod_cast le_of_add_le_add_right large)⟩
  · rintro ⟨r,tail⟩
    obtain ⟨start,large⟩ := exists_nat_gt r
    refine eventually_atTop.2 ⟨start,fun n late => tail n ?_⟩
    have : (start : ℝ) ≤ n := by exact_mod_cast late
    linarith
abbrev RealThresholdForEventuality := p046_l09

abbrev p046_l11 (u : Sequence ℝ) := Tendsto u atTop (𝓝 0)
abbrev NullSequence := p046_l11

theorem example_3_1_1_a (u : Sequence ℝ) (x : ℝ) :
    Tendsto u atTop (𝓝 x) ↔ ∀ ε > 0, ∃ r : ℝ, ∀ n : ℕ,
      r ≤ n + (1 : ℝ) → |u n - x| < ε := by
  simp only [Metric.tendsto_nhds, Real.dist_eq, p046_l09]
abbrev RealSequenceCriterion := example_3_1_1_a

theorem example_3_1_1_b [PseudoMetricSpace X] (u : Sequence X) (x : X) :
    Tendsto u atTop (𝓝 x) ↔ NullSequence (fun n => dist (u n) x) :=
  tendsto_iff_dist_tendsto_zero
abbrev NullDistanceCriterion := @example_3_1_1_b

theorem example_3_1_2 :
    let horizontal := fun p q : ℝ × ℝ => |p.1 - q.1|
    let terms := fun n => (reciprocal n, (0 : ℝ))
    IsSemimetric horizontal ∧ ∀ y : ℝ,
      Tendsto terms atTop (@nhds _ (DistanceTopology horizontal) (0,y)) := by
  let distance := fun p q : ℝ × ℝ => dist p.1 q.1
  have law : IsSemimetric distance := pullbackLaw Prod.fst
  have formula : (fun p q : ℝ × ℝ => |p.1 - q.1|) = distance := by
    funext p q; exact (Real.dist_eq _ _).symm
  dsimp only
  rw [formula]
  refine ⟨law,fun y => ?_⟩
  letI := asSpace law
  change Tendsto _ _ (@nhds _ (DistanceTopology (dist : ℝ × ℝ → ℝ × ℝ → ℝ)) _)
  rw [p035_l32, tendsto_iff_dist_tendsto_zero]
  change Tendsto (fun n => dist (reciprocal n) (0 : ℝ)) _ _
  simpa only [Real.dist_eq, sub_zero, abs_of_pos (reciprocalPositive _)] using
    (show NullSequence reciprocal from tendsto_one_div_add_atTop_nhds_zero_nat)
abbrev HorizontalGaugeManyLimits := example_3_1_2

def p046_l30 [TopologicalSpace X] (u : Sequence X) (x : X) :=
  Tendsto u atTop (𝓝 x) ∧ ∀ y, Tendsto u atTop (𝓝 y) → y = x
abbrev UniqueSequenceLimit := @p046_l30

def p047_l06 (first second : TopologicalSpace X) :=
  ∀ (u : Sequence X) (x : X), Tendsto u atTop (@nhds X first x) →
    Tendsto u atTop (@nhds X second x)
abbrev SequentiallyStronger := @p047_l06

def p047_l08 (first second : TopologicalSpace X) :=
  SequentiallyStronger first second ∧ SequentiallyStronger second first
abbrev SequentiallyEquivalent := @p047_l08

section
variable [TopologicalSpace X] {x : X} {S : Set X}

abbrev definition_3_1_1_a (x : X) := (𝓝 x).IsCountablyGenerated
abbrev FirstCountableAt := @definition_3_1_1_a

abbrev definition_3_1_1_b (X : Type*) [TopologicalSpace X] := FirstCountableTopology X
abbrev FirstCountable := @definition_3_1_1_b

theorem problem_3_1_7 (countable : FirstCountableAt x) :
    ∃ V : ℕ → Set X, Antitone V ∧ LocalBase x (range V) := by
  letI : (𝓝 x).IsCountablyGenerated := countable
  obtain ⟨V,basis⟩ := (𝓝 x).exists_antitone_basis
  refine ⟨V,basis.antitone,?_,?_⟩
  · rintro _ ⟨n,rfl⟩; exact basis.mem n
  · intro N near
    obtain ⟨n,inside⟩ := basis.mem_iff.1 near
    exact ⟨_,⟨n,rfl⟩,inside⟩
abbrev ShrinkingLocalSequence := @problem_3_1_7

theorem p047_l27 (x : X) :
    FirstCountableAt x ↔ ∃ B : Set (Set X), B.Countable ∧ LocalBase x B := by
  constructor
  · intro countable
    obtain ⟨V,_,base⟩ := problem_3_1_7 countable
    exact ⟨_,countable_range V,base⟩
  · rintro ⟨B,small,near,refines⟩
    have basis : (𝓝 x).HasBasis (· ∈ B) id := by
      refine ⟨fun {N} => ⟨refines N,?_⟩⟩
      rintro ⟨U,member,inside⟩
      exact mem_of_superset (near U member) inside
    exact HasCountableBasis.isCountablyGenerated ⟨basis,small⟩
abbrev CountableLocalBaseCriterion := @p047_l27

theorem example_3_1_4 [Finite X] : FirstCountableTopology X := by
  refine ⟨fun x => (p047_l27 x).2 ⟨(𝓝 x).sets,to_countable _,fun _ h => h,?_⟩⟩
  exact fun N near => ⟨N,near,Subset.rfl⟩
abbrev FiniteFirstCountable := @example_3_1_4

theorem problem_3_1_1 {u : Sequence X} (constant : ∀ᶠ n in atTop, u n = x) :
    Tendsto u atTop (𝓝 x) := by
  exact tendsto_const_nhds.congr' (constant.mono fun _ equal => equal.symm)
abbrev EventuallyConstantConverges := @problem_3_1_1

theorem problem_3_1_3 {u : Sequence X} (inside : ∀ n, u n ∈ S)
    (limit : Tendsto u atTop (𝓝 x)) : x ∈ closure S :=
  seqClosure_subset_closure ⟨u,inside,limit⟩
abbrev SequenceLimitInClosure := @problem_3_1_3

abbrev p048_l56 (V : ℕ → Set X) := Antitone V
abbrev Shrinking := @p048_l56

theorem problem_3_1_5 {u : Sequence X} {V : ℕ → Set X} (base : LocalBase x (range V))
    (shrinks : Antitone V) (chosen : ∀ n, u n ∈ V n) : Tendsto u atTop (𝓝 x) := by
  intro N near
  obtain ⟨_,⟨n,rfl⟩,included⟩ := base.2 N near
  exact eventually_atTop.2 ⟨n,fun k late => included (shrinks late (chosen k))⟩
abbrev ShrinkingSelectionsConverge := @problem_3_1_5

theorem theorem_3_1_1 (countable : FirstCountableAt x) :
    x ∈ closure S ↔ ∃ u : Sequence X, (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 x) := by
  refine ⟨fun adherent => ?_,fun ⟨_,inside,limit⟩ => problem_3_1_3 inside limit⟩
  obtain ⟨V,shrinks,base⟩ := problem_3_1_7 countable
  have meets (n : ℕ) := mem_closure_iff_nhds.1 adherent _ (base.1 _ ⟨n,rfl⟩)
  choose u selected using meets
  exact ⟨u,fun n => (selected n).2,problem_3_1_5 base shrinks (fun n => (selected n).1)⟩
abbrev ClosureBySequenceAtPoint := @theorem_3_1_1

theorem problem_3_1_8 {u : Sequence X} (limit : Tendsto u atTop (𝓝 x))
    {indices : ℕ → ℕ} (increasing : StrictMono indices) :
    Tendsto (u ∘ indices) atTop (𝓝 x) := limit.comp increasing.tendsto_atTop
abbrev SubsequenceRetainsLimit := @problem_3_1_8
end

theorem example_3_1_5 [PseudoMetricSpace X] : FirstCountableTopology X :=
  ⟨fun x => (p047_l27 x).2 ⟨_,countable_range _,example_2_6_1_a x⟩⟩
abbrev SemimetricFirstCountable := @example_3_1_5

theorem problem_3_1_9 {first second : TopologicalSpace X} (finer : first ≤ second) :
    SequentiallyStronger first second := fun _ _ limit => limit.mono_right (nhds_mono finer)
abbrev RefinementPreservesLimits := @problem_3_1_9

theorem problem_3_1_104 {first second : TopologicalSpace X}
    (countable : @FirstCountableTopology X first)
    (extract : ∀ (u : Sequence X) x, Tendsto u atTop (@nhds X first x) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (@nhds X second x)) :
    first ≤ second := by
  letI := first
  apply (lemma_2_5_1 first second).2
  intro S x adherent
  obtain ⟨u,inside,limit⟩ := (theorem_3_1_1 (x := x) (S := S)
    (countable.nhds_generated_countable x)).1 adherent
  obtain ⟨φ,_,subsequence⟩ := extract u x limit
  exact @problem_3_1_3 X second x S (u ∘ φ) (fun n => inside (φ n)) subsequence
abbrev RefinementBySubsequenceSelection := @problem_3_1_104

theorem theorem_3_1_2 (first second : TopologicalSpace X)
    (countable : @FirstCountableTopology X first) :
    first ≤ second ↔ SequentiallyStronger first second :=
  ⟨problem_3_1_9,fun preserves => problem_3_1_104 countable fun u x limit =>
    ⟨id,strictMono_id,preserves u x limit⟩⟩
abbrev FirstCountableRefinement := @theorem_3_1_2

theorem theorem_3_1_3 (first second : TopologicalSpace X)
    (left : @FirstCountableTopology X first) (right : @FirstCountableTopology X second) :
    first = second ↔ SequentiallyEquivalent first second := by
  rw [le_antisymm_iff,theorem_3_1_2 _ _ left,theorem_3_1_2 _ _ right]
  rfl
abbrev FirstCountableEquality := @theorem_3_1_3

theorem problem_3_1_11 {first second : TopologicalSpace X}
    (countable : @FirstCountableTopology X first) (same : SequentiallyEquivalent first second) :
    first ≤ second := (theorem_3_1_2 first second countable).2 same.1
abbrev CountableSideIsFiner := @problem_3_1_11

end Wilansky.TopologyForAnalysis.Chapter03
