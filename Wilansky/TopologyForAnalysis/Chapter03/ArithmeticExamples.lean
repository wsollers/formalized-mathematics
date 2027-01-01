import Wilansky.TopologyForAnalysis.Chapter03.ArithmeticProblems
import Wilansky.TopologyForAnalysis.Chapter03.SequenceExamples

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology Chapter02 TopologicalSpace

def p064_l36 : TopologicalSpace ℝ :=
  generateFrom {U | IsOpen U ∨ ∃ x ∉ Icc (0 : ℝ) 1, U = {x}}
abbrev ExteriorSingletonTopology := p064_l36

theorem p064_l37 {u : Sequence ℝ} {x : ℝ} (inside : x ∈ Icc (0 : ℝ) 1) :
    Tendsto u atTop (@nhds ℝ ExteriorSingletonTopology x) ↔ Tendsto u atTop (𝓝 x) := by
  rw [ExteriorSingletonTopology,p064_l36,tendsto_nhds_generateFrom_iff]
  constructor
  · intro limit N near
    obtain ⟨U,smaller,opened,member⟩ := mem_nhds_iff.1 near
    exact mem_of_superset (limit _ (Or.inl opened) member) (preimage_mono smaller)
  · rintro limit U (opened | ⟨y,outside,rfl⟩) member
    · exact limit (opened.mem_nhds member)
    · exact (outside ((show x = y from member) ▸ inside)).elim
abbrev ClosedIntervalLimitsUnchanged := @p064_l37

theorem reciprocalLimit : Tendsto reciprocal atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem problem_3_5_103_a : Tendsto reciprocal atTop (@nhds ℝ ExteriorSingletonTopology 0) :=
  (p064_l37 (by norm_num)).2 reciprocalLimit
abbrev ModifiedLineReciprocals := problem_3_5_103_a

theorem problem_3_5_103_b :
    Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (@nhds ℝ ExteriorSingletonTopology 1) :=
  (p064_l37 (by norm_num)).2 tendsto_const_nhds
abbrev ModifiedLineConstants := problem_3_5_103_b

def halfShift (n : ℕ) := 1/2 + reciprocal n
theorem problem_3_5_103_c : Tendsto halfShift atTop (@nhds ℝ ExteriorSingletonTopology (1/2)) := by
  apply (p064_l37 (by norm_num)).2
  change Tendsto (fun n => 1/2 + reciprocal n) atTop (𝓝 (1/2 : ℝ))
  simpa only [add_zero] using reciprocalLimit.const_add (1/2)
abbrev ModifiedLineHalfShift := problem_3_5_103_c

theorem problem_3_5_103_d_counterexample :
    Tendsto (fun n => reciprocal n + 1) atTop (@nhds ℝ ExteriorSingletonTopology 1) := by
  apply (p064_l37 (by norm_num)).2
  simpa only [zero_add] using reciprocalLimit.add_const 1
abbrev ExteriorSingletonSumStillConverges := problem_3_5_103_d_counterexample

theorem problem_3_5_103_e_counterexample :
    Tendsto (fun n => -reciprocal n) atTop (@nhds ℝ ExteriorSingletonTopology 0) := by
  apply (p064_l37 (by norm_num)).2
  simpa using reciprocalLimit.neg
abbrev ExteriorSingletonNegationStillConverges := problem_3_5_103_e_counterexample

theorem problem_3_5_103_f_counterexample :
    Tendsto (fun n => 2 * halfShift n) atTop (@nhds ℝ ExteriorSingletonTopology 1) := by
  apply (p064_l37 (by norm_num)).2
  have limit := (p064_l37 (by norm_num)).1 problem_3_5_103_c
  have product := limit.const_mul 2
  rw [show (2 : ℝ) * (1/2) = 1 by norm_num] at product
  exact product
abbrev ExteriorSingletonDoubleStillConverges := problem_3_5_103_f_counterexample

def separatedInterval := generateFrom {U : Set ℝ | U ∈
  {V | IsOpen V ∨ ∃ x ∉ Icc (0 : ℝ) 1, V = {x}} ∨ U = Icc 0 1}

theorem separatedCriterion (u : Sequence ℝ) (x : ℝ) (inside : x ∈ Icc (0 : ℝ) 1) :
    Tendsto u atTop (@nhds ℝ separatedInterval x) ↔
      Tendsto u atTop (@nhds ℝ ExteriorSingletonTopology x) ∧ ∀ᶠ n in atTop, u n ∈ Icc 0 1 := by
  unfold separatedInterval ExteriorSingletonTopology p064_l36
  rw [tendsto_nhds_generateFrom_iff,tendsto_nhds_generateFrom_iff]
  refine ⟨fun test => ⟨fun V h => test V (Or.inl h),test _ (Or.inr rfl) inside⟩,?_⟩
  rintro ⟨test,tail⟩ V (old | rfl) member
  · exact test V old member
  · exact tail

-- The interval from 0 to 1 is made open as well because of Errata Wilansky-012.
theorem problem_3_5_103_corrected :
    Tendsto reciprocal atTop (@nhds ℝ separatedInterval 0) ∧
    Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (@nhds ℝ separatedInterval 1) ∧
    Tendsto halfShift atTop (@nhds ℝ separatedInterval (1/2)) ∧
    ¬ Tendsto (fun n => reciprocal n + 1) atTop (@nhds ℝ separatedInterval 1) ∧
    ¬ Tendsto (fun n => -reciprocal n) atTop (@nhds ℝ separatedInterval 0) ∧
    ¬ Tendsto (fun n => 2 * halfShift n) atTop (@nhds ℝ separatedInterval 1) := by
  have test := fun u => separatedCriterion u 0 (by norm_num)
  have atOne := fun u => separatedCriterion u 1 (by norm_num)
  have atHalf := fun u => separatedCriterion u (1/2) (by norm_num)
  have small := reciprocalLimit.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  refine ⟨(test _).2 ⟨problem_3_5_103_a,small.mono fun n h =>
    ⟨(reciprocalPositive n).le,by linarith⟩⟩,
    (atOne _).2 ⟨problem_3_5_103_b,Eventually.of_forall fun _ => by norm_num⟩,
    (atHalf _).2 ⟨problem_3_5_103_c,small.mono fun n h => ?_⟩,?_,?_,?_⟩
  · unfold halfShift; constructor <;> linarith [reciprocalPositive n]
  · intro limit
    obtain ⟨n,_,bound⟩ := ((atOne _).1 limit).2.exists
    linarith [reciprocalPositive n]
  · intro limit
    obtain ⟨n,bound,_⟩ := ((test _).1 limit).2.exists
    linarith [reciprocalPositive n]
  · intro limit
    obtain ⟨n,_,bound⟩ := ((atOne _).1 limit).2.exists
    unfold halfShift at bound; linarith [reciprocalPositive n]
abbrev AlsoOpeningIntervalRepairsArithmeticExample := problem_3_5_103_corrected

theorem problem_3_5_104_a : Tendsto reciprocal atTop (@nhds ℝ RightHalfOpenTopology 0) :=
  (problem_3_1_202 _ _).2 ⟨reciprocalLimit,Eventually.of_forall fun n => (reciprocalPositive n).le⟩
abbrev RightHalfOpenPositiveReciprocals := problem_3_5_104_a

theorem problem_3_5_104_b :
    ¬ Tendsto (fun n => -reciprocal n) atTop (@nhds ℝ RightHalfOpenTopology 0) := by
  intro limit
  obtain ⟨n,nonnegative⟩ := ((problem_3_1_202 _ _).1 limit).2.exists
  linarith [reciprocalPositive n]
abbrev RightHalfOpenNegativeReciprocals := problem_3_5_104_b

-- The scalar field must keep its usual topology, independently of the topology on vectors.
theorem problem_3_5_203_b_counterexample :
    ∃ vectorTopology : TopologicalSpace ℂ,
      @BinaryNetLaw ℂ ℂ ℂ (inferInstance : PseudoMetricSpace ℂ).toUniformSpace.toTopologicalSpace
        vectorTopology vectorTopology (· • ·) 0 0 0 ∧
      ¬ @UnitScalars ℂ _ _ vectorTopology := by
  let U := {z : ℂ | ‖z‖ < 1 ∨ z = 4}
  let t := generateFrom ({U} : Set (Set ℂ))
  have zero : (0 : ℂ) ∈ U := Or.inl (by simp)
  have near : U ∈ @nhds ℂ t 0 := (show IsOpen[t] U from GenerateOpen.basic U rfl).mem_nhds zero
  have minimum (V : Set ℂ) (member : V ∈ @nhds ℂ t 0) : U ⊆ V := by
    have converges : Tendsto id (𝓟 U) (@nhds ℂ t 0) := by
      apply tendsto_nhds_generateFrom_iff.2
      rintro _ rfl _
      exact Subset.rfl
    exact converges member
  have smallProducts : @SmallScalars ℂ _ _ t := by
    refine fun V member => ⟨U,near,1/4,by norm_num,?_⟩
    intro a small x hx
    apply minimum V member
    left
    rw [smul_eq_mul,norm_mul]
    have bound : ‖x‖ ≤ 4 := by
      rcases hx with h | rfl
      · linarith
      · norm_num
    nlinarith [norm_nonneg a]
  refine ⟨t,?_,fun control => ?_⟩
  · intro I order directed inhabited scalars vectors scalarLimit vectorLimit
    exact @problem_3_5_107 I order directed inhabited ℂ _ _ t smallProducts scalars vectors
      scalarLimit vectorLimit
  · obtain ⟨V,member,inside⟩ := control U near
    have impossible := inside (1/2) (by norm_num) 4 (minimum V member (Or.inr rfl))
    change ‖(1/2 : ℂ) * 4‖ < 1 ∨ (1/2 : ℂ) * 4 = 4 at impossible
    norm_num [norm_mul] at impossible
abbrev UnbalancedZeroNeighborhood := problem_3_5_203_b_counterexample

end Wilansky.TopologyForAnalysis.Chapter03
