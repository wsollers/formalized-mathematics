import Wilansky.TopologyForAnalysis.Chapter02.BaseProblems

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Topology TopologicalSpace
variable {X : Type*}

def halfOpenIntervals := {U : Set ℝ | ∃ a b, U = Ico a b}
def example_2_6_3 := generateFrom halfOpenIntervals
abbrev RightHalfOpenTopology := example_2_6_3

theorem p044_l08 : IsTopologicalBasis (t := RightHalfOpenTopology) halfOpenIntervals := by
  letI := RightHalfOpenTopology
  refine ⟨?_,eq_univ_of_forall fun x => ⟨Ico x (x+1),⟨_,_,rfl⟩,le_rfl,lt_add_one _⟩,rfl⟩
  rintro _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩ x member
  exact ⟨_,⟨_,_,Ico_inter_Ico⟩,member,Subset.rfl⟩
abbrev RightHalfOpenBasis := p044_l08

theorem rightNeighborhood (x : ℝ) (N : Set ℝ) :
    N ∈ @nhds ℝ RightHalfOpenTopology x ↔ ∃ b > x, Ico x b ⊆ N := by
  letI := RightHalfOpenTopology
  rw [p044_l08.mem_nhds_iff]
  constructor
  · rintro ⟨_,⟨a,b,rfl⟩,⟨lower,upper⟩,included⟩
    exact ⟨b,upper,fun y inside => included ⟨lower.trans inside.1,inside.2⟩⟩
  · rintro ⟨b,above,included⟩
    exact ⟨_,⟨x,b,rfl⟩,⟨le_rfl,above⟩,included⟩

theorem p044_l09 (a b : ℝ) : @IsClopen ℝ RightHalfOpenTopology (Ico a b) := by
  letI := RightHalfOpenTopology
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 ?_),p044_l08.isOpen ⟨a,b,rfl⟩⟩
  intro x outside
  apply (rightNeighborhood _ _).2
  by_cases below : x < a
  · exact ⟨(x+a)/2,by linarith,fun y inside member => by linarith [inside.2,member.1]⟩
  · have above : b ≤ x := le_of_not_gt fun less => outside ⟨le_of_not_gt below,less⟩
    exact ⟨x+1,lt_add_one _,fun _ inside member => member.2.not_ge (above.trans inside.1)⟩
abbrev HalfOpenIntervalsClopen := p044_l09

def p044_l12 (X : Type*) [TopologicalSpace X] :=
  ∃ B : Set (Set X), IsTopologicalBasis B ∧ ∀ U ∈ B, IsClopen U
abbrev ZeroDimensional := p044_l12

theorem p044_l11 : @ZeroDimensional ℝ RightHalfOpenTopology := by
  refine ⟨_,p044_l08,?_⟩
  rintro _ ⟨a,b,rfl⟩
  exact p044_l09 _ _
abbrev RightHalfOpenZeroDimensional := p044_l11

theorem p044_l13 : RightHalfOpenTopology < (inferInstance : TopologicalSpace ℝ) := by
  refine lt_of_le_not_ge ?_ (fun reverse => problem_2_1_1_a (reverse _ (p044_l09 0 1).2))
  intro U opened
  apply (IsTopologicalBasis.isOpen_iff (t := RightHalfOpenTopology) p044_l08).2
  intro x inside
  obtain ⟨r,positive,included⟩ := (example_2_1_7 _).1 opened x inside
  refine ⟨Ico x (x+r),⟨_,_,rfl⟩,⟨le_rfl,by linarith⟩,fun y member => ?_⟩
  exact included ⟨by linarith [member.1],member.2⟩
abbrev StrictlyFinerThanEuclidean := p044_l13

theorem problem_2_6_107_a : ¬ IsClosed[RightHalfOpenTopology] (range reciprocal) := by
  letI := RightHalfOpenTopology
  intro closed
  have limit : (0:ℝ) ∈ closure (range reciprocal) := by
    apply mem_closure_iff_nhds.2
    intro N near
    obtain ⟨b,positive,included⟩ := (rightNeighborhood _ _).1 near
    obtain ⟨n,below⟩ := smallReciprocal positive
    exact ⟨_,included ⟨(reciprocalPositive n).le,below⟩,n,rfl⟩
  obtain ⟨n,zero⟩ := closed.closure_subset limit
  exact (reciprocalPositive n).ne' zero
abbrev PositiveReciprocalsNotRightClosed := problem_2_6_107_a

theorem problem_2_6_107_b : IsClosed[RightHalfOpenTopology] (range fun n => -reciprocal n) := by
  classical
  letI := RightHalfOpenTopology
  apply isOpen_compl_iff.1
  apply isOpen_iff_mem_nhds.2
  intro x outside
  apply (rightNeighborhood _ _).2
  by_cases negative : x < 0
  · have later : ∃ n, x < -reciprocal n := by
      obtain ⟨n,small⟩ := smallReciprocal (neg_pos.2 negative)
      exact ⟨n,by linarith⟩
    refine ⟨_,Nat.find_spec later,?_⟩
    rintro _ ⟨lower,upper⟩ ⟨n,rfl⟩
    have strict := lt_of_le_of_ne lower (fun equal => outside ⟨n,equal.symm⟩)
    exact upper.not_ge (neg_le_neg (reciprocalDecreases.antitone (Nat.find_min' later strict)))
  · refine ⟨x+1,lt_add_one _,?_⟩
    rintro _ ⟨lower,_⟩ ⟨n,rfl⟩
    linarith [reciprocalPositive n]
abbrev NegativeReciprocalsRightClosed := problem_2_6_107_b

theorem problem_2_6_108_a : closure[RightHalfOpenTopology] (Ioo (0:ℝ) 1) = Ico 0 1 := by
  letI := RightHalfOpenTopology
  refine Subset.antisymm (closure_minimal Ioo_subset_Ico_self (p044_l09 0 1).1) ?_
  intro x inside
  apply mem_closure_iff_nhds.2
  intro N near
  obtain ⟨b,above,included⟩ := (rightNeighborhood _ _).1 near
  obtain ⟨y,left,right⟩ := exists_between (lt_min above inside.2)
  exact ⟨y,included ⟨left.le,lt_of_lt_of_le right (min_le_left _ _)⟩,
    inside.1.trans_lt left,lt_of_lt_of_le right (min_le_right _ _)⟩
abbrev RightClosureOpenInterval := problem_2_6_108_a

private theorem unitIntervalRightOpen : IsOpen[RightHalfOpenTopology] (Ioo (0:ℝ) 1) :=
  isOpen_Ioo.mono p044_l13.le

theorem problem_2_6_108_b : @interior ℝ RightHalfOpenTopology (Ioo (0:ℝ) 1) = Ioo 0 1 := by
  letI := RightHalfOpenTopology
  exact unitIntervalRightOpen.interior_eq
abbrev RightInteriorOpenInterval := problem_2_6_108_b

theorem problem_2_6_108_c : closure[RightHalfOpenTopology] (Ioc (0:ℝ) 1) = Icc 0 1 := by
  have unitIntervalRightClosed : IsClosed[RightHalfOpenTopology] (Icc (0:ℝ) 1) :=
    isClosed_Icc.mono p044_l13.le
  letI := RightHalfOpenTopology
  refine Subset.antisymm (closure_minimal Ioc_subset_Icc_self unitIntervalRightClosed) ?_
  rintro x ⟨lower,upper⟩
  rcases upper.eq_or_lt with rfl | below
  · exact subset_closure ⟨one_pos,le_rfl⟩
  · exact closure_mono Ioo_subset_Ioc_self (by rw [problem_2_6_108_a]; exact ⟨lower,below⟩)
abbrev RightClosureLeftOpenInterval := problem_2_6_108_c

theorem problem_2_6_108_d : @interior ℝ RightHalfOpenTopology (Ioc (0:ℝ) 1) = Ioo 0 1 := by
  letI := RightHalfOpenTopology
  refine Subset.antisymm ?_ (interior_maximal Ioo_subset_Ioc_self unitIntervalRightOpen)
  intro x member
  obtain ⟨b,above,included⟩ := (rightNeighborhood _ _).1 (mem_interior_iff_mem_nhds.1 member)
  obtain ⟨y,left,right⟩ := exists_between above
  exact ⟨(interior_subset member).1,left.trans_le (included ⟨left.le,right⟩).2⟩
abbrev RightInteriorLeftOpenInterval := problem_2_6_108_d

theorem problem_2_6_203 :
    closure[RightHalfOpenTopology] (range ((↑) : ℚ → ℝ)) = univ := by
  letI := RightHalfOpenTopology
  apply eq_univ_of_forall
  intro x
  apply mem_closure_iff_nhds.2
  intro N near
  obtain ⟨b,above,included⟩ := (rightNeighborhood _ _).1 near
  obtain ⟨q,left,right⟩ := exists_rat_btwn above
  exact ⟨_,included ⟨left.le,right⟩,q,rfl⟩
abbrev RightClosureRationals := problem_2_6_203

end Wilansky.TopologyForAnalysis.Chapter02
