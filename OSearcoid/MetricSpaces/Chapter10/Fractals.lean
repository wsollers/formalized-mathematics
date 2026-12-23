import OSearcoid.MetricSpaces.Chapter10.FixedPoints
import OSearcoid.MetricSpaces.Chapter10.Hyperspace
import OSearcoid.MetricSpaces.Chapter03.Midpoints
import Mathlib.Data.Set.Card

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10
open Chapter03 Chapter07 Chapter09 Set Metric Function Filter
open scoped Topology

section Branches
variable {X I : Type*} [MetricSpace X] [ProperSpace X] [Finite I] [Nonempty I]
  (branch : I → X → X) (regular : ∀ i, Continuous (branch i))

def branchUnion (A : ClosedBoundedSets X) : ClosedBoundedSets X := by
  have compact := isCompact_of_isClosed_isBounded A.property.2.1 A.property.2.2
  have result : IsCompact (⋃ i, branch i '' A.val) :=
    isCompact_iUnion fun i => compact.image (regular i)
  exact ⟨_,(A.property.1.image (branch (Classical.arbitrary I))).mono
    (subset_iUnion (fun i => branch i '' A.val) _),result.isClosed,result.isBounded⟩

theorem branchBound {k : ℝ} (positive : 0 ≤ k)
    (bound : ∀ i x y, dist (branch i x) (branch i y) ≤ k * dist x y)
    (A B : ClosedBoundedSets X) :
    dist (branchUnion branch regular A) (branchUnion branch regular B) ≤ k * dist A B := by
  have directed (U V : ClosedBoundedSets X) (z : X) (inside : z ∈ (branchUnion branch regular U).val) :
      infDist z (branchUnion branch regular V).val ≤ k * dist U V := by
    obtain ⟨i,x,member,rfl⟩ := mem_iUnion.mp inside
    obtain ⟨y,other,nearest⟩ := V.property.2.1.exists_infDist_eq_dist V.property.1 x
    apply (infDist_le_dist_of_mem (show branch i y ∈ (branchUnion branch regular V).val from
      mem_iUnion.mpr ⟨i,mem_image_of_mem _ other⟩)).trans
    apply (bound i x y).trans
    rw [← nearest]
    exact mul_le_mul_of_nonneg_left (infDist_le_hausdorffDist_of_mem member (finiteGap U V)) positive
  exact hausdorffDist_le_of_infDist (mul_nonneg positive dist_nonneg) (directed A B)
    (fun y hy => (directed B A y hy).trans_eq (by rw [dist_comm B A]))
end Branches

def thirdBranch (right : Bool) (x : ℝ) := if right then (2+x)/3 else x/3
theorem thirdContinuous (right : Bool) : Continuous (thirdBranch right) := by
  cases right
  · change Continuous (fun x : ℝ => x / 3)
    fun_prop
  · change Continuous (fun x : ℝ => (2+x) / 3)
    fun_prop

def p197_l31 := branchUnion thirdBranch thirdContinuous
abbrev UnionOfTwoThirdScaleCopies := p197_l31

theorem branchFormula (A : ClosedBoundedSets ℝ) :
    (p197_l31 A).val = (· / 3) '' A.val ∪ (fun x => (2+x)/3) '' A.val := by
  change (⋃ i, thirdBranch i '' A.val) = _
  ext x
  simp [thirdBranch,or_comm]

theorem p197_l36 (B : ClosedBoundedSets ℝ) (x : ℝ) (right : Bool) :
    infDist (thirdBranch right x) (p197_l31 B).val ≤ infDist x B.val / 3 := by
  obtain ⟨y,member,nearest⟩ := B.property.2.1.exists_infDist_eq_dist B.property.1 x
  rw [nearest]
  apply (infDist_le_dist_of_mem (show thirdBranch right y ∈ (p197_l31 B).val from
    mem_iUnion.mpr ⟨right,mem_image_of_mem _ member⟩)).trans
  cases right <;> simp [thirdBranch,Real.dist_eq,← sub_div,abs_div] <;> norm_num
abbrev EachThirdBranchDividesTheDistanceToTheSetByAtLeastThree := p197_l36

theorem p197_l49 : ∀ A B, dist (p197_l31 A) (p197_l31 B) ≤ (1/3:ℝ) * dist A B := by
  apply branchBound thirdBranch thirdContinuous (k := 1/3) (by norm_num)
  intro right x y
  cases right <;> simp [thirdBranch,Real.dist_eq,← sub_div,abs_div] <;> norm_num <;> linarith
abbrev MiddleThirdOperatorHasHausdorffFactorOneThird := p197_l49

def cantorBody : ClosedBoundedSets ℝ :=
  ⟨cantorSet,p058_l64,isCompact_cantorSet.isClosed,isCompact_cantorSet.isBounded⟩

theorem example_10_10_5 :
    (∀ A, p197_l31 A = A ↔ A = cantorBody) ∧
      ∀ A, Tendsto (fun n => p197_l31^[n] A) atTop (𝓝 cantorBody) := by
  letI : Nonempty (ClosedBoundedSets ℝ) := ⟨cantorBody⟩
  letI := (theorem_10_7_2 ℝ).mpr inferInstance
  have fixed : p197_l31 cantorBody = cantorBody := by
    apply Subtype.ext
    rw [branchFormula]
    exact cantorSet_eq_union_halves.symm
  obtain ⟨z,_,unique,limit⟩ := theorem_10_10_3
    (show StrongContraction p197_l31 from ⟨1/3,by norm_num,p197_l49⟩)
  rw [← unique _ fixed] at limit
  exact ⟨fun A => ⟨fun same => (unique A same).trans (unique _ fixed).symm,
    fun same => same.symm ▸ fixed⟩,limit⟩
abbrev ArbitraryNonemptyCompactSeedsConvergeToTheUniqueCantorAttractor := example_10_10_5

theorem p198_l10 (n : ℕ) :
    let interval : ClosedBoundedSets ℝ :=
      ⟨Icc 0 1,nonempty_Icc.mpr zero_le_one,isClosed_Icc,isBounded_Icc 0 1⟩
    (p197_l31^[n] interval).val = preCantorSet n := by
  induction n with
  | zero => rfl
  | succ n previous =>
    dsimp only at previous ⊢
    rw [iterate_succ_apply',branchFormula,previous,preCantorSet_succ]
abbrev IntervalSeedRecoversEveryMiddleThirdStage := p198_l10

def dust (n : ℕ) := (p197_l31^[n] (singletonSet 1)).val
theorem dustStep (n : ℕ) :
    dust (n+1) = (· / 3) '' dust n ∪ (fun x => (2+x)/3) '' dust n := by
  unfold dust
  rw [iterate_succ_apply',branchFormula]

theorem p198_l15 (n : ℕ) : (dust n).Finite ∧ dust n ⊆ cantorSet ∧
    dust n ⊆ dust (n+1) ∧ (dust n).ncard = 2^n := by
  induction n with
  | zero =>
    have initial : dust 0 = {1} := rfl
    rw [dustStep,initial]
    exact ⟨finite_singleton _,singleton_subset_iff.mpr oneInCantor,
      singleton_subset_iff.mpr (Or.inr ⟨1,rfl,by norm_num⟩),by simp⟩
  | succ n previous =>
    obtain ⟨finite,inside,increases,size⟩ := previous
    have separate : Disjoint ((· / 3) '' dust n) ((fun x => (2+x)/3) '' dust n) := by
      apply disjoint_left.mpr
      rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,same⟩
      linarith [(cantorSet_subset_unitInterval (inside ha)).2,
        (cantorSet_subset_unitInterval (inside hb)).1]
    have left : InjOn (· / 3) (dust n) := fun _ _ _ _ equal => by linarith
    have right : InjOn (fun x => (2+x)/3) (dust n) := fun _ _ _ _ equal => by linarith
    refine ⟨?_,?_,?_,?_⟩
    · rw [dustStep]; exact (finite.image _).union (finite.image _)
    · rw [dustStep,cantorSet_eq_union_halves]
      exact union_subset_union (image_mono inside) (image_mono inside)
    · exact (dustStep n).le.trans ((union_subset_union (image_mono increases)
        (image_mono increases)).trans (dustStep (n+1)).ge)
    rw [dustStep,ncard_union_eq separate (finite.image _) (finite.image _),
      left.ncard_image,right.ncard_image,size,pow_succ,mul_two]
abbrev SingletonSeedGivesNestedFiniteCantorSubsetsOfDoublingSize := p198_l15

theorem p198_l05 : (dust 9).ncard = 512 := (p198_l15 9).2.2.2.trans (by norm_num)
abbrev NinthSingletonIterationHasFiveHundredTwelvePoints := p198_l05

def triangleShift : Fin 3 → ℝ × ℝ := ![(1,1),(1,50),(50,50)]
def triangleBranch (i : Fin 3) (x : ℝ × ℝ) := (1/2 : ℝ) • x + triangleShift i
def triangleStep := branchUnion triangleBranch (fun i => by unfold triangleBranch; fun_prop)

theorem example_10_10_7 : StrongContraction triangleStep ∧
    ∃ T, triangleStep T = T ∧ ∀ x, Tendsto (fun n => triangleStep^[n] (singletonSet x)) atTop (𝓝 T) := by
  have strong : StrongContraction triangleStep := by
    refine ⟨1/2,by norm_num,?_⟩
    unfold triangleStep
    apply branchBound _ _ (k := 1/2) (by norm_num)
    intro i x y
    rw [triangleBranch,triangleBranch,dist_add_right,dist_eq_norm,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),dist_eq_norm]
  letI : Nonempty (ClosedBoundedSets (ℝ × ℝ)) := ⟨singletonSet 0⟩
  letI := (theorem_10_7_2 (ℝ × ℝ)).mpr inferInstance
  obtain ⟨T,fixed,_,limit⟩ := theorem_10_10_3 strong
  exact ⟨strong,T,fixed,fun x => limit (singletonSet x)⟩
abbrev TheThreeHalfScalePlaneMapsHaveACommonSetAttractor := example_10_10_7

def fernBranch : Fin 4 → (ℝ × ℝ) → ℝ × ℝ :=
    ![fun p => (0,0.16*p.2),fun p => (0.85*p.1+0.04*p.2,-0.04*p.1+0.85*p.2+0.16),
      fun p => (0.2*p.1-0.26*p.2,0.23*p.1+0.22*p.2+0.16),
      fun p => (-0.15*p.1+0.28*p.2,0.26*p.1+0.24*p.2+0.44)]

def p199_l08 (A : Set (ℝ × ℝ)) : Set (Set (ℝ × ℝ)) :=
  range fun i => fernBranch i '' A
abbrev FamilyOfFourAffineFernImages := p199_l08

def p199_l08_union (A : Set (ℝ × ℝ)) := ⋃₀ p199_l08 A
abbrev UnionOfFernImagesHasTheRightTypeForIteration := p199_l08_union

def fernStep := branchUnion fernBranch (fun i => by
  fin_cases i <;> simp [fernBranch] <;> constructor <;> fun_prop)

theorem p199_l07_union :
    (∀ A, (fernStep A).val = p199_l08_union A.val) ∧
      ∃ F, fernStep F = F ∧ ∀ A, Tendsto (fun n => fernStep^[n] A) atTop (𝓝 F) := by
  refine ⟨fun A => by rw [p199_l08_union,p199_l08,sUnion_range]; rfl,?_⟩
  have strong : StrongContraction fernStep := by
    refine ⟨0.89,by norm_num,?_⟩
    unfold fernStep
    apply branchBound _ _ (k := 0.89) (by norm_num)
    intro i x y
    have first : |x.1-y.1| ≤ dist x y := le_max_left _ _
    have second : |x.2-y.2| ≤ dist x y := le_max_right _ _
    rw [Prod.dist_eq,max_le_iff]
    fin_cases i <;> simp [fernBranch,Real.dist_eq,abs_le] <;>
      repeat' apply And.intro
    all_goals
      linarith [(abs_le.mp first).1,(abs_le.mp first).2,(abs_le.mp second).1,
        (abs_le.mp second).2,dist_nonneg (x := x) (y := y)]
  letI : Nonempty (ClosedBoundedSets (ℝ × ℝ)) := ⟨singletonSet 0⟩
  letI := (theorem_10_7_2 (ℝ × ℝ)).mpr inferInstance
  obtain ⟨F,fixed,_,limit⟩ := theorem_10_10_3 strong
  exact ⟨F,fixed,limit⟩
abbrev UnionOfTheFourAffineImagesConvergesFromEveryCompactSeed := p199_l07_union

end OSearcoid.MetricSpaces.Chapter10
