import Wilansky.TopologyForAnalysis.Chapter12.QuotientGroups
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology Chapter02
open scoped Pointwise
variable {G H : Type*} [Group G] [Group H] {p : G → ℝ} {f : G →* H}

def p283_l49 (p : G → ℝ) (f : G →* H) (y : H) := sInf (p '' (f ⁻¹' {y}))
abbrev QuotientLength := @p283_l49 -- 283:45-50

private theorem inhabitedFiber (onto : Function.Surjective f) (p : G → ℝ) (y : H) :
    (p '' (f ⁻¹' {y})).Nonempty := by
  obtain ⟨x,rfl⟩ := onto y
  exact ⟨_,x,rfl,rfl⟩
private theorem quotientBound (length : LengthLaws p) (f : G →* H) (x : G) :
    QuotientLength p f (f x) ≤ p x :=
  csInf_le ⟨0,by rintro _ ⟨z,_,rfl⟩; exact length.nonneg z⟩ ⟨x,rfl,rfl⟩
private theorem approximateFiber (onto : Function.Surjective f) (p : G → ℝ) (y : H)
    {r : ℝ} (above : QuotientLength p f y < r) : ∃ x, f x = y ∧ p x < r := by
  obtain ⟨_,⟨x,hit,rfl⟩,small⟩ := exists_lt_of_csInf_lt (inhabitedFiber onto p y) above
  exact ⟨x,hit,small⟩

theorem lemma_12_3_1_laws (length : LengthLaws p) (onto : Function.Surjective f) :
    LengthLaws (QuotientLength p f) := by
  have nonneg (y : H) : 0 ≤ QuotientLength p f y :=
    le_csInf (inhabitedFiber onto p y) (by rintro _ ⟨x,_,rfl⟩; exact length.nonneg _)
  have reverse (y : H) : QuotientLength p f y⁻¹ ≤ QuotientLength p f y := by
    apply le_csInf (inhabitedFiber onto p y)
    rintro _ ⟨x,(hit : f x = y),rfl⟩
    simpa [length.inverse,hit] using quotientBound length f x⁻¹
  refine ⟨nonneg,le_antisymm (by simpa [length.unit] using quotientBound length f 1)
    (nonneg 1),fun y => le_antisymm (reverse y) (by simpa using reverse y⁻¹),?_⟩
  intro y z
  rw [← sub_le_iff_le_add]
  apply le_csInf (inhabitedFiber onto p y)
  rintro _ ⟨a,(first : f a = y),rfl⟩
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  apply le_csInf (inhabitedFiber onto p z)
  rintro _ ⟨b,(second : f b = z),rfl⟩
  rw [sub_le_iff_le_add,add_comm,← first,← second,← map_mul]
  exact (quotientBound length f _).trans (length.triangle a b)
abbrev FiberInfimumLengthLaws := @lemma_12_3_1_laws -- 283:55-284:5

theorem lemma_12_3_1_conjugate (length : AbsoluteValueFunction p) (onto : Function.Surjective f) :
    AbsoluteValueFunction (QuotientLength p f) := by
  have laws := lemma_12_3_1_laws length.toLengthLaws onto
  refine ⟨laws,fun b u limit => ?_⟩
  obtain ⟨a,rfl⟩ := onto b
  choose x lift estimate using fun n => approximateFiber onto p (u n)
    (lt_add_of_pos_right _ (show 0 < 1/((n : ℝ)+1) by positivity))
  have small : Tendsto (fun n => p (x n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using limit.add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n => length.nonneg _) (fun n => (estimate n).le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (length.conjugate a x small) (fun _ => laws.nonneg _) (fun n => ?_)
  simpa [lift] using quotientBound length.toLengthLaws f (a*x n*a⁻¹)
abbrev QuotientConjugationByApproximateLifts := @lemma_12_3_1_conjugate -- 284:5-9

theorem lemma_12_3_1 [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]
    (length : AbsoluteValueFunction p) (quotient : IsQuotientMap f)
    (basis : (𝓝 (1 : G)).HasBasis (fun r : ℝ => 0 < r) (fun r => {x | p x < r})) :
    AbsoluteValueFunction (QuotientLength p f) ∧
      (𝓝 (1 : H)).HasBasis (fun r : ℝ => 0 < r) (fun r => {y | QuotientLength p f y < r}) := by
  refine ⟨lemma_12_3_1_conjugate length quotient.surjective,?_⟩
  have same := (MonoidHom.isOpenQuotientMap_of_isQuotientMap quotient).map_nhds_eq 1
  rw [map_one] at same
  rw [← same]
  have balls (r : ℝ) : f '' {x | p x < r} = {y | QuotientLength p f y < r} := by
    ext y
    constructor
    · rintro ⟨x,hit,rfl⟩
      exact (quotientBound length.toLengthLaws _ x).trans_lt hit
    intro hit
    obtain ⟨x,equal,small⟩ := approximateFiber quotient.surjective p y hit
    exact ⟨x,small,equal⟩
  simpa only [balls] using basis.map f
abbrev FiberInfimumGivesQuotientTopology := @lemma_12_3_1 -- 283:45-284:18

theorem problem_12_3_13 (f : G →* H) (p : G → ℝ) (x : G) :
    QuotientLength p f (f x) = sInf ((LeftDistance p 1) '' LeftTranslate x (f.ker : Set G)) := by
  have fiber : f ⁻¹' {f x} = LeftTranslate x (f.ker : Set G) := by
    ext y
    constructor
    · intro hit
      exact ⟨x⁻¹*y,show f (x⁻¹*y) = 1 by simp [show f y = f x from hit],by group⟩
    rintro ⟨z,hit,rfl⟩
    exact show f (x*z) = f x by simp [show f z = 1 from hit]
  simp [QuotientLength,p283_l49,fiber,LeftDistance,p258_l45]
abbrev CosetDistanceToIdentity := @problem_12_3_13 -- 285:45-46

theorem theorem_12_3_4 [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (length : AbsoluteValueFunction p)
    (basis : (𝓝 (1 : G)).HasBasis (fun r : ℝ => 0 < r) (fun r => {x | p x < r})) :
    let h := QuotientLength p (QuotientGroup.mk' N)
    AbsoluteValueFunction h ∧
    (𝓝 (1 : G ⧸ N)).HasBasis (fun r : ℝ => 0 < r) (fun r => {y | h y < r}) ∧
    (∀ x : G, h x = sInf (p '' LeftTranslate x (N : Set G))) ∧
    (IsMetric (LeftDistance h) ↔ IsClosed (N : Set G)) := by
  let q := QuotientGroup.mk' N
  obtain ⟨valid,balls⟩ := lemma_12_3_1 (f := q) length (QuotientGroup.isQuotientMap_mk N) basis
  refine ⟨valid,balls,fun x => ?_,?_⟩
  · simpa [q,QuotientGroup.ker_mk',LeftDistance,p258_l45] using problem_12_3_13 q p x
  rw [problem_12_1_1 valid,← theorem_12_3_2_subgroup]
  constructor
  · intro strict
    apply IsTopologicalGroup.t2Space_iff_one_closed.mpr
    rw [← closure_eq_iff_isClosed,← p263_l45]
    apply Subset.antisymm
    · intro y member
      by_contra outside
      have positive := strict y outside
      have inside := mem_iInter₂.mp member {z | QuotientLength p q z < QuotientLength p q y}
        (balls.mem_of_mem positive)
      exact lt_irrefl (QuotientLength p q y) inside
    rw [p263_l45]
    exact subset_closure
  intro separated y different
  obtain ⟨r,positive,sub⟩ := balls.mem_iff.mp (isOpen_compl_singleton.mem_nhds (Ne.symm different))
  exact positive.trans_le (le_of_not_gt fun small => sub small rfl)
abbrev NormalQuotientLengthAndSeparation := @theorem_12_3_4 -- 284:19-26

def signLog (x : ℝ) := if x > 0 then |Real.log x| else 1
theorem problem_12_3_8_counterexample :
    ∃ x y : ℝ, x ≠ 0 ∧ y ≠ 0 ∧ signLog x + signLog y < signLog (x*y) := by
  refine ⟨-Real.exp 3,-1,neg_ne_zero.mpr (Real.exp_pos 3).ne',by norm_num,?_⟩
  have positive := Real.exp_pos 3
  simp only [neg_mul_neg,mul_one,signLog,if_pos positive,Real.log_exp]
  rw [if_neg (by linarith : ¬ -Real.exp 3 > 0)]
  norm_num
abbrev NegativeFactorsViolatePrintedTriangle := problem_12_3_8_counterexample -- 285:34-37
theorem problem_12_3_9 {x y : ℝ} (positive : 0 < x) (other : 0 < y) :
    signLog ((-x)⁻¹*(-y)) = signLog (x⁻¹*y) ∧ signLog (x⁻¹*(-y)) = 1 := by
  simp [signLog,not_lt_of_ge (neg_nonpos.mpr (mul_pos (inv_pos.mpr positive) other).le)]
abbrev SignReversalAndCrossSignDistance := @problem_12_3_9 -- 285:38

end Wilansky.TopologyForAnalysis.Chapter12
