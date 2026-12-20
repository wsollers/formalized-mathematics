import Wilansky.TopologyForAnalysis.Chapter04.FunctionalSeparation
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def p079_l24 (X : Type*) [TopologicalSpace X] : Set C(X,ℝ) :=
  {f | BddAbove (range f) ∧ BddBelow (range f)}
abbrev BoundedContinuousFunctions := p079_l24
def p079_l25 (X : Type*) [TopologicalSpace X] := ∀ f : C(X,ℝ), f ∈ BoundedContinuousFunctions X
abbrev Pseudocompact := p079_l25
theorem compactBounds [CompactSpace X] : Pseudocompact X := by
  intro f
  exact ⟨(isCompact_range f.continuous).bddAbove,(isCompact_range f.continuous).bddBelow⟩
theorem problem_4_2_103_a [Finite X] : Pseudocompact X := compactBounds
abbrev FinitePseudocompact := @problem_4_2_103_a
theorem problem_4_2_103_b (a b : ℝ) : Pseudocompact (Icc a b) := compactBounds
abbrev ClosedIntervalPseudocompact := problem_4_2_103_b
theorem problem_4_2_103_c : ¬ Pseudocompact ℝ := by
  intro bounded
  obtain ⟨a,upper⟩ := (bounded (ContinuousMap.id ℝ)).1
  exact (lt_add_one a).not_ge (upper ⟨a+1,rfl⟩)
abbrev LineNotPseudocompact := problem_4_2_103_c
theorem problem_4_2_104 (bounded : Pseudocompact X) {f : X → Y}
    (continuous : Continuous f) (onto : Function.Surjective f) : Pseudocompact Y := by
  intro g
  have equal : range (g ∘ f) = range g := by
    rw [range_comp,onto.range_eq,image_univ]
  change BddAbove (range g) ∧ BddBelow (range g)
  rw [← equal]
  exact bounded ⟨g ∘ f,g.continuous.comp continuous⟩
abbrev PseudocompactContinuousImage := @problem_4_2_104

theorem problem_4_2_105_counterexample : Pseudocompact Empty ∧
    ¬ (∀ f : C(Empty,ℝ), ∃ x, ∀ y, f y ≤ f x) := by
  refine ⟨problem_4_2_103_a,fun attain => ?_⟩
  obtain ⟨x,_⟩ := attain 0
  cases x
abbrev NoMaximumOnEmptySpace := problem_4_2_105_counterexample
theorem problem_4_2_105_corrected [Nonempty X] : Pseudocompact X ↔
    ∀ f : C(X,ℝ), ∃ x, ∀ y, f y ≤ f x := by
  constructor
  · intro bounded f
    let top := sSup (range f)
    have upper (x : X) : f x ≤ top := le_csSup (bounded f).1 (mem_range_self x)
    by_contra noMaximum
    have gap (x : X) : 0 < top - f x := sub_pos.2 ((upper x).lt_of_ne fun equal =>
      noMaximum ⟨x,fun y => (upper y).trans equal.ge⟩)
    let reciprocal : C(X,ℝ) := ⟨fun x => 1 / (top - f x),
      continuous_const.div (continuous_const.sub f.continuous) fun x => (gap x).ne'⟩
    obtain ⟨bound,largest⟩ := (bounded reciprocal).1
    have estimate (x : X) : 1 / (top - f x) ≤ bound := largest (mem_range_self x)
    have positive : 0 < bound := (one_div_pos.2 (gap (Classical.arbitrary X))).trans_le
      (estimate (Classical.arbitrary X))
    obtain ⟨_,⟨x,rfl⟩,close⟩ := exists_lt_of_lt_csSup (range_nonempty f)
      (show top - 1/bound < top from sub_lt_self _ (one_div_pos.2 positive))
    have smaller : top - f x < 1 / bound := by linarith
    have impossible := (one_div_lt_one_div_of_lt (gap x) smaller)
    rw [one_div_one_div] at impossible
    exact impossible.not_ge (estimate x)
  · intro attain f
    obtain ⟨a,upper⟩ := attain f
    obtain ⟨b,lower⟩ := attain (-f)
    refine ⟨⟨f a,?_⟩,⟨f b,?_⟩⟩
    · rintro _ ⟨x,rfl⟩; exact upper x
    · rintro _ ⟨x,rfl⟩; exact neg_le_neg_iff.1 (lower x)
abbrev NonemptyPseudocompactMaximumCriterion := @problem_4_2_105_corrected

def twoProperOpens (X : Type*) [TopologicalSpace X] :=
  ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ≠ univ ∧ V ≠ univ ∧ U ∪ V = univ
theorem problem_4_2_108_a [T1Space X] [Nontrivial X] : twoProperOpens X := by
  obtain ⟨a,b,different⟩ := exists_pair_ne X
  refine ⟨{a}ᶜ,{b}ᶜ,isClosed_singleton.isOpen_compl,isClosed_singleton.isOpen_compl,
    by simp,by simp,?_⟩
  ext x
  simp only [mem_union,mem_compl_iff,mem_singleton_iff,mem_univ,iff_true]
  exact or_iff_not_imp_left.2 fun equal other => different ((not_not.1 equal).symm.trans other)
abbrev ClosedPointsGiveProperCover := @problem_4_2_108_a
theorem problem_4_2_108_b : @NormalSpace Bool (ExcludedPointTopology true) ∧
    ExcludedPointTopology true ≠ ⊤ ∧ ¬ @twoProperOpens Bool (ExcludedPointTopology true) := by
  letI := ExcludedPointTopology true
  refine ⟨problem_4_1_8_b true,fun equal => ?_,?_⟩
  · have opened : IsOpen ({false} : Set Bool) := fun impossible => by cases impossible
    change IsOpen[ExcludedPointTopology true] _ at opened
    rw [equal] at opened
    rcases (TopologicalSpace.isOpen_top_iff _).1 opened with empty | full
    · simp at empty
    · have : true ∈ ({false} : Set Bool) := by rw [full]; trivial
      cases this
  · rintro ⟨U,V,left,right,proper,other,cover⟩
    rcases (show true ∈ U ∪ V by rw [cover]; trivial) with first | second
    · exact proper (left first)
    · exact other (right second)
abbrev NonindiscreteNormalWithoutProperCover := problem_4_2_108_b
theorem problem_4_2_109 [NormalSpace X] :
    (∃ f : C(X,ℝ), ∃ x y, f x ≠ f y) ↔ twoProperOpens X := by
  constructor
  · rintro ⟨f,x,y,different⟩
    refine ⟨{z | f z = f x}ᶜ,{z | f z = f y}ᶜ,
      (problem_4_2_5_c f.continuous _).isOpen_compl,(problem_4_2_5_c f.continuous _).isOpen_compl,
      fun full => ?_,fun full => ?_,eq_univ_of_forall fun z => ?_⟩
    · exact (show x ∈ {z | f z = f x}ᶜ by rw [full]; trivial) rfl
    · exact (show y ∈ {z | f z = f y}ᶜ by rw [full]; trivial) rfl
    · by_cases equal : f z = f x
      · exact .inr fun other => different (equal.symm.trans other)
      · exact .inl equal
  · rintro ⟨U,V,left,right,proper,other,cover⟩
    obtain ⟨x,outside⟩ := (ne_univ_iff_exists_notMem _).1 proper
    obtain ⟨y,away⟩ := (ne_univ_iff_exists_notMem _).1 other
    have apart : Disjoint Uᶜ Vᶜ := by rw [disjoint_iff_inter_eq_empty,← compl_union,cover,compl_univ]
    obtain ⟨f,zero,one,_⟩ := theorem_4_2_11 left.isClosed_compl right.isClosed_compl apart
    exact ⟨f,x,y,by rw [zero outside,one away]; simp⟩
abbrev NonconstantFunctionsByOpenCover := @problem_4_2_109

theorem problem_4_2_18 (f : C(ℝ,ℝ)) (left : f 0 = 0) (right : f 1 = 1) :
    ∃ x ∈ Icc (0 : ℝ) 1, Irrational (f x) := by
  obtain ⟨r,irrational,positive,small⟩ := exists_irrational_btwn (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨x,inside,equal⟩ := intermediate_value_Icc zero_le_one f.continuous.continuousOn
    (show r ∈ Icc (f 0) (f 1) by rw [left,right]; exact ⟨positive.le,small.le⟩)
  exact ⟨x,inside,equal.symm ▸ irrational⟩
abbrev EveryLineSeparatorTakesIrrationalValues := problem_4_2_18

theorem problem_4_2_110 : ∃ g : C(Icc (0:ℝ) 1,ℝ), ∃ S, Dense S ∧ InjOn g S ∧
    ¬ Function.Injective g := by
  obtain ⟨a,irrational,positive,small⟩ := exists_irrational_btwn (by norm_num : (0:ℝ) < 1/2)
  let g : C(Icc (0:ℝ) 1,ℝ) :=
    ⟨fun x => |x.val-a|,(continuous_subtype_val.sub continuous_const).abs⟩
  let S : Set (Icc (0:ℝ) 1) := Subtype.val ⁻¹' rationals
  refine ⟨g,S,?_,?_,?_⟩
  · intro x
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    have inside : Ioo (0:ℝ) 1 ⊆ closure (Subtype.val '' S) := by
      intro y member
      apply mem_closure_iff.2
      intro U opened contains
      obtain ⟨q,⟨within,bounds⟩,rational⟩ := (show Dense rationals from Rat.denseRange_cast).inter_open_nonempty
        (U ∩ Ioo 0 1) (opened.inter isOpen_Ioo) ⟨y,contains,member⟩
      exact ⟨q,within,⟨⟨q,bounds.1.le,bounds.2.le⟩,rational,rfl⟩⟩
    have closed := closure_minimal inside isClosed_closure
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at closed
    exact closed x.property
  · intro x first y second equal
    change |x.val-a| = |y.val-a| at equal
    rcases abs_eq_abs.1 equal with same | opposite
    · exact Subtype.ext (by linarith)
    · obtain ⟨p,left⟩ := first
      obtain ⟨q,right⟩ := second
      exfalso
      apply irrational.ne_rat ((p+q)/2)
      push_cast
      linarith
  · intro injective
    let b : Icc (0:ℝ) 1 := ⟨2*a,by constructor <;> linarith⟩
    have equal : g 0 = g b := by
      change |(0:ℝ)-a| = |2*a-a|
      rw [zero_sub,abs_neg,show 2*a-a = a by ring]
    have impossible : (0:ℝ) = 2*a := congrArg Subtype.val (injective equal)
    linarith
abbrev IrrationalFoldInjectiveOnDenseSubset := problem_4_2_110

end Wilansky.TopologyForAnalysis.Chapter04
