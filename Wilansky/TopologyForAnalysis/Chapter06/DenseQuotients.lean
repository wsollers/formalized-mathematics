import Wilansky.TopologyForAnalysis.Chapter06.SeparatedQuotients
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Wilansky.TopologyForAnalysis.Chapter05.CountableCovers
import Mathlib.Analysis.Complex.Circle

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Filter Topology Function TopologicalSpace

theorem problem_6_7_3_hint :
    ∃ t : TopologicalSpace (Option Bool), ∃ f : Option Bool → Bool, Surjective f ∧
      coinduced f t = ⊤ ∧ ¬ @Dense _ t (f ⁻¹' {true}) := by
  let block : Option Bool → Bool := Option.isSome
  let f : Option Bool → Bool := fun p => p.getD false
  let t := WeakBy block
  refine ⟨t,f,fun b => ⟨some b,rfl⟩,top_unique ?_,fun dense => ?_⟩
  · intro U opened
    obtain ⟨V,_,equal⟩ := (show IsOpen[t] (f ⁻¹' U) from opened)
    have agrees (b : Bool) : b ∈ U ↔ true ∈ V := by
      change some b ∈ f ⁻¹' U ↔ _
      rw [← equal]; rfl
    apply (isOpen_top_iff _).mpr
    by_cases member : true ∈ V
    · exact Or.inr (eq_univ_of_forall fun b => (agrees b).mpr member)
    exact Or.inl (eq_empty_iff_forall_notMem.mpr fun b inside => member ((agrees b).mp inside))
  have opened : IsOpen[t] (block ⁻¹' {false}) := ⟨_,isOpen_discrete _,rfl⟩
  obtain ⟨p,first,second⟩ := dense.inter_open_nonempty _ opened ⟨none,rfl⟩
  cases p <;> simp [f,block] at first second
abbrev ThreePointQuotientWithSparseFiber := problem_6_7_3_hint

theorem problem_6_7_3 : ∃ f : ℝ → Bool, Surjective f ∧
    coinduced f inferInstance = ⊤ ∧ ¬ Dense (f ⁻¹' {true}) := by
  classical
  let f := fun x : ℝ => decide (0 < x ∧ x ≤ 1)
  have onto : Surjective f := by
    intro b
    cases b
    · exact ⟨0,by simp [f]⟩
    · exact ⟨1,by simp [f]⟩
  have notOpen : ¬ IsOpen (f ⁻¹' {true}) := by
    have same : f ⁻¹' {true} = Ioc (0:ℝ) 1 := by ext; simp [f]
    rw [same,← interior_eq_iff_isOpen,interior_Ioc]
    intro same
    exact lt_irrefl (1:ℝ) (show (1:ℝ) ∈ Ioo 0 1 by rw [same]; simp).2
  have notClosed : ¬ IsClosed (f ⁻¹' {true}) := by
    have same : f ⁻¹' {true} = Ioc (0:ℝ) 1 := by ext; simp [f]
    rw [same,← closure_eq_iff_isClosed,closure_Ioc zero_ne_one]
    intro same
    exact lt_irrefl (0:ℝ) (show (0:ℝ) ∈ Ioc 0 1 by rw [← same]; simp).1
  refine ⟨f,onto,top_unique ?_,?_⟩
  · intro U opened
    apply (isOpen_top_iff _).mpr
    by_cases yes : true ∈ U <;> by_cases no : false ∈ U
    · exact .inr (eq_univ_of_forall (by intro b; cases b <;> assumption))
    · have same : U = {true} := by ext b; cases b <;> simp [yes,no]
      exact (notOpen (same ▸ (show IsOpen (f ⁻¹' U) from opened))).elim
    · have same : U = {true}ᶜ := by ext b; cases b <;> simp [yes,no]
      have pre : IsOpen (f ⁻¹' U) := opened
      rw [same,preimage_compl] at pre
      exact (notClosed (isOpen_compl_iff.mp pre)).elim
    exact .inl (eq_empty_iff_forall_notMem.mpr (by intro b; cases b <;> assumption))
  intro dense
  obtain ⟨x,positive,member⟩ := dense.inter_open_nonempty (Ioi 1) isOpen_Ioi nonempty_Ioi
  simp [f,not_le.mpr (show 1 < x from positive)] at member
abbrev IndiscreteQuotientWithNondenseFiber := problem_6_7_3

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem problem_6_5_201 (H : Subgroup G) (dense : Dense (H : Set G)) :
    IndiscreteTopology (G ⧸ H) := by
  apply theorem_6_7_5_b (QuotientGroup.isQuotientMap_mk H)
  intro y
  obtain ⟨x,rfl⟩ := (QuotientGroup.isQuotientMap_mk H).surjective y
  have translated := (Homeomorph.mulLeft x).surjective.denseRange.dense_image
    (Homeomorph.mulLeft x).continuous dense
  apply translated.mono
  rintro _ ⟨h,member,rfl⟩
  change (↑(x * h) : G ⧸ H) = ↑x
  exact QuotientGroup.eq.mpr (by simpa using H.inv_mem member)
abbrev DenseSubgroupIndiscreteQuotient := @problem_6_5_201
theorem problem_6_5_202_a (H : Subgroup G) (dense : Dense (H : Set G)) (x : G) :
    Tendsto (fun _ : ℕ => (x : G ⧸ H)) atTop (𝓝 ((1:G) : G ⧸ H)) := by
  haveI := problem_6_5_201 H dense
  rw [IndiscreteTopology.nhds_eq]
  exact le_top
abbrev ConstantCosetsConverge := @problem_6_5_202_a
theorem problem_6_5_202_b (H : Subgroup G) {x : G} (outside : x ∉ seqClosure (H : Set G))
    {a : G} (member : a ∈ H) {sequence : ℕ → G}
    (representatives : ∀ n, (sequence n : G ⧸ H) = ↑x) :
    ¬ Tendsto sequence atTop (𝓝 a) := by
  intro limit
  have translated : Tendsto (fun n => a * ((sequence n)⁻¹ * x)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := a)).mul
      (limit.inv.mul (tendsto_const_nhds (x := x)))
  exact outside ⟨_,fun n => H.mul_mem member (QuotientGroup.eq.mp (representatives n)),translated⟩
abbrev NoConvergentCosetRepresentatives := @problem_6_5_202_b

private def finiteChanges : Subgroup (ℝ → Circle) where
  carrier := {f | {i | f i ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' := by
    intro f g first second
    change {i | f i ≠ 1}.Finite at first
    change {i | g i ≠ 1}.Finite at second
    apply (first.union second).subset
    intro i different
    by_contra neither
    simp only [mem_union,mem_setOf_eq,not_or,not_not] at neither
    exact different (by simp [neither.1,neither.2])
  inv_mem' := by
    intro f support
    change {i | f i ≠ 1}.Finite at support
    exact support.subset fun i different equal => different (by simp [equal])

theorem problem_6_5_203 : ∃ H : Subgroup (ℝ → Circle), Dense (H : Set (ℝ → Circle)) ∧
    (fun _ : ℝ => (-1 : Circle)) ∉ seqClosure (H : Set (ℝ → Circle)) := by
  refine ⟨finiteChanges,dense_iff_inter_open.mpr ?_,?_⟩
  · intro U opened inhabited
    obtain ⟨f,member,support⟩ := problem_6_4_109 (fun _ : ℝ => (1 : Circle)) opened inhabited
    exact ⟨f,member,support⟩
  rintro ⟨sequence,small,limit⟩
  have countable : (⋃ n, {i | sequence n i ≠ 1}).Countable :=
    countable_iUnion fun n => (show {i | sequence n i ≠ 1}.Finite from small n).countable
  obtain ⟨i,_,outside⟩ := not_subset.mp (show ¬ (univ : Set ℝ) ⊆ ⋃ n, {i | sequence n i ≠ 1}
    from fun full => not_countable_univ (countable.mono full))
  have constant : (fun n => sequence n i) = fun _ => 1 := by
    funext n
    exact Classical.byContradiction fun different => outside (mem_iUnion.mpr ⟨n,different⟩)
  have pointwise := tendsto_pi_nhds.mp limit i
  rw [constant] at pointwise
  exact Circle.neg_ne_self 1 (tendsto_nhds_unique pointwise tendsto_const_nhds)
abbrev DenseFiniteChangesMissSequentialLimit := problem_6_5_203

abbrev Segment := Icc (0:ℝ) 1
def rationalDifference : Setoid Segment where
  r x y := ∃ q : ℚ, x.val - y.val = (q:ℝ)
  iseqv := ⟨fun x => ⟨0,by simp⟩,by
    rintro a b ⟨q,equal⟩; exact ⟨-q,by rw [Rat.cast_neg,← equal]; ring⟩,by
    rintro a b c ⟨p,first⟩ ⟨q,second⟩
    exact ⟨p+q,by rw [Rat.cast_add,← first,← second]; ring⟩⟩
abbrev problem_6_5_101_def := ClassProjection rationalDifference
abbrev RationalClass := problem_6_5_101_def
theorem rationalClassDense (y : Quotient rationalDifference) :
    Dense (RationalClass ⁻¹' {y}) := by
  obtain ⟨a,rfl⟩ := (p125_l13 rationalDifference).surjective y
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε positive
  have bounds : max 0 (x.val - ε) < min 1 (x.val + ε) :=
    max_lt_iff.mpr ⟨lt_min zero_lt_one (by linarith [x.property.1]),
      lt_min (by linarith [x.property.2]) (by linarith)⟩
  obtain ⟨q,lower,upper⟩ := exists_rat_btwn (sub_lt_sub_right bounds a.val)
  obtain ⟨nonnegative,nearLeft⟩ := max_lt_iff.mp (sub_lt_iff_lt_add.mp lower)
  obtain ⟨small,nearRight⟩ := lt_min_iff.mp (lt_sub_iff_add_lt.mp upper)
  let z : Segment := ⟨q+a.val,nonnegative.le,small.le⟩
  refine ⟨z,Quotient.sound (show rationalDifference.r z a from ⟨q,add_sub_cancel_right _ _⟩),?_⟩
  change dist x.val ((q:ℝ)+a.val) < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith
theorem problem_6_5_101 : IndiscreteTopology (Quotient rationalDifference) :=
  theorem_6_7_5_b (p125_l13 _) rationalClassDense
abbrev RationalClassesIndiscrete := problem_6_5_101
theorem rationalClassOpen : IsOpenMap RationalClass := by
  intro U opened
  rcases U.eq_empty_or_nonempty with rfl | inhabited
  · simp
  have full : RationalClass '' U = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,member,same⟩ := (rationalClassDense y).inter_open_nonempty U opened inhabited
    exact ⟨x,member,same⟩
  rw [full]
  exact isOpen_univ
theorem rationalClassCountable (y : Quotient rationalDifference) :
    (RationalClass ⁻¹' {y}).Countable := by
  obtain ⟨a,rfl⟩ := (p125_l13 rationalDifference).surjective y
  have diff (x : ↥(RationalClass ⁻¹' {RationalClass a})) :
      ∃ q : ℚ, x.val.val - a.val = (q:ℝ) := by
    exact Quotient.exact (show Quotient.mk rationalDifference x.val =
      Quotient.mk rationalDifference a from x.property)
  choose q hq using diff
  refine countable_coe_iff.mp (Function.Injective.countable (f := q) ?_)
  intro x z same
  have differences := hq x
  rw [same,← hq z] at differences
  exact Subtype.ext (Subtype.ext (by linarith only [differences]))
theorem problem_6_5_102 : Infinite (Quotient rationalDifference) ∧
    Continuous RationalClass ∧ IsOpenMap RationalClass ∧ Surjective RationalClass := by
  refine ⟨?_,(p125_l13 _).continuous,rationalClassOpen,(p125_l13 _).surjective⟩
  constructor
  intro finite
  have small := countable_iUnion rationalClassCountable
  have smallSegment : Countable Segment := countable_univ_iff.mp (small.mono
    fun x _ => mem_iUnion.mpr ⟨RationalClass x,rfl⟩)
  have bound := Cardinal.mk_le_aleph0 (α := Segment)
  rw [Cardinal.mk_Icc_real zero_lt_one] at bound
  exact Cardinal.aleph0_lt_continuum.not_ge bound
abbrev OpenContinuousInfiniteIndiscreteImage := problem_6_5_102

open scoped Cardinal
theorem problem_6_5_103_corrected (Y : Type) [TopologicalSpace Y] [Nonempty Y]
    (small : #Y ≤ 𝔠) : ∃ f : Segment → Y, Surjective f ∧ IsOpenMap f := by
  have size : #Segment = 𝔠 := Cardinal.mk_Icc_real zero_lt_one
  haveI : Uncountable Segment := Cardinal.aleph0_lt_mk_iff.mp
    (size.symm ▸ Cardinal.aleph0_lt_continuum)
  have enough : #Segment ≤ #(Quotient rationalDifference) := by
    by_contra! fewer
    obtain ⟨y,large⟩ := Cardinal.exists_uncountable_fiber RationalClass fewer
    exact not_countable (rationalClassCountable y).to_subtype
  obtain ⟨inject⟩ := (Cardinal.le_def Y (Quotient rationalDifference)).mp
    (small.trans (size.ge.trans enough))
  have onto := invFun_surjective inject.injective
  refine ⟨invFun inject ∘ RationalClass,onto.comp problem_6_5_102.2.2.2,?_⟩
  refine IsOpenMap.comp ?_ rationalClassOpen
  intro U opened
  haveI := problem_6_5_101
  rcases U.eq_empty_or_nonempty with rfl | inhabited
  · simp
  have full : U = univ := ((IndiscreteTopology.isOpen_iff U).mp opened).resolve_left
    inhabited.ne_empty
  rw [full,image_univ,onto.range_eq]
  exact isOpen_univ
abbrev IntervalOpenSurjectionOntoSmallNonemptySpaces := problem_6_5_103_corrected
theorem problem_6_5_103_counterexample : ¬ Nonempty (Segment → Empty) := by
  rintro ⟨f⟩
  exact (f ⟨0,le_rfl,zero_le_one⟩).elim
abbrev NoIntervalMapIntoEmptySpace := problem_6_5_103_counterexample

theorem problem_6_5_204 (Y : Type*) [Infinite Y] :
    ¬ ∃ f : ℝ → Y, Continuous[inferInstance,.cofinite] f ∧
      @IsOpenMap ℝ Y inferInstance .cofinite f ∧ Surjective f := by
  letI : TopologicalSpace Y := .cofinite
  haveI := Chapter04.p067_l08 Y
  rintro ⟨f,regular,opened,onto⟩
  have countable : Countable Y := by
    by_contra large
    haveI : Uncountable Y := ⟨large⟩
    exact Chapter05.problem_5_3_3_b Y
      ((theorem_6_5_1 regular opened onto).secondCountableTopology opened)
  obtain ⟨y,inhabited⟩ := nonempty_interior_of_iUnion_of_closed
    (fun y : Y => (isClosed_singleton (x := y)).preimage regular)
    (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨f x,rfl⟩)
  have finite : (f '' interior (f ⁻¹' {y}))ᶜ.Finite :=
    opened _ isOpen_interior (inhabited.image f)
  apply Set.infinite_univ (α := Y)
  refine (finite.insert y).subset fun z _ => ?_
  by_cases same : z = y
  · exact .inl same
  right
  rintro ⟨x,inside,rfl⟩
  have inFiber : x ∈ f ⁻¹' {y} := interior_subset inside
  exact same inFiber
abbrev NoContinuousOpenRealCofiniteSurjection := problem_6_5_204

end Wilansky.TopologyForAnalysis.Chapter06
