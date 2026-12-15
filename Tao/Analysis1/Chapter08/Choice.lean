import Tao.Analysis1.Chapter08.Comparison
import Mathlib.Topology.Order.Monotone

/-! §8.4. Principles are propositions over all index and element types in one universe.
The implications take the principle being used as an explicit argument. -/
noncomputable section
namespace Tao.Analysis1.Chapter08
open Chapter03 Chapter06 Function Set Filter
universe u
variable {I X Y : Type*}

-- 216:13-14 An inconsistency entails both a proposition and its negation.
theorem p216_l13 (P Q : Prop) (h : P) (k : ¬ P) : Q ∧ ¬ Q := (k h).elim
abbrev ExplosionFromContradiction := p216_l13

-- 216:14-20 A consistent extension cannot reverse a question already decided by the base theory.
theorem p216_l14 (base ext : Prop → Prop) (P : Prop) (incl : ∀ Q, base Q → ext Q)
    (consistent : ¬ (ext P ∧ ext (¬ P))) (decided : base P ∨ base (¬ P)) (h : ext P) :
    base P := decided.resolve_right fun n => consistent ⟨h,incl _ n⟩
abbrev PreserveDecidedStatements := p216_l14

-- 216:29-51 The general Cartesian product is the Chapter 3 coordinate predicate.
abbrev definition_8_4_1 := @TupleProduct
abbrev IndexedProduct := @definition_8_4_1

-- 216:45-51 Restrict maps into the union by their coordinate memberships.
theorem definition_8_4_1_ambient (A : I → Set X) :
    IndexedProduct A = (fun f : I → ↥(⋃ i, A i) => fun i => (f i).val) ''
      {f | ∀ i, (f i).val ∈ A i} := (ProductBySeparation A).1
abbrev ProductInsideUnionPower := @definition_8_4_1_ambient

-- 216:52-53 The constant full family contains every function, even for empty index sets.
theorem example_8_4_2_constant (I X : Type*) :
    IndexedProduct (fun _ : I => (univ : Set X)) = univ := eq_univ_of_forall fun _ _ => trivial
abbrev ConstantFamilyPower := example_8_4_2_constant

-- 216:54-57 Reindex the one-based finite product along the counting equivalence.
def example_8_4_2_finite (n : ℕ) (A : ↥(Icc 1 n) → Set X) :
    ↥(IndexedProduct A) ≃ ↥(TupleProduct (A ∘ ShiftCountingLabels n)) where
  toFun x := ⟨x.val ∘ ShiftCountingLabels n,fun i => x.property _⟩
  invFun y := ⟨y.val ∘ (ShiftCountingLabels n).symm,fun i => by
    simpa using y.property ((ShiftCountingLabels n).symm i)⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
abbrev FiniteProductLabels := @example_8_4_2_finite

-- 217:9-13 Selection for arbitrary nonempty families.
def axiom_8_1_property : Prop := ∀ (I X : Type u) (A : I → Set X),
  (∀ i, (A i).Nonempty) → (IndexedProduct A).Nonempty
abbrev Selection := axiom_8_1_property.{u}

-- 217:9-13 The ambient classical foundations supply the selection property.
theorem axiom_8_1 : Selection.{u} := fun _ _ A h => UnrestrictedProductUsingChoice A h
abbrev ProductChoice := axiom_8_1.{u}

-- 217:14-24 A choice tuple specifies a point in every factor, not a computation rule.
theorem remark_8_4_3 (A : I → Set X) :
    (IndexedProduct A).Nonempty ↔ Nonempty (∀ i, ↥(A i)) :=
  ⟨fun ⟨x,h⟩ => ⟨fun i => ⟨x i,h i⟩⟩,fun ⟨x⟩ => ⟨fun i => x i,fun i => (x i).property⟩⟩
abbrev ChoiceAsDependentTuple := @remark_8_4_3

-- 217:37-43 Countable choice restricts only the index type.
def p217_l39 : Prop := ∀ (I X : Type u) [Countable I] (A : I → Set X),
  (∀ i, (A i).Nonempty) → (IndexedProduct A).Nonempty
abbrev CountableSelection := p217_l39.{u}

-- 217:37-43 Full choice gives its countable restriction.
theorem p217_l40 (h : Selection.{u}) : CountableSelection.{u} := fun I X _ => h I X
abbrev RestrictSelection := p217_l40.{u}

variable {E : Set ℝ}

-- 218:9-10 At offset k use the closed band of width 1/(k+1).
def p218_l10 (E : Set ℝ) (k : ℕ) := E ∩ Icc (sSup E - unitFrac k) (sSup E)
abbrev SupremumBand := p218_l10

-- 218:11-12 Each band is nonempty by leastness of the upper bound.
theorem p218_l11 (ne : E.Nonempty) (b : BddAbove E) (k : ℕ) :
    (SupremumBand E k).Nonempty := by
  have pos : 0 < unitFrac k := by unfold unitFrac; positivity
  obtain ⟨x,hx,lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self _ pos)
  exact ⟨x,hx,lt.le,le_csSup b hx⟩
abbrev NonemptySupremumBands := @p218_l11

-- 218:13-17 Every such selection converges by the one-based squeeze.
theorem p218_l16 (a : Stream) (h : ∀ k, a k ∈ SupremumBand E k) :
    (∀ k, a k ∈ E) ∧ Approaches a (sSup E) := by
  refine ⟨fun k => (h k).1,Squeeze (fun k => sSup E - unitFrac k) a (fun _ => sSup E)
    _ (fun k => (h k).2) ?_ tendsto_const_nhds⟩
  simpa using UnitFractionLimit.const_sub (sSup E)
abbrev BandSqueeze := @p218_l16

-- 218:4-17 Countable choice alone supplies an approximating sequence.
theorem lemma_8_4_5_countable (ac : CountableSelection.{0}) (ne : E.Nonempty) (b : BddAbove E) :
    ∃ a : Stream, (∀ k, a k ∈ E) ∧ Approaches a (sSup E) := by
  obtain ⟨a,h⟩ := ac ℕ ℝ (SupremumBand E) (p218_l11 ne b)
  exact ⟨a,p218_l16 a h⟩
abbrev SupremumByCountableSelection := @lemma_8_4_5_countable

-- 218:4-8 A nonempty real set bounded above contains a sequence approaching its supremum.
theorem lemma_8_4_5 (ne : E.Nonempty) (b : BddAbove E) :
    ∃ a : Stream, (∀ k, a k ∈ E) ∧ Approaches a (sSup E) :=
  lemma_8_4_5_countable (p217_l40 axiom_8_1) ne b
abbrev SequenceToSupremum := @lemma_8_4_5

-- 218:18-22 For closed E the infima of the bands give a specified sequence without selection.
theorem remark_8_4_6 (ne : E.Nonempty) (b : BddAbove E) (c : IsClosed E) :
    let a := fun k => sInf (SupremumBand E k)
    (∀ k, a k ∈ E) ∧ Approaches a (sSup E) :=
  p218_l16 _ fun k => (c.inter isClosed_Icc).csInf_mem (p218_l11 ne b k)
    ⟨sSup E - unitFrac k,fun _ h => h.2.1⟩
abbrev ClosedBandInfima := @remark_8_4_6

def RelationalChoice : Prop := ∀ (X Y : Type u) (P : X → Y → Prop),
  (∀ x, ∃ y, P x y) → ∃ f : X → Y, ∀ x, P x (f x)

-- 218:30-31 The admissible witnesses form a nonempty fiber at every input.
theorem exercise_8_4_1_hint (P : X → Y → Prop) (h : ∀ x, ∃ y, P x y) :
    ∀ x, {y | P x y}.Nonempty := h
abbrev RelationFibers := @exercise_8_4_1_hint

-- 218:30-31 Apply product choice to the witness fibers.
theorem exercise_8_4_1_forward (ac : Selection.{u}) : RelationalChoice.{u} :=
  fun X Y P h => ac X Y (fun x => {y | P x y}) (exercise_8_4_1_hint P h)
abbrev ChooseWitnessFunctions := exercise_8_4_1_forward.{u}

-- 218:31-32 Conversely use the membership relation.
theorem exercise_8_4_1_converse (r : RelationalChoice.{u}) : Selection.{u} :=
  fun I X A => r I X fun i x => x ∈ A i
abbrev SelectByMembership := exercise_8_4_1_converse.{u}

-- 218:24-28 A total relation has a selecting function.
theorem proposition_8_4_7 (P : X → Y → Prop) (h : ∀ x, ∃ y, P x y) :
    ∃ f : X → Y, ∀ x, P x (f x) := by
  obtain ⟨f,hf⟩ := UnrestrictedProductUsingChoice _ (exercise_8_4_1_hint P h)
  exact ⟨f,hf⟩
abbrev SelectRelation := @proposition_8_4_7

def Transversals : Prop := ∀ (I X : Type u) (A : I → Set X), (∀ i, (A i).Nonempty) →
  Pairwise (fun i j => Disjoint (A i) (A j)) → ∃ T : Set X, ∀ i, (T ∩ A i).ncard = 1

-- 218:33-37 The range of a selector meets each disjoint factor in one point.
theorem exercise_8_4_2_forward (ac : Selection.{u}) : Transversals.{u} := by
  intro I X A h d
  obtain ⟨f,hf⟩ := ac I X A h
  refine ⟨range f,fun i => ncard_eq_one.mpr ⟨f i,?_⟩⟩
  ext x
  constructor
  · rintro ⟨⟨j,rfl⟩,hi⟩
    have e : j = i := Classical.byContradiction fun ne => disjoint_left.mp (d ne) (hf j) hi
    exact mem_singleton_iff.mpr (congrArg f e)
  · rintro rfl
    exact ⟨⟨i,rfl⟩,hf i⟩
abbrev TransversalFromChoice := exercise_8_4_2_forward.{u}

def tagged (A : I → Set X) (i : I) := {p : I × X | p.1 = i ∧ p.2 ∈ A i}

-- 218:39-219:5 Index tags separate even identical factors.
theorem exercise_8_4_2_hint (A : I → Set X) (h : ∀ i, (A i).Nonempty) :
    (∀ i, (tagged A i).Nonempty) ∧ Pairwise (fun i j => Disjoint (tagged A i) (tagged A j)) := by
  refine ⟨fun i => ?_,fun i j ne => disjoint_left.mpr fun p hp hq => ne (hp.1.symm.trans hq.1)⟩
  obtain ⟨x,hx⟩ := h i
  exact ⟨(i,x),rfl,hx⟩
abbrev DisjointTaggedFactors := @exercise_8_4_2_hint

-- 218:37-219:5 Untag the unique point of each transversal intersection.
theorem exercise_8_4_2_converse (tr : Transversals.{u}) : Selection.{u} := by
  intro I X A h
  obtain ⟨n,d⟩ := exercise_8_4_2_hint A h
  obtain ⟨T,hT⟩ := tr I (I × X) (tagged A) n d
  have one (i : I) : ∃! p, p ∈ T ∩ tagged A i := by
    obtain ⟨p,e⟩ := ncard_eq_one.mp (hT i)
    rw [e]
    exact ⟨p,rfl,fun _ k => k⟩
  exact ⟨fun i => (one i).exists.choose.2,fun i => (one i).exists.choose_spec.2.2⟩
abbrev ChoiceFromTransversal := exercise_8_4_2_converse.{u}

-- 217:35-36 Two equivalent forms of selection.
theorem remark_8_4_4 : (Selection.{u} ↔ RelationalChoice.{u}) ∧
    (Selection.{u} ↔ Transversals.{u}) :=
  ⟨⟨exercise_8_4_1_forward,exercise_8_4_1_converse⟩,
    ⟨exercise_8_4_2_forward,exercise_8_4_2_converse⟩⟩
abbrev ChoiceEquivalences := remark_8_4_4.{u}

def SectionsExist : Prop := ∀ (A B : Type u) (g : B → A), Surjective g →
  ∃ f : A → B, RightInverse f g

-- 219:9 Every surjection has nonempty inverse images of singletons.
theorem exercise_8_4_3_hint (g : Y → X) (h : Surjective g) :
    ∀ x, (g ⁻¹' {x}).Nonempty := h
abbrev NonemptyPreimageFibers := @exercise_8_4_3_hint

-- 219:6-9 Choose from these fibers, obtaining a right inverse.
theorem exercise_8_4_3_section (ac : Selection.{u}) : SectionsExist.{u} :=
  fun A B g h => ac A B (fun a => g ⁻¹' {a}) (exercise_8_4_3_hint g h)
abbrev ChoiceSplitsSurjections := exercise_8_4_3_section.{u}

-- 219:6-10 A right inverse is injective, including for empty carriers.
theorem exercise_8_4_3_forward {A B : Type u} (ac : Selection.{u}) (g : B → A)
    (h : Surjective g) : SizeAtMost A B := by
  obtain ⟨f,hf⟩ := exercise_8_4_3_section ac A B g h
  exact ⟨f,hf.injective⟩
abbrev ReverseSurjectionBySection := @exercise_8_4_3_forward

-- 219:10 Comparison with Exercise 3.6.8: when the source is inhabited both tests agree.
theorem exercise_8_4_3_comparison {A B : Type u} [Nonempty A] (ac : Selection.{u}) :
    SizeAtMost A B ↔ ∃ g : B → A, Surjective g :=
  ⟨fun h => (ExactReverseSurjectionCondition h).mpr (.inl inferInstance),
    fun ⟨g,h⟩ => ReverseSurjectionBySection ac g h⟩
abbrev InhabitedSizeSurjectionTest := @exercise_8_4_3_comparison

-- 219:10-12 An arbitrary reverse injection need not select from the given fibers.
theorem exercise_8_4_3_obstruction :
    Surjective (id : Bool → Bool) ∧ Injective Bool.not ∧ ¬ RightInverse Bool.not id := by
  refine ⟨surjective_id,fun a b e => by cases a <;> cases b <;> simp_all,fun h => ?_⟩
  exact Bool.noConfusion (h false)
abbrev ReverseInjectionNotSection := exercise_8_4_3_obstruction

-- 219:12 A section of the projection picks one member per fiber; use this for disjoint sets.
theorem exercise_8_4_3_hint_converse (sec : SectionsExist.{u}) : Transversals.{u} := by
  apply exercise_8_4_2_forward
  intro I X A h
  let π : (Σ i, ↥(A i)) → I := Sigma.fst
  have onto : Surjective π := by
    intro i
    obtain ⟨x,hx⟩ := h i
    exact ⟨⟨i,x,hx⟩,rfl⟩
  obtain ⟨s,hs⟩ := sec _ _ π onto
  refine ⟨fun i => (s i).2.val,fun i => ?_⟩
  have e : (s i).1 = i := hs i
  exact (congrArg (fun j => (s i).2.val ∈ A j) e).mp (s i).2.property
abbrev ProjectionSectionTransversal := exercise_8_4_3_hint_converse.{u}

-- 219:10-12 With sections instead of arbitrary injections the converse follows by transversals.
theorem exercise_8_4_3_corrected (sec : SectionsExist.{u}) : Selection.{u} :=
  exercise_8_4_2_converse (exercise_8_4_3_hint_converse sec)
abbrev SectionsGiveChoice := exercise_8_4_3_corrected.{u}

end Tao.Analysis1.Chapter08
