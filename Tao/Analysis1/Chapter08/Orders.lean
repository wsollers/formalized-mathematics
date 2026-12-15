import Tao.Analysis1.Chapter08.Choice
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Minimal

namespace Tao.Analysis1.Chapter08
open Set Function
variable {X Y : Type*}

-- 219:19-23 A partially ordered carrier comes with a specified binary relation.
abbrev definition_8_5_1 (X : Type*) (r : X → X → Prop) := IsPartialOrder X r
abbrev PosetLaws := definition_8_5_1

-- 219:24-28 Reflexivity, antisymmetry and transitivity are exactly the three laws.
theorem definition_8_5_1_laws (r : X → X → Prop) :
    PosetLaws X r ↔ (∀ x, r x x) ∧ (∀ x y, r x y → r y x → x = y) ∧
      (∀ x y z, r x y → r y z → r x z) :=
  ⟨fun h => ⟨h.refl,h.antisymm,h.trans⟩,
    fun ⟨a,b,c⟩ => {refl := a,antisymm := b,trans := c}⟩
abbrev ThreeOrderLaws := @definition_8_5_1_laws

-- 219:29-32 Strict comparison excludes equality.
theorem definition_8_5_1_strict [PartialOrder X] (x y : X) : x < y ↔ x ≤ y ∧ x ≠ y :=
  lt_iff_le_and_ne
abbrev StrictComparison := @definition_8_5_1_strict

-- 219:36-38 The carrier alone does not specify the structure.
abbrev p219_l36 := Σ T : Type, PartialOrder T
abbrev OrderedCarrier := p219_l36

-- 219:33-220:6 Standard number systems satisfy the partial order laws.
theorem examples_8_5_2 : PosetLaws ℕ (· ≤ ·) ∧ PosetLaws ℤ (· ≤ ·) ∧
    PosetLaws ℚ (· ≤ ·) ∧ PosetLaws ℝ (· ≤ ·) ∧ PosetLaws EReal (· ≤ ·) := by
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩
abbrev NumericalPartialOrders := examples_8_5_2

-- 220:6-8 Inclusion partially orders every collection of subsets.
theorem examples_8_5_2_inclusion (C : Set (Set X)) :
    PosetLaws C (fun a b => a.val ⊆ b.val) :=
  (ThreeOrderLaws _).mpr ⟨fun _ => Subset.rfl,fun _ _ h k => Subtype.ext (Subset.antisymm h k),
    fun _ _ _ h k => h.trans k⟩
abbrev InclusionOnCollections := @examples_8_5_2_inclusion

-- 220:11-15 A totally ordered subset is a chain.
abbrev definition_8_5_3 [PartialOrder X] (s : Set X) := IsChain (· ≤ ·) s
abbrev TotalSubset := @definition_8_5_3

-- 220:11-15 The chain predicate also gives comparability when the elements coincide.
theorem definition_8_5_3_iff [PartialOrder X] (s : Set X) :
    TotalSubset s ↔ ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x :=
  ⟨fun h _ hx _ hy => h.total hx hy,fun h _ hx _ hy _ => h _ hx _ hy⟩
abbrev ChainComparability := @definition_8_5_3_iff

theorem linearChain (X : Type*) [LinearOrder X] : TotalSubset (univ : Set X) :=
  fun _ _ _ _ _ => le_total _ _

-- 220:16-20 All five numerical orders are total.
theorem examples_8_5_4 : TotalSubset (univ : Set ℕ) ∧ TotalSubset (univ : Set ℤ) ∧
    TotalSubset (univ : Set ℚ) ∧ TotalSubset (univ : Set ℝ) ∧ TotalSubset (univ : Set EReal) :=
  ⟨linearChain _,linearChain _,linearChain _,linearChain _,linearChain _⟩
abbrev NumericalChains := examples_8_5_4

-- 220:20-21 Subsets inherit totality.
theorem examples_8_5_4_subset [PartialOrder X] {s t : Set X} (h : TotalSubset s) (k : t ⊆ s) :
    TotalSubset t := IsChain.mono k h
abbrev Subchain := @examples_8_5_4_subset

def fiveSets : Set (Finset ℕ) := {{1,2},{2},{2,3},{2,3,4},{5}}

-- 220:22-27 Two incomparable members of the inclusion example.
theorem examples_8_5_4_incomparable : ({1,2} : Finset ℕ) ∈ fiveSets ∧
    ({2,3} : Finset ℕ) ∈ fiveSets ∧ ¬ ({1,2} : Finset ℕ) ⊆ {2,3} ∧
    ¬ ({2,3} : Finset ℕ) ⊆ {1,2} ∧ ¬ TotalSubset fiveSets := by
  have a : ({1,2} : Finset ℕ) ∈ fiveSets := by simp [fiveSets]
  have b : ({2,3} : Finset ℕ) ∈ fiveSets := by simp [fiveSets]
  refine ⟨a,b,by decide,by decide,fun h => ?_⟩
  exact (by decide : ¬ (({1,2} : Finset ℕ) ≤ {2,3} ∨ ({2,3} : Finset ℕ) ≤ {1,2})) (h.total a b)
abbrev IncomparablePairs := examples_8_5_4_incomparable

-- 220:28-30 Minimal means no member strictly below.
theorem definition_8_5_5_min [PartialOrder X] (s : Set X) (x : X) :
    Minimal (· ∈ s) x ↔ x ∈ s ∧ ∀ y ∈ s, ¬ y < x := by
  rw [minimal_iff_forall_lt]
  exact ⟨fun h => ⟨h.1,fun _ hy lt => h.2 lt hy⟩,fun h => ⟨h.1,fun y lt hy => h.2 y hy lt⟩⟩
abbrev MinimalMember := @definition_8_5_5_min

-- 220:31-32 Maximal means no member strictly above.
theorem definition_8_5_5_max [PartialOrder X] (s : Set X) (x : X) :
    Maximal (· ∈ s) x ↔ x ∈ s ∧ ∀ y ∈ s, ¬ x < y := by
  rw [maximal_iff_forall_gt]
  exact ⟨fun h => ⟨h.1,fun _ hy lt => h.2 lt hy⟩,fun h => ⟨h.1,fun y lt hy => h.2 y hy lt⟩⟩
abbrev MaximalMember := @definition_8_5_5_max

-- 220:33-38 The isolated singleton is both extrema; the middle pair is neither.
theorem example_8_5_6 :
    Minimal (· ∈ fiveSets) {2} ∧ Maximal (· ∈ fiveSets) {1,2} ∧
    Maximal (· ∈ fiveSets) {2,3,4} ∧ Minimal (· ∈ fiveSets) {5} ∧
    Maximal (· ∈ fiveSets) {5} ∧ ¬ Minimal (· ∈ fiveSets) {2,3} ∧
    ¬ Maximal (· ∈ fiveSets) {2,3} := by
  simp only [definition_8_5_5_min fiveSets, definition_8_5_5_max fiveSets]
  simp only [fiveSets,
    Set.mem_insert_iff, Set.mem_singleton_iff, or_imp, forall_and, forall_eq]
  repeat' apply And.intro
  all_goals decide
abbrev InclusionExtrema := example_8_5_6

-- 220:39-41 Naturals have only a lower endpoint; integers have neither endpoint.
theorem example_8_5_7 : IsMin (0 : ℕ) ∧ (∀ n : ℕ, ¬ IsMax n) ∧
    (∀ z : ℤ, ¬ IsMin z) ∧ ∀ z : ℤ, ¬ IsMax z :=
  ⟨fun _ _ => Nat.zero_le _,fun n h => (Nat.lt_succ_self n).not_ge (h (Nat.le_succ _)),
    fun z h => (sub_one_lt z).not_ge (h (sub_one_lt z).le),
    fun z h => (lt_add_one z).not_ge (h (lt_add_one z).le)⟩
abbrev DiscreteEndpoints := example_8_5_7

-- 221:4-6 Require a least element of each nonempty subset of the chain.
def definition_8_5_8 [PartialOrder X] (s : Set X) :=
  TotalSubset s ∧ ∀ t ⊆ s, t.Nonempty → ∃ x, IsLeast t x
abbrev WellChain := @definition_8_5_8

-- 221:4-6 Minimal and least agree within a chain.
theorem definition_8_5_8_min [PartialOrder X] {s : Set X} (h : TotalSubset s) (x : X) :
    Minimal (· ∈ s) x ↔ IsLeast s x :=
  ⟨fun m => ⟨m.1,fun _ hy => (h.total m.1 hy).elim id (m.2 hy)⟩,
    fun m => ⟨m.1,fun _ hy _ => m.2 hy⟩⟩
abbrev ChainMinimalIsLeast := @definition_8_5_8_min

-- 221:7-8 The standard natural order is a well-order.
theorem examples_8_5_9_naturals : WellChain (univ : Set ℕ) :=
  ⟨linearChain _,fun _ _ h => (NaturalWellOrdering h).exists⟩
abbrev NaturalsWellOrdered := examples_8_5_9_naturals

theorem noWell [LinearOrder X] [Nonempty X] [NoMinOrder X] : ¬ WellChain (univ : Set X) := by
  intro h
  obtain ⟨x,hx⟩ := h.2 _ Subset.rfl univ_nonempty
  obtain ⟨y,hy⟩ := exists_lt x
  exact hy.not_ge (hx.2 (mem_univ y))

-- 221:9-10 The integers, rationals and reals have no least element.
theorem examples_8_5_9_fail : ¬ WellChain (univ : Set ℤ) ∧
    ¬ WellChain (univ : Set ℚ) ∧ ¬ WellChain (univ : Set ℝ) := ⟨noWell,noWell,noWell⟩
abbrev ThreeNonWellOrders := examples_8_5_9_fail

-- 221:11-12 Well-ordering is hereditary.
theorem examples_8_5_9_subset [PartialOrder X] {s t : Set X} (h : WellChain s) (k : t ⊆ s) :
    WellChain t := ⟨IsChain.mono k h.1,fun u hu => h.2 u (hu.trans k)⟩
abbrev WellSubchain := @examples_8_5_9_subset

-- 221:32-35 Upper bounds are taken in the ambient order.
abbrev definition_8_5_12 [PartialOrder X] (s : Set X) := upperBounds s
abbrev AmbientUpperBounds := @definition_8_5_12

-- 221:35-36 Strict upper bounds are external upper bounds.
def definition_8_5_12_strict [PartialOrder X] (s : Set X) (x : X) :=
  x ∈ upperBounds s ∧ x ∉ s
abbrev StrictUpper := @definition_8_5_12_strict

-- 221:36-37 Externality is exactly strict inequality at every member.
theorem definition_8_5_12_iff [PartialOrder X] {s : Set X} {x : X} :
    StrictUpper s x ↔ ∀ y ∈ s, y < x :=
  ⟨fun h _ hy => lt_of_le_of_ne (h.1 hy) fun e => h.2 (e ▸ hy),
    fun h => ⟨fun y hy => (h y hy).le,fun hx => lt_irrefl _ (h x hx)⟩⟩
abbrev StrictUpperTest := @definition_8_5_12_iff

-- 221:38-222:5 Two belongs to the closed interval and three strictly exceeds it.
theorem example_8_5_13 : (2:ℝ) ∈ upperBounds (Icc 1 2) ∧
    ¬ StrictUpper (Icc (1:ℝ) 2) 2 ∧ StrictUpper (Icc (1:ℝ) 2) 3 :=
  ⟨fun _ h => h.2,fun h => h.2 ⟨by norm_num,le_rfl⟩,
    StrictUpperTest.mpr fun _ h => h.2.trans_lt (by norm_num)⟩
abbrev ClosedIntervalUpperBounds := example_8_5_13

-- 224:7-9 On the empty type even the empty relation is a partial, total and well-order relation.
theorem exercise_8_5_1 :
    PosetLaws Empty (fun _ _ => False) ∧ (∀ x y : Empty, False ∨ False) ∧
      ∀ s : Set Empty, s.Nonempty → ∃ x ∈ s, ∀ _y ∈ s, False :=
  ⟨(ThreeOrderLaws _).mpr ⟨fun x => x.elim,fun x => x.elim,fun x => x.elim⟩,
    fun x => x.elim,fun _ ⟨x,_⟩ => x.elim⟩
abbrev EmptyOrderAnswers := exercise_8_5_1

-- 224:10-11 Reflexive directed steps on three points miss the length-two step.
theorem exercise_8_5_2_a : ∃ r : Fin 3 → Fin 3 → Prop, (∀ x, r x x) ∧
    (∀ x y, r x y → r y x → x = y) ∧ ¬ (∀ x y z, r x y → r y z → r x z) :=
  ⟨fun x y => x = y ∨ x.val+1 = y.val,by decide⟩
abbrev MissingTransitivity := exercise_8_5_2_a

-- 224:12 The full relation on two points violates antisymmetry.
theorem exercise_8_5_2_b : ∃ r : Bool → Bool → Prop, (∀ x, r x x) ∧
    (∀ x y z, r x y → r y z → r x z) ∧ ¬ (∀ x y, r x y → r y x → x = y) :=
  ⟨fun _ _ => True,by decide⟩
abbrev MissingAntisymmetry := exercise_8_5_2_b

-- 224:13 The empty relation on a singleton violates reflexivity.
theorem exercise_8_5_2_c : ∃ r : Unit → Unit → Prop, (∀ x y, r x y → r y x → x = y) ∧
    (∀ x y z, r x y → r y z → r x z) ∧ ¬ (∀ x, r x x) :=
  ⟨fun _ _ => False,by decide⟩
abbrev MissingReflexivity := exercise_8_5_2_c

abbrev PosNat := {n : ℕ // n ≠ 0}

-- 224:14-15 A divisor of a positive number has a positive quotient.
theorem exercise_8_5_3_iff (n m : PosNat) :
    n.val ∣ m.val ↔ ∃ k : PosNat, m.val = n.val*k.val := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨⟨k,fun e => m.property (by simp [h,e])⟩,h⟩
  · rintro ⟨k,h⟩; exact ⟨_,h⟩
abbrev PositiveDivisorWitness := exercise_8_5_3_iff

-- 224:15-18 Divisibility partially orders the positive naturals; two and three are incomparable.
theorem exercise_8_5_3 : PosetLaws PosNat (fun n m => n.val ∣ m.val) ∧
    ¬ (∀ n m : PosNat, n.val ∣ m.val ∨ m.val ∣ n.val) := by
  refine ⟨(ThreeOrderLaws _).mpr ⟨fun _ => dvd_refl _,fun _ _ a b =>
    Subtype.ext (Nat.dvd_antisymm a b),fun _ _ _ => dvd_trans⟩,fun h => ?_⟩
  exact (by decide : ¬ ((2:ℕ) ∣ 3 ∨ (3:ℕ) ∣ 2)) (h ⟨2,by decide⟩ ⟨3,by decide⟩)
abbrev DivisibilityNotTotal := exercise_8_5_3

-- 224:19-20 Every positive real has a smaller positive half.
theorem exercise_8_5_4 : ¬ ∃ x, Minimal (· ∈ Ioi (0:ℝ)) x := by
  rintro ⟨x,h⟩
  have pos : 0 < x := h.1
  exact ((MinimalMember _ _).mp h).2 (x/2) (show 0 < x/2 from half_pos pos) (half_lt_self pos)
abbrev NoMinimalPositiveReal := exercise_8_5_4

-- 224:21-23 Tied images do not compare distinct inputs.
def exercise_8_5_5_relation [PartialOrder Y] (f : X → Y) (x y : X) := f x < f y ∨ x = y
abbrev StrictPullback := @exercise_8_5_5_relation

-- 224:24 Strict comparison with equality adjoined always gives a partial order.
theorem exercise_8_5_5 [PartialOrder Y] (f : X → Y) : PosetLaws X (StrictPullback f) := by
  refine (ThreeOrderLaws _).mpr ⟨fun _ => .inr rfl,?_,?_⟩
  · intro x y p q
    rcases p with lt | eq
    · exact q.elim (fun rev => (lt.asymm rev).elim) Eq.symm
    · exact eq
  · intro x y z p q
    rcases p with lt | rfl
    · rcases q with gt | rfl
      · exact .inl (lt.trans gt)
      · exact .inl lt
    · exact q
abbrev PullbackPartialOrder := @exercise_8_5_5

-- 224:24-27 For a total target, injectivity is necessary and sufficient.
theorem exercise_8_5_5_total [LinearOrder Y] (f : X → Y) :
    (∀ x y, StrictPullback f x y ∨ StrictPullback f y x) ↔ Injective f := by
  constructor
  · intro h x y e
    rcases h x y with (p|p)|(p|p)
    · exact (p.ne e).elim
    · exact p
    · exact (p.ne e.symm).elim
    · exact p.symm
  · intro h x y
    exact (lt_trichotomy (f x) (f y)).elim (fun l => .inl (.inl l)) fun k =>
      k.elim (fun e => .inl (.inr (h e))) (fun l => .inr (.inl l))
abbrev TotalPullbackCriterion := @exercise_8_5_5_total

-- 224:24-27 A constant map from two inputs to the naturals disproves unconditional totality.
theorem exercise_8_5_5_counterexample :
    PosetLaws Bool (StrictPullback (fun _ => (0:ℕ))) ∧
    ¬ (∀ x y : Bool, StrictPullback (fun _ => (0:ℕ)) x y ∨ StrictPullback (fun _ => (0:ℕ)) y x) :=
  ⟨exercise_8_5_5 _,fun h => Bool.false_ne_true ((exercise_8_5_5_total _).mp h rfl)⟩
abbrev ConstantPullbackFails := exercise_8_5_5_counterexample

-- 224:28-30 Principal order ideals include the generator.
abbrev exercise_8_5_6_ideal [PartialOrder X] (x : X) := Iic x
abbrev PrincipalLowerSet := @exercise_8_5_6_ideal

-- 224:30-34 The bijection onto principal ideals reflects and preserves order.
theorem exercise_8_5_6 [PartialOrder X] :
    Bijective (Set.rangeFactorization (Iic : X → Set X)) ∧
    (∀ x y : X, x ≤ y ↔ Iic x ⊆ Iic y) := by
  have incl (x y : X) : Iic x ⊆ Iic y ↔ x ≤ y :=
    ⟨fun h => h (show x ∈ Iic x from le_rfl), fun h _ hx => le_trans hx h⟩
  have inj : Injective (Iic : X → Set X) := fun x y h =>
    le_antisymm ((incl _ _).mp h.le) ((incl _ _).mp h.ge)
  exact ⟨(Equiv.ofInjective _ inj).bijective,fun _ _ => (incl _ _).symm⟩
abbrev PrincipalIdealRepresentation := @exercise_8_5_6

-- 224:35-37 In a chain any two minimal members coincide, and likewise maximal members.
theorem exercise_8_5_7 [PartialOrder X] {s : Set X} (h : TotalSubset s) :
    (∀ x y, Minimal (· ∈ s) x → Minimal (· ∈ s) y → x = y) ∧
    ∀ x y, Maximal (· ∈ s) x → Maximal (· ∈ s) y → x = y := by
  refine ⟨fun x y a b => ((ChainMinimalIsLeast h x).mp a).unique
    ((ChainMinimalIsLeast h y).mp b),fun x y a b => ?_⟩
  exact (h.total a.1 b.1).elim (fun e => le_antisymm e (a.2 b.1 e))
    (fun e => le_antisymm (b.2 a.1 e) e)
abbrev ChainExtremaUnique := @exercise_8_5_7

end Tao.Analysis1.Chapter08
