import Tao.Analysis1.Chapter03.Counting
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.Hom.Set
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-! §8.1. A countable set in the narrow sense has a zeroth element. -/
namespace Tao.Analysis1.Chapter08
open Set Function
variable {X Y : Type*}

-- 198:20-22 Countably infinite means equivalent to the naturals.
abbrev definition_8_1_1 (X : Type*) := Nonempty (ℕ ≃ X)
abbrev Enumerable := definition_8_1_1

-- 198:20-22 Compare with the bijection predicate from Chapter 3.
theorem definition_8_1_1_iff (X : Type*) :
    Enumerable X ↔ Chapter03.Equinumerous X ℕ := by
  rw [Chapter03.Equinumerous, Chapter03.EquinumerosityViaEquivalences]
  exact ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩
abbrev EnumerabilityByBijection := definition_8_1_1_iff

-- 198:23-24 The inclusive sense allows finite sets, even the empty set.
abbrev definition_8_1_1_atMost := Countable
abbrev AtMostCountable := definition_8_1_1_atMost

-- 198:24-25 Uncountability rules out an injection into the naturals.
abbrev definition_8_1_1_uncountable := Uncountable
abbrev BeyondCountable := definition_8_1_1_uncountable

-- 198:26 Denumerable is the narrow sense, not the inclusive one.
theorem remark_8_1_2 (X : Type*) : Enumerable X ↔ Nonempty (Denumerable X) :=
  ⟨fun ⟨e⟩ => ⟨Denumerable.ofEquiv ℕ e.symm⟩,
   fun ⟨_⟩ => ⟨(Denumerable.eqv X).symm⟩⟩
abbrev DenumerablePresentation := remark_8_1_2

-- 199:35-37 The narrow sense is exactly infinite and at most countable.
theorem p199_l35 (X : Type*) : Enumerable X ↔ Countable X ∧ Infinite X := by
  rw [remark_8_1_2, nonempty_denumerable_iff]
abbrev CountableInfiniteBridge := p199_l35

-- 198:23-24 Split inclusive countability by finiteness.
theorem definition_8_1_1_cases (X : Type*) :
    Countable X ↔ Enumerable X ∨ Finite X := by
  rw [p199_l35]
  constructor
  · intro h
    rcases finite_or_infinite X with f | i
    · exact .inr f
    · exact .inl ⟨h,i⟩
  · rintro (⟨h,_⟩ | h)
    · exact h
    · infer_instance
abbrev InclusiveCountabilityCases := definition_8_1_1_cases

-- 198:24-25 The excluded cases are precisely finite and denumerable.
theorem definition_8_1_1_excluded (X : Type*) :
    Uncountable X ↔ Infinite X ∧ ¬ Enumerable X := by
  rw [← not_countable_iff, definition_8_1_1_cases, not_or, not_finite_iff_infinite, and_comm]
abbrev UncountableCharacterization := definition_8_1_1_excluded

def successorList : ℕ ≃ {n : ℕ // n ≠ 0} where
  toFun n := ⟨n+1, by omega⟩
  invFun n := n.val - 1
  left_inv n := by simp
  right_inv n := by ext; dsimp; have := n.property; omega

-- 198:11-17 Deleting zero leaves a proper infinite subset listed by successor.
theorem p198_l13 : {n : ℕ | n ≠ 0} ⊂ univ ∧ Infinite {n : ℕ // n ≠ 0} ∧
    ∀ n, (successorList n).val = n + 1 :=
  ⟨⟨subset_univ _,fun h => (h (mem_univ 0) : (0:ℕ) ≠ 0) rfl⟩,
    ((p199_l35 _).mp ⟨successorList⟩).2,fun _ => rfl⟩
abbrev ProperInfiniteSuccessorRange := p198_l13

-- 198:27-199:5 Identity, successor and doubling enumerate the three examples.
theorem examples_8_1_3 : Enumerable ℕ ∧ Enumerable {n : ℕ // n ≠ 0} ∧
    Enumerable ↥(range (fun n : ℕ => 2*n)) :=
  ⟨⟨Equiv.refl _⟩,⟨successorList⟩,⟨Equiv.ofInjective _ (by intro a b h; change 2*a = 2*b at h; omega)⟩⟩
abbrev NaturalsPositivesAndEvens := examples_8_1_3

-- 199:6-16 Every element occurs at a unique zero-based index.
theorem p199_l06 (h : Enumerable X) : ∃ f : ℕ → X, ∀ x, ∃! n, f n = x := by
  obtain ⟨e⟩ := h
  exact ⟨e,fun x => ⟨e.symm x,e.apply_symm_apply x,fun n hn =>
    e.injective (hn.trans (e.apply_symm_apply x).symm)⟩⟩
abbrev ListExactlyOnce := @p199_l06

-- 204:30-32 Strong induction starting from a member finds a least member.
theorem exercise_8_1_2_hint (s : Set ℕ) (n : ℕ) (hn : n ∈ s) :
    ∃ k, IsLeast s k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : ∃ m ∈ s, m < n
    · obtain ⟨m,hm,lt⟩ := h
      exact ih m lt hm
    · exact ⟨n,hn,fun m hm => le_of_not_gt fun lt => h ⟨m,hm,lt⟩⟩
abbrev MinimumByStrongInduction := exercise_8_1_2_hint

-- 200:4-8 A nonempty set of naturals has exactly one least member.
theorem proposition_8_1_4 {s : Set ℕ} (h : s.Nonempty) : ∃! n, IsLeast s n := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨k,hk⟩ := exercise_8_1_2_hint s n hn
  exact ⟨k,hk,fun _ hm => hm.unique hk⟩
abbrev NaturalWellOrdering := @proposition_8_1_4

-- 200:9-12 A minimum realizes the infimum, also after embedding into the reals.
theorem p200_l09 {s : Set ℕ} {k : ℕ} (h : IsLeast s k) :
    IsGLB s k ∧ IsGLB ((fun n : ℕ => (n : ℝ)) '' s) (k:ℝ) := by
  refine ⟨h.isGLB, IsLeast.isGLB ⟨⟨k,h.1,rfl⟩,?_⟩⟩
  rintro _ ⟨m,hm,rfl⟩
  change (k : ℝ) ≤ (m : ℝ)
  exact_mod_cast h.2 hm
abbrev NaturalMinimumAsInfimum := @p200_l09

-- 200:11-12 The positive evens start at two.
theorem p200_l11 : IsLeast (range (fun n : ℕ => 2*(n+1))) 2 := by
  refine ⟨⟨0,rfl⟩,?_⟩
  rintro _ ⟨n,rfl⟩; change 2 ≤ 2*(n+1); omega
abbrev LeastPositiveEven := p200_l11

-- 204:30-33 Natural well-ordering, with uniqueness.
theorem exercise_8_1_2 {s : Set ℕ} (h : s.Nonempty) : ∃! k, IsLeast s k :=
  proposition_8_1_4 h
abbrev LeastNaturalExercise := @exercise_8_1_2

-- 204:33-34 The integers themselves have no least member.
theorem exercise_8_1_2_integers : (univ : Set ℤ).Nonempty ∧
    ¬ ∃ k, IsLeast (univ : Set ℤ) k := by
  refine ⟨univ_nonempty,?_⟩
  rintro ⟨k,h⟩
  have := h.2 (mem_univ (k-1)); omega
abbrev IntegersNotWellOrdered := exercise_8_1_2_integers

-- 204:35 Halving refutes well-ordering of the positive rationals.
theorem exercise_8_1_2_rationals : (Ioi (0:ℚ)).Nonempty ∧
    ¬ ∃ k, IsLeast (Ioi (0:ℚ)) k := by
  refine ⟨⟨1,show (0:ℚ) < 1 by norm_num⟩,?_⟩
  rintro ⟨k,h⟩
  exact (half_lt_self (show 0 < k from h.1)).not_ge (h.2 (show k/2 ∈ Ioi 0 from half_pos (show 0 < k from h.1)))
abbrev PositiveRationalsNotWellOrdered := exercise_8_1_2_rationals

def unused (s : Set ℕ) (a : ℕ → ℕ) (n : ℕ) := {x ∈ s | ∀ m < n, x ≠ a m}

-- 200:25-29 Deleting any finite list still leaves infinitely many candidates.
theorem p200_l26 {s : Set ℕ} (hs : s.Infinite) (a : ℕ → ℕ) (n : ℕ) :
    (unused s a n).Infinite := by
  apply (hs.sdiff ((finite_Iio n).image a)).mono
  exact fun x hx => ⟨hx.1,fun m hm he => hx.2 ⟨m,hm,he.symm⟩⟩
abbrev InfiniteUnusedTail := @p200_l26

-- 200:19-29 Each increasing listing obeys the stated minimum recursion, including at zero.
theorem p200_l19 {s : Set ℕ} (e : ℕ ≃o s) (n : ℕ) :
    IsLeast (unused s (fun i => (e i).val) n) (e n).val := by
  refine ⟨⟨(e n).property, fun m hm => (show (e m).val < (e n).val from
    e.strictMono hm).ne'⟩,?_⟩
  intro x hx
  obtain ⟨m,hm⟩ := e.surjective ⟨x,hx.1⟩
  have le : n ≤ m := le_of_not_gt fun lt => hx.2 m lt (congrArg Subtype.val hm).symm
  exact (show (e n).val ≤ (e m).val from e.monotone le).trans (congrArg Subtype.val hm).le
abbrev LeastUnusedRecursion := @p200_l19

-- 200:30-33 The recursion forces membership, strict increase and distinct terms.
theorem p200_l30 {s : Set ℕ} {a : ℕ → ℕ} (h : ∀ n, IsLeast (unused s a n) (a n)) :
    (∀ n, a n ∈ s) ∧ StrictMono a ∧ Injective a := by
  have m : StrictMono a := by
    intro i j hij
    have k := (h j).1
    exact lt_of_le_of_ne ((h i).2 ⟨k.1,fun l hl => k.2 l (hl.trans hij)⟩) (k.2 i hij).symm
  exact ⟨fun n => (h n).1.1,m,m.injective⟩
abbrev RecursiveListingProperties := @p200_l30

-- 201:4-12 A missed member would bound every term, even the term at its successor.
theorem p201_l04 {s : Set ℕ} {a : ℕ → ℕ} (h : ∀ n, IsLeast (unused s a n) (a n)) :
    (∀ n, n ≤ a n) ∧ range a = s := by
  have k := p200_l30 h
  refine ⟨k.2.1.id_le,Set.Subset.antisymm (range_subset_iff.mpr k.1) ?_⟩
  intro x hx
  by_contra miss
  have le := (h (x+1)).2 ⟨hx,fun m _ eq => miss ⟨m,eq.symm⟩⟩
  exact Nat.not_succ_le_self x ((k.2.1.id_le _).trans le)
abbrev ListingCannotMiss := @p201_l04

-- 201:15-22 Agreement before m forces the two least unused values at m to coincide.
theorem p201_l19 {s : Set ℕ} (e d : ℕ ≃o s) (m : ℕ) (h : ∀ n < m, e n = d n) :
    e m = d m := by
  have u : unused s (fun i => (e i).val) m = unused s (fun i => (d i).val) m := by
    ext x
    simp only [unused,mem_setOf_eq]
    exact and_congr_right fun _ => forall_congr' fun n =>
      forall_congr' fun hn => by rw [h n hn]
  have t := p200_l19 e m
  rw [u] at t
  exact Subtype.ext (t.unique (p200_l19 d m))
abbrev NoFirstDifferentTerm := @p201_l19

-- 200:13-16 Infinite natural subsets have exactly one increasing bijection.
theorem proposition_8_1_5 {s : Set ℕ} (hs : s.Infinite) :
    ∃! f : ℕ → s, Bijective f ∧ ∀ n, f n < f (n+1) := by
  letI := hs.to_subtype
  let e := Nat.Subtype.orderIsoOfNat s
  refine ⟨e,⟨e.bijective,fun n => e.strictMono (Nat.lt_succ_self n)⟩,?_⟩
  rintro g ⟨hg,mg⟩
  let d : ℕ ≃o s := StrictMono.orderIsoOfSurjective g (strictMono_nat_of_lt_succ mg) hg.2
  funext n
  change d n = e n
  induction n using Nat.strong_induction_on with
  | h n ih => exact p201_l19 d e n ih
abbrev UniqueIncreasingBijection := @proposition_8_1_5

-- 204:36 The minimum recursion works at every step and lists precisely the given set.
theorem exercise_8_1_3 {s : Set ℕ} (hs : s.Infinite) :
    ∃ a : ℕ → ℕ, (∀ n, (unused s a n).Infinite ∧ IsLeast (unused s a n) (a n)) ∧
    StrictMono a ∧ Injective a ∧ (∀ n, a n ∈ s) ∧ (∀ n, n ≤ a n) ∧ range a = s ∧
    (∀ d e : ℕ ≃o s, ∀ m, (∀ n < m, d n = e n) → d m = e m) := by
  letI := hs.to_subtype
  have h := p200_l19 (Nat.Subtype.orderIsoOfNat s)
  obtain ⟨hm,hi,hj⟩ := p200_l30 h
  exact ⟨_,fun n => ⟨p200_l26 hs _ n,h n⟩,hi,hj,hm,(p201_l04 h).1,(p201_l04 h).2,p201_l19⟩
abbrev IncreasingEnumerationDetails := @exercise_8_1_3

-- 201:23-25 Finite and infinite natural subsets are both at most countable.
theorem corollary_8_1_6 (s : Set ℕ) : s.Countable := by
  apply (definition_8_1_1_cases s).mpr
  rcases s.finite_or_infinite with h | h
  · exact .inr h
  · obtain ⟨f,⟨b,_⟩,_⟩ := proposition_8_1_5 h
    exact .inl ⟨Equiv.ofBijective f b⟩
abbrev CountNaturalSubsets := corollary_8_1_6

-- 201:29-33 Restriction to a subset is bijective onto its image.
theorem p201_l31 (e : X ≃ ℕ) (s : Set X) : BijOn e s (e '' s) :=
  e.injective.injOn.bijOn_image
abbrev RestrictNumbering := @p201_l31

-- 201:26-34 Countability descends to subsets.
theorem corollary_8_1_7 {s t : Set X} (hs : s.Countable) (h : t ⊆ s) : t.Countable :=
  hs.mono h
abbrev CountableSubsets := @corollary_8_1_7

-- 204:37-205:6 Restrict to first occurrences to remove all collisions.
theorem exercise_8_1_4_hint (f : ℕ → Y) :
    BijOn f {n | ∀ m < n, f m ≠ f n} (range f) := by
  refine ⟨fun n _ => ⟨n,rfl⟩,?_,?_⟩
  · intro i hi j hj eq
    exact le_antisymm (le_of_not_gt fun h => hi j h eq.symm)
      (le_of_not_gt fun h => hj i h eq)
  · intro y hy
    obtain ⟨n,hn,_⟩ := proposition_8_1_4 (s := {m | f m = y}) hy
    exact ⟨n,fun m hm eq => hm.not_ge (hn.2 (eq.trans hn.1)),hn.1⟩
abbrev FirstOccurrenceBijection := @exercise_8_1_4_hint

-- 204:37-205:6 A sequence has at most countable range.
theorem exercise_8_1_4 (f : ℕ → Y) : (range f).Countable := by
  letI : Countable ↥{n | ∀ m < n, f m ≠ f n} := corollary_8_1_6 _
  exact Countable.of_equiv _ (Set.BijOn.equiv f (exercise_8_1_4_hint f))
abbrev CountFirstOccurrences := @exercise_8_1_4

-- 201:35-37 The image of the naturals is at most countable.
theorem proposition_8_1_8 (f : ℕ → Y) : (range f).Countable := exercise_8_1_4 f
abbrev CountSequenceRange := @proposition_8_1_8

-- 205:7 Precompose by a listing to reduce to a sequence.
theorem exercise_8_1_5 (h : Enumerable X) (f : X → Y) : (range f).Countable := by
  obtain ⟨e⟩ := h
  apply (proposition_8_1_8 (f ∘ e)).mono
  rintro _ ⟨x,rfl⟩
  exact ⟨e.symm x, by simp⟩
abbrev EnumerateBeforeMapping := @exercise_8_1_5

-- 202:4-6 Images of denumerable domains are at most countable.
theorem corollary_8_1_9 (h : Enumerable X) (f : X → Y) : (range f).Countable :=
  exercise_8_1_5 h f
abbrev CountImage := @corollary_8_1_9

-- 205:8-9 Inclusive countability is precisely injectability into the naturals.
theorem exercise_8_1_6 (X : Type*) : Countable X ↔ ∃ f : X → ℕ, Injective f :=
  ⟨fun ⟨h⟩ => h, fun h => ⟨h⟩⟩
abbrev NumberingCriterion := exercise_8_1_6

-- 204:27-29 Shift a chosen infinite sequence, fixing its complement; finite injections are onto.
theorem exercise_8_1_1 (X : Type*) :
    Infinite X ↔ ∃ s : Set X, s ⊂ univ ∧ Chapter03.Equinumerous X s := by
  classical
  constructor
  · intro h
    let e := Infinite.natEmbedding X
    let f : X → X := fun x => if u : x ∈ range e then e (u.choose + 1) else x
    have step (n : ℕ) : f (e n) = e (n+1) := by
      have hn : e n ∈ range e := ⟨n,rfl⟩
      simp only [f,dif_pos hn,e.injective hn.choose_spec]
    have inj : Injective f := by
      intro a b eq
      by_cases ha : a ∈ range e
      · obtain ⟨i,rfl⟩ := ha
        rw [step] at eq
        by_cases hb : b ∈ range e
        · obtain ⟨j,rfl⟩ := hb
          rw [step] at eq
          exact congrArg e (Nat.succ.inj (e.injective eq))
        · rw [show f b = b by simp only [f,dif_neg hb]] at eq
          exact (hb ⟨_,eq⟩).elim
      · rw [show f a = a by simp only [f,dif_neg ha]] at eq
        by_cases hb : b ∈ range e
        · obtain ⟨j,rfl⟩ := hb
          rw [step] at eq
          exact (ha ⟨_,eq.symm⟩).elim
        · simpa only [f,dif_neg hb] using eq
    refine ⟨range f,⟨subset_univ _,?_⟩,
      (Chapter03.EquinumerosityViaEquivalences _ _).mpr ⟨Equiv.ofInjective f inj⟩⟩
    intro hu
    obtain ⟨x,hx⟩ := hu (mem_univ (e 0))
    by_cases h : x ∈ range e
    · obtain ⟨n,rfl⟩ := h
      rw [step] at hx
      exact Nat.succ_ne_zero n (e.injective hx)
    · exact h ⟨0,by simpa only [f,dif_neg h] using hx.symm⟩
  · rintro ⟨s,hs,f,hf⟩
    rw [← not_finite_iff_infinite]
    intro fin
    have onto := Finite.surjective_of_injective (f := Subtype.val ∘ f)
      (Subtype.val_injective.comp hf.1)
    exact hs.2 fun x _ => by obtain ⟨y,rfl⟩ := onto x; exact (f y).property
abbrev InfiniteIffProperCopy := exercise_8_1_1

end Tao.Analysis1.Chapter08
