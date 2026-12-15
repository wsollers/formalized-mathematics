import Tao.Analysis1.Chapter08.WellOrders

/-! §8.5. Well-ordered initial pieces constructed by the same strict-bound selector. -/
namespace Tao.Analysis1.Chapter08
open Set
universe u
variable {X : Type u} [PartialOrder X] {A B : Set X} {o : X} {s : Set X → X}

def past (A : Set X) (x : X) := {y ∈ A | y < x}
def rooted (o : X) (A : Set X) := WellChain A ∧ IsLeast A o

-- 222:24-29 Under the contrary hypothesis choose one strict bound for each rooted well-chain.
theorem p222_l27 (ac : Selection.{u}) (o : X)
    (h : ∀ A, rooted o A → ∃ x, StrictUpper A x) :
    ∃ s : Set X → X, ∀ A, rooted o A → StrictUpper A (s A) := by
  apply exercise_8_4_1_forward ac (Set X) X (fun A x => rooted o A → StrictUpper A x)
  intro A
  by_cases k : rooted o A
  · obtain ⟨x,hx⟩ := h A k
    exact ⟨x,fun _ => hx⟩
  · exact ⟨o,fun a => (k a).elim⟩
abbrev SelectStrictBounds := @p222_l27

-- 222:30-33 Every noninitial member of a good set is determined by its predecessors.
def p222_l30 (o : X) (s : Set X → X) (A : Set X) :=
  rooted o A ∧ ∀ x ∈ A, x ≠ o → x = s (past A x)
abbrev Good := @p222_l30

-- 222:34-35 A noninitial point has a well-ordered past with the same first element.
theorem p222_l34 (h : Good o s A) {x} (hx : x ∈ A) (ne : x ≠ o) :
    rooted o (past A x) :=
  ⟨WellSubchain h.1.1 (fun _ k => k.1),
    ⟨h.1.2.1,lt_of_le_of_ne (h.1.2.2 hx) ne.symm⟩,fun _ k => h.1.2.2 k.1⟩
abbrev RootedPredecessors := @p222_l34

-- 222:36-38 The singleton starts the family of good sets.
theorem p222_l37 (o : X) (s : Set X → X) : Good o s {o} :=
  ⟨⟨FiniteChainWellOrdered (finite_singleton _) IsChain.singleton,isLeast_singleton⟩,
    fun _ hx ne => (ne hx).elim⟩
abbrev GoodSingleton := @p222_l37

-- Compare a point below a shared endpoint with the first point left in the other chain.
theorem sharedBelow (a : Good o s A) (b : Good o s B) {x : X} (hx : x ∈ A ∩ B) :
    ∀ y ∈ A, y ≤ x → y ∈ B ∧ past A y = past B y := by
  apply WellChainInduction a.1.1 (fun y => y ≤ x → y ∈ B ∧ past A y = past B y)
  intro y hy ih yx
  by_cases yo : y = o
  · subst y
    refine ⟨b.1.2.1,Set.ext fun z => ⟨fun k => ?_,fun k => ?_⟩⟩
    · exact (k.2.not_ge (a.1.2.2 k.1)).elim
    · exact (k.2.not_ge (b.1.2.2 k.1)).elim
  have sub : past A y ⊆ B := fun z hz => (ih z hz.1 hz.2 (hz.2.le.trans yx)).1
  have nx : x ∈ B \ past A y := ⟨hx.2,fun k => k.2.not_ge yx⟩
  obtain ⟨z,hz⟩ := b.1.1.2 (B \ past A y) sdiff_subset ⟨x,nx⟩
  have eq : past A y = past B z := by
    ext w
    constructor
    · intro hw
      have wb := sub hw
      refine ⟨wb,?_⟩
      rcases b.1.1.1.total wb hz.1.1 with le | le
      · exact lt_of_le_of_ne le fun e => hz.1.2 (e ▸ hw)
      · have lt := lt_of_le_of_ne le (fun e => hz.1.2 (e.symm ▸ hw))
        have k : z ∈ past B w := ⟨hz.1.1,lt⟩
        rw [← (ih w hw.1 hw.2 (hw.2.le.trans yx)).2] at k
        exact (hz.1.2 ⟨k.1,k.2.trans hw.2⟩).elim
    · intro hw
      by_contra bad
      exact hw.2.not_ge (hz.2 ⟨hw.1,bad⟩)
  have zo : z ≠ o := fun e => hz.1.2 (e.symm ▸
    (show o ∈ past A y from ⟨a.1.2.1,lt_of_le_of_ne (a.1.2.2 hy) (Ne.symm yo)⟩))
  have yz := (a.2 y hy yo).trans ((congrArg s eq).trans (b.2 z hz.1.1 zo).symm)
  subst z
  exact ⟨hz.1.1,eq⟩

-- 225:27-30 The two closed prefixes at a common point agree with the intersection prefix.
theorem exercise_8_5_13_hint_prefix (a : Good o s A) (b : Good o s B) {x} (hx : x ∈ A ∩ B) :
    A ∩ Iic x = (A ∩ B) ∩ Iic x ∧ B ∩ Iic x = (A ∩ B) ∩ Iic x :=
  ⟨Set.ext fun y => ⟨fun k => ⟨⟨k.1,(sharedBelow a b hx y k.1 k.2).1⟩,k.2⟩,
    fun k => ⟨k.1.1,k.2⟩⟩,Set.ext fun y =>
    ⟨fun k => ⟨⟨(sharedBelow b a ⟨hx.2,hx.1⟩ y k.1 k.2).1,k.1⟩,k.2⟩,fun k => ⟨k.1.2,k.2⟩⟩⟩
abbrev SharedClosedPrefixes := @exercise_8_5_13_hint_prefix

-- 225:30 The intersection is good, hence a legitimate input to the selector.
theorem exercise_8_5_13_hint_inter (a : Good o s A) (b : Good o s B) : Good o s (A ∩ B) := by
  refine ⟨⟨WellSubchain a.1.1 inter_subset_left,
    ⟨a.1.2.1,b.1.2.1⟩,fun _ k => a.1.2.2 k.1⟩,fun x hx ne => ?_⟩
  have e : past (A ∩ B) x = past A x := Set.ext fun y =>
    ⟨fun k => ⟨k.1.1,k.2⟩,fun k => ⟨⟨k.1,(sharedBelow a b hx y k.1 k.2.le).1⟩,k.2⟩⟩
  rw [e]
  exact a.2 x hx.1 ne
abbrev GoodIntersection := @exercise_8_5_13_hint_inter

-- 225:30-32 The first new point in either chain must be the selector at the intersection.
theorem exercise_8_5_13_hint_next (a : Good o s A) (b : Good o s B) (n : (B \ A).Nonempty) :
    IsLeast (B \ A) (s (A ∩ B)) := by
  obtain ⟨x,hx⟩ := b.1.1.2 _ sdiff_subset n
  have e : past B x = A ∩ B := by
    ext y
    constructor
    · exact fun k => ⟨Classical.byContradiction fun ny => k.2.not_ge (hx.2 ⟨k.1,ny⟩),k.1⟩
    · intro k
      refine ⟨k.2,?_⟩
      rcases b.1.1.1.total k.2 hx.1.1 with l | l
      · exact lt_of_le_of_ne l fun eq => hx.1.2 (eq ▸ k.1)
      · exact (hx.1.2 (sharedBelow b a ⟨k.2,k.1⟩ x hx.1.1 l).1).elim
  have v := b.2 x hx.1.1 (fun eq => hx.1.2 (eq.symm ▸ a.1.2.1))
  rw [e] at v
  exact v ▸ hx
abbrev FirstNewPoint := @exercise_8_5_13_hint_next

-- 225:33-35 The two differences cannot both contain that point.
theorem exercise_8_5_13_hint_nested (a : Good o s A) (b : Good o s B) : A ⊆ B ∨ B ⊆ A := by
  by_cases h : A ⊆ B
  · exact .inl h
  right
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp h
  have k := (exercise_8_5_13_hint_next b a ⟨x,hx,nx⟩).1
  rw [inter_comm B A] at k
  intro y hy
  by_contra ny
  exact k.2 (exercise_8_5_13_hint_next a b ⟨y,hy,ny⟩).1.1
abbrev NestedGoodSets := @exercise_8_5_13_hint_nested

-- 225:26-35 Every point of the larger piece outside the smaller strictly bounds the latter.
theorem exercise_8_5_13 (a : Good o s A) (b : Good o s B) {x} (hx : x ∈ B \ A) :
    StrictUpper A x := by
  have sub := (NestedGoodSets a b).resolve_right fun k => hx.2 (k hx.1)
  refine ⟨fun y hy => ?_,hx.2⟩
  exact (b.1.1.1.total (sub hy) hx.1).resolve_right fun l =>
    hx.2 (sharedBelow b a ⟨sub hy,hy⟩ x hx.1 l).1
abbrev GoodDifferenceBounds := @exercise_8_5_13

-- 222:39-223:8 Comparability by inclusion and both strict bound assertions.
theorem p222_l39 (a : Good o s A) (b : Good o s B) :
    (A ⊆ B ∨ B ⊆ A) ∧ (∀ x ∈ B \ A, StrictUpper A x) ∧ ∀ x ∈ A \ B, StrictUpper B x :=
  ⟨NestedGoodSets a b,fun _ => GoodDifferenceBounds a b,fun _ => GoodDifferenceBounds b a⟩
abbrev GoodPiecesComparable := @p222_l39

def completed (o : X) (s : Set X → X) := ⋃₀ {A | Good o s A}

-- 223:9-12 The union starts at the same point.
theorem p223_l09 (o : X) (s : Set X → X) : IsLeast (completed o s) o := by
  refine ⟨⟨{o},GoodSingleton o s,rfl⟩,?_⟩
  rintro y ⟨A,a,hy⟩
  exact a.1.2.2 hy
abbrev UnionFirstPoint := @p223_l09

-- 223:13-18 Every pair in the union lies in one common piece.
theorem p223_l13 (o : X) (s : Set X → X) : TotalSubset (completed o s) := by
  rintro x ⟨A,a,hx⟩ y ⟨B,b,hy⟩ _
  exact (NestedGoodSets a b).elim (fun k => b.1.1.1.total (k hx) hy)
    fun k => a.1.1.1.total hx (k hy)
abbrev UnionChain := @p223_l13

-- 223:19-29 A local minimum in one piece is least globally and in every piece meeting the subset.
theorem p223_l23 (a : Good o s A) {T : Set X} (sub : T ⊆ completed o s)
    {x} (m : IsLeast (T ∩ A) x) :
    IsLeast T x ∧ ∀ B, Good o s B → (T ∩ B).Nonempty → IsLeast (T ∩ B) x := by
  have l : IsLeast T x := by
    refine ⟨m.1.1,fun y hy => ?_⟩
    obtain ⟨B,b,hb⟩ := sub hy
    by_cases k : y ∈ A
    · exact m.2 ⟨hy,k⟩
    · exact (GoodDifferenceBounds a b ⟨hb,k⟩).1 m.1.2
  refine ⟨l,?_⟩
  rintro B b ⟨y,hy,hb⟩
  refine ⟨⟨l.1,?_⟩,fun _ k => l.2 k.1⟩
  by_contra nx
  exact (StrictUpperTest.mp (GoodDifferenceBounds b a ⟨m.1.2,nx⟩) y hb).not_ge (l.2 hy)
abbrev LocalMinimumIsGlobal := @p223_l23

-- 223:19-30 The union is itself good: no later piece adds an earlier predecessor.
theorem p223_l29 (o : X) (s : Set X → X) : Good o s (completed o s) := by
  refine ⟨⟨⟨UnionChain o s,?_⟩,UnionFirstPoint o s⟩,?_⟩
  · rintro T sub ⟨x,hx⟩
    obtain ⟨A,a,ha⟩ := sub hx
    obtain ⟨y,m⟩ := a.1.1.2 (T ∩ A) inter_subset_right ⟨x,hx,ha⟩
    exact ⟨y,(LocalMinimumIsGlobal a sub m).1⟩
  · rintro x ⟨A,a,hx⟩ ne
    have eq : past (completed o s) x = past A x := by
      ext y
      refine ⟨?_,fun k => ⟨⟨A,a,k.1⟩,k.2⟩⟩
      rintro ⟨⟨B,b,hy⟩,lt⟩
      refine ⟨?_,lt⟩
      by_contra ny
      exact lt.not_ge ((GoodDifferenceBounds a b ⟨hy,ny⟩).1 hx)
    rw [eq]
    exact a.2 x hx ne
abbrev UnionGood := @p223_l29

-- 223:30-34 Appending the selected strict upper bound preserves the well-order, root and rule.
theorem p223_l31 (a : Good o s A) (k : StrictUpper A (s A)) : Good o s (insert (s A) A) := by
  have c := a.1.1.1.insert (a := s A) fun _ h _ => Or.inr (k.1 h)
  have w : WellChain (insert (s A) A) := by
    rw [← singleton_union] at c ⊢
    exact (exercise_8_5_11 (FiniteChainWellOrdered (finite_singleton _) IsChain.singleton)
      a.1.1).mpr c
  refine ⟨⟨w,mem_insert_of_mem _ a.1.2.1,?_⟩,?_⟩
  · rintro y (rfl|hy)
    · exact k.1 a.1.2.1
    · exact a.1.2.2 hy
  · intro x hx ne
    rcases mem_insert_iff.mp hx with rfl | hx
    · have eq : past (insert (s A) A) (s A) = A :=
        Set.ext fun y => ⟨fun h => (mem_insert_iff.mp h.1).resolve_left h.2.ne,
          fun h => ⟨mem_insert_of_mem _ h,StrictUpperTest.mp k _ h⟩⟩
      rw [eq]
    · have eq : past (insert (s A) A) x = past A x := Set.ext fun y =>
        ⟨fun h => ⟨(mem_insert_iff.mp h.1).resolve_left (fun e => h.2.not_ge ((k.1 hx).trans e.ge)),h.2⟩,
          fun h => ⟨mem_insert_of_mem _ h.1,h.2⟩⟩
      rw [eq]; exact a.2 x hx ne
abbrev ExtendGoodSet := @p223_l31

-- 222:6-223:35 Choice and the union argument give a well-chain with no strict upper bound.
theorem lemma_8_5_14_using (ac : Selection.{u}) (o : X) :
    ∃ A, rooted o A ∧ ¬ ∃ x, StrictUpper A x := by
  by_contra fail
  have h : ∀ A, rooted o A → ∃ x, StrictUpper A x :=
    fun A a => Classical.byContradiction fun k => fail ⟨A,a,k⟩
  obtain ⟨s,hs⟩ := SelectStrictBounds ac o h
  have g := UnionGood o s
  have b := hs _ g.1
  exact b.2 ⟨_,ExtendGoodSet g b,mem_insert _ _⟩
abbrev ExhaustStrictBounds := @lemma_8_5_14_using

-- 222:6-9 The first element may be prescribed arbitrarily.
theorem lemma_8_5_14 (o : X) :
    ∃ A, WellChain A ∧ IsLeast A o ∧ ¬ ∃ x, StrictUpper A x := by
  obtain ⟨A,⟨w,l⟩,h⟩ := ExhaustStrictBounds ProductChoice o
  exact ⟨A,w,l,h⟩
abbrev RootedUnextendibleChain := @lemma_8_5_14

-- 225:36-38 In the absence of maximal points any upper bound can be raised strictly.
theorem exercise_8_5_14_hint (none : ¬ ∃ x : X, IsMax x) (h : BddAbove A) :
    ∃ x, StrictUpper A x := by
  obtain ⟨u,hu⟩ := h
  have k : ¬ IsMax u := fun m => none ⟨_,m⟩
  obtain ⟨v,hv⟩ := not_isMax_iff.mp k
  exact ⟨v,StrictUpperTest.mpr fun _ hy => (hu hy).trans_lt hv⟩
abbrev RaiseUpperBound := @exercise_8_5_14_hint

-- 223:37-39 Zorn's assertion quantified over all nonempty posets.
def lemma_8_5_15_property : Prop := ∀ (X : Type u) [PartialOrder X] [Nonempty X],
  (∀ A : Set X, TotalSubset A → BddAbove A) → ∃ x : X, IsMax x
abbrev ZornPrinciple := lemma_8_5_15_property.{u}

-- 225:36-38 A bound for the unextendible chain contradicts absence of maximal points.
theorem exercise_8_5_14 (ac : Selection.{u}) : ZornPrinciple.{u} := by
  intro T po ne bound
  obtain ⟨o⟩ := ne
  obtain ⟨A,h,n⟩ := ExhaustStrictBounds ac o
  by_contra no
  exact n (RaiseUpperBound no (bound A h.1.1))
abbrev SelectionGivesZorn := exercise_8_5_14.{u}

-- 223:37-40 Every nonempty poset in which all chains have upper bounds has a maximal point.
theorem lemma_8_5_15 [Nonempty X] (bound : ∀ A : Set X, TotalSubset A → BddAbove A) :
    ∃ x : X, IsMax x := SelectionGivesZorn ProductChoice X bound
abbrev BoundedChainsGiveMaximal := @lemma_8_5_15

end Tao.Analysis1.Chapter08
