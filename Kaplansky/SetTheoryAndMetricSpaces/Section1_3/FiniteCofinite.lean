import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.BooleanAtoms

/-! Infinite Boolean algebras need not be full powersets, PDF 27 lines 14-15.
The counterexample is the algebra of finite or cofinite subsets of Nat.
-/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u v
variable {α : Type u}

def finitePredicate (S : SetOf α) : Prop := ∃ xs : List α, ∀ x, S x → x ∈ xs

theorem finitePredicateSubset {S T : SetOf α} (hT : finitePredicate T)
    (hST : ∀ x, S x → T x) : finitePredicate S := by
  obtain ⟨xs, hxs⟩ := hT
  exact ⟨xs, fun x hx => hxs x (hST x hx)⟩

theorem finitePredicateUnion {S T : SetOf α} (hS : finitePredicate S)
    (hT : finitePredicate T) : finitePredicate (fun x => S x ∨ T x) := by
  obtain ⟨xs, hxs⟩ := hS
  obtain ⟨ys, hys⟩ := hT
  refine ⟨xs ++ ys, ?_⟩
  intro x hx
  exact List.mem_append.mpr (hx.elim (fun h => Or.inl (hxs x h)) (fun h => Or.inr (hys x h)))

def finiteOrCofinite (S : SetOf α) : Prop :=
  finitePredicate S ∨ finitePredicate (fun x => ¬ S x)

theorem finiteOrCofiniteUnion {S T : SetOf α} (hS : finiteOrCofinite S)
    (hT : finiteOrCofinite T) : finiteOrCofinite (fun x => S x ∨ T x) := by
  rcases hS with hS | hS
  · rcases hT with hT | hT
    · exact Or.inl (finitePredicateUnion hS hT)
    · exact Or.inr (finitePredicateSubset hT (fun _ h ht => h (Or.inr ht)))
  · exact Or.inr (finitePredicateSubset hS (fun _ h hs => h (Or.inl hs)))

theorem finiteOrCofiniteComplement {S : SetOf α} (hS : finiteOrCofinite S) :
    finiteOrCofinite (fun x => ¬ S x) := by
  classical
  rcases hS with hS | hS
  · exact Or.inr (finitePredicateSubset hS (fun _ h => Classical.not_not.mp h))
  · exact Or.inl hS

theorem finiteOrCofiniteIntersection {S T : SetOf α} (hS : finiteOrCofinite S)
    (hT : finiteOrCofinite T) : finiteOrCofinite (fun x => S x ∧ T x) := by
  classical
  rcases hS with hS | hS
  · exact Or.inl (finitePredicateSubset hS (fun _ h => h.1))
  · rcases hT with hT | hT
    · exact Or.inl (finitePredicateSubset hT (fun _ h => h.2))
    · apply Or.inr
      apply finitePredicateSubset (finitePredicateUnion hS hT)
      intro x h
      by_cases hs : S x
      · exact Or.inr (fun ht => h ⟨hs, ht⟩)
      · exact Or.inl hs

abbrev FiniteCofiniteSets := {S : SetOf Nat // finiteOrCofinite S}

def finiteCofiniteOrder : PartialOrderData FiniteCofiniteSets where
  le := fun A B => ∀ x, A.val x → B.val x
  refl := fun _ _ h => h
  antisymm := fun h h' => Subtype.ext (funext (fun x => propext ⟨h x, h' x⟩))
  trans := fun h h' x hx => h' x (h x hx)

def finiteCofiniteOperations : LatticeOperations finiteCofiniteOrder where
  join := fun A B => ⟨fun x => A.val x ∨ B.val x, finiteOrCofiniteUnion A.property B.property⟩
  meet := fun A B => ⟨fun x => A.val x ∧ B.val x, finiteOrCofiniteIntersection A.property B.property⟩
  le_join_left := fun _ _ _ h => Or.inl h
  le_join_right := fun _ _ _ h => Or.inr h
  join_le := fun _ _ _ h h' x hx => hx.elim (h x) (h' x)
  meet_le_left := fun _ _ _ h => h.1
  meet_le_right := fun _ _ _ h => h.2
  le_meet := fun _ _ _ h h' x hx => ⟨h x hx, h' x hx⟩

def finiteCofiniteZero : FiniteCofiniteSets := ⟨fun _ => False, Or.inl ⟨[], fun _ h => False.elim h⟩⟩
def finiteCofiniteOne : FiniteCofiniteSets := ⟨fun _ => True, Or.inr ⟨[], fun _ h => False.elim (h trivial)⟩⟩

def finiteCofiniteComplement (A : FiniteCofiniteSets) : FiniteCofiniteSets :=
  ⟨fun x => ¬ A.val x, finiteOrCofiniteComplement A.property⟩

theorem finiteCofiniteBooleanAlgebra : booleanAlgebra finiteCofiniteOperations := by
  classical
  constructor
  · refine ⟨finiteCofiniteZero, finiteCofiniteOne, ?_, ?_, ?_⟩
    · intro A x hx
      exact False.elim hx
    · intro A x hx
      trivial
    · intro A
      refine ⟨finiteCofiniteComplement A, ?_, ?_⟩
      · apply Subtype.ext
        funext x
        exact propext (by change (A.val x ∧ ¬ A.val x) ↔ False; simp)
      · apply Subtype.ext
        funext x
        exact propext (iff_true_intro (Classical.em (A.val x)))
  · constructor
    · intro A B C
      apply Subtype.ext
      funext x
      exact propext (and_or_left)
    · intro A B C
      apply Subtype.ext
      funext x
      exact propext (or_and_left)

def finiteCofiniteSingleton (n : Nat) : FiniteCofiniteSets :=
  ⟨fun x => x = n, Or.inl ⟨[n], fun x hx => by simp [hx]⟩⟩

theorem finiteCofiniteInfinite : infiniteSubset (fun _ : FiniteCofiniteSets => True) := by
  have hi : ∀ i j, finiteCofiniteSingleton i = finiteCofiniteSingleton j → i = j := by
    intro i j he
    have hp : (finiteCofiniteSingleton i).val i := rfl
    rw [he] at hp
    exact hp
  intro hfinite
  apply injectiveSequenceRangeInfinite finiteCofiniteSingleton hi
  obtain ⟨xs, hxs⟩ := hfinite
  exact ⟨xs, fun x _ => hxs x trivial⟩

def evenSingletonFamily : SetOf FiniteCofiniteSets :=
  fun A => ∃ k : Nat, A = finiteCofiniteSingleton (2 * k)

theorem finiteCofiniteEvenSingletonsNoSupremum :
    ¬ ∃ U, leastUpperBound finiteCofiniteOrder evenSingletonFamily U := by
  classical
  rintro ⟨U, hu⟩
  have heven : ∀ k, U.val (2 * k) := by
    intro k
    exact hu.1 (finiteCofiniteSingleton (2 * k)) ⟨k, rfl⟩ (2 * k) rfl
  have hcofinite : finitePredicate (fun x => ¬ U.val x) := by
    rcases U.property with hf | hc
    · have hinfinite := injectiveSequenceRangeInfinite (fun k : Nat => 2 * k)
        (by intro i j he; omega)
      apply False.elim
      apply hinfinite
      obtain ⟨xs, hxs⟩ := hf
      refine ⟨xs, ?_⟩
      rintro x ⟨k, rfl⟩
      exact hxs (2 * k) (heven k)
    · exact hc
  obtain ⟨xs, hxs⟩ := hcofinite
  have hoddInfinite := injectiveSequenceRangeInfinite (fun k : Nat => 2 * k + 1)
    (by intro i j he; omega)
  obtain ⟨o, ⟨k, hko⟩, ho⟩ := infiniteSubsetWitness _ hoddInfinite xs
  have hou : U.val o := Classical.byContradiction (fun h => ho (hxs o h))
  let V := finiteCofiniteOperations.meet U (finiteCofiniteComplement (finiteCofiniteSingleton o))
  have hv : upperBound finiteCofiniteOrder evenSingletonFamily V := by
    rintro A ⟨j, rfl⟩ x hx
    change x = 2 * j at hx
    subst x
    refine ⟨heven j, ?_⟩
    change 2 * j ≠ o
    omega
  have hbad := hu.2 V hv o hou
  exact hbad.2 rfl

theorem finiteCofiniteNotComplete : ¬ completeLattice finiteCofiniteOrder := by
  intro h
  exact finiteCofiniteEvenSingletonsNoSupremum (h.2 evenSingletonFamily).1

theorem orderIsomorphismReflectsCompleteness {β : Type v}
    {P : PartialOrderData α} {Q : PartialOrderData β} (f : OrderIsomorphism P Q)
    (hQ : completeLattice Q) : completeLattice P := by
  have hsup : ∀ S : SetOf α, ∃ u, leastUpperBound P S u := by
    intro S
    obtain ⟨u, hu⟩ := (hQ.2 (fun b => ∃ a, S a ∧ f.toFun a = b)).1
    obtain ⟨a, rfl⟩ := f.surjective u
    refine ⟨a, ?_, ?_⟩
    · intro x hx
      exact (f.map_le_iff x a).mp (hu.1 (f.toFun x) ⟨x, hx, rfl⟩)
    · intro v hv
      apply (f.map_le_iff a v).mp
      apply hu.2 (f.toFun v)
      rintro b ⟨x, hx, rfl⟩
      exact (f.map_le_iff x v).mpr (hv x hx)
  apply exercise_10 P hsup
  obtain ⟨b, hb⟩ := hsup (fun _ => False)
  exact ⟨b, fun v => hb.2 v (fun _ h => False.elim h)⟩

theorem infiniteBooleanAlgebraNeedNotBePowerSet :
    booleanAlgebra finiteCofiniteOperations ∧
    infiniteSubset (fun _ : FiniteCofiniteSets => True) ∧
    ∀ (β : Type v) (A : SetOf β),
      ¬ Nonempty (OrderIsomorphism finiteCofiniteOrder (powerSetPartialOrder A)) := by
  refine ⟨finiteCofiniteBooleanAlgebra, finiteCofiniteInfinite, ?_⟩
  intro β A h
  obtain ⟨f⟩ := h
  exact finiteCofiniteNotComplete
    (orderIsomorphismReflectsCompleteness f (powerSetCompleteComplementedDistributive A).1)
abbrev InfiniteBooleanAlgebraNeedNotBePowerSet := @infiniteBooleanAlgebraNeedNotBePowerSet

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
