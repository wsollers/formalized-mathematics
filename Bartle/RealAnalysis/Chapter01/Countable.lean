import Bartle.RealAnalysis.Chapter01.Finite
import Bartle.RealAnalysis.Chapter01.Induction
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Nat

/-! §1.3. Enumerations use position `i` for label `i+1`. -/

namespace Bartle.RealAnalysis.Chapter01

open Function Set

def definition_1_3_6_a (X : Type*) := Nonempty (ℕ ≃ X)

theorem p030_l09 (X : Type*) :
    (definition_1_3_6_a X ↔ Nonempty (Ioi (0 : ℕ) ≃ X)) ∧
    (definition_1_3_6_a X ↔ Nonempty (Denumerable X)) := by
  let shift : ℕ ≃ Ioi (0 : ℕ) :=
    { toFun := fun i => ⟨i+1,Nat.succ_pos _⟩
      invFun := fun i => i.val-1
      left_inv := fun i => Nat.add_sub_cancel i 1
      right_inv := fun i => Subtype.ext (Nat.sub_add_cancel (show 1 ≤ i.val from i.property)) }
  refine ⟨⟨fun ⟨e⟩ => ⟨shift.symm.trans e⟩,fun ⟨e⟩ => ⟨shift.trans e⟩⟩,?_⟩
  constructor
  · rintro ⟨e⟩
    exact nonempty_denumerable_iff.mpr
      ⟨e.countable_iff.mp inferInstance,e.infinite_iff.mp inferInstance⟩
  · rintro ⟨h⟩
    letI := h
    exact ⟨(Denumerable.eqv X).symm⟩

theorem definition_1_3_6_b (X : Type*) :
    Countable X ↔ Finite X ∨ definition_1_3_6_a X := by
  constructor
  · intro hc
    by_cases hf : Finite X
    · exact Or.inl hf
    · letI := hc
      letI := not_finite_iff_infinite.mp hf
      exact Or.inr (nonempty_equiv_of_countable (α := ℕ) (β := X))
  · rintro (h|⟨e⟩)
    · letI := h
      infer_instance
    · obtain ⟨equiv⟩ := e
      exact equiv.countable_iff.mp inferInstance

theorem definition_1_3_6_c (X : Type*) : Uncountable X ↔ ¬Countable X := not_countable_iff.symm

variable {α β : Type*} {A B S T : Set α}

theorem p030_l15 (X : Type*) : definition_1_3_6_a X ↔ Nonempty (X ≃ ℕ) :=
  ⟨fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ => ⟨e.symm⟩⟩

theorem p030_l16 (e : α ≃ β) : definition_1_3_6_a α ↔ definition_1_3_6_a β :=
  ⟨fun ⟨f⟩ => ⟨f.trans e⟩,fun ⟨g⟩ => ⟨g.trans e.symm⟩⟩

theorem p030_l17 (e : α ≃ β) : Countable α ↔ Countable β := e.countable_iff

universe u

theorem p030_l17_exists (X : Type u) :
    Countable X ↔ ∃ Y : Type u, Countable Y ∧ Nonempty (X ≃ Y) :=
  ⟨fun h => ⟨X,h,⟨Equiv.refl X⟩⟩,fun ⟨_,h,⟨e⟩⟩ => (p030_l17 e).mpr h⟩

theorem p030_l18 (hc : Countable α) (hi : Infinite α) : definition_1_3_6_a α :=
  ((definition_1_3_6_b α).mp hc).resolve_left (not_finite_iff_infinite.mpr hi)

theorem example_1_3_7_a :
    (∃ e : ℕ ≃ {n : ℕ | 0 < n ∧ Even n}, ∀ i, (e i).val = 2*(i+1)) ∧
    (∃ e : ℕ ≃ {n : ℕ | 0 < n ∧ Odd n}, ∀ i, (e i).val = 2*(i+1)-1) := by
  let f : ℕ → {n : ℕ | 0 < n ∧ Even n} := fun i => ⟨2*(i+1),by omega,i+1,by omega⟩
  let g : ℕ → {n : ℕ | 0 < n ∧ Odd n} := fun i => ⟨2*i+1,by omega,i,rfl⟩
  have hf : Bijective f := by
    constructor
    · intro i j h
      have : 2*(i+1) = 2*(j+1) := congrArg Subtype.val h
      omega
    · rintro ⟨n,h,k,e⟩
      exact ⟨k-1,Subtype.ext (show 2*(k-1+1) = n by omega)⟩
  have hg : Bijective g := by
    constructor
    · intro i j h
      have : 2*i+1 = 2*j+1 := congrArg Subtype.val h
      omega
    · rintro ⟨n,h,k,e⟩
      exact ⟨k,Subtype.ext e.symm⟩
  exact ⟨⟨Equiv.ofBijective f hf,fun _ => rfl⟩,
    ⟨Equiv.ofBijective g hg,fun i => show 2*i+1 = 2*(i+1)-1 by omega⟩⟩

def example_1_3_7_b (i : ℕ) : ℤ :=
  if i % 2 = 0 then -((i/2 : ℕ) : ℤ) else ((i/2 : ℕ) : ℤ)+1

theorem p030_l26 :
    example_1_3_7_b 0 = 0 ∧ ∀ k : ℕ, 1 ≤ k →
    example_1_3_7_b (2*k-1) = k ∧ example_1_3_7_b (2*k) = -(k : ℤ) := by
  refine ⟨rfl,fun k hk => ?_⟩
  simp only [example_1_3_7_b]
  split_ifs <;> omega

theorem p030_l24 : Bijective example_1_3_7_b ∧ definition_1_3_6_a ℤ := by
  have h : Bijective example_1_3_7_b := by
    constructor
    · intro x y e
      unfold example_1_3_7_b at e
      split_ifs at e <;> omega
    · intro z
      rcases lt_trichotomy z 0 with h|h|h
      · refine ⟨2*(-z).toNat, ?_⟩
        rw [(p030_l26.2 _ (by omega : 1 ≤ (-z).toNat)).2]
        omega
      · exact ⟨0,p030_l26.1.trans h.symm⟩
      · refine ⟨2*z.toNat-1, ?_⟩
        rw [(p030_l26.2 _ (by omega : 1 ≤ z.toNat)).1]
        omega
  exact ⟨h,⟨Equiv.ofBijective _ h⟩⟩

theorem p030_l27_counterexample (f : ℕ → ℤ) (h : f 1 = 0) :
    ¬∀ n, 1 ≤ n → Odd n → f n < 0 :=
  fun ht => (ht 1 le_rfl ⟨0,rfl⟩).ne h

theorem example_1_3_7_c (f : ℕ ≃ A) (g : ℕ ≃ B) (hd : Disjoint A B) :
    ∃ e : ℕ ≃ (A ∪ B : Set α), (∀ i, (e (2*i)).val = (f i).val) ∧
      (∀ j, (e (2*j+1)).val = (g j).val) := by
  classical
  let d := Equiv.natSumNatEquivNat
  let e := d.symm.trans ((Equiv.sumCongr f g).trans (Equiv.Set.union hd).symm)
  refine ⟨e,fun i => ?_,fun j => ?_⟩
  · have h : 2*i = d (Sum.inl i) := by simp [d]
    rw [h]
    simp [e]
  · have h : 2*j+1 = d (Sum.inr j) := by simp [d]
    rw [h]
    simp [e]

theorem theorem_1_3_9_a (h : T ⊆ S) (hs : S.Countable) : T.Countable := hs.mono h

theorem theorem_1_3_9_b (h : T ⊆ S) (ht : ¬T.Countable) : ¬S.Countable :=
  fun hs => ht (theorem_1_3_9_a h hs)

theorem theorem_1_3_10_counterexample :
    Countable Empty ∧ (∃ f : Empty → ℕ, Injective f) ∧ ¬∃ f : ℕ → Empty, Surjective f :=
  ⟨inferInstance,exists_injective_nat _,fun ⟨f,_⟩ => (f 0).elim⟩

theorem p031_l18 (n : ℕ) (hn : 1 ≤ n) (e : Fin n ≃ α) :
    ∃ H : ℕ → α, Surjective H ∧ (∀ i : Fin n, H i.val = e i) ∧
    (∀ k, n ≤ k → H k = e ⟨n-1,by omega⟩) := by
  let H := fun k => e ⟨min k (n-1), by omega⟩
  have h (i : Fin n) : H i.val = e i := congrArg e (Fin.ext (min_eq_left (by omega)))
  refine ⟨H,?_,h,fun k hk => congrArg e (Fin.ext (min_eq_right (by omega)))⟩
  intro x
  obtain ⟨i,rfl⟩ := e.surjective x
  exact ⟨i.val,h i⟩

theorem p031_l29 (f : ℕ → α) (hf : Surjective f) :
    ∃ g : α → ℕ, Injective g ∧ ∀ a, IsLeast {n | f n = a} (g a) := by
  classical
  let g := fun a => Nat.find (hf a)
  have hg : LeftInverse f g := fun a => Nat.find_spec (hf a)
  exact ⟨g,hg.injective,fun a => ⟨hg a,fun _ hi => Nat.find_min' (hf a) hi⟩⟩

theorem p031_l32 (g : α → ℕ) (hg : Injective g) : Countable α :=
  (Equiv.ofInjective g hg).countable_iff.mpr
    (theorem_1_3_9_a (subset_univ (range g)) countable_univ)

theorem theorem_1_3_10_corrected (X : Type*) (hx : Nonempty X) :
    (Countable X ↔ ∃ f : ℕ → X, Surjective f) ∧
    (Countable X ↔ ∃ g : X → ℕ, Injective g) := by
  refine ⟨⟨?_,?_⟩,countable_iff_exists_injective X⟩
  · intro hc
    rcases (definition_1_3_6_b X).mp hc with hf|⟨e⟩
    · rcases (definition_1_3_1_c X).mp hf with he|⟨n,hn,⟨e⟩⟩
      · obtain ⟨x⟩ := hx
        exact (he.false x).elim
      obtain ⟨f,hf,_⟩ := p031_l18 n hn e
      exact ⟨f,hf⟩
    · obtain ⟨equiv⟩ := e
      exact ⟨equiv,equiv.surjective⟩
  · rintro ⟨f,hf⟩
    obtain ⟨g,hg,_⟩ := p031_l29 f hf
    exact p031_l32 g hg

theorem theorem_1_3_10_ac (X : Type*) :
    Countable X ↔ ∃ g : X → ℕ, Injective g := countable_iff_exists_injective X

abbrev DenumerableCarrier := @definition_1_3_6_a
abbrev PositivePositions := @p030_l09
abbrev CountableCarrier := @definition_1_3_6_b
abbrev UncountableCarrier := @definition_1_3_6_c
abbrev ReverseEnumeration := @p030_l15
abbrev DenumerableTransport := @p030_l16
abbrev CountableTransport := @p030_l17
abbrev CountableViaAnyCarrier := @p030_l17_exists
abbrev CountableAndInfinite := @p030_l18
abbrev EvenOddEnumerations := @example_1_3_7_a
abbrev IntegerEnumeration := @example_1_3_7_b
abbrev IntegerPositions := @p030_l26
abbrev IntegersDenumerable := @p030_l24
abbrev FirstOddLabel := @p030_l27_counterexample
abbrev InterleaveDisjoint := @example_1_3_7_c
abbrev CountableSubset := @theorem_1_3_9_a
abbrev UncountableSuperset := @theorem_1_3_9_b
abbrev EmptyEnumeration := @theorem_1_3_10_counterexample
abbrev RepeatLast := @p031_l18
abbrev FirstOccurrences := @p031_l29
abbrev CountableFromInjection := @p031_l32
abbrev CountabilityTests := @theorem_1_3_10_corrected
abbrev InjectionCriterion := @theorem_1_3_10_ac

end Bartle.RealAnalysis.Chapter01
