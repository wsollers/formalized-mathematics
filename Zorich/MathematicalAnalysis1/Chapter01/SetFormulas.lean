import Zorich.MathematicalAnalysis1.Chapter01.SupportedSets

/-! The numbered principles on PDF 48–50 use formulas in the language
of membership and equality. An expression with n available variables is
evaluated on an n-tuple. A quantifier adds a fresh variable at position zero.
Falsity, implication and universal quantification generate the classical
connectives and quantifiers used in §1.4.3. -/

namespace Zorich.MathematicalAnalysis1.Chapter01.ChoiceModel
noncomputable section
open Filter

inductive Formula : ℕ → Type
  | equal {n : ℕ} (i j : Fin n) : Formula n
  | member {n : ℕ} (i j : Fin n) : Formula n
  | falsity {n : ℕ} : Formula n
  | implies {n : ℕ} (p q : Formula n) : Formula n
  | all {n : ℕ} (p : Formula (n+1)) : Formula n

variable {V : Type 1} [Membership V V] {n : ℕ}

def prepend (x : V) (v : Fin n → V) : Fin (n+1) → V := Fin.cons x v

def Formula.holds : {n : ℕ} → Formula n → (Fin n → V) → Prop
  | _, .equal i j, v => v i = v j
  | _, .member i j, v => v i ∈ v j
  | _, .falsity, _ => False
  | _, .implies p q, v => p.holds v → q.holds v
  | _, .all p, v => ∀ x : V, p.holds (prepend x v)

-- Separation and replacement range over every formula and every tuple
-- of parameters, including formulas with arbitrary nested quantifiers.
structure FirstSeven (V : Type 1) [Membership V V] : Prop where
  extensionality : ∀ A B : V, A = B ↔ ∀ x, x ∈ A ↔ x ∈ B
  separation : ∀ {n} (P : Formula (n+1)) (v : Fin n → V) (A : V),
    ∃ B : V, ∀ x, x ∈ B ↔ x ∈ A ∧ P.holds (prepend x v)
  union : ∀ A : V, ∃ U : V, ∀ x, x ∈ U ↔ ∃ Y ∈ A, x ∈ Y
  pairing : ∀ x y : V, ∃ A : V, ∀ z, z ∈ A ↔ z = x ∨ z = y
  powerset : ∀ A : V, ∃ P : V, ∀ Y, Y ∈ P ↔ ∀ x ∈ Y, x ∈ A
  infinity : ∃ A E : V, (∀ x, x ∉ E) ∧ E ∈ A ∧
    ∀ x ∈ A, ∃ y ∈ A, ∀ z, z ∈ y ↔ z = x ∨ z ∈ x
  replacement : ∀ {n} (F : Formula (n+2)) (v : Fin n → V) (A : V),
    (∀ x ∈ A, ∃! y, F.holds (prepend x (prepend y v))) →
    ∃ R : V, ∀ y, y ∈ R ↔ ∃ x ∈ A, F.holds (prepend x (prepend y v))

def Eighth (V : Type 1) [Membership V V] := ∀ M : V,
  (∀ X ∈ M, ∃ x, x ∈ X) →
  (∀ X ∈ M, ∀ Y ∈ M, ∀ z ∈ X, z ∈ Y → X = Y) →
  ∃ C : V, ∀ X ∈ M, ∃! x, x ∈ X ∧ x ∈ C

-- The positive model is the ordinary universe already used in §1.4.2.
theorem ordinary_model : FirstSeven Code ∧ Eighth Code := by
  refine ⟨⟨axiom_1_4_1, fun P v A => axiom_1_4_2 A (fun x => P.holds (prepend x v)),
    axiom_1_4_3, fun x y => (axiom_1_4_4 x y).1, ?_, ?_, ?_⟩, ?_⟩
  · intro A
    obtain ⟨P,h⟩ := axiom_1_4_5 A
    exact ⟨P,fun Y => (h Y).trans ZFSet.subset_def⟩
  · obtain ⟨A,empty,step⟩ := axiom_1_4_6.{0}
    exact ⟨A,∅,ZFSet.notMem_empty,empty,fun x hx =>
      ⟨_,step x hx,fun _ => ZFSet.mem_insert_iff⟩⟩
  · intro n F v A unique
    exact axiom_1_4_7 A (fun x y => F.holds (prepend x (prepend y v))) unique
  intro M nonempty disjoint
  apply axiom_1_4_8 M nonempty
  intro X hX Y hY ne
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_inter]
  exact ⟨fun h => (ne (disjoint X hX Y hY z h.1 h.2)).elim,
    fun h => (ZFSet.notMem_empty _ h).elim⟩

-- Every exchange preserves the truth of a formula when applied
-- simultaneously to all its free variables.
theorem formula_invariant (i : ℕ) (P : Formula n) (v : Fin n → Object) :
    P.holds (flip i ∘ v) ↔ P.holds v := by
  induction P with
  | equal j k => exact (flip_twice i).injective.eq_iff
  | member j k => exact flip_mem i _ _
  | falsity => exact Iff.rfl
  | implies _ _ left right => exact imp_congr (left v) (right v)
  | all P ih =>
    have changed (x : Object) :
        P.holds (prepend (flip i x) (flip i ∘ v)) ↔ P.holds (prepend x v) := by
      have same : prepend (flip i x) (flip i ∘ v) = flip i ∘ prepend x v := by
        funext j
        cases j using Fin.cases <;> simp [prepend]
      rw [same, ih]
    constructor
    · intro h x
      exact (changed x).mp (h _)
    intro h x
    obtain ⟨y,rfl⟩ := (flip_twice i).surjective x
    exact (changed y).mpr (h y)

theorem formula_parameters (v : Fin n → Object) : ∀ᶠ i in atTop, flip i ∘ v = v :=
  (eventually_all.mpr fun j => eventually_fixed (v j)).mono fun _ h => funext h

private theorem prepend_flip (i : ℕ) (x : Object) (v : Fin n → Object) :
    flip i ∘ prepend x v = prepend (flip i x) (flip i ∘ v) := by
  funext j
  cases j using Fin.cases <;> simp [prepend]

theorem separation_exists (P : Formula (n+1)) (v : Fin n → Object) (A : Object) :
    ∃ B : Object, ∀ x, x ∈ B ↔ x ∈ A ∧ P.holds (prepend x v) := by
  apply collect _ (contents A.val) (fun _ h => h.1)
  filter_upwards [eventually_fixed A, formula_parameters v] with i fixed parameters x
  have member := flip_mem i x A
  rw [fixed] at member
  have formula := formula_invariant i P (prepend x v)
  rw [prepend_flip, parameters] at formula
  exact and_congr member formula

theorem replacement_exists (F : Formula (n+2)) (v : Fin n → Object) (A : Object)
    (unique : ∀ x ∈ A, ∃! y, F.holds (prepend x (prepend y v))) :
    ∃ R : Object, ∀ y, y ∈ R ↔ ∃ x ∈ A, F.holds (prepend x (prepend y v)) := by
  let input (x : contents A.val) : Object := ⟨x.val,hereditary_member A.property x.property⟩
  choose f hf using fun x : contents A.val => (unique (input x) x.property).exists
  apply collect _ (ZFSet.range fun x => (f x).val)
  · rintro y ⟨x,hx,h⟩
    let index : contents A.val := ⟨x.val,hx⟩
    exact ZFSet.mem_range.mpr ⟨index, congrArg Subtype.val ((unique x hx).unique (hf index) h)⟩
  filter_upwards [eventually_fixed A, formula_parameters v] with i fixed parameters y
  have forward (z : Object) : (∃ x ∈ A, F.holds (prepend x (prepend z v))) →
      ∃ x ∈ A, F.holds (prepend x (prepend (flip i z) v)) := by
    rintro ⟨x,hx,h⟩
    have formula := (formula_invariant i F (prepend x (prepend z v))).mpr h
    rw [prepend_flip, prepend_flip, parameters] at formula
    exact ⟨flip i x, fixed ▸ (flip_mem i x A).mpr hx,formula⟩
  exact ⟨fun h => by simpa only [flip_twice i y] using forward _ h, forward y⟩

end
end Zorich.MathematicalAnalysis1.Chapter01.ChoiceModel
