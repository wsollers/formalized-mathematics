import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Definability
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

noncomputable section
namespace Manin.ACourseInLogicForMathematicians.Chapter10

open FirstOrder FirstOrder.Language Cardinal Filter
universe u
variable {L : Language.{u,u}} {A B : Type u} [L.Structure A] [L.Structure B]
  {α : Type} {n : ℕ}

abbrev p337_l22 (L : Language) (M : Type*) [L.Structure M] := L.completeTheory M
abbrev TheoryOfStructure := @p337_l22

abbrev item_10_1_1 (L : Language) (M N : Type*) [L.Structure M] [L.Structure N] := M ↪[L] N
abbrev StructureEmbedding := @item_10_1_1

theorem item_10_1_2 {M N : Type*} (f : M → N) (eqAtom : ∀ a b, a = b ↔ f a = f b) :
    Function.Injective f := fun a b h => (eqAtom a b).mpr h
abbrev EmbeddingInjective := @item_10_1_2

abbrev p338_l13 (L : Language) (M N : Type*) [L.Structure M] [L.Structure N] := M ≃[L] N
abbrev StructureIsomorphism := @p338_l13

def item_10_1_3 (φ : L.Formula α) (M : Type*) [L.Structure M] := {x : α → M | φ.Realize x}
abbrev DefinedRelation := @item_10_1_3

theorem item_10_1_3_rel (S : Set (α → A)) : (∅ : Set A).Definable L S ↔
    ∃ φ : L.Formula α, S = item_10_1_3 φ A := Set.empty_definable_iff
abbrev DefinabilityByFormula := @item_10_1_3_rel

abbrev item_10_1_3_op (L : Language) {M : Type*} [L.Structure M] (f : (α → M) → M) :=
  (∅ : Set M).DefinableFun L f
abbrev DefinableOperation := @item_10_1_3_op

theorem item_10_1_4_i (f : A ↪[L] B) {φ : L.BoundedFormula α n} (h : φ.IsAtomic) (v : α → A) (w : Fin n → A) :
    φ.Realize v w ↔ φ.Realize (f ∘ v) (f ∘ w) := (h.isQF.realize_embedding f).symm
abbrev AtomicPreservation := @item_10_1_4_i

theorem item_10_1_4_ii_corrected (f : A ↪[L] B) {φ : L.BoundedFormula α n} (h : φ.IsUniversal) (v : α → A) (w : Fin n → A) :
    φ.Realize (f ∘ v) (f ∘ w) → φ.Realize v w := h.realize_embedding f
abbrev UniversalReflection := @item_10_1_4_ii_corrected

theorem item_10_1_4_iii (e : A ≃[L] B) (φ : L.Formula α) (v : α → A) :
    φ.Realize v ↔ φ.Realize (e ∘ v) := (StrongHomClass.realize_formula e φ).symm
abbrev IsomorphismInvariance := @item_10_1_4_iii

theorem item_10_1_5 (e : A ≃[L] B) (φ : L.Formula α) :
    (fun v : α → A => e ∘ v) '' item_10_1_3 φ A = item_10_1_3 φ B := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (item_10_1_4_iii e φ w).mp hw
  · intro h
    have eq : e ∘ (e.symm ∘ v) = v := by funext i; simp
    refine ⟨e.symm ∘ v, (item_10_1_4_iii e φ _).mpr ?_, eq⟩
    rw [eq]
    exact h
abbrev ImageOfDefinedRelation := @item_10_1_5

inductive AdditionSymbol : ℕ → Type
  | plus : AdditionSymbol 2

def additionLanguage : Language.{0,0} := ⟨AdditionSymbol, fun _ => Empty⟩

local instance : additionLanguage.Structure ℝ where
  funMap := by
    intro n f
    change AdditionSymbol n at f
    cases f
    exact fun x => x 0 + x 1
  RelMap := by intro n r; exact Empty.elim r

private def negation : ℝ ≃[additionLanguage] ℝ where
  toEquiv := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  map_fun' := by
    intro n f
    change AdditionSymbol n at f
    cases f
    intro x
    change -(x 0 + x 1) = -x 0 + -x 1
    rw [neg_add_rev, add_comm]
  map_rel' := by intro n r; exact Empty.elim r

theorem item_10_1_6 : ¬∃ φ : additionLanguage.Formula (Fin 3),
    ∀ v : Fin 3 → ℝ, φ.Realize v ↔ v 0 * v 1 = v 2 := by
  rintro ⟨φ, h⟩
  let v : Fin 3 → ℝ := fun _ => 1
  have ht := (h v).mpr (by simp [v])
  have bad := (h (negation ∘ v)).mp ((item_10_1_4_iii negation φ v).mp ht)
  change (-1 : ℝ) * -1 = -1 at bad
  norm_num at bad
abbrev MultiplicationNotAdditivelyDefinable := @item_10_1_6

abbrev item_10_1_9 (L : Language) (M N : Type*) [L.Structure M] [L.Structure N] := M ↪ₑ[L] N
abbrev ElementaryMap := @item_10_1_9

abbrev item_10_1_9_equiv (L : Language) (M N : Type*) [L.Structure M] [L.Structure N] := M ≅[L] N
abbrev ElementaryEquivalence := @item_10_1_9_equiv

theorem item_10_1_10 (T : L.Theory) (φ : L.Sentence) :
    T ⊨ᵇ φ ↔ ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ T ∧ (S : L.Theory) ⊨ᵇ φ :=
  Theory.models_iff_finset_models
abbrev FiniteSemanticConsequence := @item_10_1_10

def item_10_1_10_valid (φ : L.Sentence) := (∅ : L.Theory) ⊨ᵇ φ
abbrev LogicalValidity := @item_10_1_10_valid

abbrev item_10_1_11 (T : L.Theory) := T.IsFinitelySatisfiable
abbrev FiniteSatisfiability := @item_10_1_11

def item_10_1_11_closed (T : L.Theory) := ∀ φ : L.Sentence, T ⊨ᵇ φ → φ ∈ T
abbrev DeductivelyClosed := @item_10_1_11_closed

theorem item_10_1_11_complete {T : L.Theory} (h : T.IsMaximal) : item_10_1_11_closed T :=
  fun _ => h.mem_of_models
abbrev CompleteSatisfiableClosed := @item_10_1_11_complete

theorem item_10_1_12 {L' : Language} [L'.Structure A] (i : L →ᴸ L') [i.IsExpansionOn A]
    (φ : L.Formula α) (v : α → A) : (i.onFormula φ).Realize v ↔ φ.Realize v := i.realize_onFormula φ
abbrev ReductSatisfaction := @item_10_1_12

abbrev item_10_1_13 (L : Language) (M : Type*) (C : Set M) := L[[C]]
abbrev LanguageWithParameters := @item_10_1_13

theorem item_10_2_1_sat {T : L.Theory} (h : T.IsFinitelySatisfiable) : T.IsSatisfiable :=
  Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr h
abbrev Compactness := @item_10_2_1_sat

theorem item_10_2_1 {T : L.Theory} (h : T.IsFinitelySatisfiable) :
    ∃ M : Theory.ModelType.{u,u,u} T, #M ≤ max ℵ₀ L.card := by
  obtain ⟨M⟩ := item_10_2_1_sat h
  rcases le_total #M (max ℵ₀ L.card) with small | large
  · exact ⟨M, small⟩
  · obtain ⟨N, ⟨e⟩, hn⟩ := exists_elementaryEmbedding_card_eq_of_le L M (max ℵ₀ L.card)
      (le_max_left _ _) (by simpa using (le_max_right ℵ₀ L.card)) (by simpa using large)
    letI : Nonempty N := e.elementarilyEquivalent.symm.nonempty
    letI : N ⊨ T := (e.theory_model_iff T).mpr inferInstance
    exact ⟨Theory.ModelType.of T N, hn.le⟩
abbrev SmallModelCompactness := @item_10_2_1

theorem item_10_2_3 {T : L.Theory} (h : T.IsFinitelySatisfiable) :
    ∃ S : L.Theory, T ⊆ S ∧ S.IsMaximal ∧ S.IsFinitelySatisfiable := by
  obtain ⟨M⟩ := item_10_2_1_sat h
  have hs := completeTheory.isMaximal L M
  exact ⟨L.completeTheory M, fun _ hφ => Theory.realize_sentence_of_mem T hφ,
    hs, hs.1.isFinitelySatisfiable⟩
abbrev LindenbaumExtension := @item_10_2_3

theorem item_10_2_4_a {M : Type*} {a b : M} (h : a = b) : b = a := h.symm
abbrev SemanticEqualitySymmetry := @item_10_2_4_a

theorem item_10_2_4_b {M : Type*} {a b c : M} (h : a = b) (k : b = c) : a = c := h.trans k
abbrev SemanticEqualityTransitivity := @item_10_2_4_b

theorem item_10_2_4_c {M : Type*} (a : M) : a = a := rfl
abbrev SemanticEqualityReflexivity := @item_10_2_4_c

theorem item_10_2_4_d (φ : L.Formula (Fin n)) {a b : Fin n → A} (h : ∀ i, a i = b i) :
    φ.Realize a → φ.Realize b := by rw [funext h]; exact id
abbrev FormulaSubstitutivity := @item_10_2_4_d

theorem item_10_2_4_e (f : L.Functions n) {a b : Fin n → A} {x y : A} (e : x = y)
    (h : ∀ i, a i = b i) (k : Structure.funMap f a = x) : Structure.funMap f b = y := by
  rw [← funext h, k, e]
abbrev FunctionSubstitutivity := @item_10_2_4_e

theorem item_10_2_4_f (φ : L.BoundedFormula α 1) (v : α → A) (a : A)
    (h : φ.Realize v (Fin.snoc (default : Fin 0 → A) a)) : Formula.Realize φ.ex v :=
  BoundedFormula.realize_ex.mpr ⟨a, h⟩
abbrev ExistentialIntroduction := @item_10_2_4_f

def p341_l40 (T : L.Theory) := ∀ p : L.Formula (Empty ⊕ Unit), p.iExs Unit ∈ T →
  ∃ t : L.Term Empty, BoundedFormula.subst p (fun _ => t) ∈ T
abbrev HasTermWitnesses := @p341_l40

theorem item_10_2_5 {T : L.Theory} (hs : T.IsFinitelySatisfiable)
    (hc : ∀ φ : L.Sentence, φ ∈ T ∨ φ.not ∈ T) (hw : p341_l40 T) : Nonempty (L.Term Empty) := by
  have hm : T.IsMaximal := ⟨item_10_2_1_sat hs, hc⟩
  let p : L.Formula (Empty ⊕ Unit) := ⊤
  have he : p.iExs Unit ∈ T := by
    apply hm.mem_of_models
    apply Theory.models_sentence_iff.mpr
    intro M
    obtain ⟨m⟩ := (inferInstance : Nonempty M)
    exact Formula.realize_iExs.mpr ⟨fun _ => m, Formula.realize_top.mpr trivial⟩
  obtain ⟨t, _⟩ := hw p he
  exact ⟨t⟩
abbrev ClosedTermExists := @item_10_2_5

theorem item_10_2_10 {I : Type} (M : I → Type u) [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)]
    (U : Ultrafilter I) (φ : L.Formula α) (x : α → ∀ i, M i) :
    (φ.Realize fun j => (x j : (U : Filter I).Product M)) ↔
      ∀ᶠ i in U, φ.Realize fun j => x j i := Ultraproduct.realize_formula_cast φ x
abbrev LosForFormulas := @item_10_2_10

def item_10_3_1 (T : L.Theory) := T.IsSatisfiable ∧ item_10_1_11_closed T
abbrev ClosedTheory := @item_10_3_1

def item_10_3_1_basis (E T : L.Theory) := item_10_3_1 T ∧ E ⊆ T ∧ ∀ φ : L.Sentence, φ ∈ T ↔ E ⊨ᵇ φ
abbrev TheoryAxioms := @item_10_3_1_basis

abbrev item_10_3_2_full (L : Language) (M : Type*) [L.Structure M] := L.elementaryDiagram M
abbrev CompleteDiagram := @item_10_3_2_full

theorem item_10_3_4 {T : L.Theory} (h : ∃ M : Theory.ModelType.{u,u,u} T, Infinite M)
    (κ : Cardinal.{u}) (hi : ℵ₀ ≤ κ) (hl : L.card ≤ κ) :
    ∃ M : Theory.ModelType.{u,u,u} T, #M = κ := Theory.exists_model_card_eq h κ hi (by simpa using hl)
abbrev LowenheimSkolem := @item_10_3_4

def item_10_3_7_principal (T : L.Theory) (p : Set (L.Formula (Fin n))) := ∃ φ : L.Formula (Fin n),
  (∀ M : Theory.ModelType.{u,u,u} T, ∃ v : Fin n → M, φ.Realize v) ∧ ∀ ψ ∈ p, T ⊨ᵇ φ.imp ψ
abbrev PrincipalType := @item_10_3_7_principal

def item_10_3_7_tuple (L : Language) {M : Type*} [L.Structure M] (v : α → M) := {φ : L.Formula α | φ.Realize v}
abbrev TupleType := @item_10_3_7_tuple

theorem item_10_3_7_i (e : A ↪ₑ[L] B) (v : α → A) : item_10_3_7_tuple L v = item_10_3_7_tuple L (e ∘ v) := by
  ext φ
  exact (e.map_formula φ v).symm
abbrev ElementaryTypePreservation := @item_10_3_7_i

theorem item_10_3_7_ii (e : A ≃[L] B) (v : α → A) : item_10_3_7_tuple L v = item_10_3_7_tuple L (e ∘ v) := by
  ext φ
  exact item_10_1_4_iii e φ v
abbrev IsomorphicTypePreservation := @item_10_3_7_ii

theorem item_10_3_8 {T : L.Theory} {p : Set (L.Formula (Fin n))} (hp : item_10_3_7_principal T p)
    (M : Theory.ModelType.{u,u,u} T) : ∃ v : Fin n → M, p ⊆ item_10_3_7_tuple L v := by
  obtain ⟨φ, ex, hall⟩ := hp
  obtain ⟨v, hv⟩ := ex M
  refine ⟨v, ?_⟩
  intro ψ hψ
  exact Formula.realize_imp.mp (Theory.models_formula_iff.mp (hall ψ hψ) M v) hv
abbrev PrincipalTypeRealized := @item_10_3_8

def item_10_6_1_cl (L : Language) {M : Type*} [L.Structure M] (U : Set M) :=
  {v | ∃ S : Set M, U.Definable₁ L S ∧ S.Finite ∧ v ∈ S}
abbrev AlgebraicClosure := @item_10_6_1_cl

theorem item_10_6_1_i (L : Language) {M : Type*} [L.Structure M] {U V : Set M} (h : U ⊆ V) :
    U ⊆ item_10_6_1_cl L U ∧ item_10_6_1_cl L U ⊆ item_10_6_1_cl L V := by
  constructor
  · intro x hx
    exact ⟨{x}, Set.Definable.singleton_of_mem L hx, Set.finite_singleton x, rfl⟩
  · rintro x ⟨S, hs, hf, hx⟩
    exact ⟨S, Set.Definable.mono hs h, hf, hx⟩
abbrev AlgebraicClosureMonotone := @item_10_6_1_i

def item_10_6_2_ind {M : Type*} (cl : Set M → Set M) (U : Set M) := ∀ V, V ⊂ U → cl U ≠ cl V
abbrev Independent := @item_10_6_2_ind

def item_10_6_2_basis {M : Type*} (cl : Set M → Set M) (U : Set M) :=
  item_10_6_2_ind cl U ∧ ∀ V, U ⊆ V → item_10_6_2_ind cl V → V ⊆ U
abbrev PregeometryBasis := @item_10_6_2_basis

end Manin.ACourseInLogicForMathematicians.Chapter10
