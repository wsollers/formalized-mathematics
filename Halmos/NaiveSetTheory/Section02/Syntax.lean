/-! The four source syntax definitions, authorized separately by the owner.
These finite expressions have named variables and structural parentheses.
They carry no interpretation, proof calculus, or derivability claims.
-/
namespace Halmos.NaiveSetTheory.Section02

universe u

/-- Halmos's sentences may have free variables. -/
inductive prose_candidate_P013L010 (ν : Type u) where
  | membership (x y : ν)
  | equality (x y : ν)
  | negation (p : prose_candidate_P013L010 ν)
  | conjunction (p q : prose_candidate_P013L010 ν)
  | disjunction (p q : prose_candidate_P013L010 ν)
  | implication (p q : prose_candidate_P013L010 ν)
  | equivalence (p q : prose_candidate_P013L010 ν)
  | existential (x : ν) (body : prose_candidate_P013L010 ν)
  | universal (x : ν) (body : prose_candidate_P013L010 ν)
abbrev Sentence := prose_candidate_P013L010

inductive definition_P013L019 where
  | conjunction | disjunction | negation | implication | equivalence
  | existential | universal
abbrev LogicalOperators := definition_P013L019

/-- Each operator accepts exactly the arguments required by its formation rule. -/
def OperatorArguments (ν : Type u) : LogicalOperators → Type u
  | .negation => Sentence ν
  | .conjunction | .disjunction | .implication | .equivalence => Sentence ν × Sentence ν
  | .existential | .universal => ν × Sentence ν

def prose_candidate_P013L028 {ν : Type u} (op : LogicalOperators)
    (args : OperatorArguments ν op) : Sentence ν :=
  match op, args with
  | .negation, p => .negation p
  | .conjunction, (p, q) => .conjunction p q
  | .disjunction, (p, q) => .disjunction p q
  | .implication, (p, q) => .implication p q
  | .equivalence, (p, q) => .equivalence p q
  | .existential, (x, p) => .existential x p
  | .universal, (x, p) => .universal x p
abbrev SentenceConstruction := @prose_candidate_P013L028

/-- There is a free occurrence of `x`; a quantifier binds only its own body. -/
def prose_candidate_P014L017 {ν : Type u} (x : ν) : Sentence ν → Prop
  | .membership y z | .equality y z => x = y ∨ x = z
  | .negation p => prose_candidate_P014L017 x p
  | .conjunction p q | .disjunction p q | .implication p q | .equivalence p q =>
      prose_candidate_P014L017 x p ∨ prose_candidate_P014L017 x q
  | .existential y p | .universal y p => x ≠ y ∧ prose_candidate_P014L017 x p
abbrev FreeVariable := @prose_candidate_P014L017

/-- A condition in `x` is a sentence with `x` free; other names may also be free. -/
abbrev Condition (ν : Type u) (x : ν) := {p : Sentence ν // FreeVariable x p}

/-- Rebinding a name hides every occurrence inside that quantifier. -/
theorem BoundNameNotFree {ν : Type u} (x : ν) (p : Sentence ν) :
    ¬ FreeVariable x (.universal x (.existential x p)) :=
  fun h => h.1 rfl

/-- Binding in one branch does not bind the same name in the other branch. -/
theorem QuantifierScopeIsLocal {ν : Type u} (x y : ν) (p : Sentence ν) :
    FreeVariable x (.conjunction (.universal x p) (.membership x y)) :=
  Or.inr (Or.inl rfl)

end Halmos.NaiveSetTheory.Section02
