import Std

/-! One-sorted, function-free first-order logic. Bound variables use de Bruijn
indices. Source-theory assumptions are explicit data, not Lean axioms. -/
namespace Halmos.NaiveSetTheory.Foundation

inductive Formula where
  | equal : Nat → Nat → Formula
  | member : Nat → Nat → Formula
  | falsum : Formula
  | implies : Formula → Formula → Formula
  | conjunction : Formula → Formula → Formula
  | universal : Formula → Formula
  deriving DecidableEq

def Negation (p : Formula) : Formula := .implies p .falsum

def Disjunction (p q : Formula) : Formula := .implies (Negation p) q

def Existential (p : Formula) : Formula := Negation (.universal (Negation p))

def Lift (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => r n + 1

def Rename (r : Nat → Nat) : Formula → Formula
  | .equal i j => .equal (r i) (r j)
  | .member i j => .member (r i) (r j)
  | .falsum => .falsum
  | .implies p q => .implies (Rename r p) (Rename r q)
  | .conjunction p q => .conjunction (Rename r p) (Rename r q)
  | .universal p => .universal (Rename (Lift r) p)

def Extend {D : Type u} (v : Nat → D) (x : D) : Nat → D
  | 0 => x
  | n + 1 => v n

def Interpret {D : Type u} (mem : D → D → Prop) (v : Nat → D) : Formula → Prop
  | .equal i j => v i = v j
  | .member i j => mem (v i) (v j)
  | .falsum => False
  | .implies p q => Interpret mem v p → Interpret mem v q
  | .conjunction p q => Interpret mem v p ∧ Interpret mem v q
  | .universal p => ∀ x, Interpret mem (Extend v x) p

theorem ExtendLift {D : Type u} (v : Nat → D) (x : D) (r : Nat → Nat) :
    (fun n => Extend v x (Lift r n)) = Extend (fun n => v (r n)) x := by
  funext n
  cases n <;> rfl

theorem InterpretRename {D : Type u} (mem : D → D → Prop) (p : Formula)
    (r : Nat → Nat) (v : Nat → D) :
    Interpret mem v (Rename r p) ↔ Interpret mem (fun n => v (r n)) p := by
  induction p generalizing r v with
  | equal i j => rfl
  | member i j => rfl
  | falsum => rfl
  | implies p q hp hq => simp only [Rename, Interpret, hp, hq]
  | conjunction p q hp hq => simp only [Rename, Interpret, hp, hq]
  | universal p hp =>
      simp only [Rename, Interpret, hp, ExtendLift]

def Instantiate (i : Nat) (p : Formula) : Formula :=
  Rename (fun n => match n with | 0 => i | k + 1 => k) p

theorem InterpretInstantiate {D : Type u} (mem : D → D → Prop)
    (p : Formula) (i : Nat) (v : Nat → D) :
    Interpret mem v (Instantiate i p) ↔ Interpret mem (Extend v (v i)) p := by
  unfold Instantiate
  rw [InterpretRename]
  have he : (fun n => v (match n with | 0 => i | k + 1 => k)) =
      Extend v (v i) := by
    funext n
    cases n <;> rfl
  rw [he]

theorem InterpretShift {D : Type u} (mem : D → D → Prop)
    (p : Formula) (v : Nat → D) (x : D) :
    Interpret mem (Extend v x) (Rename Nat.succ p) ↔ Interpret mem v p := by
  rw [InterpretRename]
  rfl

theorem InterpretNegation {D : Type u} (mem : D → D → Prop)
    (p : Formula) (v : Nat → D) :
    Interpret mem v (Negation p) ↔ ¬ Interpret mem v p := Iff.rfl

theorem InterpretDisjunction {D : Type u} (mem : D → D → Prop)
    (p q : Formula) (v : Nat → D) :
    Interpret mem v (Disjunction p q) ↔ Interpret mem v p ∨ Interpret mem v q := by
  classical
  change (¬ Interpret mem v p → Interpret mem v q) ↔ _
  constructor
  · intro h
    by_cases hp : Interpret mem v p
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · intro h hn
    exact h.elim (fun hp => False.elim (hn hp)) id

theorem InterpretExistential {D : Type u} (mem : D → D → Prop)
    (p : Formula) (v : Nat → D) :
    Interpret mem v (Existential p) ↔ ∃ x, Interpret mem (Extend v x) p := by
  classical
  simp [Existential, Negation, Interpret]

def HoldsContext {D : Type u} (mem : D → D → Prop) (v : Nat → D)
    (context : List Formula) : Prop := ∀ p ∈ context, Interpret mem v p

def ModelsTheory {D : Type u} (mem : D → D → Prop) (theory : List Formula) : Prop :=
  ∀ p ∈ theory, ∀ v, Interpret mem v p

/-! The universal introduction rule shifts every open assumption, preventing
capture of a variable free in the context. Theory entries are universally closed
by ModelsTheory. Later axiom schemes will supply finite lists of instances. -/
inductive Derivation (theory : List Formula) : List Formula → Formula → Type where
  | assumption {context p} : p ∈ context → Derivation theory context p
  | source {context p} : p ∈ theory → Derivation theory context p
  | implicationIntro {context p q} : Derivation theory (p :: context) q →
      Derivation theory context (.implies p q)
  | implicationElim {context p q} : Derivation theory context (.implies p q) →
      Derivation theory context p → Derivation theory context q
  | conjunctionIntro {context p q} : Derivation theory context p →
      Derivation theory context q → Derivation theory context (.conjunction p q)
  | conjunctionLeft {context p q} : Derivation theory context (.conjunction p q) →
      Derivation theory context p
  | conjunctionRight {context p q} : Derivation theory context (.conjunction p q) →
      Derivation theory context q
  | explosion {context p} : Derivation theory context .falsum → Derivation theory context p
  | doubleNegation {context p} : Derivation theory context (Negation (Negation p)) →
      Derivation theory context p
  | universalIntro {context p} :
      Derivation theory (context.map (Rename Nat.succ)) p →
      Derivation theory context (.universal p)
  | universalElim {context p} (i : Nat) : Derivation theory context (.universal p) →
      Derivation theory context (Instantiate i p)
  | equalityRefl {context} (i : Nat) : Derivation theory context (.equal i i)
  | equalityElim {context p i j} : Derivation theory context (.equal i j) →
      Derivation theory context (Instantiate i p) →
      Derivation theory context (Instantiate j p)

theorem Soundness {D : Type u} [Nonempty D] (mem : D → D → Prop)
    {theory context : List Formula} {p : Formula} (d : Derivation theory context p)
    (model : ModelsTheory mem theory) (v : Nat → D) (h : HoldsContext mem v context) :
    Interpret mem v p := by
  classical
  induction d generalizing v with
  | assumption hp => exact h _ hp
  | source hp => exact model _ hp v
  | implicationIntro d ih =>
      intro hp
      apply ih v
      intro q hq
      rcases List.mem_cons.mp hq with heq | hq
      · subst q; exact hp
      · exact h q hq
  | implicationElim d e ihd ihe => exact ihd v h (ihe v h)
  | conjunctionIntro d e ihd ihe => exact ⟨ihd v h, ihe v h⟩
  | conjunctionLeft d ih => exact (ih v h).1
  | conjunctionRight d ih => exact (ih v h).2
  | explosion d ih => exact False.elim (ih v h)
  | doubleNegation d ih => exact Classical.byContradiction (ih v h)
  | universalIntro d ih =>
      intro x
      apply ih (Extend v x)
      intro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact (InterpretShift mem r v x).mpr (h r hr)
  | universalElim i d ih => exact (InterpretInstantiate mem _ i v).mpr (ih v h (v i))
  | equalityRefl i => rfl
  | equalityElim d e ihd ihe =>
      apply (InterpretInstantiate mem _ _ v).mpr
      have eqv := ihd v h
      have hp := (InterpretInstantiate mem _ _ v).mp (ihe v h)
      change v _ = v _ at eqv
      rw [← eqv]
      exact hp

theorem ClosedSoundness {D : Type u} [Nonempty D] (mem : D → D → Prop)
    {theory : List Formula} {p : Formula} (d : Derivation theory [] p)
    (model : ModelsTheory mem theory) (v : Nat → D) : Interpret mem v p := by
  apply Soundness mem d model v
  intro q hq
  cases hq

/-! These are logical non-derivability checks, not consistency assertions for
the source set theory, whose schemes have not yet been encoded. -/
theorem NoLogicalContradiction (d : Derivation [] [] .falsum) : False := by
  apply ClosedSoundness (fun (_ _ : Unit) => False) d
    (fun _ h => by cases h) (fun _ => ())

theorem NoCapturedGeneralization
    (d : Derivation [] [.equal 0 1] (.universal (.equal 0 1))) : False := by
  have h := Soundness (fun (_ _ : Bool) => False) d
    (fun _ h => by cases h) (fun _ => false)
    (by intro p hp; simp only [List.mem_singleton] at hp; subst p; rfl)
  have bad : true = false := h true
  cases bad

end Halmos.NaiveSetTheory.Foundation
