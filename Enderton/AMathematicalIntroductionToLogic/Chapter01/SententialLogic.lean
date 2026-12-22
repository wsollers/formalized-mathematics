import Mathlib.Data.Set.Insert

noncomputable section
namespace Enderton.AMathematicalIntroductionToLogic.Chapter01

inductive Binary where
  | both | either | arrow | same

private def combine : Binary → Prop → Prop → Prop
  | .both, p, q => p ∧ q
  | .either, p, q => p ∨ q
  | .arrow, p, q => p → q
  | .same, p, q => p ↔ q

inductive p029_l36 (S : Type*) where
  | atom : S → p029_l36 S
  | neg : p029_l36 S → p029_l36 S
  | binary : Binary → p029_l36 S → p029_l36 S → p029_l36 S
abbrev Wff := @p029_l36

variable {S : Type*}

private def letters : Wff S → ℕ
  | .atom _ => 1
  | .neg p => letters p
  | .binary _ p q => letters p + letters q

private def binaryCount : Wff S → ℕ
  | .atom _ => 0
  | .neg p => binaryCount p
  | .binary _ p q => binaryCount p + binaryCount q + 1

theorem exercise_1_1_3 (p : Wff S) : letters p = binaryCount p + 1 := by
  induction p with
  | atom => rfl
  | neg _ ih => exact ih
  | binary _ _ _ ih ik =>
    simp only [letters, binaryCount, ih, ik]
    omega
abbrev LeavesAndBinaryNodes := @exercise_1_1_3

abbrev p033_l12 (S : Type*) := S → Prop
abbrev Assignment := @p033_l12

def p033_l33 (v : Assignment S) : Wff S → Prop
  | .atom a => v a
  | .neg p => ¬ p033_l33 v p
  | .binary op p q => combine op (p033_l33 v p) (p033_l33 v q)
abbrev Evaluate := @p033_l33

private def obeys (v : Assignment S) (f : Wff S → Prop) : Prop :=
  (∀ a, f (.atom a) ↔ v a) ∧ (∀ p, f (.neg p) ↔ ¬ f p) ∧
    (∀ op p q, f (.binary op p q) ↔ combine op (f p) (f q))

theorem theorem_12A (v : Assignment S) : ∃! f, obeys v f := by
  refine ⟨p033_l33 v, ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩, ?_⟩
  intro f hf
  funext p
  induction p with
  | atom a => exact propext (hf.1 a)
  | neg p ih => exact (propext (hf.2.1 p)).trans (congrArg Not ih)
  | binary op p q ih ik =>
    rw [propext (hf.2.2 op p q), ih, ik]
    rfl
abbrev UniqueEvaluation := @theorem_12A

def p036_l17 (Γ : Set (Wff S)) (p : Wff S) : Prop :=
  ∀ v : Assignment S, (∀ q ∈ Γ, p033_l33 v q) → p033_l33 v p
abbrev Entails := @p036_l17

def p036_l26 (p : Wff S) := ∀ v : Assignment S, p033_l33 v p
abbrev Tautology := @p036_l26

theorem p036_l40 (p q : Wff S) : p036_l17 {p, .binary .arrow p q} q := by
  intro v h
  have imp : p033_l33 v p → p033_l33 v q := h (.binary .arrow p q) (by simp)
  exact imp (h p (by simp))
abbrev ModusPonens := @p036_l40

def p037_l04 (p q : Wff S) := p036_l17 {p} q ∧ p036_l17 {q} p
abbrev EquivalentFormulas := @p037_l04

theorem exercise_1_2_2_a (p q : Wff S) : p036_l26 (.binary .arrow (.binary .arrow (.binary .arrow p q) p) p) := by
  intro v
  change ((p033_l33 v p → p033_l33 v q) → p033_l33 v p) → p033_l33 v p
  exact fun h => Classical.byContradiction fun hn => hn (h fun hp => (hn hp).elim)
abbrev PeirceLaw := @exercise_1_2_2_a

theorem exercise_1_2_3_a (p q : Wff S) : p036_l26 (.binary .either (.binary .arrow p q) (.binary .arrow q p)) := by
  intro v
  change (p033_l33 v p → p033_l33 v q) ∨ (p033_l33 v q → p033_l33 v p)
  exact (Classical.em (p033_l33 v p)).elim (fun h => Or.inr fun _ => h)
    (fun h => Or.inl fun hp => (h hp).elim)
abbrev ComparableTruthValues := @exercise_1_2_3_a

theorem exercise_1_2_3_b (p q r : Wff S) :
    p036_l17 {.binary .arrow (.binary .both p q) r}
      (.binary .either (.binary .arrow p r) (.binary .arrow q r)) := by
  intro v h
  have step : p033_l33 v p ∧ p033_l33 v q → p033_l33 v r := h (.binary .arrow (.binary .both p q) r) rfl
  change (p033_l33 v p → p033_l33 v r) ∨ (p033_l33 v q → p033_l33 v r)
  exact (Classical.em (p033_l33 v p)).elim (fun hp => Or.inr fun hq => step ⟨hp, hq⟩)
    (fun hn => Or.inl fun hp => (hn hp).elim)
abbrev DisjunctiveConsequents := @exercise_1_2_3_b

theorem exercise_1_2_4_a (Γ : Set (Wff S)) (p q : Wff S) :
    p036_l17 (insert p Γ) q ↔ p036_l17 Γ (.binary .arrow p q) := by
  constructor
  · intro h v hv hp
    apply h v
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hp
    · exact hv x hx
  · intro h v hv
    have imp : p033_l33 v p → p033_l33 v q :=
      h v fun x hx => hv x (Set.mem_insert_of_mem p hx)
    exact imp (hv p (Set.mem_insert p Γ))
abbrev SemanticDeduction := @exercise_1_2_4_a

theorem exercise_1_2_4_b (p q : Wff S) : p037_l04 p q ↔ p036_l26 (.binary .same p q) := by
  constructor
  · intro h v
    change p033_l33 v p ↔ p033_l33 v q
    constructor
    · intro hp
      apply h.1 v
      intro x hx
      exact (Set.mem_singleton_iff.mp hx).symm ▸ hp
    · intro hq
      apply h.2 v
      intro x hx
      exact (Set.mem_singleton_iff.mp hx).symm ▸ hq
  · intro h
    have equiv : ∀ v, p033_l33 v p ↔ p033_l33 v q := h
    exact ⟨fun v hv => (equiv v).mp (hv p rfl), fun v hv => (equiv v).mpr (hv q rfl)⟩
abbrev EquivalenceAndBiconditional := @exercise_1_2_4_b

theorem exercise_1_2_5_a (Γ : Set (Wff S)) (p q : Wff S) (h : p036_l17 Γ p ∨ p036_l17 Γ q) :
    p036_l17 Γ (.binary .either p q) := by
  intro v hv
  change p033_l33 v p ∨ p033_l33 v q
  exact h.imp (fun a => a v hv) (fun b => b v hv)
abbrev EntailDisjunction := @exercise_1_2_5_a

theorem exercise_1_2_5_b : ∃ p q : Wff Unit, p036_l17 ∅ (.binary .either p q) ∧
    ¬ (p036_l17 ∅ p ∨ p036_l17 ∅ q) := by
  refine ⟨.atom (), .neg (.atom ()), fun v _ => Classical.em (v ()), ?_⟩
  rintro (h | h)
  · exact h (fun _ => False) (by simp)
  · have hn : ¬ True := h (fun _ => True) (by simp)
    exact hn trivial
abbrev DisjunctionDoesNotSplit := @exercise_1_2_5_b

def p041_l19 {T : Type*} (σ : S → Wff T) : Wff S → Wff T
  | .atom a => σ a
  | .neg p => .neg (p041_l19 σ p)
  | .binary op p q => .binary op (p041_l19 σ p) (p041_l19 σ q)
abbrev Substitute := @p041_l19

theorem exercise_1_2_8_a {T : Type*} (σ : S → Wff T) (v : Assignment T) (p : Wff S) :
    p033_l33 (fun a => p033_l33 v (σ a)) p = p033_l33 v (p041_l19 σ p) := by
  induction p with
  | atom => rfl
  | neg _ ih => exact congrArg Not ih
  | binary _ _ _ ih ik => simp only [p033_l33, p041_l19, ih, ik]
abbrev SubstitutionEvaluation := @exercise_1_2_8_a

theorem exercise_1_2_8_b {T : Type*} (σ : S → Wff T) {p : Wff S} (h : p036_l26 p) :
    p036_l26 (p041_l19 σ p) := by
  intro v
  rw [← exercise_1_2_8_a]
  exact h _
abbrev TautologySubstitution := @exercise_1_2_8_b

theorem exercise_1_2_14 (v : Assignment S) {f g} (hf : obeys v f) (hg : obeys v g) : f = g :=
  (theorem_12A v).unique hf hg
abbrev ExtensionsCoincide := @exercise_1_2_14

theorem example_1_6_3 (p q : Wff S) (v : Assignment S) :
    p033_l33 v (.binary .either (.binary .both p q) (.binary .both (.neg p) (.neg q))) ↔
      (p033_l33 v p ↔ p033_l33 v q) := by
  change (p033_l33 v p ∧ p033_l33 v q ∨ ¬ p033_l33 v p ∧ ¬ p033_l33 v q) ↔ _
  constructor
  · rintro (⟨hp, hq⟩ | ⟨hp, hq⟩)
    · exact ⟨fun _ => hq, fun _ => hp⟩
    · exact ⟨fun p' => (hp p').elim, fun q' => (hq q').elim⟩
  · intro h
    exact (Classical.em (p033_l33 v p)).elim (fun a => Or.inl ⟨a, h.mp a⟩)
      (fun a => Or.inr ⟨a, fun b => a (h.mpr b)⟩)
abbrev RelayAgreement := @example_1_6_3

def p072_l26 (Γ : Set (Wff S)) := ∃ v : Assignment S, ∀ p ∈ Γ, p033_l33 v p
abbrev Satisfiable := @p072_l26

end Enderton.AMathematicalIntroductionToLogic.Chapter01
