import Halmos.NaiveSetTheory.Foundation.Dependencies

namespace Halmos.NaiveSetTheory.Foundation

/-! Reuse a proof under additional open assumptions without changing its theory.
Universal introduction shifts the entire enlarged context, preserving freshness. -/
noncomputable def WeakenContext {theory context : List Formula} {p : Formula}
    (d : Derivation theory context p) (target : List Formula)
    (h : ∀ q ∈ context, q ∈ target) : Derivation theory target p := by
  induction d generalizing target with
  | assumption hp => exact .assumption (h _ hp)
  | source hp => exact .source hp
  | implicationIntro d ih =>
      apply Derivation.implicationIntro
      apply ih
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (h _ hq)
  | implicationElim d e ihd ihe => exact .implicationElim (ihd target h) (ihe target h)
  | conjunctionIntro d e ihd ihe => exact .conjunctionIntro (ihd target h) (ihe target h)
  | conjunctionLeft d ih => exact .conjunctionLeft (ih target h)
  | conjunctionRight d ih => exact .conjunctionRight (ih target h)
  | explosion d ih => exact .explosion (ih target h)
  | doubleNegation d ih => exact .doubleNegation (ih target h)
  | universalIntro d ih =>
      apply Derivation.universalIntro
      apply ih
      intro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact List.mem_map.mpr ⟨r, h _ hr, rfl⟩
  | universalElim i d ih => exact .universalElim i (ih target h)
  | equalityRefl i => exact .equalityRefl i
  | equalityElim d e ihd ihe => exact .equalityElim (ihd target h) (ihe target h)

theorem WeakenPreservesSources {theory context : List Formula} {p : Formula}
    (d : Derivation theory context p) (target : List Formula)
    (h : ∀ q ∈ context, q ∈ target) :
    UsedSources (WeakenContext d target h) = UsedSources d := by
  induction d generalizing target with
  | assumption _ => rfl
  | source _ => rfl
  | equalityRefl _ => rfl
  | implicationIntro d ih => exact ih _ _
  | conjunctionLeft d ih => exact ih _ _
  | conjunctionRight d ih => exact ih _ _
  | explosion d ih => exact ih _ _
  | doubleNegation d ih => exact ih _ _
  | universalIntro d ih => exact ih _ _
  | universalElim i d ih => exact ih _ _
  | implicationElim d e ihd ihe =>
      exact (congrArg (fun l => l ++ UsedSources (WeakenContext e target h)) (ihd target h)).trans
        (congrArg (fun l => UsedSources d ++ l) (ihe target h))
  | conjunctionIntro d e ihd ihe =>
      exact (congrArg (fun l => l ++ UsedSources (WeakenContext e target h)) (ihd target h)).trans
        (congrArg (fun l => UsedSources d ++ l) (ihe target h))
  | equalityElim d e ihd ihe =>
      exact (congrArg (fun l => l ++ UsedSources (WeakenContext e target h)) (ihd target h)).trans
        (congrArg (fun l => UsedSources d ++ l) (ihe target h))

noncomputable def ClosedInContext {theory : List Formula} {p : Formula}
    (d : Derivation theory [] p) (context : List Formula) : Derivation theory context p :=
  WeakenContext d context (fun _ h => by cases h)

theorem ClosedInContextSources {theory : List Formula} {p : Formula}
    (d : Derivation theory [] p) (context : List Formula) :
    UsedSources (ClosedInContext d context) = UsedSources d :=
  WeakenPreservesSources d context _

/-! Existence is the classical encoding not-forall-not. A witness is an existing
variable; no new term symbol or inference constructor is introduced. -/
noncomputable def ExistsIntro {theory context : List Formula} {p : Formula}
    (i : Nat) (d : Derivation theory context (Instantiate i p)) :
    Derivation theory context (Existential p) := by
  apply Derivation.implicationIntro
  have witness := WeakenContext d ((Formula.universal (Negation p)) :: context)
    (fun _ h => List.mem_cons_of_mem _ h)
  have denial : Derivation theory ((Formula.universal (Negation p)) :: context)
      (.universal (Negation p)) := .assumption (List.mem_cons_self ..)
  exact .implicationElim (.universalElim i denial) witness

theorem ExistsIntroSources {theory context : List Formula} {p : Formula}
    (i : Nat) (d : Derivation theory context (Instantiate i p)) :
    UsedSources (ExistsIntro i d) = UsedSources d := by
  exact WeakenPreservesSources d _ _

/-! The conclusion and open context are shifted under the fresh witness.
This side condition prevents an existential witness from escaping its scope. -/
noncomputable def ExistsElim {theory context : List Formula} {p q : Formula}
    (existsProof : Derivation theory context (Existential p))
    (branch : Derivation theory (p :: context.map (Rename Nat.succ)) (Rename Nat.succ q)) :
    Derivation theory context q := by
  apply Derivation.doubleNegation
  apply Derivation.implicationIntro
  have ep := WeakenContext existsProof (Negation q :: context)
    (fun _ h => List.mem_cons_of_mem _ h)
  apply Derivation.implicationElim ep
  apply Derivation.universalIntro
  apply Derivation.implicationIntro
  have bp := WeakenContext branch
    (p :: Rename Nat.succ (Negation q) :: context.map (Rename Nat.succ))
    (by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  have deny : Derivation theory
      (p :: Rename Nat.succ (Negation q) :: context.map (Rename Nat.succ))
      (Negation (Rename Nat.succ q)) :=
    .assumption (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact .implicationElim deny bp

theorem ExistsElimSources {theory context : List Formula} {p q : Formula}
    (existsProof : Derivation theory context (Existential p))
    (branch : Derivation theory (p :: context.map (Rename Nat.succ)) (Rename Nat.succ q)) :
    UsedSources (ExistsElim existsProof branch) = UsedSources existsProof ++ UsedSources branch := by
  change UsedSources (WeakenContext existsProof _ _) ++ UsedSources (WeakenContext branch _ _) = _
  rw [WeakenPreservesSources, WeakenPreservesSources]

end Halmos.NaiveSetTheory.Foundation
