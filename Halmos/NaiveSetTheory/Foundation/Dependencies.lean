import Halmos.NaiveSetTheory.Foundation.Logic

namespace Halmos.NaiveSetTheory.Foundation

/-! Preserve occurrences, including repetitions: the list records precisely
the formulas at source leaves, not merely the available ambient theory. -/
def UsedSources {theory context : List Formula} {p : Formula}
    (d : Derivation theory context p) : List Formula :=
  match d with
  | .assumption _ => []
  | .source (p := q) _ => [q]
  | .implicationIntro d => UsedSources d
  | .implicationElim d e => UsedSources d ++ UsedSources e
  | .conjunctionIntro d e => UsedSources d ++ UsedSources e
  | .conjunctionLeft d => UsedSources d
  | .conjunctionRight d => UsedSources d
  | .explosion d => UsedSources d
  | .doubleNegation d => UsedSources d
  | .universalIntro d => UsedSources d
  | .universalElim _ d => UsedSources d
  | .equalityRefl _ => []
  | .equalityElim d e => UsedSources d ++ UsedSources e

theorem UsedSourcesInTheory {theory context : List Formula} {p : Formula}
    (d : Derivation theory context p) : ∀ q ∈ UsedSources d, q ∈ theory := by
  induction d with
  | assumption _ => simp [UsedSources]
  | source h => simpa [UsedSources] using h
  | equalityRefl _ => simp [UsedSources]
  | implicationIntro d ih => exact ih
  | conjunctionLeft d ih => exact ih
  | conjunctionRight d ih => exact ih
  | explosion d ih => exact ih
  | doubleNegation d ih => exact ih
  | universalIntro d ih => exact ih
  | universalElim _ d ih => exact ih
  | implicationElim d e ihd ihe =>
      intro q h
      exact (List.mem_append.mp h).elim (ihd q) (ihe q)
  | conjunctionIntro d e ihd ihe =>
      intro q h
      exact (List.mem_append.mp h).elim (ihd q) (ihe q)
  | equalityElim d e ihd ihe =>
      intro q h
      exact (List.mem_append.mp h).elim (ihd q) (ihe q)

noncomputable def RebaseDerivation {theory context : List Formula} {p : Formula}
    (d : Derivation theory context p) (target : List Formula)
    (h : ∀ q ∈ UsedSources d, q ∈ target) : Derivation target context p := by
  induction d with
  | assumption hp => exact .assumption hp
  | source hp => exact .source (h _ (by simp [UsedSources]))
  | implicationIntro d ih => exact .implicationIntro (ih h)
  | conjunctionLeft d ih => exact .conjunctionLeft (ih h)
  | conjunctionRight d ih => exact .conjunctionRight (ih h)
  | explosion d ih => exact .explosion (ih h)
  | doubleNegation d ih => exact .doubleNegation (ih h)
  | universalIntro d ih => exact .universalIntro (ih h)
  | universalElim i d ih => exact .universalElim i (ih h)
  | equalityRefl i => exact .equalityRefl i
  | implicationElim d e ihd ihe =>
      exact .implicationElim (ihd (fun q hq => h q (List.mem_append_left _ hq)))
        (ihe (fun q hq => h q (List.mem_append_right _ hq)))
  | conjunctionIntro d e ihd ihe =>
      exact .conjunctionIntro (ihd (fun q hq => h q (List.mem_append_left _ hq)))
        (ihe (fun q hq => h q (List.mem_append_right _ hq)))
  | equalityElim d e ihd ihe =>
      exact .equalityElim (ihd (fun q hq => h q (List.mem_append_left _ hq)))
        (ihe (fun q hq => h q (List.mem_append_right _ hq)))

noncomputable def PruneDerivation {theory context : List Formula} {p : Formula}
    (d : Derivation theory context p) : Derivation (UsedSources d) context p :=
  RebaseDerivation d (UsedSources d) (fun _ h => h)

theorem UsedSourcesSoundness {D : Type u} [Nonempty D] (mem : D → D → Prop)
    {theory context : List Formula} {p : Formula} (d : Derivation theory context p)
    (model : ModelsTheory mem (UsedSources d)) (v : Nat → D)
    (h : HoldsContext mem v context) : Interpret mem v p :=
  Soundness mem (PruneDerivation d) model v h

theorem UnusedContradictionExcluded :
    UsedSources (Derivation.equalityRefl (theory := [.falsum]) (context := []) 0) = [] := rfl

theorem RepeatedSourceOccurrences (p : Formula) :
    UsedSources (Derivation.conjunctionIntro
      (Derivation.source (p := p) (theory := [p]) (context := []) (by simp))
      (Derivation.source (p := p) (by simp))) = [p, p] := rfl

end Halmos.NaiveSetTheory.Foundation
