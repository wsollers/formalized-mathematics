# Representation

Declarations live under `Lang.UndergraduateAlgebra`. Names starting with a PDF row
refer to unnumbered material. PascalCase abbreviations are direct aliases;
there is no second proof or duplicate coverage credit. Dependencies name
other source records; `mathlib` lists principal reused declarations.
Standalone proofs using only library facts have no local prerequisites.

## Chapter01

Positive counts use `ℕ` with a positivity condition or a shift by one.
Multiplying sums by the positive denominator avoids division in ℤ. Ordinary
inclusion is `⊆`, proper inclusion `⊂`; `Int.ModEq` uses integer remainders.
Division returns the canonical pair together with the characterization of all
solutions. No conjecture is taken as a premise. For open exercises the
inclusive PDF range includes the instructions and any following hints;
separate subparts start at the letter where recoverable. Some OCR rows
interleave neighboring columns, so consult the rendered exercise before
attempting a numerical answer.

## Chapter02

Use bundled homomorphisms `G →* H` and equivalences `G ≃* H`.
`Nat.card` is only interpreted as order for finite groups; the finite-order
witness is positive. For the subgroup chain `K ≤ H ≤ G`, `K.relIndex H`
means the index of K in H. The product has coordinatewise multiplication.

## Chapter03

Rings are unital, not necessarily commutative. `Ideal R` is a left
ideal; quotients require two-sidedness. Lang's integral rings are
commutative domains. `IsField` states the field property without choosing
an inverse operation. The kernel and quotient results in §3 are reused in
exercises 18–19. A fraction field is specified by its universal embedding,
not by exposing a choice of representatives.
