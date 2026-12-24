import Zorich.MathematicalAnalysis2.Chapter10.ContinuousTransformationCriterion

namespace Zorich.MathematicalAnalysis2.Chapter10

variable (K : Type*) [NormedField K] {n : ℕ}

-- PDF 74:7–11. Keep the same multilinear maps and select those
-- which are continuous for the product topology.
def p074_l07 (X : Fin n → Type*) (Y : Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
    [NormedAddCommGroup Y] [NormedSpace K Y] : Set (multilinearTransformations K X Y) :=
  {A | Continuous A}

variable (E Y : Type*) [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup Y] [NormedSpace K Y]

-- PDF 74:12–13. The corresponding notation with a single input.
def p074_l12 : Set (E →ₗ[K] Y) := {A | Continuous A}

-- The correspondence of §10.2.1 restricts to these two sets.
-- One direction uses the projection, the other forms the one-tuple.
def continuousOneVariableEquiv :
    ↥(p074_l07 K (fun _ : Fin 1 => E) Y) ≃ ↥(p074_l12 K E Y) := by
  apply Equiv.symm
  apply (p066_l23 K E Y).symm.subtypeEquiv
  intro A
  change Continuous A ↔ Continuous (fun x : Fin 1 → E => A (x 0))
  constructor
  · intro continuous
    exact continuous.comp (continuous_apply (0 : Fin 1))
  intro continuous
  have embed : Continuous (fun x : E => fun _ : Fin 1 => x) :=
    continuous_pi fun _ => continuous_id
  exact continuous.comp embed

abbrev ContinuousMultilinearTransformations := @p074_l07
abbrev ContinuousLinearTransformations := @p074_l12

end Zorich.MathematicalAnalysis2.Chapter10
