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

section Operations

variable {K} {X : Fin n → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y]

-- PDF 74:14–21. The operations on the ambient multilinear maps
-- are exactly pointwise addition and scalar multiplication.
theorem p074_l14 (A B : multilinearTransformations K X Y) (c : K) (x : ∀ i, X i) :
    (A + B) x = A x + B x ∧ (c • A) x = c • A x :=
  ⟨rfl, rfl⟩

-- PDF 74:22–30. Closure under both operations gives the vector
-- space with precisely the continuous transformations as its elements.
def p074_l22 (K : Type*) [NormedField K] (X : Fin n → Type*) (Y : Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
    [NormedAddCommGroup Y] [NormedSpace K Y] : Submodule K (multilinearTransformations K X Y) where
  carrier := p074_l07 K X Y
  zero_mem' := continuous_const
  add_mem' := by
    intro A B continuousA continuousB
    change Continuous A at continuousA
    change Continuous B at continuousB
    exact continuousA.add continuousB
  smul_mem' := by
    intro c A continuousA
    change Continuous A at continuousA
    exact continuous_const.smul continuousA

abbrev PointwiseTransformationOperations := @p074_l14
abbrev ContinuousTransformationSpace := @p074_l22

end Operations

end Zorich.MathematicalAnalysis2.Chapter10
