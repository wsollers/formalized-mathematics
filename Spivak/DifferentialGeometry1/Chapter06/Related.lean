import Mathlib.Geometry.Manifold.MFDeriv.Basic

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter06
open Function
open scoped Manifold ContDiff
variable {E F L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup L] [NormedSpace ℝ L]
  {H K P : Type*} [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {D : ModelWithCorners ℝ L P}
  {M N Z : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z]
  [ChartedSpace H M] [ChartedSpace K N] [ChartedSpace P Z]

/-- The differential sends the first field to the second along the map. -/
def p205_l03 (f : M → N) (X : ∀ p : M, TangentSpace I p) (Y : ∀ q : N, TangentSpace J q) :=
  ∀ p, mfderiv I J f p (X p) = Y (f p)
abbrev RelatedFields := @p205_l03

/-- Intertwining the actions of fields with pullback on test functions. -/
def p205_l05 {A B : Type*} (P : B → A) (X : A → A) (Y : B → B) := ∀ b, X (P b) = P (Y b)
abbrev RelatedOperators := @p205_l05

/-- Proposition 2 · Existence and uniqueness of the lift as a tangent assignment. -/
theorem p205_l14 (I : ModelWithCorners ℝ E H) {f : M → N} (Y : ∀ q : N, TangentSpace J q)
    (hi : ∀ p, Injective (mfderiv I J f p)) (hr : ∀ p, Y (f p) ∈ Set.range (mfderiv I J f p)) :
    ∃! X : ∀ p : M, TangentSpace I p, RelatedFields f X Y := by
  choose X hX using hr
  exact ⟨X, hX, fun Z hZ => funext fun p => hi p ((hZ p).trans (hX p).symm)⟩
abbrev UniqueLift := @p205_l14

/-- Proposition 3 · Intertwining is preserved by operator commutators. -/
theorem p205_l30 {A B : Type*} [AddCommGroup A] [AddCommGroup B] (P : B →+ A)
    {X X' : A → A} {Y Y' : B → B} (h : RelatedOperators P X Y) (h' : RelatedOperators P X' Y') :
    RelatedOperators P (fun a => X (X' a) - X' (X a)) (fun b => Y (Y' b) - Y' (Y b)) := by
  intro b
  change X (X' (P b)) - X' (X (P b)) = P (Y (Y' b) - Y' (Y b))
  rw [h' b, h b, h (Y' b), h' (Y b), map_sub]
abbrev RelatedCommutators := @p205_l30

end Spivak.DifferentialGeometry1.Chapter06
