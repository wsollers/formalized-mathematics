import Zorich.MathematicalAnalysis2.Chapter10.MultilinearTransformations
import Mathlib.Tactic.FinCases

namespace Zorich.MathematicalAnalysis2.Chapter10

variable (K : Type*) [Field K] {Y : Type*} [AddCommGroup Y] [Module K Y]
  {U : Fin 2 → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
  {V : Fin 3 → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

-- PDF 66:27–28. Write out the two or three separate linearity
-- conditions, allowing different vector spaces in each position.
def bilinearTransformation (A : (∀ i, U i) → Y) : Prop :=
  ∀ x : ∀ i, U i,
    definition_10_2_1 K (fun u : U 0 => A (Function.update x 0 u)) ∧
    definition_10_2_1 K (fun v : U 1 => A (Function.update x 1 v))

def trilinearTransformation (B : (∀ i, V i) → Y) : Prop :=
  ∀ x : ∀ i, V i,
    definition_10_2_1 K (fun u : V 0 => B (Function.update x 0 u)) ∧
    definition_10_2_1 K (fun v : V 1 => B (Function.update x 1 v)) ∧
    definition_10_2_1 K (fun w : V 2 => B (Function.update x 2 w))

-- The displayed tests exhaust exactly the coordinates in Definition 2.
theorem p066_l27 (A : (∀ i, U i) → Y) (B : (∀ i, V i) → Y) :
    (definition_10_2_2 K A ↔ bilinearTransformation K A) ∧
    (definition_10_2_2 K B ↔ trilinearTransformation K B) := by
  constructor
  · refine ⟨fun linear x => ⟨linear x 0, linear x 1⟩, ?_⟩
    intro bilinear x i
    obtain ⟨first,second⟩ := bilinear x
    fin_cases i
    · exact first
    · exact second
  refine ⟨fun linear x => ⟨linear x 0, linear x 1, linear x 2⟩, ?_⟩
  intro trilinear x i
  obtain ⟨first,second,third⟩ := trilinear x
  fin_cases i
  · exact first
  · exact second
  · exact third

abbrev BilinearAndTrilinearMaps := @p066_l27

end Zorich.MathematicalAnalysis2.Chapter10
