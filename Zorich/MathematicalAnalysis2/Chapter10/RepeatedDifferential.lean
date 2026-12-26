import Zorich.MathematicalAnalysis2.Chapter10.HigherPartialCoordinates

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y} {x : X} {k : ℕ}

-- PDF 101:33–35. The exponent counts the equal arguments of the
-- differential. No multiplication on the space of vectors is needed.
def formula_10_68 (n : ℕ) (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain)
    (h : X) : Y :=
  (multilinearDifferential n member).val (fun _ => h)

-- PDF 101:36–42. Substitute the same vector in every slot of
-- the basis expansion. Each factor uses the coordinates of h.
theorem diagonalBasisExpansion (basis : Module.Basis (Fin k) K X) (n : ℕ)
    (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain) (h : X) :
    formula_10_68 n member h =
      ∑ indices : Fin (n + 1) → Fin k,
        (∏ j, basis.equivFun h (indices j)) •
          (multilinearDifferential n member).val (fun j => basis (indices j)) :=
  (p101_l18 basis n member (fun _ => h)).2

-- With the real directional derivatives of §10.5.2 the coefficients
-- are precisely the corresponding indexed partial derivatives.
theorem p101_l36 {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set X} {f : X → Y} {x : X}
    (basis : Module.Basis (Fin k) ℝ X) (n : ℕ)
    (member : x ∈ (definition_10_5_1 ℝ U f (n + 1)).domain) (h : X) :
    formula_10_68 n member h =
      ∑ indices : Fin (n + 1) → Fin k,
        (∏ j, basis.equivFun h (indices j)) • indexedPartial U f basis indices x :=
  p101_l25_corrected basis n member (fun _ => h)

abbrev RepeatedDifferentialValue := @formula_10_68
abbrev DiagonalPartialExpansion := @p101_l36

end
end Zorich.MathematicalAnalysis2.Chapter10
