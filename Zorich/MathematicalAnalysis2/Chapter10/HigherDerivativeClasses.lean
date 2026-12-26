import Zorich.MathematicalAnalysis2.Chapter10.ContinuousDifferentialsByOrder

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X}

-- PDF 102:59–61. A member of C⁽ⁿ⁾(U,Y) is a mapping on U.
-- As in §10.4 we use a representative on X for its increments.
-- The zero-order mapping is the original one.
def p102_l59 (K : Type*) [RCLike K] [NormedSpace K X] [NormedSpace K Y]
    (domain : IsOpen U) (n : ℕ) : Set (U → Y) :=
  {φ | ∃ f : X → Y, formula_10_58 domain f = φ ∧ ∀ j ≤ n, continuousOrder K U f j}

-- Every lower derivative is continuous by existence of the next
-- derivative. Uniqueness on U lets us use any representative.
theorem memHigherDerivativeClass (domain : IsOpen U) (f : X → Y) (n : ℕ) :
    formula_10_58 domain f ∈ p102_l59 K domain n ↔ continuousOrder K U f n := by
  constructor
  · rintro ⟨g, same, allOrders⟩
    have stages := (continuousOrder_iff_stages domain n).mp (allOrders n le_rfl)
    apply (continuousOrder_iff_stages domain n).mpr
    exact stages.congr domain (fun x member => congrFun same ⟨x, member⟩)
  intro top
  have stages := (continuousOrder_iff_stages domain n).mp top
  exact ⟨f, rfl, fun j order => (continuousOrder_iff_stages domain j).mpr
    (stages.lower order)⟩

-- At order zero the condition is just continuity of the map on U.
theorem zeroDerivativeClass (K : Type*) [RCLike K] [NormedSpace K X] [NormedSpace K Y]
    (domain : IsOpen U) (φ : U → Y) :
    φ ∈ p102_l59 K domain 0 ↔ Continuous φ := by
  classical
  let f := fun x => if member : x ∈ U then φ ⟨x, member⟩ else 0
  have restrict : formula_10_58 domain f = φ := by
    funext x
    simp [formula_10_58, formula_10_50, f, x.property]
  rw [← restrict, memHigherDerivativeClass, continuousOrder_iff_stages domain, continuousStages]
  exact continuousOn_iff_continuous_restrict

-- At order one the class agrees with the original C¹(U,Y).
theorem firstDerivativeClass (K : Type*) [RCLike K] [NormedSpace K X] [NormedSpace K Y]
    (domain : IsOpen U) : p102_l59 K (Y := Y) domain 1 = p093_l15 K domain := by
  ext φ
  constructor
  · rintro ⟨f, same, allOrders⟩
    exact ⟨f, same, (firstContinuousStage domain).mp
      ((continuousOrder_iff_stages domain 1).mp (allOrders 1 le_rfl))⟩
  rintro ⟨f, same, regular⟩
  rw [← same]
  exact (memHigherDerivativeClass domain f 1).mpr
    ((continuousOrder_iff_stages domain 1).mpr ((firstContinuousStage domain).mpr regular))

abbrev MappingsWithContinuousDerivatives := @p102_l59

end
end Zorich.MathematicalAnalysis2.Chapter10
