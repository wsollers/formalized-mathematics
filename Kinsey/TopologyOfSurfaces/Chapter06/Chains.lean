import Kinsey.TopologyOfSurfaces.Chapter05.Moves
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section

open Chapter05

theorem figure_6_1 :
    Classes [(0,3),(1,2),(1,0),(2,3)] ![0,0,0,0] ∧
    Classes [(0,2),(1,3),(1,0),(2,3)] ![0,0,0,0] ∧
    (squareCensus ![0,1,0,1] ![0,0,0,0]).chi = 0 ∧
    euler 2 0 0 = euler 2 1 1 ∧ ¬ Nonempty (Bool ≃ₜ Chapter02.UnitTwoSphere) :=
  ⟨exercise_5_7_torus.2.1,exercise_5_7_klein.2.1,exercise_5_7_torus.2.2,
    figure_5_22_points.1.trans figure_5_15.symm,figure_5_22_points.2⟩
abbrev TwoEulerCollisions := figure_6_1

variable {I V E F : Type}

/-- Orient each *identified* edge once relative to a reference arrow,
and each polygon once relative to a reference traversal. -/
abbrev definition_6_1 (E F : Type) := (E → Bool) × (F → Bool)
abbrev Directions := definition_6_1

open Classical in
theorem p124_l24 [Fintype E] [Fintype F] :
    Fintype.card (Directions E F) = 2 ^ (Fintype.card E + Fintype.card F) := by
  simp [Directions,definition_6_1,Fintype.card_fun,pow_add]
abbrev IndependentOrientations := @p124_l24

abbrev definition_6_2 (I : Type) := I →₀ ℤ
abbrev Chain := definition_6_2

def atom (i : I) : Chain I := Finsupp.single i 1

theorem p125_l03 (i : I) : (0 : ℤ) • atom i = 0 ∧ atom i ≠ 0 := by
  simp [atom]
abbrev EmptyAndUnitChains := @p125_l03

theorem definition_6_3 (x y : Chain I) (i : I) : (x + y) i = x i + y i := rfl
abbrev AdditionByCell := @definition_6_3

theorem p126_l02 (A B C : Chain I) :
    (B - (3 : ℤ) • C) + (A + B + C) = A + (2 : ℤ) • B - (2 : ℤ) • C := by abel
abbrev CollectChainTerms := @p126_l02

theorem theorem_6_4 (x y z : Chain I) :
    x + y = y + x ∧ x + (y + z) = x + y + z ∧ x + 0 = x ∧
    x + -x = x - x ∧ x - x = 0 :=
  ⟨add_comm _ _,(add_assoc _ _ _).symm,add_zero _,(sub_eq_add_neg _ _).symm,sub_self _⟩
abbrev ChainGroupLaws := @theorem_6_4

theorem exercise_6_1 (x y z : Chain I) :
    x + y = y + x ∧ x + (y + z) = x + y + z ∧ x + 0 = x ∧
    x + -x = x - x ∧ x - x = 0 := theorem_6_4 x y z
abbrev ChainArithmeticProof := @exercise_6_1

abbrev definition_6_5 (cells : ℕ → Type) (k : ℕ) := Chain (cells k)
abbrev ChainGroup := definition_6_5

def p126_l17 [Fintype I] : Chain I ≃ₗ[ℤ] (Fin (Fintype.card I) → ℤ) :=
  (Finsupp.domLCongr (Fintype.equivFin I)).trans (Finsupp.linearEquivFunOnFinite ℤ ℤ _)
abbrev FiniteChainCoordinates := @p126_l17

def p124_l12 : Chain (Fin 2) ≃ₗ[ℤ] ℤ × ℤ :=
  (Finsupp.linearEquivFunOnFinite ℤ ℤ _).trans (LinearEquiv.finTwoArrow ℤ ℤ)
abbrev TwoLoopCoordinates := p124_l12

theorem p124_l07 (m n : ℤ) :
    TwoLoopCoordinates (m • atom 0 + n • atom 1) = (m,n) := by
  change ((m • atom (0 : Fin 2) + n • atom 1) 0,
    (m • atom (0 : Fin 2) + n • atom 1) 1) = (m,n)
  simp [atom,Finsupp.single_apply]
abbrev SignedLoopTrips := p124_l07

def figure_6_4 :
    List (Chain (Fin 6)) × List (Chain (Fin 4)) × List (Chain (Fin 2)) :=
  let a := atom (0 : Fin 6)
  let b := atom (1 : Fin 6)
  let c := atom (2 : Fin 6)
  let f := atom (5 : Fin 6)
  let σ := atom (0 : Fin 4)
  let τ := atom (1 : Fin 4)
  let ρ := atom (2 : Fin 4)
  let P := atom (0 : Fin 2)
  let Q := atom (1 : Fin 2)
  ([(2 : ℤ) • a,-b,b+c,(2 : ℤ) • a-b+(3 : ℤ) • c,
    (2 : ℤ) • a-b+(3 : ℤ) • c-(4 : ℤ) • f],
   [(-2 : ℤ) • σ,τ-(3 : ℤ) • ρ,σ+τ+ρ],
   [(2 : ℤ) • P,(0 : ℤ) • P,-P,P+Q,(3 : ℤ) • P-(2 : ℤ) • Q])
abbrev SubdividedSquareChains := figure_6_4

def oneCoordinate : Chain Unit ≃ₗ[ℤ] ℤ :=
  (Finsupp.linearEquivFunOnFinite ℤ ℤ _).trans (LinearEquiv.funUnique Unit ℤ ℤ)

def figure_6_5 :
    (Chain Unit ≃ₗ[ℤ] ℤ) × (Chain Unit ≃ₗ[ℤ] ℤ) × (Chain (Fin 2) ≃ₗ[ℤ] ℤ × ℤ) :=
  (oneCoordinate,oneCoordinate,TwoLoopCoordinates)
abbrev BigonCoordinates := figure_6_5

theorem p134_l17 : ¬ Nonempty (Chain (Fin 2) ≃ₗ[ℤ] Chain (Fin 6)) := by
  rintro ⟨e⟩
  have h := e.finrank_eq
  simp [Chain,definition_6_2] at h
abbrev SubdivisionChangesEdgeGroup := p134_l17

end
end Kinsey.TopologyOfSurfaces.Chapter06
