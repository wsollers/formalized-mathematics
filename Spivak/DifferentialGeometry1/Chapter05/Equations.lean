import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter05
open Set Function
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An autonomous solution in model coordinates on a time interval. -/
def p151_l14 (F : E → E) (c : ℝ → E) (J : Set ℝ) : Prop := ∀ t ∈ J, HasDerivAt c (F (c t)) t
abbrev IntegralCurve := @p151_l14

/-- Theorem 1 · Every contraction on a nonempty complete metric space has a unique fixed point. -/
theorem p154_l09 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {f : X → X} {k : ℝ≥0}
    (h : ContractingWith k f) : ∃! x, f x = x :=
  ⟨ContractingWith.fixedPoint f h, h.fixedPoint_isFixedPt, fun _ hx => h.fixedPoint_unique hx⟩
abbrev ContractionPrinciple := @p154_l09

/-- Theorem 2 · Local existence for a C¹ field on a complete model. -/
theorem p156_l02 [CompleteSpace E] {F : E → E} {x : E} (h : ContDiffAt ℝ 1 F x) (t₀ : ℝ) :
    ∃ c : ℝ → E, c t₀ = x ∧ ∃ ε > (0 : ℝ), IntegralCurve F c (Ioo (t₀ - ε) (t₀ + ε)) :=
  h.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
abbrev LocalIntegralCurve := @p156_l02

/-- Theorem 3 · Corrected coincidence time; uniform Lipschitz case. -/
theorem p158_l09 {F : E → E} {U : Set E} {c d : ℝ → E} {a b t₀ : ℝ} {k : ℝ≥0}
    (h : LipschitzOnWith k F U) (ht : t₀ ∈ Ioo a b)
    (hc : IntegralCurve F c (Ioo a b)) (hd : IntegralCurve F d (Ioo a b))
    (hcu : MapsTo c (Ioo a b) U) (hdu : MapsTo d (Ioo a b) U) (he : c t₀ = d t₀) :
    EqOn c d (Ioo a b) :=
  ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => U) (fun _ _ => h) ht
    (fun t ht => ⟨hc t ht, hcu ht⟩) (fun t ht => ⟨hd t ht, hdu ht⟩) he
abbrev UniquenessAtMeetingTime := @p158_l09

/-- Algebraic laws of a global one-parameter group acting on points. -/
def p163_l02 {M : Type*} (φ : ℝ → M → M) : Prop :=
  (∀ p, φ 0 p = p) ∧ ∀ t s p, φ (t + s) p = φ t (φ s p)
abbrev FlowLaws := @p163_l02

/-- Time reversal inverts each time map. -/
theorem p163_l02_inv {M : Type*} {φ : ℝ → M → M} (h : FlowLaws φ) (t : ℝ) : LeftInverse (φ (-t)) (φ t) := by
  intro p
  rw [← h.2, neg_add_cancel, h.1]
abbrev NegativeTimeInverse := @p163_l02_inv

/-- The time maps commute. -/
theorem p163_l02_comm {M : Type*} {φ : ℝ → M → M} (h : FlowLaws φ) (t s : ℝ) (p : M) :
    φ t (φ s p) = φ s (φ t p) := by rw [← h.2, ← h.2, add_comm]
abbrev TimesCommute := @p163_l02_comm

/-- Adjoin the clock as an additional dependent variable. -/
def p179_l19 (F : ℝ → E → E) (z : ℝ × E) : ℝ × E := (1, F z.1 z.2)
abbrev AutonomousExtension := @p179_l19

end Spivak.DifferentialGeometry1.Chapter05
