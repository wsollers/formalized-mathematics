import Mathlib.Analysis.Distribution.Support

noncomputable section
namespace Dieudonne.TreatiseOnAnalysis3.Chapter17
open TopologicalSpace Distribution Filter LineDeriv
open scoped Distributions Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Opens E}

/-- 17.3.1 · Real scalar tests of arbitrary differentiability order on a model open set. -/
abbrev p259_l12 (U : Opens E) (r : ℕ∞) := TestFunction U ℝ r
abbrev ScalarTest := @p259_l12

/-- 17.3.1 · Real distributions on a Euclidean open set, of order bounded by r. -/
abbrev p259_l28 (U : Opens E) (r : ℕ∞) := Distribution U ℝ r
abbrev ScalarDistribution := @p259_l28

/-- 17.3.3 · Scalar point-current evaluation, including order zero. -/
theorem p260_l19 (x : E) {r : ℕ∞} (φ : 𝓓^{r}(U, ℝ)) : Distribution.delta x φ = φ x :=
  Distribution.delta_apply x φ
abbrev DiracEvaluation := @p260_l19

/-- 17.4.3 · Closed support in a full model space. -/
abbrev p263_l11 (T : 𝓓'((⊤ : Opens E), ℝ)) := dsupport T
abbrev DistributionSupport := @p263_l11

/-- 17.4.3 · Every open neighborhood must carry a test on which the functional is nonzero. -/
theorem p263_l12 (T : 𝓓'((⊤ : Opens E), ℝ)) (x : E) :
    x ∈ dsupport T ↔ ∀ s, x ∈ s → IsOpen s → ∃ φ : 𝓓((⊤ : Opens E), ℝ), tsupport φ ⊆ s ∧ T φ ≠ 0 :=
  mem_dsupport_iff_forall_exists_ne x
abbrev SupportCriterion := @p263_l12

/-- 17.4.3 · Point mass on a finite-dimensional full model. -/
theorem p263_l15 [FiniteDimensional ℝ E] (a : E) :
    dsupport (Distribution.delta a : 𝓓'((⊤ : Opens E), ℝ)) = {a} :=
  dsupport_delta a (show a ∈ (⊤ : Opens E) from trivial)
abbrev DiracSupport := @p263_l15

/-- 17.5.5 · First directional derivative by transposition, with a minus sign. -/
theorem p268_l24 (T : 𝓓'(U, ℝ)) (φ : 𝓓(U, ℝ)) (v : E) : ∂_{v} T φ = -T (∂_{v} φ) := by
  rw [Distribution.lineDerivOp_apply_apply, map_neg]
abbrev DistributionDerivative := @p268_l24

/-- 17.5.6 · First directional derivative of a point mass acts by negative derivative evaluation. -/
theorem p269_l36 (a v : E) (φ : 𝓓(U, ℝ)) :
    ∂_{v} (Distribution.delta a : 𝓓'(U, ℝ)) φ = -(∂_{v} φ) a := by
  rw [DistributionDerivative, Distribution.delta_apply]
abbrev DiracDerivative := @p269_l36

/-- 17.5.7 · Closed positive half-line, including zero. -/
abbrev p270_l22 : ℝ → ℝ := (Set.Ici 0).indicator (fun _ => 1)
abbrev Heaviside := @p270_l22

/-- 17.6.2 · Positivity on real tests. -/
def p276_l34 (T : 𝓓'(U, ℝ)) : Prop := ∀ φ : 𝓓(U, ℝ), (∀ x, 0 ≤ φ x) → 0 ≤ T φ
abbrev PositiveFunctional := @p276_l34

/-- 17.6.2 · Point evaluation is positive. -/
theorem p276_l34_dirac (U : Opens E) (a : E) : PositiveFunctional (Distribution.delta a : 𝓓'(U, ℝ)) :=
  fun φ h => h a
abbrev PositivePointMass := @p276_l34_dirac

/-- 17.7.1 · Compactness of the support on a full model. -/
abbrev p277_l10 (T : 𝓓'((⊤ : Opens E), ℝ)) := IsCompact (DistributionSupport T)
abbrev CompactDistributionSupport := @p277_l10

/-- 17.7.3 · A point mass has compact support. -/
theorem p279_l12 [FiniteDimensional ℝ E] (a : E) :
    CompactDistributionSupport (Distribution.delta a : 𝓓'((⊤ : Opens E), ℝ)) := by
  change IsCompact (dsupport (Distribution.delta a : 𝓓'((⊤ : Opens E), ℝ)))
  rw [DiracSupport]
  exact isCompact_singleton
abbrev PointMassCompact := @p279_l12

/-- 17.8.1 · Weak convergence tests every fixed test function separately. -/
def p280_l16 {α : Type*} (l : Filter α) (S : α → 𝓓'(U, ℝ)) (T : 𝓓'(U, ℝ)) :=
  ∀ φ : 𝓓(U, ℝ), Tendsto (fun i => S i φ) l (𝓝 (T φ))
abbrev WeakLimit := @p280_l16

/-- 17.8 · Differentiation preserves weak limits by transposition. -/
theorem p280_l35 {α : Type*} {l : Filter α} {S : α → 𝓓'(U, ℝ)} {T : 𝓓'(U, ℝ)}
    (h : WeakLimit l S T) (v : E) : WeakLimit l (fun i => ∂_{v} (S i)) (∂_{v} T) := by
  intro φ
  simp only [DistributionDerivative]
  exact (h (∂_{v} φ)).neg
abbrev WeakDerivativeContinuity := @p280_l35

end Dieudonne.TreatiseOnAnalysis3.Chapter17
