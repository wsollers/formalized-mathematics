import Copson.MetricSpaces.Chapter08.Implicit
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

noncomputable section
open Matrix Set Filter Topology
namespace Copson.MetricSpaces.Chapter08

variable {m n : ℕ} {F : ImplicitSystem m n}

def segmentPoint (u d : StateVector m × StateVector n) (r : ℝ) := u + r • d

theorem p141_l06 (u d : StateVector m × StateVector n)
    (left : F u = 0) (right : F (u+d) = 0) :
    F (segmentPoint u d 0) = 0 ∧ F (segmentPoint u d 1) = 0 := by
  simp [segmentPoint, left, right]
abbrev IncrementEndpoints := @p141_l06

theorem p141_l10 (u d : StateVector m × StateVector n)
    (left : F u = 0) (right : F (u+d) = 0)
    (smooth : ∀ r ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ F (segmentPoint u d r)) :
    ∃ τ : Fin n → ℝ, ∀ i, τ i ∈ Ioo (0 : ℝ) 1 ∧ fderiv ℝ F (segmentPoint u d (τ i)) d i = 0 := by
  have row (i : Fin n) : ∃ r ∈ Ioo (0 : ℝ) 1, fderiv ℝ F (segmentPoint u d r) d i = 0 := by
    let g := fun r => F (segmentPoint u d r) i
    have derivative (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
        HasDerivAt g (fderiv ℝ F (segmentPoint u d r) d i) r := by
      have line : HasDerivAt (segmentPoint u d) d r := by
        simpa only [one_smul] using! ((hasDerivAt_id' r).smul_const d).const_add u
      exact (PiLp.proj 2 (fun _ : Fin n => ℝ) i (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt r
        ((smooth r hr).hasFDerivAt.comp_hasDerivAt r line)
    apply exists_hasDerivAt_eq_zero (f := g) zero_lt_one
      (fun r hr => (derivative r hr).continuousAt.continuousWithinAt)
    · simp [g, segmentPoint, left, right]
    · exact fun r hr => derivative r (Ioo_subset_Icc_self hr)
  exact Classical.skolem.mp row
abbrev RowwiseRolleParameters := @p141_l10

theorem p141_l14 (p : StateVector m × StateVector n) (dt : StateVector m) (dx : StateVector n)
    (i : Fin n) (zero : fderiv ℝ F p (dt,dx) i = 0) :
    StateJacobian F p dx i + fderiv ℝ F p (dt,0) i = 0 := by
  change fderiv ℝ F p (0,dx) i + fderiv ℝ F p (dt,0) i = _
  have split : (dt,dx) = ((0,dx) : StateVector m × StateVector n) + (dt,0) := by simp
  rw [split, map_add] at zero
  exact zero
abbrev SplitRowIncrement := @p141_l14

def p141_l17 {P : Type*} (A : P → Matrix (Fin n) (Fin n) ℝ) (points : Fin n → P) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => A (points i) i j
abbrev MixedRows := @p141_l17

theorem p141_l19 {P : Type*} [TopologicalSpace P] {A : P → Matrix (Fin n) (Fin n) ℝ}
    (regular : Continuous A) : Continuous (fun points => (MixedRows A points).det) := by
  apply Continuous.matrix_det
  exact continuous_matrix fun i j => (regular.comp (continuous_apply i)).matrix_elem i j
abbrev MixedDeterminantContinuity := @p141_l19

theorem p141_l19_system {S : Set (StateVector m × StateVector n)}
    (opened : IsOpen S) (smooth : ContDiffOn ℝ 1 F S) :
    Continuous (fun points : Fin n → S =>
      (MixedRows (fun u : S => JacobianMatrix F u) points).det) := by
  apply p141_l19
  apply continuous_matrix
  intro i j
  simp_rw [p139_l15]
  have derivative : Continuous (fun u : S => fderiv ℝ F u) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact ((smooth.contDiffAt (opened.mem_nhds u.property)).continuousAt_fderiv one_ne_zero).comp
      continuous_subtype_val.continuousAt
  have column : Continuous (fun u : S => StateJacobian F u (PiLp.single 2 j 1)) :=
    derivative.clm_apply (continuous_const
      (y := ((0, PiLp.single 2 j (1 : ℝ)) : StateVector m × StateVector n)))
  exact (PiLp.proj 2 (fun _ : Fin n => ℝ) i (𝕜 := ℝ)).continuous.comp column
abbrev MixedJacobianDeterminantOnOpenSet := @p141_l19_system

theorem p141_l21 {P : Type*} [TopologicalSpace P] {A : P → Matrix (Fin n) (Fin n) ℝ}
    (regular : Continuous A) {p : P} (base : A p = 1) :
    (MixedRows A (fun _ => p)).det = 1 ∧
      ∀ᶠ points in 𝓝 (fun _ : Fin n => p), 1/2 < (MixedRows A points).det := by
  have value : (MixedRows A (fun _ => p)).det = 1 := by
    have same : MixedRows A (fun _ => p) = A p := by ext i j; rfl
    rw [same, base, det_one]
  have lower : 1/2 < (MixedRows A (fun _ => p)).det := by rw [value]; norm_num
  exact ⟨value, (p141_l19 regular).continuousAt.eventually (lt_mem_nhds lower)⟩
abbrev MixedDeterminantBoundedAwayFromZero := @p141_l21

theorem p141_l24 (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (dx : Fin n → ℝ) (dt : Fin m → ℝ) (nonzero : A.det ≠ 0)
    (equations : A *ᵥ dx + B *ᵥ dt = 0) :
    dx = (-(A⁻¹ * B)) *ᵥ dt := by
  have equal := congrArg (fun v => A⁻¹ *ᵥ v) equations
  simp only [mulVec_add, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr nonzero),
    one_mulVec, mulVec_zero] at equal
  rw [neg_mulVec]
  exact eq_neg_of_add_eq_zero_left equal
abbrev SolveFiniteIncrementSystem := @p141_l24

theorem p141_l28 (C : Matrix (Fin n) (Fin m) ℝ) (dx : Fin n → ℝ) (dt : Fin m → ℝ)
    (equation : dx = C *ᵥ dt) (i : Fin n) (j : Fin m)
    (nonzero : dt j ≠ 0) (only : ∀ k, k ≠ j → dt k = 0) : dx i / dt j = C i j := by
  rw [equation, div_eq_iff nonzero]
  change ∑ k, C i k * dt k = _
  exact Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
    (fun k _ different => by rw [only k different, mul_zero])
abbrev SingleParameterIncrementQuotient := @p141_l28

theorem p141_l26_counterexample {jump : ℝ} (nonzero : jump ≠ 0) :
    let choose := fun h : ℝ => if h ≤ jump then (1:ℝ)/3 else 2/3
    let coefficient := fun h => h*choose h
    let equation := fun (x t s : ℝ) => x - t*s
    (∀ h, choose h ∈ Ioo (0 : ℝ) 1 ∧
      equation 0 h 0 = 0 ∧
      HasDerivAt (fun r => equation 0 (h*r) 0) 0 (choose h) ∧
      HasDerivAt (fun s => equation 0 (h * choose h) s) (-coefficient h) 0 ∧
      HasDerivAt (fun x => equation x (h * choose h) 0) 1 0) ∧
      ¬ ContinuousAt coefficient jump := by
  intro choose coefficient equation
  constructor
  · intro h
    refine ⟨by unfold choose; split_ifs <;> norm_num, by simp [equation], ?_, ?_, ?_⟩
    · simpa [equation] using hasDerivAt_const (choose h) (0 : ℝ)
    · simpa [equation, coefficient] using
        (((hasDerivAt_id' (0 : ℝ)).const_mul (h * choose h)).const_sub 0)
    · simpa [equation] using hasDerivAt_id' (0 : ℝ)
  · intro regular
    have same : coefficient =ᶠ[𝓝[>] jump] fun h => h*(2/3) := by
      filter_upwards [self_mem_nhdsWithin] with h larger
      simp [coefficient, choose, not_le.mpr (show jump < h from larger)]
    have right : Continuous (fun h : ℝ => h*(2/3)) := continuous_id.mul continuous_const
    have equal := tendsto_nhds_unique
      (regular.continuousWithinAt (s := Ioi jump)).tendsto
      ((right.continuousWithinAt (x := jump) (s := Ioi jump)).tendsto.congr' same.symm)
    simp only [coefficient, choose, le_refl, if_true] at equal
    exact nonzero (by linarith)
abbrev ArbitraryRolleSelectionCanJump := @p141_l26_counterexample

-- Limits only, no continuity, because of Errata Copson-055.
theorem p141_l26_corrected (choose : ℝ → ℝ) (inside : ∀ h, choose h ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun h => h * choose h) (𝓝 0) (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq, sub_zero, abs_mul]
  exact squeeze_zero (fun _ => by positivity)
    (fun h => mul_le_of_le_one_right (abs_nonneg h)
      (by rw [abs_of_pos (inside h).1]; exact (inside h).2.le))
    (by simpa using (continuous_abs.tendsto (0 : ℝ)))
abbrev ShrinkingIncrementControlsAnySelector := p141_l26_corrected

theorem p141_l30_limit {P : Type*} [TopologicalSpace P]
    {A : P → Matrix (Fin n) (Fin n) ℝ} {B : P → Matrix (Fin n) (Fin m) ℝ}
    (regularA : Continuous A) (regularB : Continuous B)
    {p : P} (nonzero : (A p).det ≠ 0)
    {points : ℝ → Fin n → P} (approach : ∀ i, Tendsto (fun h => points h i) (𝓝 0) (𝓝 p)) :
    let C := fun q : Fin n → P =>
      -((MixedRows A q)⁻¹ * (Matrix.of fun i j => B (q i) i j))
    Tendsto (fun h => C (points h)) (𝓝 0) (𝓝 (-((A p)⁻¹ * B p))) := by
  intro C
  let base := fun _ : Fin n => p
  let rowsB := fun q : Fin n → P => Matrix.of fun i j => B (q i) i j
  have joint : Tendsto points (𝓝 0) (𝓝 base) := tendsto_pi_nhds.mpr approach
  have left : Continuous (MixedRows A) :=
    continuous_matrix fun i j => (regularA.comp (continuous_apply i)).matrix_elem i j
  have right : Continuous rowsB :=
    continuous_matrix fun i j => (regularB.comp (continuous_apply i)).matrix_elem i j
  have limitA : Tendsto (fun h => MixedRows A (points h)) (𝓝 0) (𝓝 (A p)) := by
    have atBase : MixedRows A base = A p := by ext i j; rfl
    simpa only [Function.comp_def, atBase] using (left.tendsto base).comp joint
  have limitB : Tendsto (fun h => rowsB (points h)) (𝓝 0) (𝓝 (B p)) := by
    have atBase : rowsB base = B p := by ext i j; rfl
    simpa only [Function.comp_def, atBase] using (right.tendsto base).comp joint
  have inverse := (continuousAt_matrix_inv (A p)
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ nonzero)).tendsto.comp limitA
  have multiply : Continuous (fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ =>
      q.1 * q.2) := continuous_fst.matrix_mul continuous_snd
  exact ((multiply.tendsto _).comp (inverse.prodMk_nhds limitB)).neg
abbrev LimitOfSelectedIncrementCoefficients := @p141_l30_limit

end Copson.MetricSpaces.Chapter08
