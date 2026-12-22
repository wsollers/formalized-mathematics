import Copson.MetricSpaces.Chapter08.InitialValues
import Copson.MetricSpaces.Chapter08.Parameters
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
open Set Filter Topology Function Metric
namespace Copson.MetricSpaces.Chapter08

abbrev p138_l25 (m n : ℕ) := StateVector m × StateVector n → StateVector n
abbrev ImplicitSystem := p138_l25

variable {m n : ℕ} {F : ImplicitSystem m n} {u : StateVector m × StateVector n}
variable {S : Set (StateVector m × StateVector n)}

theorem p139_l02 (m n : ℕ) :
    Module.finrank ℝ (StateVector m × StateVector n) = m + n := by
  simp [Module.finrank_prod, StateVector, p126_l17, finrank_euclideanSpace]
abbrev JointDimension := p139_l02

def p139_l02_euclidean (m n : ℕ) :
    WithLp 2 (StateVector m × StateVector n) ≃ₗᵢ[ℝ] StateVector (m+n) :=
  (((EuclideanSpace.basisFun (Fin m) ℝ).prod
    (EuclideanSpace.basisFun (Fin n) ℝ)).reindex finSumFinEquiv).repr
abbrev EuclideanJointCoordinates := p139_l02_euclidean

theorem p139_l04 (F : ImplicitSystem m n) (u : StateVector m × StateVector n) :
    F u = 0 ↔ ∀ i, F u i = 0 := by
  exact ⟨fun eq i => by rw [eq]; rfl, fun eq => by ext i; exact eq i⟩
abbrev VectorAndComponentZeros := @p139_l04

theorem p139_l07 :
    ContDiffOn ℝ 1 F S ↔ ∀ i, ContDiffOn ℝ 1 (fun p => F p i) S :=
  contDiffOn_piLp 2
abbrev ComponentwiseSmoothSystem := @p139_l07

def p139_l09 (F : ImplicitSystem m n) (u : StateVector m × StateVector n) :=
  fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ (StateVector m) (StateVector n)
abbrev StateJacobian := @p139_l09

theorem p139_l14 (smooth : DifferentiableAt ℝ F u) (zero : F u = 0) :
    let translated := fun p => F (u + p)
    translated 0 = 0 ∧ StateJacobian translated 0 = StateJacobian F u ∧
      ∀ t x, translated (t-u.1, x-u.2) = F (t,x) := by
  intro translated
  refine ⟨by simp [translated, zero], ?_, fun t x => ?_⟩
  · have derivative : HasFDerivAt translated (fderiv ℝ F u) 0 := by
      have outer : HasFDerivAt F (fderiv ℝ F u) (u+0) := by
        simpa only [add_zero] using smooth.hasFDerivAt
      simpa [translated, Function.comp_def] using
        outer.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) (0 : StateVector m × StateVector n)).const_add u)
    unfold StateJacobian p139_l09
    rw [derivative.fderiv]
  · change F (u.1 + (t-u.1), u.2 + (x-u.2)) = _
    simp
abbrev TranslateBaseZero := @p139_l14

def p139_l16 (F : ImplicitSystem m n) (u : StateVector m × StateVector n) :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (StateJacobian F u).toLinearMap
abbrev JacobianMatrix := @p139_l16

theorem p139_l15 (F : ImplicitSystem m n) (u : StateVector m × StateVector n) (i j : Fin n) :
    JacobianMatrix F u i j = StateJacobian F u (PiLp.single 2 j 1) i := by
  rw [JacobianMatrix, p139_l16, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply] <;> rfl
abbrev StatePartialDerivativeEntry := @p139_l15

theorem p139_l17 (F : ImplicitSystem m n) (u : StateVector m × StateVector n) :
    (JacobianMatrix F u).det = (StateJacobian F u).det :=
  LinearMap.det_toMatrix _ _
abbrev JacobianDeterminant := @p139_l17

theorem p139_l18 (regular : (StateJacobian F u).det ≠ 0) : (StateJacobian F u).IsInvertible :=
  ⟨(StateJacobian F u).toContinuousLinearEquivOfDetNeZero regular,
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _⟩
abbrev InvertibleStateDerivative := @p139_l18

def p139_l20 (F : ImplicitSystem m n) (A : StateVector n ≃L[ℝ] StateVector n) :
    ImplicitSystem m n := fun p => A.symm (F p)
abbrev NormalizedSystem := @p139_l20

theorem p139_l21 (A : StateVector n ≃L[ℝ] StateVector n)
    (smooth : DifferentiableAt ℝ F u) :
    StateJacobian (NormalizedSystem F A) u = A.symm.toContinuousLinearMap ∘L StateJacobian F u := by
  unfold StateJacobian p139_l09
  rw [show fderiv ℝ (NormalizedSystem F A) u =
      A.symm.toContinuousLinearMap ∘L fderiv ℝ F u from
    (A.symm.toContinuousLinearMap.hasFDerivAt.comp u smooth.hasFDerivAt).fderiv]
  rfl
abbrev NormalizedJacobian := @p139_l21

theorem p139_l22 (A : StateVector n ≃L[ℝ] StateVector n) (smooth : DifferentiableAt ℝ F u)
    (jacobianEq : A.toContinuousLinearMap = StateJacobian F u) :
    StateJacobian (NormalizedSystem F A) u = ContinuousLinearMap.id ℝ _ ∧
      ∀ p, NormalizedSystem F A p = 0 ↔ F p = 0 := by
  constructor
  · rw [p139_l21 A smooth, ← jacobianEq]
    apply ContinuousLinearMap.ext
    intro v
    exact A.symm_apply_apply v
  · intro p
    simp [NormalizedSystem, p139_l20]
abbrev IdentityJacobianSameZeros := @p139_l22

def p139_l26 (F : ImplicitSystem m n) (x : StateVector n) (t : StateVector m) := x-F (t,x)
abbrev ImplicitIteration := @p139_l26

theorem p139_l27 (F : ImplicitSystem m n) (x : StateVector n) (t : StateVector m) :
    ImplicitIteration F x t = x ↔ F (t,x) = 0 := by simp [ImplicitIteration, p139_l26]
abbrev ImplicitFixedPointCriterion := @p139_l27

theorem p139_l10 (opened : IsOpen S) (inside : u ∈ S)
    (components : ∀ i, ContDiffOn ℝ 1 (fun p => F p i) S)
    (regular : (StateJacobian F u).det ≠ 0) (zero : F u = 0) :
    ∃ (α : StateVector m → StateVector n) (γ δ : ℝ), 0 < γ ∧ 0 < δ ∧ α u.1 = u.2 ∧
      ContDiffOn ℝ 1 α (ball u.1 γ) ∧
      ∀ t ∈ ball u.1 γ, α t ∈ ball u.2 δ ∧ (t,α t) ∈ S ∧ F (t,α t) = 0 ∧
        ∀ x ∈ ball u.2 δ, F (t,x) = 0 ↔ α t = x := by
  have smooth := (p139_l07.mpr components).contDiffAt (opened.mem_nhds inside)
  have invertible := p139_l18 regular
  let α := smooth.implicitFunction one_ne_zero invertible
  have base : α u.1 = u.2 := smooth.implicitFunction_apply_self one_ne_zero invertible
  have graph : ∀ᶠ p in 𝓝 u, p ∈ S ∧ (F p = 0 ↔ α p.1 = p.2) := by
    filter_upwards [opened.mem_nhds inside,
      smooth.eventually_apply_eq_iff_implicitFunction one_ne_zero invertible] with p hp equation
    exact ⟨hp, by simpa only [zero] using equation⟩
  obtain ⟨δ, radius, localGraph⟩ := Metric.mem_nhds_iff.mp graph
  have regularity : ContDiffAt ℝ 1 α u.1 := smooth.contDiffAt_implicitFunction one_ne_zero invertible
  have nearParameter : ∀ᶠ t in 𝓝 u.1, t ∈ ball u.1 δ := ball_mem_nhds _ radius
  have nearState : ∀ᶠ t in 𝓝 u.1, α t ∈ ball u.2 δ :=
    regularity.continuousAt.eventually (show ∀ᶠ x in 𝓝 (α u.1), x ∈ ball u.2 δ by
      rw [base]
      exact ball_mem_nhds _ radius)
  have nearby := nearParameter.and (nearState.and (regularity.eventually (by simp)))
  obtain ⟨γ, width, small⟩ := Metric.mem_nhds_iff.mp nearby
  refine ⟨α, γ, δ, width, radius, base, fun t ht => (small ht).2.2.contDiffWithinAt, ?_⟩
  intro t ht
  have pair (x) (hx : x ∈ ball u.2 δ) : (t,x) ∈ ball u δ :=
    mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt (mem_ball.mp (small ht).1) (mem_ball.mp hx))
  have member := (small ht).2.1
  obtain ⟨valid, solves⟩ := localGraph (pair _ member)
  exact ⟨member, valid, solves.mpr rfl, fun x hx => (localGraph (pair _ hx)).2⟩
abbrev LocalImplicitFunction := @p139_l10

theorem p141_l30 (opened : IsOpen S) (inside : u ∈ S)
    (smooth : ContDiffOn ℝ 1 F S) (regular : (StateJacobian F u).det ≠ 0) :
    ∃ α : StateVector m → StateVector n, α u.1 = u.2 ∧
      (∀ᶠ t in 𝓝 u.1, F (t,α t) = F u) ∧
      HasStrictFDerivAt α (-(StateJacobian F u).inverse ∘L
        (fderiv ℝ F u ∘L ContinuousLinearMap.inl ℝ (StateVector m) (StateVector n))) u.1 ∧
      ContinuousAt (fderiv ℝ α) u.1 := by
  have localSmooth := smooth.contDiffAt (opened.mem_nhds inside)
  have invertible := p139_l18 regular
  exact ⟨_, localSmooth.implicitFunction_apply_self one_ne_zero invertible,
    localSmooth.eventually_apply_implicitFunction one_ne_zero invertible,
    localSmooth.hasStrictFDerivAt_implicitFunction one_ne_zero invertible,
    (localSmooth.contDiffAt_implicitFunction one_ne_zero invertible).continuousAt_fderiv one_ne_zero⟩
abbrev ImplicitDerivativeAndContinuity := @p141_l30

theorem p141_l02 (opened : IsOpen S) (inside : (0,0) ∈ S)
    (smooth : ContDiffOn ℝ 1 F S) (normalized : StateJacobian F (0,0) = ContinuousLinearMap.id ℝ _)
    (zero : F (0,0) = 0) :
    ∃ (α : StateVector m → StateVector n) (γ δ : ℝ), 0 < γ ∧ 0 < δ ∧ α 0 = 0 ∧
      ContinuousOn α (ball 0 γ) ∧ ∀ t ∈ ball 0 γ, α t ∈ ball 0 δ ∧ F (t,α t) = 0 ∧
        ∀ x ∈ ball 0 δ, F (t,x) = 0 ↔ α t = x := by
  have regular : (StateJacobian F (0,0)).det ≠ 0 := by
    rw [normalized]
    change LinearMap.det (LinearMap.id : StateVector n →ₗ[ℝ] StateVector n) ≠ 0
    rw [LinearMap.det_id]
    exact one_ne_zero
  obtain ⟨α, γ, δ, width, radius, base, differentiable, graph⟩ :=
    p139_l10 opened inside (p139_l07.mp smooth) regular zero
  exact ⟨α, γ, δ, width, radius, base, differentiable.continuousOn, fun t ht =>
    ⟨(graph t ht).1, (graph t ht).2.2.1, (graph t ht).2.2.2⟩⟩
abbrev NormalizedImplicitContinuity := @p141_l02

end Copson.MetricSpaces.Chapter08
