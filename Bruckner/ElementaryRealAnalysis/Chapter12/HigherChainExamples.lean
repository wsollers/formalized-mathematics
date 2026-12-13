import Bruckner.ElementaryRealAnalysis.Chapter12.HigherChain

/-! §12.5.7, Examples 12.37 and 12.38. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 HigherChainProof Filter
open scoped Topology

namespace HigherChainProof

abbrev powerPath (k : ℕ) (s : ℝ) := s ^ k

theorem powerPathSecond (k : ℕ) (t : ℝ) :
    HasDerivAt (deriv (powerPath k)) ((k : ℝ) * ((k - 1 : ℕ) * t ^ (k - 1 - 1))) t := by
  have h : deriv (powerPath k) = fun s : ℝ => (k : ℝ) * s ^ (k - 1) :=
    funext fun s => (hasDerivAt_pow k s).deriv
  rw [h]
  exact (hasDerivAt_pow (k - 1) t).const_mul _

theorem squareCubeRows :
    Partial SquareTimesCube 0 = (fun p : Rn 2 => 2 * p 0 * p 1 ^ 3) ∧
    Partial SquareTimesCube 1 = (fun p : Rn 2 => p 0 ^ 2 * (3 * p 1 ^ 2)) := by
  constructor
  · funext p
    simpa [SquareTimesCube, p748_l22] using
      p713_l18 (partMul (partPow (coordPart p 0 0) 2) (partPow (coordPart p 1 0) 3))
  · funext p
    simpa [SquareTimesCube, p748_l22] using
      p713_l18 (partMul (partPow (coordPart p 0 1) 2) (partPow (coordPart p 1 1) 3))

theorem squareCubeMixed (p : Rn 2) :
    D₂ SquareTimesCube 0 1 p = D₂ SquareTimesCube 1 0 p := by
  unfold D₂
  rw [squareCubeRows.1, squareCubeRows.2]
  rw [p713_l18 (partMul (partMul (partConst p 1 2) (coordPart p 0 1))
    (partPow (coordPart p 1 1) 3))]
  rw [p713_l18 (partMul (partPow (coordPart p 0 0) 2)
    (partMul (partConst p 0 3) (partPow (coordPart p 1 0) 2)))]
  norm_num <;> ring

end HigherChainProof

theorem p769_l14 (t : ℝ) :
    let z := SquareTimesCube ∘ PlaneTrajectory (powerPath 4) (powerPath 5)
    z t = t ^ 23 ∧ HasDerivAt (deriv z) (506 * t ^ 21) t := by
  intro z
  have hz : z = powerPath 23 := by
    funext s
    change (s ^ 4) ^ 2 * (s ^ 5) ^ 3 = s ^ 23
    ring
  rw [hz]
  exact ⟨rfl, (powerPathSecond 23 t).congr_deriv (by norm_num <;> ring)⟩

abbrev DirectAccelerationOfThePowerCurve := p769_l14

theorem example_12_37 (t : ℝ) :
    let x := powerPath 4
    let y := powerPath 5
    HasDerivAt (deriv (SquareTimesCube ∘ PlaneTrajectory x y))
      (formula74 SquareTimesCube x y t) t ∧
    formula74 SquareTimesCube x y t = 506 * t ^ 21 := by
  intro x y
  have h : Motion SquareTimesCube x y t := by
    refine ⟨Eventually.of_forall fun s => ⟨(hasDerivAt_pow 4 s).differentiableAt,
      (hasDerivAt_pow 5 s).differentiableAt, ?_⟩,
      (powerPathSecond 4 t).differentiableAt, (powerPathSecond 5 t).differentiableAt⟩
    exact ((coordDiff 0 (PlaneTrajectory x y s)).pow 2).mul
      ((coordDiff 1 (PlaneTrajectory x y s)).pow 3)
  have hr (i : Fin 2) : DifferentiableAt ℝ (Partial SquareTimesCube i) (PlaneTrajectory x y t) := by
    have X := coordDiff 0 (PlaneTrajectory x y t)
    have Y := coordDiff 1 (PlaneTrajectory x y t)
    fin_cases i
    · change DifferentiableAt ℝ (Partial SquareTimesCube 0) _
      rw [squareCubeRows.1]; exact (X.const_mul 2).mul (Y.pow 3)
    · change DifferentiableAt ℝ (Partial SquareTimesCube 1) _
      rw [squareCubeRows.2]; exact (X.pow 2).mul ((Y.pow 2).const_mul 3)
  have H := symmetric_rule h hr (squareCubeMixed _)
  exact ⟨H, H.unique (p769_l14 t).2⟩

abbrev PowerCurveAccelerationByTheSecondChainRule := example_12_37

def p769_l17 (c : ℝ) (f : Rn 2 → ℝ) (p : Rn 2) : Prop :=
  (∃ a, HasSecondPartialAt f 0 0 p a) ∧ (∃ b, HasSecondPartialAt f 1 1 p b) ∧
    c ^ 2 * D₂ f 0 0 p = D₂ f 1 1 p

abbrev OneDimensionalWaveEquationAt := p769_l17

abbrev p769_l23 (c : ℝ) (p : Rn 2) := p 0 + c * p 1

abbrev TravellingWavePhase := p769_l23

theorem p769_l35 (c : ℝ) (p : Rn 2) {g : ℝ → ℝ}
    (h : DifferentiableAt ℝ g (TravellingWavePhase c p)) :
    let u := TravellingWavePhase c
    HasPartialAt u 0 p 1 ∧ HasPartialAt u 1 p c ∧
    HasPartialAt (g ∘ u) 0 p (deriv g (u p)) ∧
    HasPartialAt (g ∘ u) 1 p (c * deriv g (u p)) := by
  intro u
  have h₀ : HasPartialAt u 0 p 1 := by
    simpa [u, TravellingWavePhase, p769_l23] using
      partAdd (coordPart p 0 0) (partMul (partConst p 0 c) (coordPart p 1 0))
  have h₁ : HasPartialAt u 1 p c := by
    simpa [u, TravellingWavePhase, p769_l23] using
      partAdd (coordPart p 0 1) (partMul (partConst p 1 c) (coordPart p 1 1))
  have H (i : Fin 2) (a : ℝ) (ha : HasPartialAt u i p a) :
      HasPartialAt (g ∘ u) i p (deriv g (u p) * a) := by
    change HasDerivAt (fun s : ℝ => u (p + s • Axis i)) a 0 at ha
    exact h.hasDerivAt.comp_of_eq 0 ha (by simp [u])
  refine ⟨h₀, h₁, ?_, ?_⟩
  · simpa only [mul_one] using H 0 1 h₀
  · rw [mul_comm]; exact H 1 c h₁

abbrev PhaseAndFirstDerivativesOfATravellingWave := @p769_l35

theorem p770_l04 (c : ℝ) (p : Rn 2) {g : ℝ → ℝ}
    (h : ∀ᶠ s in 𝓝 (TravellingWavePhase c p), DifferentiableAt ℝ g s)
    (h' : DifferentiableAt ℝ (deriv g) (TravellingWavePhase c p)) :
    let u := TravellingWavePhase c
    HasSecondPartialAt (g ∘ u) 0 0 p (deriv (deriv g) (u p)) ∧
    HasSecondPartialAt (g ∘ u) 1 1 p (c ^ 2 * deriv (deriv g) (u p)) := by
  intro u
  have hu : ContinuousAt u p := ((coordDiff 0 p).add ((coordDiff 1 p).const_mul c)).continuousAt
  have hn := hu.tendsto.eventually h
  obtain ⟨_, _, hx, ht⟩ := p769_l35 c p h'
  constructor
  · refine ⟨hn.mono fun z hz => ⟨_, (p769_l35 c z hz).2.2.1⟩, ?_⟩
    apply HasLineDerivAt.congr_of_eventuallyEq hx
    filter_upwards [hn] with z hz
    exact p713_l18 (p769_l35 c z hz).2.2.1
  · refine ⟨hn.mono fun z hz => ⟨_, (p769_l35 c z hz).2.2.2⟩, ?_⟩
    have hh : HasPartialAt (fun z => c * deriv g (u z)) 1 p (c ^ 2 * deriv (deriv g) (u p)) := by
      simpa only [Function.comp_apply, zero_mul, zero_add, sq, mul_assoc] using
        partMul (partConst p 1 c) ht
    apply HasLineDerivAt.congr_of_eventuallyEq hh
    filter_upwards [hn] with z hz
    exact p713_l18 (p769_l35 c z hz).2.2.2

abbrev PureSecondPartialsOfATravellingWave := @p770_l04

theorem example_12_38 (c : ℝ) {g : ℝ → ℝ} (h : Differentiable ℝ g)
    (h' : Differentiable ℝ (deriv g)) (p : Rn 2) :
    OneDimensionalWaveEquationAt c (g ∘ TravellingWavePhase c) p := by
  obtain ⟨hx, ht⟩ := p770_l04 c p (Eventually.of_forall h) (h' _)
  refine ⟨⟨_, hx⟩, ⟨_, ht⟩, ?_⟩
  unfold D₂
  rw [p714_l54 hx, p714_l54 ht]

abbrev TwiceDifferentiableTravellingWavesSolveTheWaveEquation := @example_12_38

end Bruckner.ElementaryRealAnalysis.Chapter12
