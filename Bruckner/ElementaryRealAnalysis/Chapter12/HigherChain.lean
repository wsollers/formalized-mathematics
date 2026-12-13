import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Bruckner.ElementaryRealAnalysis.Chapter12.Differentials
import Bruckner.ElementaryRealAnalysis.Chapter12.Mixed
import Bruckner.ElementaryRealAnalysis.Chapter12.Sufficient
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! §12.5.7, (68)–(74). A second derivative needs first derivatives on a
neighborhood. Neither continuity of second derivatives nor symmetry is
part of the general chain calculation. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology

namespace HigherChainProof

variable {n : ℕ} {f g : Rn n → ℝ} {p : Rn n} {i j : Fin n} {a b : ℝ}

abbrev D₂ (f : Rn n → ℝ) (i j : Fin n) (p : Rn n) := Partial (Partial f i) j p

/-- Local regularity used for the coordinate calculations. -/
structure Regular (f : Rn n → ℝ) (p : Rn n) : Prop where
  near : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ f z
  row : ∀ i, DifferentiableAt ℝ (Partial f i) p

theorem regular_of_twice (h : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ f z)
    (h' : DifferentiableAt ℝ (fderiv ℝ f) p) : Regular f p := by
  refine ⟨h, fun k => ?_⟩
  have hc : DifferentiableAt ℝ (fun _ : Rn n => Axis k) p := differentiableAt_const _
  apply (h'.clm_apply hc).congr_of_eventuallyEq
  filter_upwards [h] with z hz
  exact hz.lineDeriv_eq_fderiv

theorem Regular.second (h : Regular f p) (i j : Fin n) :
    HasSecondPartialAt f i j p (D₂ f i j p) :=
  ⟨h.near.mono fun _ hz => ⟨_, hz.hasFDerivAt.hasLineDerivAt (Axis i)⟩,
    (h.row i).lineDifferentiableAt.hasLineDerivAt⟩

theorem coordDiff (i : Fin n) (p : Rn n) :
    DifferentiableAt ℝ (fun z : Rn n => z i) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt

theorem coordPart (p : Rn n) (i j : Fin n) :
    HasPartialAt (fun z : Rn n => z i) j p (if i = j then 1 else 0) := by
  change HasDerivAt (fun t : ℝ => (p + t • Axis j) i) _ 0
  by_cases h : i = j
  · simpa only [p713_l08, if_pos h] using
      (hasDerivAt_id' (0 : ℝ)).const_add (p i)
  · simpa only [p713_l08, if_neg h] using hasDerivAt_const (0 : ℝ) (p i)

theorem partConst (p : Rn n) (i : Fin n) (a : ℝ) :
    HasPartialAt (fun _ : Rn n => a) i p 0 :=
  hasDerivAt_const (0 : ℝ) a

theorem partAdd (hf : HasPartialAt f i p a) (hg : HasPartialAt g i p b) :
    HasPartialAt (fun z => f z + g z) i p (a + b) :=
  HasDerivAt.add (f := fun t : ℝ => f (p + t • Axis i))
    (g := fun t : ℝ => g (p + t • Axis i)) hf hg

theorem partSub (hf : HasPartialAt f i p a) (hg : HasPartialAt g i p b) :
    HasPartialAt (fun z => f z - g z) i p (a - b) := by
  change HasDerivAt (fun t : ℝ => f (p + t • Axis i)) a 0 at hf
  change HasDerivAt (fun t : ℝ => g (p + t • Axis i)) b 0 at hg
  exact hf.sub hg

theorem partMul (hf : HasPartialAt f i p a) (hg : HasPartialAt g i p b) :
    HasPartialAt (fun z => f z * g z) i p (a * g p + f p * b) := by
  change HasDerivAt (fun t : ℝ => f (p + t • Axis i)) a 0 at hf
  change HasDerivAt (fun t : ℝ => g (p + t • Axis i)) b 0 at hg
  simpa only [zero_smul, add_zero] using! hf.mul hg

theorem partPow (hf : HasPartialAt f i p a) (m : ℕ) :
    HasPartialAt (fun z => f z ^ m) i p (m * f p ^ (m - 1) * a) := by
  change HasDerivAt (fun t : ℝ => f (p + t • Axis i)) a 0 at hf
  simpa only [zero_smul, add_zero] using! hf.pow m

theorem vectorDerivative {γ : ℝ → Rn n} {t : ℝ} {v : Rn n}
    (h : ∀ k, HasDerivAt (fun s => γ s k) (v k) t) : HasDerivAt γ v t := by
  have H : HasDerivAt (fun s k => γ s k) (fun k => v k) t := hasDerivAt_pi.mpr h
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.hasFDerivAt.comp_hasDerivAt t H

end HigherChainProof

open HigherChainProof

abbrev p767_l06 (f : Rn 2 → ℝ) (p : Rn 2) : ℝ := D₂ f 0 0 p + D₂ f 1 1 p

abbrev PlanarLaplacian := p767_l06

def p766_l36 (f : Rn 2 → ℝ) (p : Rn 2) : Prop :=
  (∃ a, HasSecondPartialAt f 0 0 p a) ∧
  (∃ b, HasSecondPartialAt f 1 1 p b) ∧ PlanarLaplacian f p = 0

abbrev LaplaceEquationAt := p766_l36

/-- The wording here is twice differentiable, not twice continuously
differentiable as in the earlier Exercise 12.2.3. -/
def p767_l04 (f : Rn 2 → ℝ) (D : Set (Rn 2)) : Prop :=
  ∀ p ∈ D, (∀ᶠ z in 𝓝 p, DifferentiableAt ℝ f z) ∧
    DifferentiableAt ℝ (fderiv ℝ f) p ∧ LaplaceEquationAt f p

abbrev TwiceDifferentiableHarmonicOn := p767_l04

abbrev p767_l33 (x y : ℝ → ℝ) (t : ℝ) : Rn 2 := !₂[x t, y t]

abbrev PlaneTrajectory := p767_l33

variable {F : Rn 2 → ℝ} {x y : ℝ → ℝ} {t : ℝ}

namespace HigherChainProof

/-- The two coordinate lines identify the coefficients of the linear
approximation. For the chain rule only the path itself is also needed. -/
def Along (F : Rn 2 → ℝ) (γ : ℝ → Rn 2) (t : ℝ) : Prop :=
  ∃ (S : Set (Rn 2)) (L : Rn 2 →L[ℝ] ℝ), HasFDerivWithinAt F L S (γ t) ∧
    (∀ᶠ u in 𝓝 t, γ u ∈ S) ∧
    ∀ i : Fin 2, ∀ᶠ r : ℝ in 𝓝 0, γ t + r • Axis i ∈ S

theorem along_of_diff {γ : ℝ → Rn 2} (h : DifferentiableAt ℝ F (γ t)) :
    Along F γ t :=
  ⟨univ, _, h.hasFDerivAt.hasFDerivWithinAt, Eventually.of_forall fun _ => mem_univ _,
    fun _ => Eventually.of_forall fun _ => mem_univ _⟩

theorem along_rule (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (h : Along F (PlaneTrajectory x y) t) :
    HasDerivAt (F ∘ PlaneTrajectory x y)
      (Partial F 0 (PlaneTrajectory x y t) * deriv x t +
       Partial F 1 (PlaneTrajectory x y t) * deriv y t) t := by
  obtain ⟨s, L, hL, hγ, ha⟩ := h
  let v : Rn 2 := !₂[deriv x t, deriv y t]
  have hv : HasDerivAt (PlaneTrajectory x y) v t := by
    apply vectorDerivative
    intro k
    fin_cases k
    · exact hx.hasDerivAt
    · exact hy.hasDerivAt
  have he (k : Fin 2) : Partial F k (PlaneTrajectory x y t) = L (Axis k) :=
    ((hL.hasLineDerivWithinAt (Axis k)).hasLineDerivAt' (ha k)).lineDeriv
  have hv' : v = deriv x t • Axis 0 + deriv y t • Axis 1 := by
    have H := expandAxes v
    rw [Fin.sum_univ_two] at H
    exact H.symm
  refine (hL.comp_hasDerivAt t hv hγ).congr_deriv ?_
  rw [he, he, hv', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

structure Motion (F : Rn 2 → ℝ) (x y : ℝ → ℝ) (t : ℝ) : Prop where
  near : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ x u ∧ DifferentiableAt ℝ y u ∧
    DifferentiableAt ℝ F (PlaneTrajectory x y u)
  ax : DifferentiableAt ℝ (deriv x) t
  ay : DifferentiableAt ℝ (deriv y) t

abbrev chainProduct (F : Rn 2 → ℝ) (x y : ℝ → ℝ) (i : Fin 2) (w : ℝ → ℝ) :=
  fun u => Partial F i (PlaneTrajectory x y u) * deriv w u

abbrev formula74 (F : Rn 2 → ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  let p := PlaneTrajectory x y t
  D₂ F 0 0 p * deriv x t ^ 2 + 2 * D₂ F 1 0 p * deriv x t * deriv y t +
    D₂ F 1 1 p * deriv y t ^ 2 + Partial F 0 p * deriv (deriv x) t +
    Partial F 1 p * deriv (deriv y) t

end HigherChainProof

theorem p767_l47 (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (h : DifferentiableAt ℝ F (PlaneTrajectory x y t)) :
    HasDerivAt (F ∘ PlaneTrajectory x y)
      (Partial F 0 (PlaneTrajectory x y t) * deriv x t +
       Partial F 1 (PlaneTrajectory x y t) * deriv y t) t :=
  along_rule hx hy (along_of_diff h)

abbrev ChainRuleAlongAPlaneTrajectory := @p767_l47

/-- Both lines of (71), including the existence of each product derivative. -/
theorem p768_l10 (h : Motion F x y t)
    (h₀ : DifferentiableAt ℝ (Partial F 0 ∘ PlaneTrajectory x y) t)
    (h₁ : DifferentiableAt ℝ (Partial F 1 ∘ PlaneTrajectory x y) t) :
    let γ := PlaneTrajectory x y
    HasDerivAt (deriv (F ∘ γ))
      (deriv (chainProduct F x y 0 x) t + deriv (chainProduct F x y 1 y) t) t ∧
    HasDerivAt (chainProduct F x y 0 x)
      (deriv (Partial F 0 ∘ γ) t * deriv x t + Partial F 0 (γ t) * deriv (deriv x) t) t ∧
    HasDerivAt (chainProduct F x y 1 y)
      (deriv (Partial F 1 ∘ γ) t * deriv y t + Partial F 1 (γ t) * deriv (deriv y) t) t := by
  intro γ
  have a := h₀.hasDerivAt.mul h.ax.hasDerivAt
  have b := h₁.hasDerivAt.mul h.ay.hasDerivAt
  refine ⟨?_, a, b⟩
  have e : deriv (F ∘ γ) =ᶠ[𝓝 t] (chainProduct F x y 0 x + chainProduct F x y 1 y) := by
    filter_upwards [h.near] with u hu
    exact (p767_l47 hu.1 hu.2.1 hu.2.2).deriv
  exact (a.differentiableAt.hasDerivAt.add b.differentiableAt.hasDerivAt).congr_of_eventuallyEq e

abbrev DifferentiateBothProductsAlongTheTrajectory := @p768_l10

theorem p768_l63_corrected (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (h₀ : Along (Partial F 0) (PlaneTrajectory x y) t) :
    HasDerivAt (Partial F 0 ∘ PlaneTrajectory x y)
      (D₂ F 0 0 (PlaneTrajectory x y t) * deriv x t +
       D₂ F 0 1 (PlaneTrajectory x y t) * deriv y t) t :=
  along_rule hx hy h₀

abbrev DifferentiateTheFirstPartialAlongTheCurve := @p768_l63_corrected

/-- The top line of (72) mistakenly differentiates `F₂` rather than `F₁`
in its second summand. Take `F(x,y)=y²` on the vertical line. -/
theorem p768_l63_counterexample :
    ∃ (f : Rn 2 → ℝ) (u v : ℝ → ℝ), (∀ z, Regular f z) ∧
      (∀ s, DifferentiableAt ℝ u s ∧ DifferentiableAt ℝ v s) ∧
      HasDerivAt (Partial f 0 ∘ PlaneTrajectory u v) 0 0 ∧
      D₂ f 0 0 (PlaneTrajectory u v 0) * deriv u 0 +
        D₂ f 1 1 (PlaneTrajectory u v 0) * deriv v 0 ≠ 0 := by
  let f (z : Rn 2) := z 1 ^ 2
  have h₀ : Partial f 0 = fun _ => 0 := by
    funext z
    simpa [f] using p713_l18 (partPow (coordPart z 1 0) 2)
  have h₁ : Partial f 1 = fun z => 2 * z 1 := by
    funext z
    simpa [f] using p713_l18 (partPow (coordPart z 1 1) 2)
  have h₁₁ (z : Rn 2) : D₂ f 1 1 z = 2 := by
    unfold D₂
    rw [h₁]
    simpa using p713_l18 (partMul (partConst z 1 2) (coordPart z 1 1))
  refine ⟨f, fun _ => 0, id, fun z => ⟨Eventually.of_forall fun w =>
    (coordDiff 1 w).pow 2, ?_⟩, fun s => ⟨differentiableAt_const _, differentiableAt_id⟩, ?_, ?_⟩
  · intro i
    fin_cases i
    · change DifferentiableAt ℝ (Partial f 0) z
      rw [h₀]; exact differentiableAt_const _
    · change DifferentiableAt ℝ (Partial f 1) z
      rw [h₁]; exact (coordDiff 1 z).const_mul _
  · rw [h₀]; exact hasDerivAt_const (0 : ℝ) 0
  · rw [h₁₁]
    norm_num

abbrev VerticalSquareRefutesThePrintedFirstRow := p768_l63_counterexample

theorem p768_l89 (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (h₁ : Along (Partial F 1) (PlaneTrajectory x y) t) :
    HasDerivAt (Partial F 1 ∘ PlaneTrajectory x y)
      (D₂ F 1 1 (PlaneTrajectory x y t) * deriv y t +
       D₂ F 1 0 (PlaneTrajectory x y t) * deriv x t) t := by
  rw [add_comm]
  exact along_rule hx hy h₁

abbrev DifferentiateTheSecondPartialAlongTheCurve := @p768_l89

theorem p768_l129 (h : Motion F x y t)
    (h₀ : Along (Partial F 0) (PlaneTrajectory x y) t)
    (h₁ : Along (Partial F 1) (PlaneTrajectory x y) t) :
    let p := PlaneTrajectory x y t
    HasDerivAt (deriv (F ∘ PlaneTrajectory x y))
      (D₂ F 0 0 p * deriv x t ^ 2 + (D₂ F 1 0 p + D₂ F 0 1 p) * deriv x t * deriv y t +
       D₂ F 1 1 p * deriv y t ^ 2 + Partial F 0 p * deriv (deriv x) t +
       Partial F 1 p * deriv (deriv y) t) t := by
  intro p
  obtain ⟨hx, hy, _⟩ := h.near.self_of_nhds
  have hA := p768_l63_corrected hx hy h₀
  have hB := p768_l89 hx hy h₁
  obtain ⟨H, hX, hY⟩ := p768_l10 h hA.differentiableAt hB.differentiableAt
  refine H.congr_deriv ?_
  rw [hX.deriv, hY.deriv, hA.deriv, hB.deriv]
  dsimp only [p]
  ring

abbrev TrajectoryAccelerationWithBothMixedOrders := @p768_l129

namespace HigherChainProof

theorem symmetric_rule (h : Motion F x y t)
    (hr : ∀ i, DifferentiableAt ℝ (Partial F i) (PlaneTrajectory x y t))
    (he : D₂ F 0 1 (PlaneTrajectory x y t) = D₂ F 1 0 (PlaneTrajectory x y t)) :
    HasDerivAt (deriv (F ∘ PlaneTrajectory x y)) (formula74 F x y t) t := by
  refine (p768_l129 h (along_of_diff (hr 0)) (along_of_diff (hr 1))).congr_deriv ?_
  dsimp only [formula74]
  rw [he]
  ring

end HigherChainProof

theorem p768_l102 {p : Rn 2}
    (h₁ : ∀ i, ∀ᶠ z in 𝓝 p, ∃ a, HasPartialAt F i z a)
    (h₂ : ∀ i j, ∀ᶠ z in 𝓝 p, ∃ a, HasPartialAt (Partial F i) j z a)
    (hc : ∀ i j, ContinuousAt (Partial (Partial F i) j) p) :
    D₂ F 0 1 p = D₂ F 1 0 p :=
  theorem_12_5 (h₁ 0) (h₁ 1) (h₂ 0 1) (h₂ 1 0) (hc 0 1) (hc 1 0)

abbrev ContinuousMixedPartialsAgreeInTheTrajectoryRule := @p768_l102

theorem p768_l104 (h : Motion F x y t)
    (h₁ : ∀ i, ∀ᶠ z in 𝓝 (PlaneTrajectory x y t), ∃ a, HasPartialAt F i z a)
    (h₂ : ∀ i j, ∀ᶠ z in 𝓝 (PlaneTrajectory x y t), ∃ a, HasPartialAt (Partial F i) j z a)
    (hc : ∀ i j, ContinuousAt (Partial (Partial F i) j) (PlaneTrajectory x y t)) :
    HasDerivAt (deriv (F ∘ PlaneTrajectory x y)) (formula74 F x y t) t := by
  refine symmetric_rule h (fun i => ?_) (p768_l102 h₁ h₂ hc)
  exact exercise_12_4_16 0 (h₂ i 0).self_of_nhds (fun j _ => ⟨h₂ i j, hc i j⟩)

abbrev SecondChainRuleAlongAPlaneTrajectory := @p768_l104

end Bruckner.ElementaryRealAnalysis.Chapter12
