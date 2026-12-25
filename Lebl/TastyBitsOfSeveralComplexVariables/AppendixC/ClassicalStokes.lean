import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.GeneralStokes
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.VectorCalculus

/-!
## Circulation and curl, p. 224

The degree in the printed specialization needs correction. With
Theorem C.6's convention, the line integral is the integral of a
one-form, and its derivative is the two-form of the curl (p. 223).
Evaluate on the oriented tangent to the boundary and on the ordered
surface directions to recover the two vector calculus densities.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function MeasureTheory Intrinsic FaceStokes AtlasChange
open scoped ContDiff Topology
namespace ClassicalStokes
variable {M : Set (R 3)} {F : Fin 3 → R 3 → ℂ}

/-- Pair the field with a real tangent vector. -/
def circulation (F : Fin 3 → R 3 → ℂ) (p v : R 3) : ℂ :=
  ∑ j, F j p * (v j : ℂ)

/-- Curl paired with the oriented area vector u × v. -/
def curlFlux (F : Fin 3 → R 3 → ℂ) (p u v : R 3) : ℂ :=
  (pd 1 (F 2) p - pd 2 (F 1) p) * ((u 1 * v 2 - u 2 * v 1 : ℝ) : ℂ) +
  (pd 2 (F 0) p - pd 0 (F 2) p) * ((u 2 * v 0 - u 0 * v 2 : ℝ) : ℂ) +
  (pd 0 (F 1) p - pd 1 (F 0) p) * ((u 0 * v 1 - u 1 * v 0 : ℝ) : ℂ)

def coordinate (j : Fin 3) : Fiber 3 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (R 3) ℂ (0 : Fin 1)
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j))

def oneForm (F : Fin 3 → R 3 → ℂ) (p : R 3) : Fiber 3 1 :=
  ∑ j, F j p • coordinate j

lemma evaluate (F : Fin 3 → R 3 → ℂ) (p : R 3) (v : Fin 1 → R 3) :
    oneForm F p v = circulation F p (v 0) := by
  change ContinuousAlternatingMap.apply ℝ (R 3) ℂ v (∑ j, F j p • coordinate j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

lemma regular {p : R 3} (smooth : ∀ j, ContDiffAt ℝ ∞ (F j) p) :
    ContDiffAt ℝ ∞ (oneForm F) p := by
  exact ContDiffAt.sum fun j _ => (smooth j).smul contDiffAt_const

lemma curl {p : R 3} (smooth : ∀ j, ContDiffAt ℝ ∞ (F j) p) (v : Fin 2 → R 3) :
    extDeriv (oneForm F) p v = curlFlux F p (v 0) (v 1) := by
  have diff (j) := (smooth j).differentiableAt (by simp)
  have term (w : Fin 1 → R 3) (u : R 3) :
      fderiv ℝ (fun x => oneForm F x w) p u = ∑ j, (w 0 j : ℂ) * fderiv ℝ (F j) p u := by
    simp_rw [evaluate, circulation]
    rw [fderiv_fun_sum (A := fun j x => F j x * (w 0 j : ℂ))
      (fun j _ => (diff j).mul_const _), _root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_mul_const (diff j)]
    rfl
  rw [extDeriv_apply ((regular smooth).differentiableAt (by simp)), Fin.sum_univ_two,
    term, term]
  have first : (0 : Fin 2).removeNth v 0 = v 1 := rfl
  have second : (1 : Fin 2).removeNth v 0 = v 0 := rfl
  simp_rw [first, second, coordinates _ (v 0), coordinates _ (v 1)]
  simp [curlFlux, pd, Fin.sum_univ_three]
  ring

variable (smooth : ∀ p ∈ M, ∀ j, ContDiffAt ℝ ∞ (F j) p)

def surfaceValues (F : Fin 3 → R 3 → ℂ) (c : Patch M 2) : R 2 → Fiber 2 1 :=
  (source c).indicator fun x =>
    (oneForm F (c.φ x)).compContinuousLinearMap (fderiv ℝ c.φ x)

lemma surfaceFormula (F : Fin 3 → R 3 → ℂ) (c : Patch M 2) {x} (hx : x ∈ source c) :
    surfaceValues F c x = (oneForm F (c.φ x)).compContinuousLinearMap (fderiv ℝ c.φ x) :=
  indicator_of_mem hx _

include smooth in
lemma surfaceCompatible : surfaceValues F ∈ forms M 2 1 := by
  refine ⟨?_, fun _ _ hx => indicator_of_notMem hx _, ?_⟩
  · intro c
    have coeff : ContDiffOn ℝ ∞ (oneForm F ∘ c.φ) (source c) :=
      fun x hx => ((regular (smooth _ (c.into hx).1)).comp x (c.smooth x hx)).contDiffWithinAt
    have vectors : ContDiffOn ℝ ∞ (fderiv ℝ c.φ) (source c) :=
      fun x hx => ((c.smooth x hx).fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).contDiffWithinAt
    exact (Restriction.smoothPull coeff vectors).congr fun _ hx => surfaceFormula _ _ hx
  intro c d x hx
  rw [surfaceFormula _ _ hx.1, surfaceFormula _ _ (intoOverlap c d hx).1,
    show d.φ (Transition c d x) = c.φ x from d.right hx.2, chartDerivative c d hx]
  ext
  rfl

def surfaceForm (smooth : ∀ p ∈ M, ∀ j, ContDiffAt ℝ ∞ (F j) p) : forms M 2 1 :=
  ⟨surfaceValues F, surfaceCompatible smooth⟩

/-- The pullback formula works through a boundary point because the
chart is smooth there and the relative derivative is unique. -/
lemma surfaceDensity (c : Patch M 2) {x} (hx : x ∈ source c) :
    interiorDensity (surfaceForm smooth) c x =
      curlFlux F (c.φ x) (fderiv ℝ c.φ x (axes 2 0)) (fderiv ℝ c.φ x (axes 2 1)) := by
  let w (y : R 2) := (oneForm F (c.φ y)).compContinuousLinearMap (fderiv ℝ c.φ y)
  have same : EqOn ((surfaceForm smooth).val c) w (source c) :=
    fun _ hy => surfaceFormula F _ hy
  have differentiable := (regular (smooth _ (c.into hx).1)).differentiableAt (by simp)
  have coeff := differentiable.comp x ((c.smooth x hx).differentiableAt (by simp))
  have vectors := ((c.smooth x hx).fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).differentiableAt
    (by simp)
  have diff : DifferentiableAt ℝ w x := coeff.continuousAlternatingMapCompContinuousLinearMap vectors
  have eq : extDerivWithin ((surfaceForm smooth).val c) (source c) x = extDeriv w x := by
    rw [extDerivWithin, fderivWithin_congr' same hx, diff.fderivWithin (uniqueSource c x hx)]
    rfl
  change values (surfaceForm smooth) c x (axes 2) = _
  rw [onSource _ _ hx, eq]
  unfold w
  rw [extDeriv_pullback differentiable (c.smooth x hx) symmOrder]
  exact curl (smooth _ (c.into hx).1) _

open Restriction in
lemma boundaryDensity (a : Orientation M 2) (b : Patch (Boundary M 2) 1)
    {y} (hy : y ∈ source b) :
    top b y (boundaryTrace (covered a) 1 (surfaceForm smooth)) =
      circulation F (b.φ y) (fderiv ℝ b.φ y (axes 1 0)) := by
  have sub : Boundary M 2 ⊆ M := fun _ h => h.1
  obtain ⟨c,hc⟩ := covered a _ (sub (b.into hy).1)
  have hw := inWindow b c hy hc
  have target := inTarget b c sub hw
  have inside : lift b c y ∈ source c := c.onto target
  have eq : c.φ (lift b c y) = b.φ y := c.right target
  change localForm (covered a) sub (surfaceForm smooth) b y (axes 1) = _
  rw [localEq b c sub (covered a) _ hw, pull]
  change (surfaceValues F c (lift b c y)).compContinuousLinearMap _ _ = _
  rw [surfaceFormula F c inside, eq]
  change oneForm F (b.φ y) (fderiv ℝ c.φ (lift b c y) ∘ tangent b c y ∘ axes 1) = _
  rw [evaluate, comp_apply, comp_apply, push b c sub hw]

variable {k : ℕ} {a : Orientation M k}

/-- Integrate a vector calculus density using the chart weights of p. 221. -/
def weightedIntegral (P : WeightCover a) (g : Patch M k → R k → ℂ) : ℂ :=
  ∑ i ∈ P.indices, ∫ x in source i.val, P.weight i (i.val.φ x) • g i.val x

lemma integralFormula (compact : IsCompact M) (P : WeightCover a)
    {u : forms M k k} {z : ℂ} (h : HasTopIntegral a u z) (g : Patch M k → R k → ℂ)
    (eq : ∀ c, ∀ x ∈ source c, top c x u = g c x) :
    weightedIntegral P g = z := by
  rw [h.equal P compact a.compatible]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply setIntegral_congr_fun (source_measurable i.val)
  intro x hx
  dsimp only
  rw [← eq i.val x hx]
  rfl

end ClassicalStokes

open ClassicalStokes in
/-- Corrected classical specialization of Theorem C.6. The circulation
along the induced boundary equals the flux of curl through the surface,
for arbitrary subordinate partitions in the two integrals. -/
theorem p224_l15_corrected {M : Set (R 3)} {a : Orientation M 2}
    {b : Orientation (Boundary M 2) 1} (induced : OutwardFirstBoundary a b)
    (compact : IsCompact M) {F : Fin 3 → R 3 → ℂ}
    (smooth : ∀ p ∈ M, ∀ j, ContDiffAt ℝ ∞ (F j) p)
    (P : WeightCover b) (Q : WeightCover a) :
    weightedIntegral P (fun c x => circulation F (c.φ x) (fderiv ℝ c.φ x (axes 1 0))) =
    weightedIntegral Q (fun c x => curlFlux F (c.φ x)
      (fderiv ℝ c.φ x (axes 2 0)) (fderiv ℝ c.φ x (axes 2 1))) := by
  obtain ⟨z, line, surface, _, _⟩ :=
    theorem_C_6 (a := a) (b := .charts b) induced compact (surfaceForm smooth)
  exact (integralFormula (compactBoundary a compact) P
    (u := boundaryTrace (covered a) 1 (surfaceForm smooth)) (z := z)
    line _ (fun c _ hx => boundaryDensity smooth a c hx)).trans
    (integralFormula compact Q surface _ (fun c _ hx => surfaceDensity smooth c hx)).symm

abbrev CirculationEqualsCurlFlux := @p224_l15_corrected

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
