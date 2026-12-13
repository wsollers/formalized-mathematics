import Bruckner.ElementaryRealAnalysis.Chapter12.HigherChain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/-! The same two-coordinate calculation applies to the plane, a horizontal
slice of space and a meridian. `turn i j` leaves all other coordinates fixed.
In particular, the other coordinates are not discarded when taking partials. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Real
open scoped Topology

namespace HigherChainProof

variable {n : ℕ} {i j k : Fin n} {q : Rn n} {f : Rn n → ℝ}

def turn (i j : Fin n) (q : Rn n) : Rn n :=
  WithLp.toLp 2 fun k => if k = i then q i * cos (q j)
    else if k = j then q i * sin (q j) else q k

theorem turn_apply (q : Rn n) (i j k : Fin n) :
    turn i j q k = if k = i then q i * cos (q j)
      else if k = j then q i * sin (q j) else q k := rfl

theorem turnDiff (i j : Fin n) (q : Rn n) : DifferentiableAt ℝ (turn i j) q := by
  refine (differentiableAt_piLp 2).mpr fun k => ?_
  by_cases hi : k = i
  · simp only [turn_apply, if_pos hi]
    exact (coordDiff i q).mul (coordDiff j q).cos
  by_cases hj : k = j
  · simp only [turn_apply, if_neg hi, if_pos hj]
    exact (coordDiff i q).mul (coordDiff j q).sin
  simp only [turn_apply, if_neg hi, if_neg hj]
  exact coordDiff k q

theorem partCos (q : Rn n) (j k : Fin n) :
    HasPartialAt (fun z : Rn n => cos (z j)) k q
      (-sin (q j) * (if j = k then 1 else 0)) := by
  have h := coordPart q j k
  change HasDerivAt (fun s : ℝ => (q + s • Axis k) j) _ 0 at h
  simpa only [zero_smul, add_zero] using! h.cos

theorem partSin (q : Rn n) (j k : Fin n) :
    HasPartialAt (fun z : Rn n => sin (z j)) k q
      (cos (q j) * (if j = k then 1 else 0)) := by
  have h := coordPart q j k
  change HasDerivAt (fun s : ℝ => (q + s • Axis k) j) _ 0 at h
  simpa only [zero_smul, add_zero] using! h.sin

theorem turnChain (hij : i ≠ j) (hk : k = i ∨ k = j)
    (hf : DifferentiableAt ℝ f (turn i j q)) {a b : ℝ}
    (hx : HasPartialAt (fun z : Rn n => z i * cos (z j)) k q a)
    (hy : HasPartialAt (fun z : Rn n => z i * sin (z j)) k q b) :
    HasPartialAt (f ∘ turn i j) k q
      (a * Partial f i (turn i j q) + b * Partial f j (turn i j q)) := by
  let v := a • Axis i + b • Axis j
  have ve (l : Fin n) : v l = a * (if l = i then 1 else 0) + b * (if l = j then 1 else 0) := by
    simp only [v, p667_l05, p667_l09, Axis, p713_l04, EuclideanSpace.single_apply]
  have hv : HasDerivAt (fun t : ℝ => turn i j (q + t • Axis k)) v 0 := by
    apply vectorDerivative
    intro l
    by_cases hi : l = i
    · subst l
      simp only [turn_apply, ve, if_pos (rfl : i = i), if_neg hij, mul_one, mul_zero, add_zero]
      exact hx
    by_cases hj : l = j
    · subst l
      simp only [turn_apply, ve, if_neg hij.symm, if_pos (rfl : j = j), mul_zero, zero_add, mul_one]
      exact hy
    have hl : l ≠ k := by rcases hk with rfl | rfl <;> assumption
    simp only [turn_apply, ve, if_neg hi, if_neg hj, p713_l08, if_neg hl, mul_zero, add_zero]
    exact hasDerivAt_const (0 : ℝ) (q l)
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
  refine h.congr_deriv ?_
  simp only [v, map_add, map_smul, smul_eq_mul, Partial, p713_l11, hf.lineDeriv_eq_fderiv]

abbrev radial (f : Rn n → ℝ) (i j : Fin n) (q : Rn n) :=
  cos (q j) * Partial f i (turn i j q) + sin (q j) * Partial f j (turn i j q)

abbrev angular (f : Rn n → ℝ) (i j : Fin n) (q : Rn n) :=
  q i * (cos (q j) * Partial f j (turn i j q) - sin (q j) * Partial f i (turn i j q))

theorem dr (hij : i ≠ j) (hf : DifferentiableAt ℝ f (turn i j q)) :
    HasPartialAt (f ∘ turn i j) i q (radial f i j q) := by
  have h := turnChain hij (Or.inl rfl) hf
    (partMul (coordPart q i i) (partCos q j i))
    (partMul (coordPart q i i) (partSin q j i))
  simpa [radial, hij.symm] using h

theorem da (hij : i ≠ j) (hf : DifferentiableAt ℝ f (turn i j q)) :
    HasPartialAt (f ∘ turn i j) j q (angular f i j q) := by
  have h := turnChain hij (Or.inr rfl) hf
    (partMul (coordPart q i j) (partCos q j j))
    (partMul (coordPart q i j) (partSin q j j))
  have e : angular f i j q =
      (0 * cos (q j) + q i * (-sin (q j) * 1)) * Partial f i (turn i j q) +
      (0 * sin (q j) + q i * (cos (q j) * 1)) * Partial f j (turn i j q) := by
    unfold angular
    ring
  rw [e]
  simpa only [if_neg hij, if_pos (rfl : j = j)] using h

theorem fixedPart (hi : k ≠ i) (hj : k ≠ j) (f : Rn n → ℝ) (q : Rn n) :
    Partial (f ∘ turn i j) k q = Partial f k (turn i j q) := by
  have h (t : ℝ) : turn i j (q + t • Axis k) = turn i j q + t • Axis k := by
    ext l
    by_cases hl : l = k
    · subst l
      simp [turn_apply, p713_l08, hi, hj]
    · simp [turn_apply, p713_l08, hi.symm, hj.symm, hl]
  simp only [Partial, p713_l11, lineDeriv, Function.comp_apply, h]

theorem fixedSecond (hi : k ≠ i) (hj : k ≠ j) (f : Rn n → ℝ) (q : Rn n) :
    D₂ (f ∘ turn i j) k k q = D₂ f k k (turn i j q) := by
  have he : Partial (f ∘ turn i j) k = Partial f k ∘ turn i j :=
    funext (fixedPart hi hj f)
  unfold D₂
  rw [he, fixedPart hi hj]

theorem Regular.pull (h : Regular f (turn i j q)) (hij : i ≠ j) :
    Regular (f ∘ turn i j) q := by
  have H := turnDiff i j q
  have hn := H.continuousAt.tendsto.eventually h.near
  refine ⟨hn.mono fun z hz => hz.comp z (turnDiff i j z), fun k => ?_⟩
  have X := (h.row i).comp q H
  have Y := (h.row j).comp q H
  have C := (coordDiff j q).cos
  have S := (coordDiff j q).sin
  by_cases hi : k = i
  · subst k
    have d : DifferentiableAt ℝ (radial f i j) q := (C.mul X).add (S.mul Y)
    apply d.congr_of_eventuallyEq
    filter_upwards [hn] with z hz
    exact p713_l18 (dr hij hz)
  by_cases hj : k = j
  · subst k
    have d : DifferentiableAt ℝ (angular f i j) q :=
      (coordDiff i q).mul ((C.mul Y).sub (S.mul X))
    apply d.congr_of_eventuallyEq
    filter_upwards [hn] with z hz
    exact p713_l18 (da hij hz)
  exact ((h.row k).comp q H).congr_of_eventuallyEq
    (Eventually.of_forall (fixedPart hi hj f))

theorem radialRow (h : Regular f (turn i j q)) (hij : i ≠ j) (k : Fin n) :
    let p := turn i j q
    let x := Partial f i
    let y := Partial f j
    let c := cos (q j)
    let s := sin (q j)
    let d : ℝ := if j = k then 1 else 0
    D₂ (f ∘ turn i j) i k q =
      (-s * d * x p + c * Partial (x ∘ turn i j) k q) +
      (c * d * y p + s * Partial (y ∘ turn i j) k q) := by
  intro p x y c s d
  have H := turnDiff i j q
  have hx : HasPartialAt (x ∘ turn i j) k q (Partial (x ∘ turn i j) k q) :=
    ((h.row i).comp q H).lineDifferentiableAt.hasLineDerivAt
  have hy : HasPartialAt (y ∘ turn i j) k q (Partial (y ∘ turn i j) k q) :=
    ((h.row j).comp q H).lineDifferentiableAt.hasLineDerivAt
  apply p713_l18
  apply HasLineDerivAt.congr_of_eventuallyEq
    (partAdd (partMul (partCos q j k) hx) (partMul (partSin q j k) hy))
  filter_upwards [H.continuousAt.tendsto.eventually h.near] with z hz
  exact p713_l18 (dr hij hz)

theorem angularRow (h : Regular f (turn i j q)) (hij : i ≠ j) (k : Fin n) :
    let p := turn i j q
    let x := Partial f i
    let y := Partial f j
    let c := cos (q j)
    let s := sin (q j)
    let d : ℝ := if j = k then 1 else 0
    D₂ (f ∘ turn i j) j k q =
      (if i = k then 1 else 0) * (c * y p - s * x p) +
      q i * ((-s * d * y p + c * Partial (y ∘ turn i j) k q) -
             (c * d * x p + s * Partial (x ∘ turn i j) k q)) := by
  intro p x y c s d
  have H := turnDiff i j q
  have hx : HasPartialAt (x ∘ turn i j) k q (Partial (x ∘ turn i j) k q) :=
    ((h.row i).comp q H).lineDifferentiableAt.hasLineDerivAt
  have hy : HasPartialAt (y ∘ turn i j) k q (Partial (y ∘ turn i j) k q) :=
    ((h.row j).comp q H).lineDifferentiableAt.hasLineDerivAt
  apply p713_l18
  apply HasLineDerivAt.congr_of_eventuallyEq (partMul (coordPart q i k)
    (partSub (partMul (partCos q j k) hy) (partMul (partSin q j k) hx)))
  filter_upwards [H.continuousAt.tendsto.eventually h.near] with z hz
  exact p713_l18 (da hij hz)

/-- Entries of the Cartesian Hessian in the radial and transversal unit
directions. The last identity keeps the two orders separate. -/
theorem rotatedEntries (h : Regular f (turn i j q)) (hij : i ≠ j) :
    let u := f ∘ turn i j
    let p := turn i j q
    let r := q i
    let c := cos (q j)
    let s := sin (q j)
    let A := D₂ f i i p
    let M := D₂ f i j p + D₂ f j i p
    let B := D₂ f j j p
    D₂ u i i q = c ^ 2 * A + c * s * M + s ^ 2 * B ∧
    D₂ u j j q + r * Partial u i q = r ^ 2 * (s ^ 2 * A - c * s * M + c ^ 2 * B) ∧
    r * (D₂ u i j q + D₂ u j i q) - 2 * Partial u j q =
      r ^ 2 * ((c ^ 2 - s ^ 2) * M + 2 * c * s * (B - A)) := by
  dsimp only
  rw [radialRow h hij i, angularRow h hij j, radialRow h hij j, angularRow h hij i,
    p713_l18 (dr hij h.near.self_of_nhds), p713_l18 (da hij h.near.self_of_nhds),
    p713_l18 (dr hij (h.row i)), p713_l18 (dr hij (h.row j)),
    p713_l18 (da hij (h.row i)), p713_l18 (da hij (h.row j))]
  simp only [radial, angular, D₂, if_pos (rfl : i = i), if_pos (rfl : j = j),
    if_neg hij, if_neg hij.symm]
  constructor
  · ring
  constructor <;> ring

abbrev polarSum (u : Rn n → ℝ) (i j : Fin n) (q : Rn n) :=
  D₂ u i i q + 1 / q i ^ 2 * D₂ u j j q + 1 / q i * Partial u i q

theorem clearedTrace (h : Regular f (turn i j q)) (hij : i ≠ j) :
    let u := f ∘ turn i j
    let p := turn i j q
    q i ^ 2 * (D₂ f i i p + D₂ f j j p) =
      q i ^ 2 * D₂ u i i q + D₂ u j j q + q i * Partial u i q := by
  intro u p
  obtain ⟨h₁, h₂, _⟩ := rotatedEntries h hij
  rw [add_assoc, h₂, h₁]
  calc
    _ = q i ^ 2 * (D₂ f i i p + D₂ f j j p) *
        (sin (q j) ^ 2 + cos (q j) ^ 2) := by rw [sin_sq_add_cos_sq, mul_one]
    _ = _ := by dsimp only [p]; ring

theorem polarTrace (h : Regular f (turn i j q)) (hij : i ≠ j) (hr : q i ≠ 0) :
    D₂ f i i (turn i j q) + D₂ f j j (turn i j q) = polarSum (f ∘ turn i j) i j q := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  refine (clearedTrace h hij).trans ?_
  unfold polarSum
  field_simp
  <;> ring

end HigherChainProof

open HigherChainProof

abbrev p767_l10 := turn (0 : Fin 2) 1

abbrev PolarSubstitution := p767_l10

theorem p767_l11 (q : Rn 2) :
    PolarSubstitution q = !₂[q 0 * cos (q 1), q 0 * sin (q 1)] := by
  ext k
  fin_cases k <;> simp [PolarSubstitution, p767_l10, turn_apply]

abbrev PolarSchemaInCartesianCoordinates := p767_l11

variable {f : Rn 2 → ℝ} {q : Rn 2}

theorem p767_l29 (h : Regular f (PolarSubstitution q)) (hr : q 0 ≠ 0) :
    let u := f ∘ PolarSubstitution
    let r := q 0
    let c := cos (q 1)
    let s := sin (q 1)
    let V := D₂ u 1 1 q / r ^ 2 + Partial u 0 q / r
    let W := (D₂ u 0 1 q + D₂ u 1 0 q) / r - 2 * Partial u 1 q / r ^ 2
    D₂ f 0 0 (PolarSubstitution q) = c ^ 2 * D₂ u 0 0 q + s ^ 2 * V - c * s * W ∧
    D₂ f 1 1 (PolarSubstitution q) = s ^ 2 * D₂ u 0 0 q + c ^ 2 * V + c * s * W := by
  intro u r c s V W
  let p := PolarSubstitution q
  let A := D₂ f 0 0 p
  let M := D₂ f 0 1 p + D₂ f 1 0 p
  let B := D₂ f 1 1 p
  have hij : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨hR, hV, hW⟩ := rotatedEntries (i := 0) (j := 1) h hij
  have er : r ≠ 0 := hr
  have ev : V = s ^ 2 * A - c * s * M + c ^ 2 * B := by
    apply mul_left_cancel₀ (pow_ne_zero 2 er)
    refine Eq.trans ?_ hV
    dsimp only [V]
    change r ^ 2 * _ = D₂ u 1 1 q + r * Partial u 0 q
    field_simp
    <;> ring
  have ew : W = (c ^ 2 - s ^ 2) * M + 2 * c * s * (B - A) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 er)
    refine Eq.trans ?_ hW
    dsimp only [W]
    change r ^ 2 * _ = r * (D₂ u 0 1 q + D₂ u 1 0 q) - 2 * Partial u 1 q
    field_simp
    <;> ring
  have rr : D₂ u 0 0 q = c ^ 2 * A + c * s * M + s ^ 2 * B := hR
  have hs : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
  rw [rr, ev, ew]
  constructor
  · calc
      _ = A * (s ^ 2 + c ^ 2) ^ 2 := by rw [hs, one_pow, mul_one] <;> rfl
      _ = _ := by ring
  · calc
      _ = B * (s ^ 2 + c ^ 2) ^ 2 := by rw [hs, one_pow, mul_one] <;> rfl
      _ = _ := by ring

abbrev RecoverEachPureCartesianPartialFromPolarPartials := @p767_l29

theorem exercise_12_5_14 (h : Regular f (PolarSubstitution q)) (hr : q 0 ≠ 0) :
    let u := f ∘ PolarSubstitution
    PlanarLaplacian f (PolarSubstitution q) =
      D₂ u 0 0 q + 1 / q 0 ^ 2 * D₂ u 1 1 q + 1 / q 0 * Partial u 0 q :=
  polarTrace (i := 0) (j := 1) h (by decide) hr

abbrev LaplacianInPolarCoordinates := @exercise_12_5_14

theorem p767_l31 (h : Regular f (PolarSubstitution q)) (hr : q 0 ≠ 0) :
    let u := f ∘ PolarSubstitution
    Regular u q ∧ (LaplaceEquationAt f (PolarSubstitution q) ↔
      D₂ u 0 0 q + 1 / q 0 ^ 2 * D₂ u 1 1 q + 1 / q 0 * Partial u 0 q = 0) := by
  intro u
  refine ⟨Regular.pull (i := 0) (j := 1) h (by decide), ?_⟩
  rw [← exercise_12_5_14 h hr]
  exact ⟨fun H => H.2.2, fun H => ⟨⟨_, h.second 0 0⟩, ⟨_, h.second 1 1⟩, H⟩⟩

abbrev PolarLaplaceEquationWithDerivativeExistence := @p767_l31

theorem exercise_12_5_14_origin (f : Rn 2 → ℝ) (h : Regular f 0) (θ : ℝ) :
    let q : Rn 2 := !₂[0, θ]
    PolarSubstitution q = 0 ∧ D₂ (f ∘ PolarSubstitution) 1 1 q = 0 := by
  intro q
  have he : PolarSubstitution q = 0 := by
    ext k
    fin_cases k <;> simp [p767_l11, q]
  have H : Regular f (PolarSubstitution q) := by rw [he]; exact h
  have hc := clearedTrace (i := 0) (j := 1) H (by decide)
  have hz : q 0 = 0 := rfl
  refine ⟨he, ?_⟩
  simpa only [hz, ne_eq, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_add,
    add_zero, PolarSubstitution, p767_l10] using hc.symm

abbrev PolarOriginCollapsesEveryAngle := exercise_12_5_14_origin

end Bruckner.ElementaryRealAnalysis.Chapter12
