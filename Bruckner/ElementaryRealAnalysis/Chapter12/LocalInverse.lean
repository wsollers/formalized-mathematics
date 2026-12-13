import Bruckner.ElementaryRealAnalysis.Chapter12.SmoothPartials
import Bruckner.ElementaryRealAnalysis.Chapter12.SystemImplicitPair
import Bruckner.ElementaryRealAnalysis.Chapter12.VectorChain
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum

/-! §12.6.4 and Exercise 12.8.13. The implicit theorem supplies existence,
not merely a formal derivative of a putative inverse. The matrix chain
rule then gives all four entries, with **positive** diagonal cofactors.
The denominator throughout is the signed determinant. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology Matrix

variable {F S : Rn 2 → Rn 2} {D I J : Set (Rn 2)} {p y : Rn 2}

theorem p787_l20 :
    (∀ y ∈ I, S y ∈ D ∧ F (S y) 0 = y 0 ∧ F (S y) 1 = y 1) ↔
      MapsTo S I D ∧ RightInvOn S F I := by
  constructor
  · intro h
    refine ⟨fun _ hy => (h _ hy).1, fun y hy => ?_⟩
    ext i
    fin_cases i
    · exact (h y hy).2.1
    · exact (h y hy).2.2
  · rintro ⟨hm, hr⟩ y hy
    exact ⟨hm hy, by rw [hr hy], by rw [hr hy]⟩

abbrev SolvingBothCoordinatesGivesARightInverse := @p787_l20

theorem example_12_49 :
    RightInvOn Real.sqrt (fun x : ℝ => x ^ 2) (Ici 0) ∧
    (∀ x : ℝ, Real.sqrt (x ^ 2) = |x|) ∧
    LeftInvOn Real.sqrt (fun x : ℝ => x ^ 2) (Ici 0) ∧
    ¬ Function.LeftInverse Real.sqrt (fun x : ℝ => x ^ 2) ∧
    ¬ Function.Injective (fun x : ℝ => x ^ 2) := by
  refine ⟨fun _ hu => Real.sq_sqrt hu, Real.sqrt_sq_eq_abs,
    fun x hx => (Real.sqrt_sq_eq_abs x).trans (abs_of_nonneg hx), ?_, ?_⟩
  · intro h
    have he := h (-1)
    norm_num [Real.sqrt_sq_eq_abs] at he
  · intro h
    have he : (-1 : ℝ) = 1 := h (by norm_num)
    norm_num at he

abbrev SquareAndPrincipalRootHaveDifferentCompositeDomains := example_12_49

theorem example_12_49_local {x : ℝ} (hx : x ≠ 0) :
    ∃ U V : Set ℝ, IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ x ^ 2 ∈ V ∧
      (fun t : ℝ => t ^ 2) '' U = V ∧ InjOn (fun t : ℝ => t ^ 2) U := by
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨Iio 0, Ioi 0, isOpen_Iio, h, isOpen_Ioi, sq_pos_of_ne_zero hx, ?_, ?_⟩
    · ext u
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact sq_pos_of_ne_zero (ne_of_lt (mem_Iio.mp ht))
      · intro hu
        exact ⟨-Real.sqrt u, neg_lt_zero.mpr (Real.sqrt_pos.2 hu),
          (neg_sq _).trans (Real.sq_sqrt (le_of_lt hu))⟩
    · intro a ha b hb hab
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab with h' | h'
      · exact h'
      · exact ((ne_of_lt (lt_trans ha (neg_pos.mpr hb))) h').elim
  · refine ⟨Ioi 0, Ioi 0, isOpen_Ioi, h, isOpen_Ioi, sq_pos_of_ne_zero hx, ?_, ?_⟩
    · ext u
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact sq_pos_of_ne_zero (ne_of_gt (mem_Ioi.mp ht))
      · intro hu
        exact ⟨Real.sqrt u, Real.sqrt_pos.2 hu, Real.sq_sqrt (le_of_lt hu)⟩
    · exact fun _ ha _ hb => (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).mp

abbrev SquaringIsLocallyBijectiveAwayFromZero := @example_12_49_local

namespace PlanarInverse

abbrev Jac := Jacobian (n := 2) (m := 2)

def Regular (F : Rn 2 → Rn 2) (D : Set (Rn 2)) : Prop :=
  ∀ i, (∀ x ∈ D, ∀ j, ∃ a, HasPartialAt (fun z => F z i) j x a) ∧
    ∀ j, ContinuousOn (Partial (fun z => F z i) j) D

theorem regular_iff (hD : IsOpen D) : Regular F D ↔ ContDiffOn ℝ 1 F D := by
  rw [contDiffOn_piLp 2]
  exact forall_congr' fun i => continuousPartials_iff (f := fun z => F z i) hD

/-- `I` is the neighborhood of the image; `J` is the neighborhood of the input. -/
structure Chart (F : Rn 2 → Rn 2) (D : Set (Rn 2)) (p : Rn 2)
    (I J : Set (Rn 2)) (S : Rn 2 → Rn 2) : Prop where
  openI : IsOpen I
  image : F p ∈ I
  openJ : IsOpen J
  center : p ∈ J
  sub : J ⊆ D
  forward : MapsTo F J I
  backward : MapsTo S I J
  left : LeftInvOn S F J
  right : RightInvOn S F I
  unique : ∀ y ∈ I, ∃! x, x ∈ J ∧ F x = y
  regular : Regular S I

abbrev residual (F : Rn 2 → Rn 2) (i : Fin 2) (q : Rn 2 × Rn 2) : ℝ :=
  F q.2 i - q.1 i

theorem residualLine (i : Fin 2) (h : DifferentiableAt ℝ (fun z => F z i) p)
    (v : Rn 2 × Rn 2) :
    lineDeriv ℝ (residual F i) (y, p) v =
      fderiv ℝ (fun z => F z i) p v.2 - v.1 i := by
  have h₂ := h.hasFDerivAt.comp (f := Prod.snd) (y, p) hasFDerivAt_snd
  have h₁ := (EuclideanSpace.proj i : Rn 2 →L[ℝ] ℝ).hasFDerivAt.comp
    (f := Prod.fst) (y, p) hasFDerivAt_fst
  exact ((h₂.sub h₁).hasLineDerivAt v).lineDeriv

theorem residualSource (i j : Fin 2) (h : DifferentiableAt ℝ (fun z => F z i) p) :
    lineDeriv ℝ (residual F i) (y, p) (0, Axis j) = Jac F p i j := by
  rw [residualLine i h]
  change fderiv ℝ (fun z => F z i) p (Axis j) - 0 =
    lineDeriv ℝ (fun z => F z i) p (Axis j)
  rw [sub_zero, h.lineDeriv_eq_fderiv]

theorem jacIdentity (h : F =ᶠ[𝓝 p] id) : Jac F p = 1 := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) p).congr_of_eventuallyEq h
  ext i j
  rw [Matrix.one_apply]
  exact (p803_l24 hd i j).2.symm.trans (EuclideanSpace.single_apply j (1 : ℝ) i)

theorem chartProduct (hD : IsOpen D) (hr : Regular F D)
    (h : Chart F D p I J S) (hy : y ∈ I) : Jac F (S y) * Jac S y = 1 := by
  have hF := ((regular_iff hD).mp hr).contDiffAt (hD.mem_nhds (h.sub (h.backward hy)))
  have hS := ((regular_iff h.openI).mp h.regular).contDiffAt (h.openI.mem_nhds hy)
  have he : F ∘ S =ᶠ[𝓝 y] id := by
    filter_upwards [h.openI.mem_nhds hy] with z hz using h.right hz
  exact (p806_l66 hS.differentiableAt_one hF.differentiableAt_one).symm.trans (jacIdentity he)

end PlanarInverse

open PlanarInverse

theorem p788_l38 (h : ∀ i, DifferentiableAt ℝ (fun z => F z i) p) (y : Rn 2) :
    (residual F 0 (y, p) = 0 ∧ residual F 1 (y, p) = 0 ↔ F p = y) ∧
    sysJ (residual F 0) (residual F 1) (y, p) = (Jac F p).det := by
  constructor
  · simp only [PlanarInverse.residual, sub_eq_zero]
    constructor
    · rintro ⟨h₀, h₁⟩
      ext i
      fin_cases i
      · exact h₀
      · exact h₁
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · rw [sysJ, SystemMinor, p783_l05, TwoRowJacobian, p782_l77, Matrix.det_fin_two_of,
      sysU, sysV, residualSource 0 0 (h 0), residualSource 1 0 (h 1),
      residualSource 0 1 (h 0), residualSource 1 1 (h 1), Matrix.det_fin_two]

abbrev SubtractTheTargetWithoutChangingTheSourceJacobian := @p788_l38

theorem theorem_12_50_existence (hD : IsOpen D) (hp : p ∈ D) (hr : Regular F D)
    (hd : (Jac F p).det ≠ 0) : ∃ I J S, Chart F D p I J S := by
  have hc (i : Fin 2) : ContDiffOn ℝ 1 (fun z => F z i) D :=
    (continuousPartials_iff hD).mp (hr i)
  have hf (x) (hx : x ∈ D) (i : Fin 2) :=
    ((hc i).contDiffAt (hD.mem_nhds hx)).differentiableAt_one
  let W : Set (Rn 2 × Rn 2) := univ ×ˢ D
  have hW : IsOpen W := isOpen_univ.prod hD
  have hr' (i : Fin 2) : ContDiffOn ℝ 1 (residual F i) W := by
    have hs : ContDiffOn ℝ 1 (fun q : Rn 2 × Rn 2 => F q.2 i) W :=
      (hc i).comp contDiff_snd.contDiffOn (fun _ hq => hq.2)
    exact hs.sub ((EuclideanSpace.proj i : Rn 2 →L[ℝ] ℝ).contDiff.comp contDiff_fst).contDiffOn
  obtain ⟨he, hj⟩ := p788_l38 (hf p hp) (F p)
  obtain ⟨h₀, h₁⟩ := he.mpr rfl
  obtain ⟨I, U, S, hI, hi, hU, hu, hsub, _, hm, hs, heq, _, _⟩ :=
    theorem_12_48 hW (show (F p, p) ∈ W from ⟨mem_univ _, hp⟩) (hr' 0) (hr' 1)
      h₀ h₁ (hj.symm ▸ hd)
  have hUD : U ⊆ D := fun x hx => (hsub (show (F p, x) ∈ I ×ˢ U from ⟨hi, hx⟩)).2
  have he' (y) (hy : y ∈ I) (x) (hx : x ∈ U) : F x = y ↔ S y = x :=
    (p788_l38 (hf x (hUD hx)) y).1.symm.trans (heq y hy x hx)
  have hright : RightInvOn S F I := fun y hy => (he' y hy _ (hm hy)).mpr rfl
  let J := U ∩ F ⁻¹' I
  have hJ : IsOpen J :=
    (((regular_iff hD).mp hr).continuousOn.mono hUD).isOpen_inter_preimage hU hI
  have hm' : MapsTo S I J := by
    intro y hy
    refine ⟨hm hy, ?_⟩
    change F (S y) ∈ I
    rwa [hright hy]
  refine ⟨I, J, S, hI, hi, hJ, ⟨hu, hi⟩, fun _ hx => hUD hx.1, fun _ hx => hx.2,
    hm', fun x hx => (he' _ hx.2 x hx.1).mp rfl, hright, ?_, (regular_iff hI).mpr hs⟩
  exact fun y hy => ⟨S y, ⟨hm' hy, hright hy⟩,
    fun x hx => ((he' y hy x hx.1.1).mp hx.2).symm⟩

abbrev NonzeroJacobianGivesTwoOpenInverseNeighborhoods := @theorem_12_50_existence

theorem note_287 (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    A * B = 1 ↔ A.det ≠ 0 ∧ B = A.det⁻¹ • !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
  have hinv : A⁻¹ = A.det⁻¹ • !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  rw [← hinv]
  constructor
  · exact fun h => ⟨Matrix.det_ne_zero_of_right_inverse h, (Matrix.inv_eq_right_inv h).symm⟩
  · rintro ⟨h, rfl⟩
    exact Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr h)

abbrev SolveTheFourEntriesOfARightInverse := note_287

theorem exercise_12_8_13_corrected (hD : IsOpen D) (hp : p ∈ D) (hr : Regular F D)
    (hd : (Jac F p).det ≠ 0) :
    ∃ I J S, Chart F D p I J S ∧ ∀ y ∈ I,
      let A := Jac F (S y)
      A * Jac S y = 1 ∧ A.det ≠ 0 ∧
        Jac S y = A.det⁻¹ • !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
  obtain ⟨I, J, S, h⟩ := theorem_12_50_existence hD hp hr hd
  refine ⟨I, J, S, h, fun y hy => ?_⟩
  have hm := chartProduct hD hr h hy
  exact ⟨hm, (note_287 _ _).mp hm⟩

abbrev InverseFunctionTheoremByTheMatrixChainRule := @exercise_12_8_13_corrected

theorem exercise_12_6_10_corrected (hD : IsOpen D) (hr : Regular F D)
    (hc : Chart F D p I J S) (hy : y ∈ I) :
    let A := Jac F (S y)
    HasPartialAt (fun z => S z 0) 0 y (A 1 1 / A.det) ∧
    HasPartialAt (fun z => S z 0) 1 y (-A 0 1 / A.det) ∧
    HasPartialAt (fun z => S z 1) 0 y (-A 1 0 / A.det) ∧
    HasPartialAt (fun z => S z 1) 1 y (A 0 0 / A.det) := by
  let A := Jac F (S y)
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![A 1 1, -A 0 1; -A 1 0, A 0 0]
  have hm := chartProduct hD hr hc hy
  have h (i j : Fin 2) : HasPartialAt (fun z => S z i) j y (C i j / A.det) := by
    obtain ⟨a, ha⟩ := (hc.regular i).1 y hy j
    have he : Jac S y = A.det⁻¹ • C := ((note_287 _ _).mp hm).2
    have hv : Jac S y i j = a := p713_l18 ha
    rw [he, Matrix.smul_apply, smul_eq_mul] at hv
    rw [div_eq_inv_mul, hv]
    exact ha
  exact ⟨h 0 0, h 0 1, h 1 0, h 1 1⟩

abbrev InversePartialsHavePositiveDiagonalAndNegativeOffDiagonalCofactors :=
  @exercise_12_6_10_corrected

theorem theorem_12_50_corrected (hD : IsOpen D) (hp : p ∈ D) (hr : Regular F D)
    (hd : (Jac F p).det ≠ 0) :
    ∃ I J S, Chart F D p I J S ∧ ∀ y ∈ I,
      let A := Jac F (S y)
      A.det ≠ 0 ∧
      HasPartialAt (fun z => S z 0) 0 y (A 1 1 / A.det) ∧
      HasPartialAt (fun z => S z 0) 1 y (-A 0 1 / A.det) ∧
      HasPartialAt (fun z => S z 1) 0 y (-A 1 0 / A.det) ∧
      HasPartialAt (fun z => S z 1) 1 y (A 0 0 / A.det) := by
  obtain ⟨I, J, S, h, h'⟩ := exercise_12_8_13_corrected hD hp hr hd
  exact ⟨I, J, S, h, fun y hy =>
    ⟨(h' y hy).2.1, exercise_12_6_10_corrected hD hr h hy⟩⟩

abbrev PlanarInverseFunctionTheoremWithCorrectedCofactors := @theorem_12_50_corrected

theorem exercise_12_6_14 (hD : IsOpen D) (hp : p ∈ D) (hr : Regular F D)
    (hd : (Jac F p).det ≠ 0) :
    ∃ I J S, Chart F D p I J S ∧
      ∀ y ∈ I, (Jac S y).det = (Jac F (S y)).det⁻¹ := by
  obtain ⟨I, J, S, h, h'⟩ := exercise_12_8_13_corrected hD hp hr hd
  refine ⟨I, J, S, h, fun y hy => ?_⟩
  rw [← Matrix.inv_eq_right_inv (h' y hy).1, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]

abbrev InverseJacobianDeterminantIsTheReciprocal := @exercise_12_6_14

/-- Both printed minus signs on the diagonal fail even for the identity.
Every local right inverse is forced to have identity derivative there. -/
theorem theorem_12_50_counterexample (p : Rn 2) :
    IsOpen (Set.univ : Set (Rn 2)) ∧ p ∈ (Set.univ : Set (Rn 2)) ∧
    Regular id univ ∧ (Jac id p).det ≠ 0 ∧
    ∀ S : Rn 2 → Rn 2, id ∘ S =ᶠ[𝓝 p] id →
      let A := Jac id (S p)
      Jac S p 0 0 ≠ -A 1 1 / A.det ∧ Jac S p 1 1 ≠ -A 0 0 / A.det := by
  have hj (q : Rn 2) : Jac id q = 1 := jacIdentity EventuallyEq.rfl
  refine ⟨isOpen_univ, mem_univ _, (regular_iff isOpen_univ).mpr contDiffOn_id,
    by simp [hj], fun S hS => ?_⟩
  have h : Jac S p = 1 := jacIdentity hS
  dsimp only
  rw [h, hj]
  norm_num [Matrix.one_apply]

abbrev IdentityRefutesBothPrintedDiagonalSigns := theorem_12_50_counterexample

/-- In the printed computation the x-column gives a zero determinant
for the identity, whereas replacing `gᵤ` by another `fᵤ` gives one. -/
theorem p789_l07_counterexample (p : Rn 2) :
    let A := Jac id p
    let X := !![A 0 0, -1; A 1 0, 0]
    let X' := !![A 0 0, -1; A 0 0, 0]
    A.det ≠ 0 ∧ X.det ≠ X'.det ∧
      A 1 1 ≠ -X.det / A.det ∧ A 1 1 ≠ -X'.det / A.det := by
  have hj : Jac id p = 1 := jacIdentity EventuallyEq.rfl
  dsimp only
  rw [hj]
  norm_num [Matrix.det_fin_two_of, Matrix.one_apply]

abbrev WrongColumnAndRepeatedFirstEntryGiveDifferentWrongAnswers := p789_l07_counterexample

theorem p789_l07_corrected (hD : IsOpen D) (hr : Regular F D)
    (hc : Chart F D p I J S) (hy : y ∈ I) :
    let R := residual F
    let q := (y, S y)
    let M := SystemMinor (R 0) (R 1) q sysU (sysX 1)
    M = -Jac F (S y) 0 0 ∧
      HasPartialAt (fun z => S z 1) 1 y (-M / sysJ (R 0) (R 1) q) := by
  have hF (i : Fin 2) : DifferentiableAt ℝ (fun z => F z i) (S y) :=
    (((continuousPartials_iff hD).mp (hr i)).contDiffAt
      (hD.mem_nhds (hc.sub (hc.backward hy)))).differentiableAt_one
  have he (i : Fin 2) :
      lineDeriv ℝ (residual F i) (y, S y) (sysX 1) = -(Axis (1 : Fin 2)) i := by
    rw [residualLine i (hF i)]
    simp [sysX]
  have hd : SystemMinor (residual F 0) (residual F 1) (y, S y) sysU (sysX 1) =
      -Jac F (S y) 0 0 := by
    rw [SystemMinor, p783_l05, TwoRowJacobian, p782_l77, Matrix.det_fin_two_of, he 0, he 1,
      sysU, residualSource 0 0 (hF 0), residualSource 1 0 (hF 1)]
    simp [Axis, p713_l04, EuclideanSpace.single_apply]
  refine ⟨hd, ?_⟩
  rw [hd, neg_neg, (p788_l38 hF y).2]
  exact (exercise_12_6_10_corrected hD hr hc hy).2.2.2

abbrev SecondInverseComponentUsesTheYColumn := @p789_l07_corrected

end Bruckner.ElementaryRealAnalysis.Chapter12
