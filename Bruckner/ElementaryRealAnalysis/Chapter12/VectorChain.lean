import Bruckner.ElementaryRealAnalysis.Chapter12.Jacobian
import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Bruckner.ElementaryRealAnalysis.Chapter12.VectorDerivativeReview
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §§12.8.4–5. Operator norms, the two normalized errors in the proof
of (109), and the coordinate forms of the vector chain rule. The proof
also works with a scalar input, intermediate space or output. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set Metric Asymptotics
open scoped Topology

variable {n m p q : ℕ}

abbrev p808_l08 (A : Rn n →L[ℝ] Rn m) : ℝ := ‖A‖

abbrev EuclideanOperatorNorm := @p808_l08

theorem p808_l06 [NeZero n] (A : Rn n →L[ℝ] Rn m) :
    IsCompact (sphere (0 : Rn n) 1) ∧ Continuous (fun x => ‖A x‖) ∧
    IsGreatest ((fun x => ‖A x‖) '' sphere (0 : Rn n) 1) ‖A‖ := by
  have hs := isCompact_sphere (0 : Rn n) 1
  have hn : (sphere (0 : Rn n) 1).Nonempty :=
    ⟨Axis 0, mem_sphere_zero_iff_norm.mpr (by simp [Axis, p713_l04, EuclideanSpace.norm_single])⟩
  have hc := A.continuous.norm
  obtain ⟨x, hx, hm⟩ := hs.exists_isMaxOn hn hc.continuousOn
  have hub : ∀ y ∈ sphere (0 : Rn n) 1, ‖A y‖ ≤ ‖A‖ := by
    intro y hy
    simpa only [mem_sphere_zero_iff_norm.mp hy, mul_one] using A.le_opNorm y
  refine ⟨hs, hc, ⟨x, hx, le_antisymm (hub x hx) ?_⟩, ?_⟩
  · exact ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
      fun y hy => isMaxOn_iff.mp hm y (mem_sphere_zero_iff_norm.mpr hy)
  · rintro _ ⟨y, hy, rfl⟩
    exact hub y hy

abbrev OperatorNormIsAnAttainedMaximum := @p808_l06

theorem p808_l12 (A : Rn n →L[ℝ] Rn m) {x : Rn n} (hx : x ≠ 0) :
    ‖A x‖ = ‖A (‖x‖⁻¹ • x)‖ * ‖x‖ ∧ ‖A x‖ ≤ ‖A‖ * ‖x‖ := by
  refine ⟨?_, A.le_opNorm x⟩
  rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    mul_comm _ ‖x‖, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]

abbrev NormalizeBeforeApplyingTheOperatorBound := @p808_l12

theorem exercise_12_8_6 (n m : ℕ) [NeZero n] :
    Nonempty (Module ℝ (Rn n →ₗ[ℝ] Rn m)) ∧
    ∀ (A B : Rn n →ₗ[ℝ] Rn m) (c : ℝ),
      (∀ x, (A + B) x = A x + B x ∧ (c • A) x = c • A x) ∧
      IsGreatest ((fun x => ‖A x‖) '' sphere (0 : Rn n) 1) ‖A.toContinuousLinearMap‖ ∧
      0 ≤ ‖A.toContinuousLinearMap‖ ∧ (‖A.toContinuousLinearMap‖ = 0 ↔ A = 0) ∧
      ‖(A + B).toContinuousLinearMap‖ ≤ ‖A.toContinuousLinearMap‖ + ‖B.toContinuousLinearMap‖ ∧
      ‖(c • A).toContinuousLinearMap‖ = |c| * ‖A.toContinuousLinearMap‖ := by
  refine ⟨⟨inferInstance⟩, fun A B c => ⟨fun _ => ⟨rfl, rfl⟩,
    (p808_l06 A.toContinuousLinearMap).2.2, norm_nonneg _, ?_, ?_, ?_⟩⟩
  · rw [norm_eq_zero]
    exact LinearMap.toContinuousLinearMap.map_eq_zero_iff
  · rw [map_add]
    exact norm_add_le _ _
  · rw [map_smul, norm_smul, Real.norm_eq_abs]

abbrev TheSpaceOfAllLinearTransformationsWithItsMaximumNorm := exercise_12_8_6

section Proof

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : F → G} {A : E →L[ℝ] F} {B : F →L[ℝ] G} {x : E}

theorem p809_l16 :
    HasFDerivAt f A x ↔
      Tendsto (fun h => ‖f (x + h) - f x - A h‖ / ‖h‖) (𝓝 0) (𝓝 0) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, ← isLittleO_norm_left, ← isLittleO_norm_right]
  apply isLittleO_iff_tendsto
  intro h hh
  have : h = 0 := norm_eq_zero.mp hh
  simp [this]

abbrev TotalDerivativeByTheNormalizedErrorLimit := @p809_l16

/-- Apply this once at `x` and once at `f x`. The coefficient is zero
at zero, so a nonzero first step may have exactly zero image step. -/
theorem p809_l21 (hf : HasFDerivAt f A x) :
    ∃ e : E → F, Tendsto e (𝓝 0) (𝓝 0) ∧
      ∀ h, f (x + h) - f x - A h = ‖h‖ • e h := by
  refine ⟨fun h => ‖h‖⁻¹ • (f (x + h) - f x - A h),
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf).norm_right.tendsto_inv_smul_nhds_zero, ?_⟩
  intro h
  by_cases hh : h = 0
  · simp [hh]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hh), one_smul]

abbrev VanishingVectorCoefficientForEitherRemainder := @p809_l21

variable {e : E → F} {d : F → G}

theorem p809_l34 (he : ∀ h, f (x + h) - f x - A h = ‖h‖ • e h) (h : E) :
    f (x + h) - f x = A h + ‖h‖ • e h ∧
    ‖f (x + h) - f x‖ ≤ (‖A‖ + ‖e h‖) * ‖h‖ := by
  have hk := (sub_eq_iff_eq_add'.mp (he h))
  refine ⟨hk, ?_⟩
  rw [hk, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) ?_)
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm]

abbrev ImageStepAndItsNormBound := @p809_l34

theorem p810_l04 (he : ∀ h, f (x + h) - f x - A h = ‖h‖ • e h)
    (hd : ∀ k, g (f x + k) - g (f x) - B k = ‖k‖ • d k) (h : E) :
    let k := f (x + h) - f x
    f (x + h) = f x + k ∧
    (g ∘ f) (x + h) - (g ∘ f) x - B (A h) = g (f x + k) - g (f x) - B (A h) ∧
    (g ∘ f) (x + h) - (g ∘ f) x - B (A h) = ‖h‖ • B (e h) + ‖k‖ • d k := by
  let k := f (x + h) - f x
  have hk : f (x + h) = f x + k := by unfold k; abel
  have hb : B k - B (A h) = ‖h‖ • B (e h) := by
    rw [← map_sub, show k - A h = ‖h‖ • e h from he h, map_smul]
  refine ⟨hk, ?_, ?_⟩
  · exact congrArg (fun y => g y - g (f x) - B (A h)) hk
  · change g (f (x + h)) - g (f x) - B (A h) = ‖h‖ • B (e h) + ‖k‖ • d k
    rw [hk, ← hb, ← hd k]
    abel

abbrev ExactDecompositionOfTheCompositeRemainder := @p810_l04

/-- In (116) the first summand needs the norm of the vector `E₁(h)`.
The real estimate holds even at zero with totalized division. -/
theorem p810_l22_corrected (he : ∀ h, f (x + h) - f x - A h = ‖h‖ • e h)
    (hd : ∀ k, g (f x + k) - g (f x) - B k = ‖k‖ • d k) (h : E) :
    let k := f (x + h) - f x
    ‖(g ∘ f) (x + h) - (g ∘ f) x - B (A h)‖ / ‖h‖ ≤
      (‖‖h‖ • B (e h)‖ + ‖‖k‖ • d k‖) / ‖h‖ ∧
    (‖‖h‖ • B (e h)‖ + ‖‖k‖ • d k‖) / ‖h‖ ≤
      ‖B‖ * ‖e h‖ + ‖d k‖ * (‖A‖ + ‖e h‖) := by
  let k := f (x + h) - f x
  constructor
  · rw [(p810_l04 he hd h).2.2]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
  · by_cases hh : h = 0
    · rw [hh, norm_zero, div_zero]
      positivity
    rw [div_le_iff₀ (norm_pos_iff.mpr hh), norm_smul, norm_smul,
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    calc
      _ ≤ ‖h‖ * (‖B‖ * ‖e h‖) + ((‖A‖ + ‖e h‖) * ‖h‖) * ‖d k‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (p809_l34 he h).2 (norm_nonneg _))
      _ = _ := by ring

abbrev CompositeErrorControlledByBothErrorNorms := @p810_l22_corrected

/-- Even when the intermediate space is scalar the printed first term
can be negative. Take the outer map to be identity, with zero error. -/
theorem p810_l22_counterexample :
    ∃ f e : ℝ → ℝ, HasFDerivAt f (0 : ℝ →L[ℝ] ℝ) 0 ∧ Tendsto e (𝓝 0) (𝓝 0) ∧
      (∀ h, f (0 + h) - f 0 = ‖h‖ • e h) ∧
      ¬ ‖f 1 - f 0‖ / ‖(1 : ℝ)‖ ≤ ‖ContinuousLinearMap.id ℝ ℝ‖ * e 1 + 0 := by
  refine ⟨fun t => -(t * t), fun t => -‖t‖, ?_, ?_, ?_, ?_⟩
  · have h := hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)
    simpa only [Pi.neg_def, Pi.mul_def, id_eq, zero_smul, add_zero, neg_zero] using (h.mul h).neg
  · simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).norm.neg
  · intro h
    simp only [zero_add, zero_mul, neg_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs,
      mul_neg, ← sq, sq_abs] <;> ring
  · norm_num [ContinuousLinearMap.norm_id]

abbrev SignedFirstErrorDoesNotBoundEvenAScalarRemainder := p810_l22_counterexample

theorem p810_l24 (hf : ContinuousAt f x) (he : Tendsto e (𝓝 0) (𝓝 0))
    (hd : Tendsto d (𝓝 0) (𝓝 0)) (A : E →L[ℝ] F) (B : F →L[ℝ] G) :
    let k := fun h => f (x + h) - f x
    Tendsto k (𝓝 0) (𝓝 0) ∧ Tendsto (d ∘ k) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun h => ‖B‖ * ‖e h‖ + ‖d (k h)‖ * (‖A‖ + ‖e h‖)) (𝓝 0) (𝓝 0) := by
  have ht : Tendsto (fun h : E => x + h) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_id (α := E) (x := 𝓝 0)).const_add x
  have hk : Tendsto (fun h => f (x + h) - f x) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (hf.tendsto.comp ht).sub_const (f x)
  refine ⟨hk, hd.comp hk, ?_⟩
  simpa [Function.comp_def] using
    (he.norm.const_mul ‖B‖).add ((hd.comp hk).norm.mul (he.norm.const_add ‖A‖))

abbrev ImageStepSecondErrorAndMajorantTendToZero := @p810_l24

theorem p811_l04 (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B (f x)) :
    Tendsto (fun h => ‖(g ∘ f) (x + h) - (g ∘ f) x - B (A h)‖ / ‖h‖) (𝓝 0) (𝓝 0) := by
  obtain ⟨e, he, heq⟩ := p809_l21 hf
  obtain ⟨d, hd, hdq⟩ := p809_l21 hg
  refine squeeze_zero (fun _ => div_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    (p810_l24 hf.continuousAt he hd A B).2.2
  intro h
  exact (p810_l22_corrected heq hdq h).1.trans (p810_l22_corrected heq hdq h).2

abbrev CompositeNormalizedErrorVanishesBySqueezing := @p811_l04

theorem theorem_12_58 {D : Set E} {H : Set F} (hD : IsOpen D) (hx : x ∈ D)
    (hH : IsOpen H) (hmap : MapsTo f D H)
    (hf : DifferentiableWithinAt ℝ f D x) (hg : DifferentiableWithinAt ℝ g H (f x)) :
    HasFDerivAt (g ∘ f) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x ∧
    DifferentiableAt ℝ (g ∘ f) x ∧
    fderiv ℝ (g ∘ f) x = (fderiv ℝ g (f x)).comp (fderiv ℝ f x) := by
  have h : HasFDerivAt (g ∘ f) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x :=
    p809_l16.mpr (p811_l04 (hf.differentiableAt (hD.mem_nhds hx)).hasFDerivAt
      (hg.differentiableAt (hH.mem_nhds (hmap hx))).hasFDerivAt)
  exact ⟨h, h.differentiableAt, h.fderiv⟩

abbrev VectorChainRuleOnOpenDomains := @theorem_12_58

theorem vectorChainAt (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B (f x)) :
    HasFDerivAt (g ∘ f) (B.comp A) x := by
  have h := (theorem_12_58 isOpen_univ (mem_univ x) isOpen_univ (mapsTo_univ f _)
    hf.differentiableAt.differentiableWithinAt hg.differentiableAt.differentiableWithinAt).1
  rwa [hf.fderiv, hg.fderiv] at h

end Proof

set_option maxHeartbeats 800000 in
theorem p809_l20 {f : Rn n → Rn m} {g : Rn m → Rn p} {x : Rn n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    Tendsto (fun h => oneNorm ((g ∘ f) (x + h) - (g ∘ f) x -
      fderiv ℝ g (f x) (fderiv ℝ f x h)) / oneNorm h) (𝓝[≠] 0) (𝓝 0) :=
  (p802_l51 (f := g ∘ f) (x := x) (L := (fderiv ℝ g (f x)).comp (fderiv ℝ f x))).mp
    (vectorChainAt hf.hasFDerivAt hg.hasFDerivAt)

abbrev CompositeRemainderInTheBooksSumNorm := @p809_l20

theorem p805_l22 {u v : ℝ → ℝ} {a b t : ℝ} (hu : HasDerivAt u a t)
    (hv : HasDerivAt v b (u t)) : HasDerivAt (v ∘ u) (b * a) t := by
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, mul_comm] using (vectorChainAt hu.hasFDerivAt hv.hasFDerivAt).hasDerivAt

abbrev ScalarChainRuleAsAOneDimensionalSpecialCase := @p805_l22

theorem p805_l26 {u : Rn n → Rn m} {v : Rn m → ℝ} {z : Rn n} {i : Fin n} {a : Rn m}
    (hu : HasLineDerivAt ℝ u a z (Axis i)) (hv : DifferentiableAt ℝ v (u z)) :
    HasPartialAt (v ∘ u) i z (∑ j, Partial v j (u z) * a j) := by
  let γ : ℝ → Rn m := fun t => u (z + t • Axis i)
  have hγ : HasDerivAt γ a 0 := hu
  have hv' : DifferentiableAt ℝ v (γ 0) := by simpa [γ] using hv
  have h := (vectorChainAt hγ.hasFDerivAt hv'.hasFDerivAt).hasDerivAt
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
    p736_l13 hv'] at h
  simpa only [γ, zero_smul, add_zero, HasPartialAt, p713_l10, HasLineDerivAt,
    Function.comp_def] using h

abbrev CoordinateChainRuleNeedsOnlyTheInnerCoordinateLine := @p805_l26

theorem p806_l04 {f : Rn 2 → Rn 2} {g : Rn 2 → ℝ} {x : Rn 2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) (j : Fin 2) :
    Partial (g ∘ f) j x = (ScalarDerivativeRow g (f x) * Jacobian f x) 0 j ∧
    Partial (g ∘ f) j x =
      Partial g 0 (f x) * Partial (fun z => f z 0) j x +
      Partial g 1 (f x) * Partial (fun z => f z 1) j x := by
  have h := p713_l18 (p805_l26 (hf.hasFDerivAt.hasLineDerivAt (Axis j)) hg)
  rw [Fin.sum_univ_two, ← jacobian_apply_axis hf 0 j, ← jacobian_apply_axis hf 1 j] at h
  exact ⟨by rw [Matrix.mul_apply, Fin.sum_univ_two]; exact h, h⟩

abbrev TheTwoColumnsOfThePlanarChainSchema := @p806_l04

theorem p806_l57 {f : Rn 2 → Rn 2} {g : Rn 2 → ℝ} {x : Rn 2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    ScalarDerivativeRow (g ∘ f) x = ScalarDerivativeRow g (f x) * Jacobian f x := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact (p806_l04 hf hg j).1

abbrev PlanarCompositeDerivativeIsTheRowMatrixProduct := @p806_l57

theorem p806_l66 {f : Rn n → Rn m} {g : Rn m → Rn p} {x : Rn n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    Jacobian (g ∘ f) x = Jacobian g (f x) * Jacobian f x := by
  have h := vectorChainAt hf.hasFDerivAt hg.hasFDerivAt
  ext i j
  rw [jacobian_apply_axis h.differentiableAt, h.fderiv,
    ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  simpa only [jacobian_apply_axis hf, jacobian_apply_axis hg] using
    p802_l59 (fderiv ℝ g (f x)) (fderiv ℝ f x (Axis j)) i

abbrev JacobianOfACompositionIsTheMatrixProduct := @p806_l66

theorem exercise_12_8_7 {u : Rn n → ℝ} {x : Rn n} (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (Real.exp ∘ u) x ∧
    fderiv ℝ (Real.exp ∘ u) x = Real.exp (u x) • fderiv ℝ u x := by
  have hd := vectorChainAt hu.hasFDerivAt (Real.hasDerivAt_exp (u x)).hasFDerivAt
  refine ⟨hd.differentiableAt, hd.fderiv.trans ?_⟩
  ext v
  simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]

abbrev ExponentialDifferentialWithoutAnExtraHypothesis := @exercise_12_8_7

theorem exercise_12_8_8 {u v : ℝ → ℝ} {a b t : ℝ} {g : Rn 2 → ℝ}
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t)
    (hg : DifferentiableAt ℝ g !₂[u t, v t]) :
    HasDerivAt (fun s => g !₂[u s, v s])
      (Partial g 0 !₂[u t, v t] * a + Partial g 1 !₂[u t, v t] * b) t := by
  have hp : HasDerivAt (fun s => ![u s, v s]) ![a, b] t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hu
    · exact hv
  let L := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  have hγ : HasDerivAt (fun s => (!₂[u s, v s] : Rn 2)) !₂[a, b] t :=
    L.hasFDerivAt.comp_hasDerivAt t hp
  have h := (vectorChainAt hγ.hasFDerivAt hg.hasFDerivAt).hasDerivAt
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
    p736_l13 hg, Fin.sum_univ_two] at h
  exact h

abbrev TwoBranchesFromTheSameParameter := @exercise_12_8_8

theorem exercise_12_8_9 {u : ℝ → ℝ} {a t : ℝ} {g : Rn 2 → ℝ}
    (hu : HasDerivAt u a t) (hg : DifferentiableAt ℝ g !₂[u t, t]) :
    HasDerivAt (fun s => g !₂[u s, s])
      (Partial g 0 !₂[u t, t] * a + Partial g 1 !₂[u t, t]) t := by
  simpa only [id_eq, mul_one] using exercise_12_8_8 hu (hasDerivAt_id t) hg

abbrev DirectAndIndirectDependenceOnOneParameter := @exercise_12_8_9

section ThreeMaps

variable {D : Set (Rn n)} {H : Set (Rn m)} {K : Set (Rn p)}
  {f : Rn n → Rn m} {g : Rn m → Rn p} {h : Rn p → Rn q} {x : Rn n}

theorem note_286 (hD : IsOpen D) (hx : x ∈ D) (hH : IsOpen H) (hK : IsOpen K)
    (hfD : MapsTo f D H) (hgH : MapsTo g H K)
    (hf : DifferentiableWithinAt ℝ f D x) (hg : DifferentiableWithinAt ℝ g H (f x))
    (hh : DifferentiableWithinAt ℝ h K (g (f x))) :
    HasFDerivAt (h ∘ g ∘ f)
      ((fderiv ℝ h (g (f x))).comp ((fderiv ℝ g (f x)).comp (fderiv ℝ f x))) x := by
  have hgf := theorem_12_58 hD hx hH hfD hf hg
  have ht := (theorem_12_58 hD hx hK (hgH.comp hfD) hgf.2.1.differentiableWithinAt hh).1
  rwa [hgf.2.2] at ht

abbrev OpenSetsAndThreeSuccessiveBasePoints := @note_286

theorem exercise_12_8_10 (hD : IsOpen D) (hx : x ∈ D) (hH : IsOpen H) (hK : IsOpen K)
    (hfD : MapsTo f D H) (hgH : MapsTo g H K)
    (hf : DifferentiableWithinAt ℝ f D x) (hg : DifferentiableWithinAt ℝ g H (f x))
    (hh : DifferentiableWithinAt ℝ h K (g (f x))) :
    DifferentiableAt ℝ (h ∘ g ∘ f) x ∧
    fderiv ℝ (h ∘ g ∘ f) x =
      (fderiv ℝ h (g (f x))).comp ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) ∧
    Jacobian (h ∘ g ∘ f) x = Jacobian h (g (f x)) * Jacobian g (f x) * Jacobian f x := by
  have ht := note_286 hD hx hH hK hfD hgH hf hg hh
  have hf' := hf.differentiableAt (hD.mem_nhds hx)
  have hg' := hg.differentiableAt (hH.mem_nhds (hfD hx))
  have hh' := hh.differentiableAt (hK.mem_nhds (hgH (hfD hx)))
  refine ⟨ht.differentiableAt, ht.fderiv, ?_⟩
  rw [p806_l66 (hg'.comp x hf') hh', p806_l66 hf' hg', Matrix.mul_assoc] <;> rfl

abbrev TripleCompositionAndTheThreeJacobianFactors := @exercise_12_8_10

end ThreeMaps
end Bruckner.ElementaryRealAnalysis.Chapter12
