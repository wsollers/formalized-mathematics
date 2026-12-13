import Bruckner.ElementaryRealAnalysis.Chapter11.NormsAlternatives
import Bruckner.ElementaryRealAnalysis.Chapter12.VectorDerivativeReview
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! §12.8.2. The limit in (101) uses nonzero increments. We compare
both norms and the filter for the increment, not just the numerator.
An open-domain function is represented by any extension off the domain. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Asymptotics Set
open scoped Topology

variable {n m : ℕ} {f g : Rn n → Rn m} {x : Rn n} {T : Rn n →L[ℝ] Rn m}

private theorem puncturedRatio {E : Type*} [NormedAddCommGroup E] {a b : E → ℝ}
    (hb : b 0 = 0) (hab : ∀ y, b y = 0 → a y = 0) :
    a =o[𝓝 0] b ↔ Tendsto (fun y => a y / b y) (𝓝[≠] 0) (𝓝 0) := by
  rw [isLittleO_iff_tendsto hab]
  simpa only [ContinuousAt, hb, div_zero] using
    (continuousAt_iff_punctured_nhds (f := fun y => a y / b y) (a := (0 : E)))

theorem p799_l44 :
    HasFDerivAt f T x ↔
      Tendsto (fun h => ‖f (x + h) - f x - T h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, ← isLittleO_norm_norm]
  refine puncturedRatio norm_zero ?_
  intro h hh
  simp [norm_eq_zero.mp hh]

abbrev EuclideanVectorDerivativeByPuncturedRelativeError := @p799_l44

/- Separate types keep the two norm instances apart. For the application
below `e` is algebraically the identity on the same finite-dimensional space. -/
private theorem normComparison {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗ[ℝ] F) {N : E → ℝ} (hN : RealVectorNormLaws N) :
    (∃ C : ℝ, ∀ z, N z ≤ C * ‖e z‖) ∧ (∃ C : ℝ, ∀ z, ‖e z‖ ≤ C * N z) := by
  letI : Norm E := ⟨N⟩
  letI : NormedAddCommGroup E := NormedAddCommGroup.ofCore hN
  letI : NormedSpace ℝ E := NormedSpace.ofCore hN
  let a := e.toContinuousLinearEquiv
  refine ⟨⟨‖a.symm.toContinuousLinearMap‖, fun z => ?_⟩,
    ⟨‖a.toContinuousLinearMap‖, fun z => a.toContinuousLinearMap.le_opNorm z⟩⟩
  have h := a.symm.toContinuousLinearMap.le_opNorm (a z)
  change ‖a.symm (a z)‖ ≤ ‖a.symm.toContinuousLinearMap‖ * ‖a z‖ at h
  rw [a.symm_apply_apply] at h
  exact h

private theorem normComparisonAlong {ι : Type*} (l : Filter ι) (u : ι → Rn n)
    {N : Rn n → ℝ} (hN : RealVectorNormLaws N) :
    (fun i => N (u i)) =O[l] u ∧ u =O[l] (fun i => N (u i)) := by
  obtain ⟨⟨C, hC⟩, ⟨B, hB⟩⟩ := normComparison (LinearEquiv.refl ℝ (Rn n)) hN
  have hn (i : ι) : ‖N (u i)‖ = N (u i) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (((note_264 N).mp hN).1 (u i)).1]
  constructor
  · refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun i => ?_⟩
    rw [hn]
    exact hC (u i)
  · refine isBigO_iff.mpr ⟨B, Eventually.of_forall fun i => ?_⟩
    rw [hn]
    exact hB (u i)

variable {N N' : Rn n → ℝ} {M M' : Rn m → ℝ}

theorem p800_l05 {ι : Type*} {l : Filter ι} {u : ι → Rn n} (hN : RealVectorNormLaws N) :
    Tendsto u l (𝓝 x) ↔ Tendsto (fun i => N (u i - x)) l (𝓝 0) := by
  obtain ⟨h₁, h₂⟩ := normComparisonAlong l (fun i => u i - x) hN
  rw [← tendsto_sub_nhds_zero_iff]
  exact ⟨h₁.trans_tendsto, h₂.trans_tendsto⟩

abbrev ConvergenceByAnyFiniteDimensionalNorm := @p800_l05

theorem p800_l05_filter (hN : RealVectorNormLaws N) :
    Filter.comap N (𝓝[≠] (0 : ℝ)) = 𝓝[≠] (0 : Rn n) := by
  have ht (l : Filter (Rn n)) :
      Tendsto N l (𝓝[≠] 0) ↔ Tendsto id l (𝓝[≠] 0) := by
    obtain ⟨h₁, h₂⟩ := normComparisonAlong l id hN
    have h0 (z : Rn n) : N z = 0 ↔ z = 0 := (((note_264 N).mp hN).1 z).2
    rw [tendsto_nhdsWithin_iff, tendsto_nhdsWithin_iff]
    exact and_congr ⟨h₂.trans_tendsto, h₁.trans_tendsto⟩
      (by simp only [mem_compl_iff, mem_singleton_iff, h0, id_eq])
  refine le_antisymm ?_ ((ht _).mpr tendsto_id).le_comap
  have h := (ht _).mp (tendsto_comap (f := N) (x := 𝓝[≠] (0 : ℝ)))
  simpa only [Tendsto, Filter.map_id] using h

abbrev NonzeroIncrementsShrinkInAnyNorm := @p800_l05_filter

theorem p800_l04 (hN : RealVectorNormLaws N) (hM : RealVectorNormLaws M) :
    HasFDerivAt f T x ↔
      Tendsto (fun h => M (f (x + h) - f x - T h) / N h) (𝓝[≠] 0) (𝓝 0) := by
  let r : Rn n → Rn m := fun h => f (x + h) - f x - T h
  have nz (z : Rn n) : N z = 0 ↔ z = 0 := (((note_264 N).mp hN).1 z).2
  have mz (z : Rn m) : M z = 0 ↔ z = 0 := (((note_264 M).mp hM).1 z).2
  have hr (h : Rn n) (hh : N h = 0) : M (r h) = 0 := by
    apply (mz _).mpr
    simp [r, (nz h).mp hh]
  obtain ⟨h₁, h₂⟩ := normComparisonAlong (𝓝 0) (fun h : Rn n => h) hN
  obtain ⟨h₃, h₄⟩ := normComparisonAlong (𝓝 0) r hM
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Iff.trans ?_ (puncturedRatio (a := fun h => M (r h)) (b := N) ((nz 0).mpr rfl) hr)
  exact ⟨fun h => (h₃.trans_isLittleO h).trans_isBigO h₂,
    fun h => (h₄.trans_isLittleO h).trans_isBigO h₁⟩

abbrev IndependentInputAndOutputNormsForTheDerivative := @p800_l04

theorem p800_l06 :
    HasFDerivAt f T x ↔
      Tendsto (fun h => oneNorm (f (x + h) - f x - T h) / oneNorm h) (𝓝[≠] 0) (𝓝 0) :=
  p800_l04 (exercise_11_2_6_a n) (exercise_11_2_6_a m)

abbrev SumOfAbsoluteCoordinatesDerivativeCriterion := @p800_l06

abbrev definition_12_53 (f : Rn n → Rn m) (D : Set (Rn n)) (x : Rn n) : Prop :=
  DifferentiableWithinAt ℝ f D x

abbrev VectorDifferentiableOnDomainAt := @definition_12_53

theorem definition_12_53_iff {D : Set (Rn n)} (hD : IsOpen D) (hx : x ∈ D) :
    VectorDifferentiableOnDomainAt f D x ↔
      ∃ A : Rn n →ₗ[ℝ] Rn m,
        Tendsto (fun h => oneNorm (f (x + h) - f x - A h) / oneNorm h) (𝓝[≠] 0) (𝓝 0) := by
  constructor
  · intro hf
    have hd : DifferentiableWithinAt ℝ f D x := hf
    have h := hd.differentiableAt (hD.mem_nhds hx)
    exact ⟨(fderiv ℝ f x).toLinearMap, p800_l06.mp h.hasFDerivAt⟩
  · rintro ⟨A, hA⟩
    have h : HasFDerivAt f A.toContinuousLinearMap x :=
      (p800_l06 (T := A.toContinuousLinearMap)).mpr hA
    exact h.differentiableAt.differentiableWithinAt

abbrev OpenDomainDifferentiabilityIffLinearRelativeApproximation := @definition_12_53_iff

abbrev definition_12_54 (f : Rn n → Rn m) (x : {z // DifferentiableAt ℝ f z})
    (h : Rn n) : Rn m := fderiv ℝ f x.val h

abbrev VectorDifferentialAt := @definition_12_54

abbrev definition_12_55 (f : Rn n → Rn m) (x : {z // DifferentiableAt ℝ f z}) :
    Rn n →L[ℝ] Rn m := fderiv ℝ f x.val

abbrev VectorDerivativeAt := @definition_12_55

theorem p800_l23 (hT : HasFDerivAt f T x) :
    VectorDerivativeAt f ⟨x, hT.differentiableAt⟩ = T ∧
      ∀ h, VectorDifferentialAt f ⟨x, hT.differentiableAt⟩ h = T h :=
  ⟨hT.fderiv, fun h => DFunLike.congr_fun hT.fderiv h⟩

abbrev LinearApproximationDeterminesDerivativeAndDifferential := @p800_l23

theorem p800_l24 (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun h => oneNorm (f (x + h) - f x - fderiv ℝ f x h) / oneNorm h)
      (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun h => ‖f (x + h) - f x - fderiv ℝ f x h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) :=
  ⟨p800_l06.mp hf.hasFDerivAt, p799_l44.mp hf.hasFDerivAt⟩

abbrev RelativeErrorAfterApplyingTheDerivative := @p800_l24

theorem p800_l31 {u : ℝ → ℝ} {a t : ℝ} :
    HasDerivAt u a t ↔
      Tendsto (fun h => |u (t + h) - u t - a * h| / |h|) (𝓝[≠] 0) (𝓝 0) := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, ← isLittleO_abs_abs]
  simp only [smul_eq_mul, mul_comm]
  refine puncturedRatio abs_zero ?_
  intro h hh
  simp [abs_eq_zero.mp hh]

abbrev RealDerivativeByAbsoluteRelativeError := @p800_l31

theorem exercise_12_8_1 (hN : RealVectorNormLaws N) (hM : RealVectorNormLaws M)
    (hN' : RealVectorNormLaws N') (hM' : RealVectorNormLaws M') :
    Tendsto (fun h => M (f (x + h) - f x - T h) / N h)
      (Filter.comap N (𝓝[≠] (0 : ℝ))) (𝓝 0) ↔
    Tendsto (fun h => M' (f (x + h) - f x - T h) / N' h)
      (Filter.comap N' (𝓝[≠] (0 : ℝ))) (𝓝 0) := by
  rw [p800_l05_filter hN, p800_l05_filter hN']
  exact (p800_l04 hN hM).symm.trans (p800_l04 hN' hM')

abbrev RelativeErrorLimitIsIndependentOfBothNorms := @exercise_12_8_1

theorem note_285 (A : Rn n →ₗ[ℝ] Rn m) (x h : Rn n) : A (x + h) - A x - A h = 0 := by
  rw [map_add, add_sub_cancel_left, sub_self]

abbrev LinearMapHasIdenticallyZeroRemainder := @note_285

theorem exercise_12_8_2 (A : Rn n →ₗ[ℝ] Rn m) (x : Rn n) :
    HasFDerivAt A A.toContinuousLinearMap x ∧ fderiv ℝ A x = A.toContinuousLinearMap := by
  have h : HasFDerivAt A A.toContinuousLinearMap x := by
    apply p799_l44.mpr
    change Tendsto (fun v => ‖A (x + v) - A x - A v‖ / ‖v‖) (𝓝[≠] 0) (𝓝 0)
    simp only [note_285, norm_zero, zero_div]
    exact tendsto_const_nhds
  exact ⟨h, h.fderiv⟩

abbrev LinearTransformationIsItsOwnDerivative := @exercise_12_8_2

theorem exercise_12_8_3 (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : ℝ) :
    DifferentiableAt ℝ (f + g) x ∧ DifferentiableAt ℝ (a • f) x ∧
    fderiv ℝ (f + g) x = fderiv ℝ f x + fderiv ℝ g x ∧
    fderiv ℝ (a • f) x = a • fderiv ℝ f x := by
  have hs := hf.hasFDerivAt.add hg.hasFDerivAt
  have ha := hf.hasFDerivAt.const_smul a
  exact ⟨hs.differentiableAt, ha.differentiableAt, hs.fderiv, ha.fderiv⟩

abbrev VectorDerivativeOfSumAndScalarMultiple := @exercise_12_8_3

theorem exercise_12_8_4 {u : Rn n → ℝ} (hu : DifferentiableAt ℝ u x)
    (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (u • g) x ∧
      fderiv ℝ (u • g) x = (fderiv ℝ u x).smulRight (g x) + u x • fderiv ℝ g x := by
  have h := hu.hasFDerivAt.smul hg.hasFDerivAt
  exact ⟨h.differentiableAt, h.fderiv.trans (add_comm _ _)⟩

abbrev ScalarTimesVectorProductDerivative := @exercise_12_8_4

end Bruckner.ElementaryRealAnalysis.Chapter12
