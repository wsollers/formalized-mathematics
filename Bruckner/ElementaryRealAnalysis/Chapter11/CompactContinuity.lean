import Bruckner.ElementaryRealAnalysis.Chapter11.Compact
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith

/-! §11.9, PDF 703–704. The function is constrained only on its indicated
domain. Compactness does not imply that the domain has a point. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Filter Set Topology

variable {n m : ℕ} {E : Set (Rn n)} {f : Rn n → Rn m}

theorem theorem_11_46 (hE : IsCompact E) (hf : ContinuousOn f E) :
    IsCompact (f '' E) :=
  hE.image_of_continuousOn hf

abbrev ContinuousImageOfCompactEuclideanSet := @theorem_11_46

theorem p703_l12 (hE : IsCompact E) (hf : ContinuousOn f E)
    {y : ℕ → Rn m} (hy : ∀ k, y k ∈ f '' E) :
    ∃ u : ℕ → Rn n, (∀ k, u k ∈ E ∧ f (u k) = y k) ∧
      ∃ x ∈ E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) ∧
        f x ∈ f '' E ∧ Tendsto (y ∘ φ) atTop (𝓝 (f x)) := by
  have lift : ∀ k, ∃ z ∈ E, f z = y k := hy
  choose u hu he using lift
  obtain ⟨x, hx, φ, hφ, ht⟩ := hE.isSeqCompact hu
  refine ⟨u, fun k => ⟨hu k, he k⟩, x, hx, φ, hφ, ht, mem_image_of_mem f hx, ?_⟩
  have hw : Tendsto (u ∘ φ) atTop (𝓝[E] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun k => hu (φ k)⟩
  exact ((hf x hx).tendsto.comp hw).congr' (Eventually.of_forall fun k => he (φ k))

abbrev LiftAnImageSequenceAndPassToASubsequence := @p703_l12

theorem p703_l22 {g : Rn n → ℝ} (hE : IsCompact E) (hg : ContinuousOn g E) :
    IsCompact (g '' E) ∧ IsClosed (g '' E) ∧ Bornology.IsBounded (g '' E) := by
  have hc := hE.image_of_continuousOn hg
  exact ⟨hc, hc.isClosed, hc.isBounded⟩

abbrev RealCompactImageIsClosedAndBounded := @p703_l22

theorem p703_l23_counterexample :
    Bornology.IsBounded (∅ : Set ℝ) ∧
      ¬ ∃ c d : ℝ, c ≤ d ∧ (∅ : Set ℝ) ⊆ Icc c d ∧
        ∀ a b : ℝ, a ≤ b → (∅ : Set ℝ) ⊆ Icc a b → Icc c d ⊆ Icc a b := by
  refine ⟨isCompact_empty.isBounded, ?_⟩
  rintro ⟨c, d, hcd, _, hmin⟩
  have h := hmin (c + 1) (c + 1) le_rfl (empty_subset _) (left_mem_Icc.mpr hcd)
  exact (lt_add_of_pos_right c zero_lt_one).not_ge h.1

abbrev EmptyImageHasNoSmallestNonemptyClosedInterval := p703_l23_counterexample

theorem p703_l23_corrected {S : Set ℝ} (hc : IsClosed S)
    (hb : Bornology.IsBounded S) (hne : S.Nonempty) :
    IsLeast S (sInf S) ∧ IsGreatest S (sSup S) ∧ S ⊆ Icc (sInf S) (sSup S) ∧
      ∀ a b : ℝ, S ⊆ Icc a b → Icc (sInf S) (sSup S) ⊆ Icc a b := by
  have hS := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc, hb⟩
  have hmin := hS.isLeast_sInf hne
  have hmax := hS.isGreatest_sSup hne
  exact ⟨hmin, hmax, fun _ hx => ⟨hmin.2 hx, hmax.2 hx⟩,
    fun _ _ h => Icc_subset_Icc (h hmin.1).1 (h hmax.1).2⟩

abbrev TightClosedIntervalOfANonemptyClosedBoundedRealSet := @p703_l23_corrected

theorem corollary_11_47_counterexample :
    let E : Set (Rn 1) := ∅
    let g : Rn 1 → ℝ := fun _ => 0
    IsCompact E ∧ ContinuousOn g E ∧
      (¬ ∃ x ∈ E, IsMaxOn g E x) ∧ (¬ ∃ x ∈ E, IsMinOn g E x) := by
  exact ⟨isCompact_empty, continuous_const.continuousOn,
    fun ⟨_, hx, _⟩ => hx, fun ⟨_, hx, _⟩ => hx⟩

abbrev EmptyEuclideanDomainHasNeitherExtremum := corollary_11_47_counterexample

theorem corollary_11_47_corrected {g : Rn n → ℝ} (hE : IsCompact E)
    (hne : E.Nonempty) (hg : ContinuousOn g E) :
    (∃ x ∈ E, IsMaxOn g E x) ∧ (∃ x ∈ E, IsMinOn g E x) :=
  ⟨hE.exists_isMaxOn hne hg, hE.exists_isMinOn hne hg⟩

abbrev ExtremeValuesOnNonemptyCompactEuclideanSets := @corollary_11_47_corrected

theorem p703_l28 (g : ℝ → ℝ) (A : Set ℝ) :
    UniformContinuousOn g A ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, ∀ y ∈ A, |x - y| < δ → |g x - g y| < ε := by
  simp only [Metric.uniformContinuousOn_iff, Real.dist_eq]

abbrev UniformContinuitySpecializesToAbsoluteValues := p703_l28

theorem definition_11_48 (f : Rn n → Rn m) (E : Set (Rn n)) :
    UniformContinuousOn f E ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ < δ → ‖f x - f y‖ < ε := by
  simp only [Metric.uniformContinuousOn_iff, dist_eq_norm]

abbrev UniformContinuityByEuclideanNorms := @definition_11_48

theorem theorem_11_49 (hE : IsCompact E) (hf : ContinuousOn f E) :
    UniformContinuousOn f E :=
  hE.uniformContinuousOn_of_continuous hf

abbrev UniformContinuityOnCompactEuclideanSets := @theorem_11_49

theorem p704_l06 (hE : IsCompact E) (hf : ContinuousOn f E)
    {u v : ℕ → Rn n} (hu : ∀ k, u k ∈ E) (hv : ∀ k, v k ∈ E)
    (hs : Tendsto (fun k => ‖u k - v k‖) atTop (𝓝 0)) :
    ∃ x ∈ E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 x) ∧ Tendsto (v ∘ φ) atTop (𝓝 x) ∧
      Tendsto (fun k => ‖f (u (φ k)) - f (v (φ k))‖) atTop (𝓝 0) ∧
      ∀ c > 0, ∃ k, ‖f (u k) - f (v k)‖ < c := by
  obtain ⟨x, hx, φ, hφ, ht⟩ := hE.isSeqCompact hu
  have hd : Tendsto (fun k => u k - v k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hs
  have ht' : Tendsto (v ∘ φ) atTop (𝓝 x) := by
    simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using
      ht.sub (hd.comp hφ.tendsto_atTop)
  have h₁ := (hf x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ht, Eventually.of_forall fun k => hu (φ k)⟩)
  have h₂ := (hf x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ht', Eventually.of_forall fun k => hv (φ k)⟩)
  have hlim : Tendsto (fun k => ‖f (u (φ k)) - f (v (φ k))‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, norm_zero] using (h₁.sub h₂).norm
  refine ⟨x, hx, φ, hφ, ht, ht', hlim, fun c hc => ?_⟩
  obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds hc)).exists
  exact ⟨φ k, hk⟩

abbrev PairedSubsequencesRuleOutPositiveImageSeparation := @p704_l06

theorem p703_l06_counterexample :
    IsCompact (∅ : Set ℝ) ∧ ContinuousOn (id : ℝ → ℝ) ∅ ∧
      (¬ ∃ x ∈ (∅ : Set ℝ), IsMaxOn id ∅ x) ∧ (¬ ∃ x ∈ (∅ : Set ℝ), IsMinOn id ∅ x) :=
  ⟨isCompact_empty, continuous_id.continuousOn,
    fun ⟨_, hx, _⟩ => hx, fun ⟨_, hx, _⟩ => hx⟩

abbrev EmptyRealDomainHasNoExtrema := p703_l06_counterexample

theorem p703_l06_corrected {A : Set ℝ} {g : ℝ → ℝ} (hA : IsCompact A) (hg : ContinuousOn g A) :
    Bornology.IsBounded (g '' A) ∧ UniformContinuousOn g A ∧
      (A.Nonempty → (∃ x ∈ A, IsMaxOn g A x) ∧ (∃ x ∈ A, IsMinOn g A x)) :=
  ⟨(hA.image_of_continuousOn hg).isBounded, hA.uniformContinuousOn_of_continuous hg,
    fun hne => ⟨hA.exists_isMaxOn hne hg, hA.exists_isMinOn hne hg⟩⟩

abbrev CompactDomainPropertiesOnTheRealLine := @p703_l06_corrected

theorem p701_l29 (hE : IsCompact E) (hf : ContinuousOn f E) :
    Bornology.IsBounded (f '' E) ∧ UniformContinuousOn f E ∧
      (E.Nonempty → ∀ g : Rn m → ℝ, ContinuousOn g (f '' E) →
        (∃ x ∈ E, IsMaxOn (g ∘ f) E x) ∧ (∃ x ∈ E, IsMinOn (g ∘ f) E x)) :=
  ⟨(theorem_11_46 hE hf).isBounded, theorem_11_49 hE hf, fun hne _ hg =>
    corollary_11_47_corrected hE hne (hg.comp hf (mapsTo_image _ _))⟩

abbrev CompactDomainPropertiesForVectorMaps := @p701_l29

theorem p703_l09 (hE : IsCompact E) (hne : E.Nonempty) (hf : ContinuousOn f E) :
    ((∃ x ∈ E, IsMaxOn (fun z => ‖f z‖) E x) ∧
      (∃ x ∈ E, IsMinOn (fun z => ‖f z‖) E x)) ∧
    ∀ i : Fin m, (∃ x ∈ E, IsMaxOn (fun z => f z i) E x) ∧
      (∃ x ∈ E, IsMinOn (fun z => f z i) E x) := by
  have h := (p701_l29 hE hf).2.2 hne
  exact ⟨h (fun v => ‖v‖) continuous_norm.continuousOn, fun i =>
    h (fun v => v i) (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn⟩

abbrev NormAndCoordinateExtremaOnCompactDomains := @p703_l09

theorem exercise_11_9_1 (hE : Bornology.IsBounded E) (hf : UniformContinuousOn f E) :
    Bornology.IsBounded (f '' E) := by
  have ht : TotallyBounded E := hE.isCompact_closure.totallyBounded.subset subset_closure
  apply TotallyBounded.isBounded
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hf ε hε
  obtain ⟨T, hTE, hT, hc⟩ := Metric.finite_approx_of_totallyBounded ht δ hδ
  refine ⟨f '' T, hT.image f, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hc hx)
  exact mem_iUnion₂.mpr ⟨f z, mem_image_of_mem f hz,
    Metric.mem_ball.mpr (h x hx z (hTE hz) (Metric.mem_ball.mp hxz))⟩

abbrev UniformContinuityPreservesEuclideanBoundedness := @exercise_11_9_1

/-- Take a finite subcover by half-radius balls and choose a positive
radius smaller than every selected half-radius, even for an empty cover. -/
theorem exercise_11_9_2 (hE : IsCompact E) (hf : ContinuousOn f E) :
    UniformContinuousOn f E := by
  have hb : exercise_11_8_2_property E := (exercise_11_8_2 E).mpr ((theorem_11_44 E).mp hE)
  refine Metric.uniformContinuousOn_iff.mpr fun ε hε => ?_
  choose r hr hosc using fun a : E =>
    Metric.continuousOn_iff.mp hf a.val a.property (ε / 2) (half_pos hε)
  let U : E → Set (Rn n) := fun a => Metric.ball a.val (r a / 2)
  have hU : exercise_11_8_2_cover E U := by
    refine ⟨fun _ => Metric.isOpen_ball, fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩⟩
    exact Metric.mem_ball_self (half_pos (hr ⟨x, hx⟩))
  obtain ⟨I, hI⟩ := hb U hU
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ a ∈ I, d < r a / 2 := by
    apply (eventually_all_finset I).mpr
    intro a _
    exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos (hr a)))
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hmin⟩ := (hpos.and hsmall).exists
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hI hx)
  have h₁ : dist x a.val < r a / 2 := Metric.mem_ball.mp hxa
  have h₂ : dist y a.val < r a := by
    linarith [dist_triangle_left y a.val x, hmin a ha]
  have hx' := hosc a x hx (h₁.trans (half_lt_self (hr a)))
  have hy' := hosc a y hy h₂
  linarith [dist_triangle_right (f x) (f y) (f a.val)]

abbrev HeineCantorByFiniteOpenSubcovers := @exercise_11_9_2

theorem exercise_11_9_3 (n : ℕ) :
    UniformContinuous (fun x : Rn n => ‖x‖) :=
  uniformContinuous_norm

abbrev EuclideanNormIsUniformlyContinuous := exercise_11_9_3

end Bruckner.ElementaryRealAnalysis.Chapter11
