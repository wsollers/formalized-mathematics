import Hunter.AnIntroductionToRealAnalysis.Chapter03.OpenSets
import Hunter.AnIntroductionToRealAnalysis.Chapter03.Uniform

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter03

open Set Filter Topology Chapter01 Chapter02
open scoped Real

variable {K : Set ℝ} {f : ℝ → ℝ}

theorem theorem_3_31 (hk : IsCompact K) (hf : ContinuousOn f K) : IsCompact (f '' K) :=
  hk.image_of_continuousOn hf

abbrev CompactContinuousImage := @theorem_3_31

theorem p034_l18 (hk : IsCompact K) (hf : ContinuousOn f K) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ f '' K) :
    ∃ x ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 (f x)) := by
  change ∀ n, ∃ x ∈ K, f x = u n at hu
  choose v hv he using hu
  obtain ⟨x, hx, φ, hφ, ht⟩ := hk.tendsto_subseq hv
  refine ⟨x, hx, φ, hφ, ?_⟩
  exact ((theorem_3_6 hx f).mp (hf _ hx) (v ∘ φ) (fun n => hv (φ n)) ht).congr'
    (Eventually.of_forall fun n => he (φ n))

abbrev ImageSubsequenceViaLifts := @p034_l18

theorem p034_l31 {ι : Type*} (hk : IsCompact K) (hf : ContinuousOn f K)
    {U : ι → Set ℝ} (hu : p012_l34 (f '' K) U) :
    (∀ i, RelativeOpen K (DomainPreimage K f (U i))) ∧
    (K ⊆ ⋃ i, DomainPreimage K f (U i)) ∧
    ∃ t : Finset ι, p012_l41 K (fun i => DomainPreimage K f (U i)) t ∧
      p012_l41 (f '' K) U t := by
  have hr := fun i => (theorem_3_30 K f).mp hf (U i) (hu.1 i)
  have hc : K ⊆ ⋃ i, DomainPreimage K f (U i) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hu.2 (mem_image_of_mem _ hx))
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  refine ⟨hr, hc, ?_⟩
  change ∀ i, ∃ W, IsOpen W ∧ DomainPreimage K f (U i) = K ∩ W at hr
  choose V ho he using hr
  have hc' : K ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hx)
    rw [he i] at hi
    exact mem_iUnion.mpr ⟨i, hi.2⟩
  obtain ⟨t, ht⟩ := hk.elim_finite_subcover V ho hc'
  have h : p012_l41 K (fun i => DomainPreimage K f (U i)) t := by
    intro x hx
    obtain ⟨i, hi, hv⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂.mpr ⟨i, hi, by dsimp only; rw [he i]; exact ⟨hx, hv⟩⟩
  refine ⟨t, h, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hi, hv⟩ := mem_iUnion₂.mp (h hx)
  exact mem_iUnion₂.mpr ⟨i, hi, hv.2⟩

abbrev ImageCoverViaRelativePreimages := @p034_l31

def decay (x : ℝ) := 1 / (1 + x ^ 2)

lemma notClosedHalfOpen : ¬ IsClosed (Ioc (0 : ℝ) 1) := by
  intro h
  have hz : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  exact (lt_irrefl (0 : ℝ)) (h.closure_subset hz).1

theorem example_3_32 :
    IsClosed (Ici (0 : ℝ)) ∧ ContinuousOn decay (Ici 0) ∧
    decay '' Ici 0 = Ioc 0 1 ∧ ¬ IsClosed (decay '' Ici 0) := by
  have h : Continuous (fun x : ℝ => 1 / (1 + x ^ 2)) :=
    continuous_const.div₀ (continuous_const.add (continuous_id.pow 2)) fun x => by positivity
  have he : decay '' Ici 0 = Ioc 0 1 := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      unfold decay
      exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 1 + x ^ 2)).mpr
        (by nlinarith [sq_nonneg x])⟩
    · rintro ⟨hy, hu⟩
      have hp := sub_nonneg.mpr (one_le_one_div hy hu)
      refine ⟨√(1 / y - 1), Real.sqrt_nonneg _, ?_⟩
      rw [decay, Real.sq_sqrt hp, show 1 + (1 / y - 1) = 1 / y by ring, one_div_one_div]
  exact ⟨isClosed_Ici, h.continuousOn, he, by rw [he]; exact notClosedHalfOpen⟩

abbrev ClosedRayNonclosedImage := example_3_32

theorem theorem_3_33_counterexample :
    IsCompact (∅ : Set ℝ) ∧ ContinuousOn (fun x : ℝ => x) ∅ ∧
    ¬ (∃ x ∈ (∅ : Set ℝ), IsMaxOn id ∅ x) ∧ ¬ (∃ x ∈ (∅ : Set ℝ), IsMinOn id ∅ x) := by
  simp

abbrev EmptyDomainNoExtrema := theorem_3_33_counterexample

theorem theorem_3_33_corrected (hk : IsCompact K) (hf : ContinuousOn f K) :
    BoundedOnDomain f K ∧ (K.Nonempty →
      (∃ x ∈ K, IsMaxOn f K x) ∧ ∃ y ∈ K, IsMinOn f K y) :=
  ⟨(p020_l47 _ _).mpr ((theorem_1_46 _).mp (theorem_3_31 hk hf)).2,
    fun h => ⟨hk.exists_isMaxOn h hf, hk.exists_isMinOn h hf⟩⟩

abbrev CompactBoundsAndAttainment := @theorem_3_33_corrected

lemma noReciprocalMax {A : Set ℝ} (hs : Ioc (0 : ℝ) 1 ⊆ A) :
    ¬ ∃ y, IsGreatest ((fun x : ℝ => 1 / x) '' A) y := by
  rintro ⟨y, hy⟩
  obtain ⟨n, hn⟩ := (counting_tendsto.eventually_gt_atTop y).exists
  have hl : 1 / reciprocal n ≤ y :=
    hy.2 (mem_image_of_mem _ (hs ⟨reciprocal_pos n, reciprocal_le_one n⟩))
  rw [p017_l74.1] at hl
  exact hn.not_ge hl

theorem example_3_34 :
    let g := fun x : ℝ => 1 / x
    IsCompact (Icc (0 : ℝ) 1) ∧ ¬ ContinuousWithinAt g (Icc 0 1) 0 ∧
    ¬ BoundedOnDomain g (Icc 0 1) ∧ (¬ ∃ y, IsGreatest (g '' Icc 0 1) y) ∧
    g 0 = 0 ∧ IsLeast (g '' Icc 0 1) 0 := by
  intro g
  have hz : g 0 = 0 := by simp [g]
  refine ⟨isCompact_Icc, ?_, ?_, noReciprocalMax Ioc_subset_Icc_self, hz,
    ⟨⟨0, ⟨le_rfl, zero_le_one⟩, hz⟩, ?_⟩⟩
  · intro h
    have ht : ContinuousWithinAt g (Ici 0) 0 := by
      rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at h
      exact h
    exact not_tendsto_nhds_of_tendsto_atTop example_2_15.1 (g 0)
      (ht.mono Ioi_subset_Ici_self)
  · rintro ⟨M, hm, h⟩
    exact example_2_20.1 ⟨M, hm, fun x hx => h x (Ioc_subset_Icc_self hx)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact div_nonneg zero_le_one hx.1

abbrev CompactDomainUnboundedReciprocal := example_3_34

theorem example_3_35 :
    let g := fun x : ℝ => 1 / x
    ContinuousOn g (Ioc 0 1) ∧ ¬ IsCompact (Ioc (0 : ℝ) 1) ∧
    ¬ BoundedOnDomain g (Ioc 0 1) ∧ (¬ ∃ y, IsGreatest (g '' Ioc 0 1) y) ∧
    g 1 = 1 ∧ IsLeast (g '' Ioc 0 1) 1 := by
  refine ⟨example_3_27.1, fun h => notClosedHalfOpen h.isClosed, example_2_20.1,
    noReciprocalMax Subset.rfl, one_div_one, ⟨⟨1, ⟨zero_lt_one, le_rfl⟩, one_div_one⟩, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact one_le_one_div hx.1 hx.2

abbrev NoncompactDomainUnboundedReciprocal := example_3_35

theorem example_3_36 :
    let A := Ioo (0 : ℝ) 1
    ContinuousOn id A ∧ ¬ IsCompact A ∧ BoundedOnDomain id A ∧
    IsGLB (id '' A) 0 ∧ IsLUB (id '' A) 1 ∧ 0 ∉ id '' A ∧ 1 ∉ id '' A := by
  intro A
  rw [image_id]
  exact ⟨continuousOn_id, fun h => example_1_38 ((p014_l06 _).mpr h),
    ⟨1, zero_le_one, fun x hx => by simpa [abs_of_pos hx.1] using hx.2.le⟩,
    isGLB_Ioo zero_lt_one, isLUB_Ioo zero_lt_one,
    fun h => lt_irrefl _ h.1, fun h => lt_irrefl _ h.2⟩

abbrev UnattainedOpenIntervalBounds := example_3_36

def ripple (x : ℝ) := x + dampedWave x
def trough (n : ℕ) : ℝ := 1 / ((n : ℝ) * (2 * π) + 3 * π / 2)

lemma ripple_end : ripple (2 / π) = 4 / π := by
  have he : 1 / (2 / π) = π / 2 := by rw [one_div, inv_div]
  rw [ripple, dampedWave, wave, he, Real.sin_pi_div_two]
  ring

theorem example_3_37_counterexample :
    (2 / π : ℝ) ∈ Icc 0 (2 / π) ∧ 1 / π < ripple (2 / π) ∧
    ¬ IsGreatest (ripple '' Icc 0 (2 / π)) (1 / π) := by
  have hm : (2 / π : ℝ) ∈ Icc 0 (2 / π) := ⟨by positivity, le_rfl⟩
  have hh : 1 / π < ripple (2 / π) := by
    rw [ripple_end]
    exact div_lt_div_of_pos_right (by norm_num) Real.pi_pos
  exact ⟨hm, hh, fun h => hh.not_ge (h.2 (mem_image_of_mem _ hm))⟩

abbrev RippleUpperBoundObstruction := example_3_37_counterexample

theorem example_3_37_corrected :
    let A := Icc (0 : ℝ) (2 / π)
    IsCompact A ∧ ContinuousOn ripple A ∧ ripple 0 = 0 ∧ ripple (2 / π) = 4 / π ∧
    IsLeast (ripple '' A) 0 ∧ IsGreatest (ripple '' A) (4 / π) := by
  intro A
  have hz : ripple 0 = 0 := by simp [ripple, example_3_12.1]
  have hb (x : ℝ) (hx : x ∈ A) : 0 ≤ ripple x ∧ ripple x ≤ 4 / π := by
    have h := example_3_12.2.1 x
    rw [abs_of_nonneg hx.1] at h
    obtain ⟨hl, hu⟩ := abs_le.mp h
    unfold ripple
    rw [show 4 / π = 2 / π + 2 / π by ring]
    constructor <;> linarith [hx.2]
  refine ⟨isCompact_Icc, (continuous_id.add example_3_12.2.2).continuousOn, hz, ripple_end,
    ⟨⟨0, ⟨le_rfl, by positivity⟩, hz⟩, ?_⟩,
    ⟨⟨_, example_3_37_counterexample.1, ripple_end⟩, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩; exact (hb x hx).1
  · rintro _ ⟨x, hx, rfl⟩; exact (hb x hx).2

abbrev ExactRippleExtrema := example_3_37_corrected

theorem p035_l53 : StrictAnti trough ∧
    (∀ n, trough n ∈ Ioo (0 : ℝ) (2 / π) ∧ wave (trough n) = -1 ∧ ripple (trough n) = 0) ∧
    {x ∈ Ioo (0 : ℝ) (2 / π) | ripple x = 0}.Infinite := by
  have ht : StrictAnti trough := by
    intro m n h
    unfold trough
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h : (m : ℝ) < n)
      (show 0 < 2 * π by positivity)]
  have h (n : ℕ) : trough n ∈ Ioo (0 : ℝ) (2 / π) ∧
      wave (trough n) = -1 ∧ ripple (trough n) = 0 := by
    have hw : wave (trough n) = -1 := by
      rw [wave, trough, one_div, one_div, inv_inv, add_comm, Real.sin_add_nat_mul_two_pi,
        show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    refine ⟨⟨by unfold trough; positivity, ?_⟩, hw, ?_⟩
    · unfold trough
      rw [div_lt_div_iff₀ (by positivity) Real.pi_pos]
      nlinarith [Real.pi_pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) Real.pi_pos.le]
    · rw [ripple, dampedWave, hw]; ring
  refine ⟨ht, h, (infinite_range_of_injective ht.injective).mono ?_⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨(h n).1, (h n).2.2⟩

abbrev InfinitelyManyInteriorMinima := p035_l53

theorem theorem_3_38 (hk : IsCompact K) (hf : ContinuousOn f K) : UniformContinuousOn f K :=
  hk.uniformContinuousOn_of_continuous hf

abbrev HeineCantorWithin := @theorem_3_38

theorem p033_l03 (hf : ContinuousOn f K) (hn : ¬ UniformContinuousOn f K) :
    ¬ TwoSidedBounds K ∨ ¬ IsClosed K := by
  by_cases hb : TwoSidedBounds K
  · exact .inr (fun hc => hn (theorem_3_38 ((theorem_1_46 K).mpr ⟨hc, hb⟩) hf))
  · exact .inl hb

abbrev NonuniformDomainObstruction := @p033_l03

theorem p034_l13 {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    BoundedOnDomain f (Icc a b) ∧ UniformContinuousOn f (Icc a b) ∧
    (∃ x ∈ Icc a b, IsMaxOn f (Icc a b) x) ∧ ∃ y ∈ Icc a b, IsMinOn f (Icc a b) y :=
  ⟨(theorem_3_33_corrected isCompact_Icc hf).1, theorem_3_38 isCompact_Icc hf,
    (theorem_3_33_corrected isCompact_Icc hf).2 ⟨a, le_rfl, hab⟩⟩

abbrev ClosedSegmentConsequences := @p034_l13

theorem p036_l41 (hk : IsCompact K) (hf : ContinuousOn f K) {u v : ℕ → ℝ}
    (hu : ∀ i, u i ∈ K) (hv : ∀ i, v i ∈ K)
    (h : Tendsto (fun i => |u i - v i|) atTop (𝓝 0)) :
    ∃ x ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) ∧
      Tendsto (v ∘ φ) atTop (𝓝 x) ∧
      Tendsto (fun i => |f (u (φ i)) - f (v (φ i))|) atTop (𝓝 0) := by
  obtain ⟨x, hx, φ, hφ, ht⟩ := hk.tendsto_subseq hu
  have ht' : Tendsto (v ∘ φ) atTop (𝓝 x) := ht.congr_dist (by
    simpa [Real.dist_eq, Function.comp_def] using h.comp hφ.tendsto_atTop)
  have hs := (theorem_3_6 hx f).mp (hf _ hx)
  refine ⟨x, hx, φ, hφ, ht, ht', ?_⟩
  simpa [Real.dist_eq, Function.comp_def] using
    (hs _ (fun i => hu (φ i)) ht).dist (hs _ (fun i => hv (φ i)) ht')

abbrev CommonSubsequenceAndOutputGap := @p036_l41

theorem example_3_39 : UniformContinuousOn ripple (Icc 0 (2 / π)) :=
  theorem_3_38 isCompact_Icc example_3_37_corrected.2.1

abbrev UniformRipple := example_3_39

end Hunter.AnIntroductionToRealAnalysis.Chapter03
