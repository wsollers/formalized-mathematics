import Hunter.AnIntroductionToRealAnalysis.Chapter05.Supremum
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter05

open Filter Set Topology
open scoped ENNReal

abbrev definition_5_30 (K : Set ℝ) [CompactSpace K] := C(↥K, ℝ)

abbrev ContinuousFunctions := @definition_5_30

variable {K : Set ℝ} [CompactSpace K]

theorem theorem_5_31 (K : Set ℝ) [CompactSpace K] :
    Nonempty (Module ℝ C(↥K, ℝ)) ∧ ∀ (f g : C(↥K, ℝ)) (k : ℝ) (x : K),
      (k • f) x = k * f x ∧ (f + g) x = f x + g x :=
  ⟨⟨inferInstance⟩, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

abbrev PointwiseVectorSpace := theorem_5_31

def definition_5_32 {X : Type*} [AddCommGroup X] [Module ℝ X] (p : X → ℝ) :=
  (∀ x, 0 ≤ p x ∧ (p x = 0 ↔ x = 0)) ∧
  (∀ (k : ℝ) x, p (k • x) = |k| * p x) ∧
  ∀ x y, p (x + y) ≤ p x + p y

abbrev RealNormLaws := @definition_5_32

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem p075_l09 (x y : X) :
    definition_5_32 (norm : X → ℝ) ∧ dist x y = ‖x - y‖ :=
  ⟨⟨fun _ => ⟨norm_nonneg _, norm_eq_zero⟩,
    fun k z => by rw [norm_smul, Real.norm_eq_abs], fun z w => norm_add_le z w⟩,
    dist_eq_norm _ _⟩

abbrev NormAndDistance := @p075_l09

theorem p075_l10 :
    definition_5_32 (abs : ℝ → ℝ) ∧ definition_5_32 (fun x : ℝ => 2 * |x|) ∧
    |(1 : ℝ) - 0| ≠ 2 * |(1 : ℝ) - 0| := by
  refine ⟨(p075_l09 (0 : ℝ) 0).1, ⟨fun x => ⟨by positivity, by simp⟩, ?_, ?_⟩,
    by norm_num⟩
  · intro k x
    simp only [smul_eq_mul, abs_mul]
    ring
  · intro x y
    linarith [abs_add_le x y]

abbrev DifferentNormDistances := p075_l10

theorem p075_l21 (f : C(↥K, ℝ)) :
    ENNReal.ofReal ‖f‖ = ⨆ x : K, ENNReal.ofReal |f x| := by
  rw [ofReal_norm, ContinuousMap.enorm_eq_iSup_enorm]
  simp only [Real.enorm_eq_ofReal_abs]

abbrev CompactNormIsExtendedSup := @p075_l21

theorem p075_l23 (f : C(↥K, ℝ)) :
    (⨆ x : K, ENNReal.ofReal |f x|) < ∞ ∧
    ((⨆ x : K, ENNReal.ofReal |f x|) = 0 ↔ ∀ x, f x = 0) := by
  rw [← p075_l21]
  refine ⟨ENNReal.ofReal_lt_top, ?_⟩
  constructor
  · intro h x
    have hn := ENNReal.ofReal_eq_zero.mp h
    exact norm_le_zero_iff.mp ((f.norm_coe_le_norm x).trans hn)
  · intro h
    have hz : f = 0 := ContinuousMap.ext fun x => h x
    simp [hz]

abbrev CompactNormFinitenessAndKernel := @p075_l23

theorem p075_l25_counterexample :
    ∃ (k : ℝ) (f : C(↥(Icc (0 : ℝ) 1), ℝ)), ‖k • f‖ ≠ k * ‖f‖ := by
  letI : Nonempty ↥(Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  refine ⟨-1, 1, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, norm_one]
  norm_num

abbrev NegativeScalarObstruction := p075_l25_counterexample

theorem p075_l25_corrected (k : ℝ) (f : C(↥K, ℝ)) : ‖k • f‖ = |k| * ‖f‖ := by
  rw [norm_smul, Real.norm_eq_abs]

abbrev CompactNormHomogeneity := @p075_l25_corrected

theorem p075_l31 (f g : C(↥K, ℝ)) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ ∧ ∀ x, |f x + g x| ≤ |f x| + |g x| ∧
      |f x| + |g x| ≤ ‖f‖ + ‖g‖ := by
  refine ⟨norm_add_le _ _, fun x => ⟨abs_add_le _ _, ?_⟩⟩
  exact add_le_add (f.norm_coe_le_norm x) (g.norm_coe_le_norm x)

abbrev CompactTriangleBounds := @p075_l31

theorem theorem_5_33 (K : Set ℝ) [CompactSpace K] :
    Nonempty (NormedSpace ℝ C(↥K, ℝ)) ∧ definition_5_32 (norm : C(↥K, ℝ) → ℝ) ∧
    ∀ f : C(↥K, ℝ), ‖f‖ = ⨆ x : K, |f x| :=
  ⟨⟨inferInstance⟩, (p075_l09 (0 : C(↥K, ℝ)) 0).1, fun f => f.norm_eq_iSup_norm⟩

abbrev CompactSupNormedSpace := theorem_5_33

theorem definition_5_34 (u : ℕ → X) (x : X) :
    (Tendsto u atTop (𝓝 x) ↔ Tendsto (fun i => ‖u i - x‖) atTop (𝓝 0)) ∧
    (Tendsto u atTop (𝓝 x) ↔ ∀ ε > (0 : ℝ), ∃ N : ℕ, 0 < N ∧
      ∀ i, N < i + 1 → ‖u i - x‖ < ε) ∧
    (CauchySeq u ↔ ∀ ε > (0 : ℝ), ∃ N : ℕ, 0 < N ∧
      ∀ m n, N < m + 1 → N < n + 1 → ‖u m - u n‖ < ε) := by
  refine ⟨by simpa only [dist_eq_norm] using
    (tendsto_iff_dist_tendsto_zero (f := u) (x := atTop) (a := x)), ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    simp only [dist_eq_norm]
    constructor
    · intro h ε he
      obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε he)
      exact ⟨N + 1, Nat.succ_pos _, fun i hi => hN i (by omega)⟩
    · intro h ε he
      obtain ⟨N, _, hN⟩ := h ε he
      exact eventually_atTop.mpr ⟨N, fun i hi => hN i (by omega)⟩
  · rw [Metric.cauchySeq_iff]
    simp only [dist_eq_norm]
    constructor
    · intro h ε he
      obtain ⟨N, hN⟩ := h ε he
      exact ⟨N + 1, Nat.succ_pos _, fun m n hm hn => hN m (by omega) n (by omega)⟩
    · intro h ε he
      obtain ⟨N, _, hN⟩ := h ε he
      exact ⟨N, fun m hm n hn => hN m n (by omega) (by omega)⟩

abbrev NormSequenceCriteria := @definition_5_34

theorem definition_5_35 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    CompleteSpace X ↔ ∀ u : ℕ → X, CauchySeq u → ∃ x, Tendsto u atTop (𝓝 x) := by
  refine ⟨?_, Metric.complete_of_cauchySeq_tendsto⟩
  intro h u hu
  letI : CompleteSpace X := h
  exact cauchySeq_tendsto_of_complete hu

abbrev BanachSequenceCriterion := definition_5_35

theorem theorem_5_36 (K : Set ℝ) [CompactSpace K] :
    CompleteSpace C(↥K, ℝ) ∧ ∀ u : ℕ → C(↥K, ℝ), CauchySeq u →
      ∃ f : C(↥K, ℝ), Tendsto (fun n => ‖u n - f‖) atTop (𝓝 0) := by
  refine ⟨inferInstance, fun u hu => ?_⟩
  obtain ⟨f, hf⟩ := (definition_5_35 _).mp inferInstance u hu
  exact ⟨f, (definition_5_34 u f).1.mp hf⟩

abbrev CompactSupBanachSpace := theorem_5_36

end Hunter.AnIntroductionToRealAnalysis.Chapter05
