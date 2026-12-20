import Hunter.AnIntroductionToRealAnalysis.Chapter07.Radial

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter07

open Set
open scoped ENNReal InnerProductSpace

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

abbrev definition_7_11 (p : X → ℝ) := Chapter05.definition_5_32 p

abbrev RealVectorLength := @definition_7_11

theorem proposition_7_12 {p : X → ℝ} (h : definition_7_11 p) :
    definition_7_1_corrected (fun x y => p (x - y)) := by
  refine ⟨fun x y => ⟨(h.1 _).1, (h.1 _).2.trans sub_eq_zero⟩, ?_, ?_⟩
  · intro x y
    simpa using h.2.1 (-1) (y - x)
  · intro x z y
    simpa only [sub_add_sub_cancel] using h.2.2 (x - z) (z - y)

abbrev DistanceFromLength := @proposition_7_12

theorem p099_l42_counterexample :
    ∃ p : ℝ → ℝ, (∀ x, 0 ≤ p x ∧ (p x = 0 ↔ x = 0)) ∧
      (∀ x y, p (x + y) ≤ p x + p y) ∧ p (1 - 0) ≠ p (0 - 1) := by
  refine ⟨fun x => 2 * |x| + x, fun x => ?_, fun x y => ?_, by norm_num⟩
  · have hneg : -x ≤ |x| := by simpa only [abs_neg] using le_abs_self (-x)
    have h : |x| ≤ 2 * |x| + x := by linarith
    refine ⟨(abs_nonneg _).trans h, ?_, fun hx => by simp [hx]⟩
    intro hx
    exact abs_eq_zero.mp (le_antisymm (h.trans hx.le) (abs_nonneg _))
  · linarith [abs_add_le x y]

abbrev AsymmetricPositiveGauge := p099_l42_counterexample

theorem p099_l42_corrected {p : X → ℝ} (h : definition_7_11 p) (x : X) :
    p (-x) = p x := by
  simpa using h.2.1 (-1) x

abbrev NegativeUnitGivesSymmetry := @p099_l42_corrected

theorem p100_l03 {p : X → ℝ} (h : definition_7_11 p) (x y z : X) (k : ℝ) :
    p ((x + z) - (y + z)) = p (x - y) ∧
    p (k • x - k • y) = |k| * p (x - y) := by
  rw [add_sub_add_right_eq_sub, ← smul_sub, h.2.1]
  exact ⟨rfl, rfl⟩

abbrev TranslationsAndDilations := @p100_l03

theorem example_7_13 : definition_7_11 (abs : ℝ → ℝ) ∧ Module.finrank ℝ ℝ = 1 :=
  ⟨Chapter05.p075_l10.1, by simp⟩

abbrev AbsoluteLengthLine := example_7_13

variable {n : ℕ}

theorem example_7_15_counterexample :
    ¬ definition_7_11 (fun x : Fin 2 → ℝ => max |x 0| (|x 1| ^ 2)) := by
  intro h
  have h₂ := h.2.1 2 ![0, 1]
  norm_num [Pi.smul_apply, smul_eq_mul, max_def] at h₂

abbrev PoweredCoordinateBreaksScaling := example_7_15_counterexample

theorem example_7_15_corrected (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    Module.finrank ℝ (V p n) = n ∧ definition_7_11 (norm : V p n → ℝ) ∧
    (p ≠ ∞ → ∀ x : V p n,
      ‖x‖ = (∑ i, |x i| ^ p.toReal) ^ (1 / p.toReal)) ∧
    (∀ x : V ∞ n, ‖x‖ = ⨆ i, |x i|) ∧
    (0 < n → ∀ x : V ∞ n, IsGreatest (range fun i => |x i|) ‖x‖) := by
  refine ⟨?_, (Chapter05.p075_l09 (0 : V p n) 0).1, ?_, fun x => PiLp.norm_eq_ciSup x, ?_⟩
  · exact (WithLp.linearEquiv p ℝ (Fin n → ℝ)).finrank_eq.trans (by simp)
  · intro hp x
    have h : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
    exact PiLp.norm_eq_sum h x
  · intro hn x
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|)
      Finset.univ_nonempty
    have hle (j : Fin n) : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
    refine ⟨⟨i, le_antisymm (hle i) ?_⟩, ?_⟩
    · rw [PiLp.norm_eq_ciSup]
      exact ciSup_le fun j => hi j (Finset.mem_univ _)
    · rintro _ ⟨j, rfl⟩
      exact hle j

abbrev FiniteDimensionalLpNorms := example_7_15_corrected

def planeNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  Module.finrank ℝ (V p 2) = 2 ∧ definition_7_11 (norm : V p 2 → ℝ) ∧
    ∀ v w : V p 2, dist v w = ‖v - w‖

lemma planeNorm_of_exponent (p : ℝ≥0∞) [Fact (1 ≤ p)] : planeNorm p :=
  ⟨(example_7_15_corrected p 2).1, (example_7_15_corrected p 2).2.1,
    fun _ _ => dist_eq_norm _ _⟩

theorem example_7_14 (x : V 1 2) (y : E 2) (z : V ∞ 2) :
    ‖x‖ = |x 0| + |x 1| ∧ ‖y‖ = √(y 0 ^ 2 + y 1 ^ 2) ∧
    ‖z‖ = max |z 0| |z 1| ∧
    planeNorm 1 ∧ planeNorm 2 ∧ planeNorm ∞ := by
  refine ⟨?_, ?_, ?_, planeNorm_of_exponent _, planeNorm_of_exponent _,
    planeNorm_of_exponent _⟩
  · simpa using example_7_6 x 0
  · simpa using example_7_4 y 0
  · simpa using example_7_7 z 0

abbrev ThreePlaneLengths := example_7_14

theorem p100_l29 (x y : E n) :
    ‖x‖ = √⟪x, x⟫_ℝ ∧ ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  refine ⟨norm_eq_sqrt_real_inner _, ?_⟩
  simp only [PiLp.inner_apply, Real.inner_apply]

abbrev EuclideanInnerFormula := @p100_l29

theorem p100_l40 {p : ℝ≥0∞} [Fact (1 ≤ p)] (x y : V p n) :
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _

abbrev MinkowskiAllExponents := @p100_l40

theorem example_7_16 {K : Type*} [TopologicalSpace K] [CompactSpace K] (f g : C(K, ℝ)) :
    definition_7_11 (norm : C(K, ℝ) → ℝ) ∧ ‖f‖ = (⨆ x, |f x|) ∧
    dist f g = ‖f - g‖ ∧ dist f g = ⨆ x, |f x - g x| :=
  ⟨(Chapter05.p075_l09 f g).1, f.norm_eq_iSup_norm, dist_eq_norm _ _, (example_7_9 f g).1⟩

abbrev ContinuousSupremumLength := @example_7_16

def FromNorm (d : X → X → ℝ) : Prop :=
  ∃ p : X → ℝ, definition_7_11 p ∧ ∀ x y, d x y = p (x - y)

theorem example_7_17_counterexample :
    FromNorm (discrete : (Fin 0 → ℝ) → (Fin 0 → ℝ) → ℝ) := by
  refine ⟨norm, (Chapter05.p075_l09 (0 : Fin 0 → ℝ) 0).1, fun x y => ?_⟩
  rw [Subsingleton.elim x y, sub_self, norm_zero]
  simp [discrete]

abbrev ZeroSpaceDiscreteNorm := example_7_17_counterexample

theorem example_7_17_corrected (X : Type*) [AddCommGroup X] [Module ℝ X] [Nontrivial X] :
    ¬ FromNorm (discrete : X → X → ℝ) ∧ ¬ FromNorm rail := by
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    have hx' : p x = 1 := by simpa [discrete, hx] using (he x 0).symm
    have k : discrete ((2 : ℝ) • x) 0 = 2 := by
      rw [he, sub_zero, hp.2.1, hx']
      norm_num
    unfold discrete at k
    split at k <;> norm_num at k
  · rintro ⟨p, _, he⟩
    let u : E 2 := WithLp.toLp 2 ![1, 0]
    let v : E 2 := WithLp.toLp 2 ![0, 1]
    have h : ¬ spoke (u + v) v := by
      rintro ⟨k, hk⟩
      have h₀ := congrArg (fun w : E 2 => w 0) hk
      norm_num [u, v, PiLp.toLp_apply] at h₀
    have hn : u + v ≠ 0 := fun e => h ⟨0, by rw [e, zero_smul]⟩
    have hu : ‖u‖ = 1 := by simpa [u, PiLp.toLp_apply] using (example_7_14 0 u 0).2.1
    have hv : ‖v‖ = 1 := by simpa [v, PiLp.toLp_apply] using (example_7_14 0 v 0).2.1
    have heq : rail (u + v) v = rail u 0 := by rw [he, he, add_sub_cancel_right, sub_zero]
    rw [rail_detour h, (rail_zero u).1, hu, hv] at heq
    linarith [norm_pos_iff.mpr hn]

abbrev DiscreteAndRadialObstructions := example_7_17_corrected

end Hunter.AnIntroductionToRealAnalysis.Chapter07
