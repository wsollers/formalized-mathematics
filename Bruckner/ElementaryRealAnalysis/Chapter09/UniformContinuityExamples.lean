import Bruckner.ElementaryRealAnalysis.Chapter09.PointwiseExamplesTent
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformContinuityDiagonal

/-! §9.4 counterexamples. The moving tents also give moving zeros after
subtraction from their peak height. On noncompact intervals one unbounded
positive profile supplies examples for all three convergence questions. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology

private theorem tentPeak (n : ℕ) :
    ∃ x ∈ Icc (0 : ℝ) 1, MovingTent n x = 2 * ((n : ℝ) + 1) := by
  obtain ⟨ha, hab, hb, _, hpeak, _⟩ := figure_9_2 n
  exact ⟨_, ⟨ha.le, hab.le.trans hb⟩, hpeak⟩

theorem p587_l33 :
    (∀ n, ContinuousOn (MovingTent n) (Icc 0 1)) ∧
      PointwiseLimitOn MovingTent (fun _ => 0) (Icc 0 1) ∧
      ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) ∧
      ¬ UniformLimitOn MovingTent (fun _ => 0) (Icc 0 1) := by
  refine ⟨example_9_6.1, example_9_6.2.1, continuousOn_const, fun hu => ?_⟩
  obtain ⟨N, hN⟩ := (definition_9_9_iff _ _ _).mp hu 1 zero_lt_one
  obtain ⟨x, hx, hpeak⟩ := tentPeak N
  have h := hN N le_rfl x hx
  rw [sub_zero, hpeak, abs_of_pos (show 0 < 2 * ((N : ℝ) + 1) by positivity)] at h
  linarith [Nat.cast_nonneg (α := ℝ) N]

abbrev ContinuousLimitDoesNotRequireUniformConvergence := p587_l33

theorem exercise_9_4_8_counterexample :
    ∃ G : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (G n) (Icc 0 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => G n x) atTop atTop) ∧
      (¬ ∀ x ∈ Icc (0 : ℝ) 1, ∀ n, G n x ≤ G (n + 1) x) ∧
      ¬ (∀ M : ℝ, 0 < M → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0 : ℝ) 1, M < G n x) := by
  let G (n : ℕ) (x : ℝ) := 2 * ((n : ℝ) + 1) - MovingTent n x
  have hc (n : ℕ) : ContinuousOn (G n) (Icc 0 1) :=
    continuousOn_const.sub (p587_l33.1 n)
  have hp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : Tendsto (fun n => G n x) atTop atTop := by
    apply tendsto_atTop.2
    intro M
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop M,
      (p587_l33.2.1 x hx).eventually (gt_mem_nhds zero_lt_one)] with n hn hs
    change M ≤ (n : ℝ) at hn
    change MovingTent n x < 1 at hs
    dsimp [G]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfail : ¬ (∀ M : ℝ, 0 < M → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0 : ℝ) 1,
      M < G n x) := by
    intro h
    obtain ⟨N, hN⟩ := h 1 zero_lt_one
    obtain ⟨x, hx, he⟩ := tentPeak N
    have hlt := hN N le_rfl x hx
    norm_num [G, he] at hlt
  exact ⟨G, hc, hp, fun hm => hfail (exercise_9_4_8 hc hm hp), hfail⟩

abbrev MovingZerosPreventUniformDivergenceWithoutMonotonicity := exercise_9_4_8_counterexample

variable {I : Set ℝ} {g : ℝ → ℝ} {a b : ℝ}

private def Profile (g : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContinuousOn g I ∧ (∀ x ∈ I, 0 < g x) ∧ ∀ M : ℝ, ∃ x ∈ I, M < g x

private theorem openProfile (hab : a < b) : Profile (fun x => 1 / (x - a)) (Ioo a b) := by
  refine ⟨continuousOn_const.div (continuousOn_id.sub continuousOn_const)
    (fun x hx => (sub_pos.mpr hx.1).ne'), fun x hx => one_div_pos.mpr (sub_pos.mpr hx.1), ?_⟩
  intro M
  obtain ⟨t, ht⟩ := exists_gt (max M (1 / (b - a)))
  have ht' := (le_max_right _ _).trans_lt ht
  have hba := sub_pos.mpr hab
  have hpos := (one_div_pos.mpr hba).trans ht'
  have hlt : 1 / t < b - a := by
    simpa only [one_div, inv_inv] using one_div_lt_one_div_of_lt (one_div_pos.mpr hba) ht'
  refine ⟨a + 1 / t, ⟨lt_add_of_pos_right _ (one_div_pos.mpr hpos), by linarith⟩, ?_⟩
  simpa [one_div] using (le_max_left _ _).trans_lt ht

private theorem rayProfile (a : ℝ) : Profile (fun x => x - a + 1) (Ici a) := by
  refine ⟨(continuousOn_id.sub continuousOn_const).add continuousOn_const, ?_, ?_⟩
  · intro x hx
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hx) zero_lt_one
  · intro M
    exact ⟨a + max M 0, mem_Ici.mpr (le_add_of_nonneg_right (le_max_right _ _)),
      by linarith only [le_max_left M (0 : ℝ)]⟩

private theorem shrinkingProfile (h : Profile g I) :
    ¬ IsCompact I ∧ ∃ G : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (G n) I) ∧
      (∀ x ∈ I, StrictAnti (fun n => G n x)) ∧ PointwiseLimitOn G (fun _ => 0) I ∧
      ContinuousOn (fun _ : ℝ => (0 : ℝ)) I ∧ ContinuousConvergenceOn G (fun _ => 0) I ∧
      ¬ UniformLimitOn G (fun _ => 0) I := by
  obtain ⟨hc, hp, hlarge⟩ := h
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  let G (n : ℕ) (x : ℝ) := g x / ((n : ℝ) + 1)
  refine ⟨?_, G, fun n => hc.div_const _, ?_, ?_, continuousOn_const, ?_, ?_⟩
  · intro hI
    obtain ⟨M, hM⟩ := hI.bddAbove_image hc
    obtain ⟨x, hx, hgt⟩ := hlarge M
    exact hgt.not_ge (hM (mem_image_of_mem g hx))
  · intro x hx i j hij
    have hlt : (i : ℝ) < j := Nat.cast_lt.mpr hij
    exact div_lt_div_of_pos_left (hp x hx) (by positivity) (by linarith)
  · exact fun x _ => (tendsto_const_nhds (x := g x)).div_atTop ht
  · intro x hx u hu hlim
    exact ((hc x hx).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hu⟩)).div_atTop ht
  · intro hu
    obtain ⟨N, hN⟩ := (definition_9_9_iff _ _ _).mp hu 1 zero_lt_one
    obtain ⟨x, hx, hgt⟩ := hlarge ((N : ℝ) + 1)
    have hlt := hN N le_rfl x hx
    rw [sub_zero] at hlt
    have h1 : 1 < G N x := (lt_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mpr
      (by simpa using hgt)
    exact hlt.not_ge (h1.le.trans (le_abs_self _))

theorem exercise_9_4_4 :
    ¬ IsCompact (Ioo (0 : ℝ) 1) ∧ ∃ G : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (G n) (Ioo 0 1)) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, StrictAnti (fun n => G n x)) ∧
      PointwiseLimitOn G (fun _ => 0) (Ioo 0 1) ∧
      ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Ioo 0 1) ∧ ¬ UniformLimitOn G (fun _ => 0) (Ioo 0 1) := by
  obtain ⟨hn, G, hc, hm, hp, hz, _, hu⟩ := shrinkingProfile (openProfile zero_lt_one)
  exact ⟨hn, G, hc, hm, hp, hz, hu⟩

abbrev DecreasingContinuousNonuniformLimitOnOpenInterval := exercise_9_4_4

theorem exercise_9_4_5 :
    ¬ IsCompact (Ici (0 : ℝ)) ∧ ∃ G : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (G n) (Ici 0)) ∧
      (∀ x ∈ Ici (0 : ℝ), StrictAnti (fun n => G n x)) ∧
      PointwiseLimitOn G (fun _ => 0) (Ici 0) ∧
      ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Ici 0) ∧ ¬ UniformLimitOn G (fun _ => 0) (Ici 0) := by
  obtain ⟨hn, G, hc, hm, hp, hz, _, hu⟩ := shrinkingProfile (rayProfile 0)
  exact ⟨hn, G, hc, hm, hp, hz, hu⟩

abbrev DecreasingContinuousNonuniformLimitOnClosedRay := exercise_9_4_5

private theorem risingProfile (h : Profile g I) :
    ∃ G : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (G n) I) ∧
      (∀ x ∈ I, ∀ n, G n x ≤ G (n + 1) x) ∧ (∀ x ∈ I, Tendsto (fun n => G n x) atTop atTop) ∧
      ¬ (∀ M : ℝ, 0 < M → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ I, M < G n x) := by
  let G (n : ℕ) (x : ℝ) := (n : ℝ) + 1 - g x
  refine ⟨G, fun _ => continuousOn_const.sub h.1, ?_, ?_, ?_⟩
  · intro x _ n
    simp only [G, Nat.cast_add, Nat.cast_one]
    linarith
  · intro x _
    apply tendsto_atTop.2
    intro M
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop (M + g x)] with n hn
    change M + g x ≤ (n : ℝ) at hn
    dsimp [G]
    linarith
  · intro hu
    obtain ⟨N, hN⟩ := hu 1 zero_lt_one
    obtain ⟨x, hx, hgt⟩ := h.2.2 ((N : ℝ) + 1)
    have hlt := hN N le_rfl x hx
    dsimp [G] at hlt
    linarith

theorem exercise_9_4_9_ray :
    ∃ G : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (G n) (Ici 0)) ∧
      (∀ x ∈ Ici (0 : ℝ), ∀ n, G n x ≤ G (n + 1) x) ∧
      (∀ x ∈ Ici (0 : ℝ), Tendsto (fun n => G n x) atTop atTop) ∧
      ¬ (∀ M : ℝ, 0 < M → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Ici (0 : ℝ), M < G n x) :=
  risingProfile (rayProfile 0)

abbrev IncreasingDivergenceNotUniformOnClosedRay := exercise_9_4_9_ray

theorem exercise_9_4_9_open :
    ∃ G : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (G n) (Ioo 0 1)) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ n, G n x ≤ G (n + 1) x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => G n x) atTop atTop) ∧
      ¬ (∀ M : ℝ, 0 < M → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Ioo (0 : ℝ) 1, M < G n x) :=
  risingProfile (openProfile zero_lt_one)

abbrev IncreasingDivergenceNotUniformOnOpenInterval := exercise_9_4_9_open

theorem exercise_9_4_11_open (hab : a < b) :
    ∃ G : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (G n) (Ioo a b)) ∧
      ContinuousConvergenceOn G (fun _ => 0) (Ioo a b) ∧ ¬ UniformLimitOn G (fun _ => 0) (Ioo a b) := by
  obtain ⟨_, G, hc, _, _, _, hd, hu⟩ := shrinkingProfile (openProfile hab)
  exact ⟨G, hc, hd, hu⟩

abbrev ContinuousConvergenceNotUniformOnOpenInterval := @exercise_9_4_11_open

theorem exercise_9_4_11_ray (a : ℝ) :
    ∃ G : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (G n) (Ici a)) ∧
      ContinuousConvergenceOn G (fun _ => 0) (Ici a) ∧ ¬ UniformLimitOn G (fun _ => 0) (Ici a) := by
  obtain ⟨_, G, hc, _, _, _, hd, hu⟩ := shrinkingProfile (rayProfile a)
  exact ⟨G, hc, hd, hu⟩

abbrev ContinuousConvergenceNotUniformOnClosedRay := exercise_9_4_11_ray

end Bruckner.ElementaryRealAnalysis.Chapter09
