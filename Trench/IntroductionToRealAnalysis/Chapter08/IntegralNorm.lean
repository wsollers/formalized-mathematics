import Trench.IntroductionToRealAnalysis.Chapter08.Contractions

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Filter Set Topology MeasureTheory Lebl.BasicAnalysis1.Chapter05
variable {a b : ℝ} (e : a < b)

def integralNorm (f : SegmentMap a b) := area (fun t => |extendAlong e.le f t|) a b
def integralDist (f g : SegmentMap a b) := integralNorm e (f-g)
lemma absCont (f : SegmentMap a b) : Continuous (fun t => |extendAlong e.le f t|) :=
  (extCont e.le f).abs
lemma absInt (f : SegmentMap a b) : RI (fun t => |extendAlong e.le f t|) a b :=
  lemma_5_2_7 e.le (absCont e f).continuousOn
lemma normIntegral (f : SegmentMap a b) :
    integralNorm e f = ∫ t in a..b, |extendAlong e.le f t| :=
  continuousBridge e.le (absCont e f).continuousOn

theorem exercise_8_1_25_a : NormLaws (integralNorm e) := by
  refine ⟨fun f => ?_,fun f => ?_,fun r f => ?_,fun f g => ?_⟩
  · rw [normIntegral]
    exact intervalIntegral.integral_nonneg e.le (fun _ _ => abs_nonneg _)
  · constructor
    · intro q
      ext x
      have k := exercise_5_2_5 e (absCont e f).continuousOn (fun _ _ => abs_nonneg _) q x x.property
      simpa [extendAlong,projIcc_val] using k
    rintro rfl
    rw [normIntegral]; simp [extendAlong]
  · have q := ((absInt e f).scale |r|).2
    simpa [integralNorm,extendAlong,abs_mul] using q
  · have h := exercise_5_2_2 (absInt e f) (absInt e g)
    exact ((absInt e (f+g)).mono h.1 fun t _ => abs_add_le _ _).trans_eq h.2
abbrev ContinuousIntegralNorm := @exercise_8_1_25_a

lemma profileCauchy (u : ℕ → SegmentMap a b)
    (bnd : ∀ n (x : Icc a b), |u n x| ≤ 1)
    (pt : ∀ x : ℝ, ∀ h : x ∈ Ioo a b, ∃ y : ℝ,
      Tendsto (fun n => u n ⟨x,h.1.le,h.2.le⟩) atTop (𝓝 y)) :
    CauchyFor (integralDist e) u := by
  let F (p : ℕ × ℕ) (t : ℝ) := |extendAlong e.le (u p.1 - u p.2) t|
  have l : Tendsto (fun p => ∫ t in Ioo a b, F p t) atTop (𝓝 (∫ _ in Ioo a b, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2:ℝ))
    · exact Eventually.of_forall fun p => (absCont e (u p.1-u p.2)).aestronglyMeasurable
    · refine Eventually.of_forall fun p => Eventually.of_forall fun x => ?_
      let z := projIcc a b e.le x
      change ‖|u p.1 z - u p.2 z|‖ ≤ 2
      rw [Real.norm_eq_abs,abs_abs]
      linarith [abs_sub (u p.1 z) (u p.2 z),bnd p.1 z,bnd p.2 z]
    · exact continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨y,hy⟩ := pt x hx
    have r : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_fst
    have s : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    simpa [F,extendAlong,projIcc_of_mem e.le (Ioo_subset_Icc_self hx),Function.comp_def] using
      ((hy.comp r).sub (hy.comp s)).abs
  simp only [CauchyFor,integralDist,normIntegral,intervalIntegral.integral_of_le e.le,
    integral_Ioc_eq_integral_Ioo]
  simpa [F] using l

def profile (a b : ℝ) (n : ℕ) : SegmentMap a b :=
  ⟨fun x => (((x:ℝ)-a)/(b-a))^(n+1),by fun_prop⟩

theorem exercise_8_1_25_b : CauchyFor (integralDist e) (profile a b) := by
  have d := sub_pos.mpr e
  apply profileCauchy
  · intro n x
    have lo := div_nonneg (sub_nonneg.mpr x.property.1) d.le
    have hi : ((x:ℝ)-a)/(b-a) ≤ 1 := (div_le_one d).mpr (sub_le_sub_right x.property.2 _)
    exact (abs_of_nonneg (pow_nonneg lo (n+1))).trans_le (pow_le_one₀ lo hi)
  intro x hx
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (sub_nonneg.mpr hx.1.le) d.le)
    ((div_lt_one d).mpr (sub_lt_sub_right hx.2 a))
  exact ⟨0,h.comp (tendsto_add_atTop_nat 1)⟩
abbrev RescaledPowersIntegralCauchy := @exercise_8_1_25_b

def ramp (a b c : ℝ) (n : ℕ) : SegmentMap a b :=
  ⟨fun x => min 1 (max 0 ((n:ℝ)*((x:ℝ)-c))),by fun_prop⟩
lemma rampLeft {c : ℝ} (n : ℕ) {x : Icc a b} (hx : (x:ℝ) ≤ c) : ramp a b c n x = 0 := by
  have k := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) (sub_nonpos.mpr hx)
  simp [ramp,max_eq_left k]
lemma rampRight {c d : ℝ} (h : c < d) :
    ∀ᶠ n in atTop, ∀ x : Icc a b, d ≤ (x:ℝ) → ramp a b c n x = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(d-c)))]
    with n hn x hx
  have k : 1 ≤ (n:ℝ)*((x:ℝ)-c) :=
    ((div_le_iff₀ (sub_pos.mpr h)).mp hn).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hx c) (by positivity))
  exact min_eq_left (k.trans (le_max_right _ _))

lemma forcedPlateau {c d y : ℝ} (ca : a ≤ c) (cd : c < d) (db : d ≤ b)
    {u : ℕ → SegmentMap a b} {f : SegmentMap a b}
    (l : Goes (integralDist e) u f)
    (r : ∀ᶠ n in atTop, ∀ t ∈ Icc c d, extendAlong e.le (u n) t = y) :
    ∀ t ∈ Icc c d, extendAlong e.le f t = y := by
  let g (t : ℝ) := |y - extendAlong e.le f t|
  have k : Continuous g := (continuous_const.sub (extCont e.le f)).abs
  have z : area g c d ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds l
    filter_upwards [r] with n hn
    rw [continuousBridge cd.le k.continuousOn,integralDist,normIntegral]
    have q : EqOn g (fun t => |extendAlong e.le (u n - f) t|) (uIcc c d) := by
      rw [uIcc_of_le cd.le]
      intro t ht
      unfold g
      rw [← hn t ht]
      rfl
    rw [intervalIntegral.integral_congr q]
    exact intervalIntegral.integral_mono_interval ca cd.le db
      (Eventually.of_forall fun _ => abs_nonneg _) ((absCont e _).intervalIntegrable _ _)
  have w : area g c d = 0 := le_antisymm z (by
    rw [continuousBridge cd.le k.continuousOn]
    exact intervalIntegral.integral_nonneg cd.le (fun _ _ => abs_nonneg _))
  intro t ht
  exact (sub_eq_zero.mp (abs_eq_zero.mp
    (exercise_5_2_5 cd k.continuousOn (fun _ _ => abs_nonneg _) w t ht))).symm

theorem exercise_8_1_25_c : ¬ CompleteFor (integralDist e) := by
  obtain ⟨c,ac,cb⟩ := exists_between e
  have q : CauchyFor (integralDist e) (ramp a b c) := by
    apply profileCauchy
    · intro n x
      exact (abs_of_nonneg (le_min zero_le_one (le_max_left _ _))).trans_le (min_le_left _ _)
    intro x hx
    rcases le_or_gt x c with h|h
    · exact ⟨0,tendsto_const_nhds.congr' (Eventually.of_forall fun n => (rampLeft n h).symm)⟩
    exact ⟨1,tendsto_const_nhds.congr' ((rampRight (a := a) (b := b) h).mono
      fun _ hn => (hn ⟨x,hx.1.le,hx.2.le⟩ le_rfl).symm)⟩
  intro H
  obtain ⟨f,l⟩ := H _ q
  have left := forcedPlateau e le_rfl ac cb.le l (y := 0)
    (Eventually.of_forall fun n t ht => by
      rw [extendAlong,projIcc_of_mem _ (show t ∈ Icc a b from ⟨ht.1,ht.2.trans cb.le⟩)]
      exact rampLeft n ht.2) c ⟨ac.le,le_rfl⟩
  have right : Ioo c b ⊆ {x | extendAlong e.le f x = 1} := by
    intro x hx
    refine forcedPlateau e (ac.trans hx.1).le hx.2 le_rfl l ?_ x ⟨le_rfl,hx.2.le⟩
    filter_upwards [rampRight (a := a) (b := b) hx.1] with n hn t ht
    rw [extendAlong,projIcc_of_mem _ (show t ∈ Icc a b from
      ⟨((ac.trans hx.1).le.trans ht.1),ht.2⟩)]
    exact hn _ ht.1
  have h := closure_minimal right (isClosed_eq (extCont e.le f) continuous_const)
  rw [closure_Ioo cb.ne] at h
  exact zero_ne_one (left.symm.trans (h (show c ∈ Icc c b from ⟨le_rfl,cb.le⟩)))
abbrev ContinuousIntegralNormIncomplete := @exercise_8_1_25_c
end Trench.IntroductionToRealAnalysis.Chapter08
