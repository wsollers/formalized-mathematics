import Bruckner.ElementaryRealAnalysis.Chapter13.SetsExercisesFunctions
import Bruckner.ElementaryRealAnalysis.Chapter13.Category
import Mathlib.Topology.Order.LiminfLimsup

/-! Examples 13.106–107. The same two estimates work at a punctured
endpoint and along the sequence filter. All bounds are for actual values,
not essential suprema. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter Metric
open scoped Topology ENNReal

namespace CategoryEstimates

variable {ι : Type*} {F : Filter ι} [F.NeBot]

theorem boundedAbove (g : lp (fun _ : ι => ℝ) ∞) (F : Filter ι) :
    F.IsBoundedUnder (· ≤ ·) (fun i => g i) := by
  refine isBoundedUnder_of_eventually_le (a := ‖g‖) (Eventually.of_forall fun i => ?_)
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    (lp.norm_apply_le_norm (by simp) g i))

theorem boundedBelow (g : lp (fun _ : ι => ℝ) ∞) (F : Filter ι) :
    F.IsBoundedUnder (· ≥ ·) (fun i => g i) := by
  refine isBoundedUnder_of_eventually_ge (a := -‖g‖) (Eventually.of_forall fun i => ?_)
  exact (abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (lp.norm_apply_le_norm
    (by simp) g i))).1

theorem extrema (g : lp (fun _ : ι => ℝ) ∞) {u v : ι → ℝ} {L l : ℝ}
    (hu : Tendsto u F (𝓝 L)) (hv : Tendsto v F (𝓝 l))
    (hb : ∀ᶠ i in F, v i ≤ g i ∧ g i ≤ u i)
    (hp : ∃ᶠ i in F, g i = u i) (hm : ∃ᶠ i in F, g i = v i) :
    limsup (fun i => g i) F = L ∧ liminf (fun i => g i) F = l := by
  have hlo := boundedBelow g F
  have hhi := boundedAbove g F
  constructor
  · refine le_antisymm ((limsup_le_limsup (hb.mono fun _ h => h.2)
      hlo.isCoboundedUnder_le hu.isBoundedUnder_le).trans_eq hu.limsup_eq) ?_
    refine le_limsup_of_le hhi fun b h => le_of_tendsto_of_frequently hu ?_
    exact (hp.and_eventually h).mono fun _ hi => hi.1.symm.trans_le hi.2
  · refine le_antisymm ?_ (hv.liminf_eq.symm.trans_le
      (liminf_le_liminf (hb.mono fun _ h => h.1) hv.isBoundedUnder_ge
        hhi.isCoboundedUnder_ge))
    refine liminf_le_of_le hlo fun b h => ge_of_tendsto_of_frequently hv ?_
    exact (hm.and_eventually h).mono fun _ hi => hi.2.trans_eq hi.1

end CategoryEstimates

open CategoryEstimates

theorem p930_l23 {ι : Type*} (F : Filter ι) [F.NeBot]
    {g h : lp (fun _ : ι => ℝ) ∞} {δ : ℝ} (hd : dist h g < δ) :
    limsup (fun i => g i) F - δ ≤ limsup (fun i => h i) F ∧
      liminf (fun i => h i) F ≤ liminf (fun i => g i) F + δ ∧
      limsup (fun i => g i) F - liminf (fun i => g i) F - 2 * δ ≤
        limsup (fun i => h i) F - liminf (fun i => h i) F := by
  have ht (i : ι) : -δ < h i - g i ∧ h i - g i < δ := by
    rw [← abs_lt, ← Real.norm_eq_abs]
    rw [dist_eq_norm] at hd
    exact (lp.norm_apply_le_norm (by simp) (h - g) i).trans_lt hd
  have h₁ : limsup (fun i => g i) F - δ ≤ limsup (fun i => h i) F := by
    refine le_limsup_of_le (boundedAbove h F) fun b hb => sub_le_iff_le_add.mpr ?_
    exact limsup_le_of_le (boundedBelow g F).isCoboundedUnder_le
      (hb.mono fun i hi => by linarith [(ht i).1])
  have h₂ : liminf (fun i => h i) F ≤ liminf (fun i => g i) F + δ := by
    refine liminf_le_of_le (boundedBelow h F) fun b hb => sub_le_iff_le_add.mp ?_
    exact le_liminf_of_le (boundedAbove g F).isCoboundedUnder_ge
      (hb.mono fun i hi => by linarith [(ht i).2])
  exact ⟨h₁, h₂, by linarith⟩

abbrev UniformPerturbationBoundsBothExtremeLimits := @p930_l23

theorem p930_l47 {ι : Type*} (F : Filter ι) [F.NeBot]
    {g h : lp (fun _ : ι => ℝ) ∞} {δ : ℝ} (hd : dist h g < δ)
    (hgap : 2 * δ < limsup (fun i => g i) F - liminf (fun i => g i) F) :
    0 < limsup (fun i => h i) F - liminf (fun i => h i) F ∧
      ¬ ∃ L : ℝ, Tendsto (fun i => h i) F (𝓝 L) := by
  have hp := (sub_pos.mpr hgap).trans_le (p930_l23 F hd).2.2
  refine ⟨hp, ?_⟩
  rintro ⟨L, hL⟩
  rw [hL.limsup_eq, hL.liminf_eq, sub_self] at hp
  exact lt_irrefl _ hp

abbrev LargeOscillationPersistsThroughoutTheBall := @p930_l47

variable {a b : ℝ}

theorem p929_l13 (a b : ℝ) :
    Dense (Set.univ : Set C(Icc a b, ℝ)) ∧ ¬ IsNowhereDense (Set.univ : Set C(Icc a b, ℝ)) := by
  refine ⟨dense_univ, ?_⟩
  rw [IsNowhereDense, closure_univ, interior_univ]
  exact univ_nonempty.ne_empty

abbrev ContinuousMapsAreDenseInTheirOwnSpace := p929_l13

private theorem frequentRight (hab : a < b) {S : Set ℝ} (hd : Dense S) :
    ∃ᶠ t in 𝓝[≠] (⟨a, le_rfl, hab.le⟩ : Icc a b), t.val ∈ S := by
  refine Metric.nhdsWithin_basis_ball.frequently_iff.mpr fun r hr => ?_
  obtain ⟨y, hy, ha, hy'⟩ := hd.exists_between (lt_min hab (lt_add_of_pos_right a hr))
  obtain ⟨hyb, hyr⟩ := lt_min_iff.mp hy'
  let t : Icc a b := ⟨y, ha.le, hyb.le⟩
  refine ⟨t, ⟨mem_ball.mpr ?_, ?_⟩, hy⟩
  · change dist y a < r
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ha)]
    linarith
  · exact fun he => ha.ne' (congrArg Subtype.val he)

private theorem endpointNeBot (hab : a < b) :
    (𝓝[≠] (⟨a, le_rfl, hab.le⟩ : Icc a b)).NeBot := by
  refine ⟨fun h => ?_⟩
  have hf := frequentRight hab dense_univ
  rw [h] at hf
  exact frequently_bot hf

def p929_l25 (f : IntervalSupMaps a b) (ε : ℝ) : IntervalSupMaps a b := by
  classical
  let u (t : Icc a b) := if Irrational t.val then f t - ε / 2 else f t + ε / 2
  refine ⟨u, memℓp_infty ⟨‖f‖ + ‖ε / 2‖, ?_⟩⟩
  rintro _ ⟨t, rfl⟩
  have h := lp.norm_apply_le_norm (by simp) f t
  unfold u
  dsimp only
  split
  · exact (norm_sub_le _ _).trans (add_le_add_left h _)
  · exact (norm_add_le _ _).trans (add_le_add_left h _)

abbrev RationalIrrationalHalfRadiusPerturbation := @p929_l25

theorem p929_l32 (hab : a < b) (f : IntervalSupMaps a b) {ε : ℝ} (hε : 0 < ε)
    (he : let F := 𝓝[≠] (⟨a, le_rfl, hab.le⟩ : Icc a b);
          limsup (fun t => f t) F = liminf (fun t => f t) F) :
    let F := 𝓝[≠] (⟨a, le_rfl, hab.le⟩ : Icc a b)
    let g := p929_l25 f ε
    dist g f ≤ ε / 2 ∧ (∀ t, |g t - f t| = ε / 2) ∧
      limsup (fun t => g t) F - liminf (fun t => g t) F = ε := by
  classical
  let F := 𝓝[≠] (⟨a, le_rfl, hab.le⟩ : Icc a b)
  let g := p929_l25 f ε
  have hr : ∃ᶠ t in F, ¬ Irrational t.val := by
    exact (frequentRight hab (S := range ((↑) : ℚ → ℝ)) Rat.denseRange_cast).mono
      fun _ ht => fun hi => hi ht
  have hi : ∃ᶠ t in F, Irrational t.val := frequentRight hab dense_irrational
  letI : F.NeBot := endpointNeBot hab
  have ht := tendsto_of_liminf_eq_limsup (u := fun t => f t) (f := F)
    rfl he (boundedAbove f F) (boundedBelow f F)
  have hg (t : Icc a b) :
      g t = if Irrational t.val then f t - ε / 2 else f t + ε / 2 := rfl
  have hval (t : Icc a b) : |g t - f t| = ε / 2 := by
    rw [hg]
    by_cases h : Irrational t.val
    · rw [if_pos h, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos (half_pos hε)]
    · rw [if_neg h, add_sub_cancel_left, abs_of_pos (half_pos hε)]
  refine ⟨?_, hval, ?_⟩
  · rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le (half_pos hε).le fun t => ?_
    change ‖g t - f t‖ ≤ ε / 2
    rw [Real.norm_eq_abs, hval]
  · have hp : Tendsto (fun t => f t + ε / 2) F
        (𝓝 (liminf (fun t => f t) F + ε / 2)) := ht.add tendsto_const_nhds
    have hm : Tendsto (fun t => f t - ε / 2) F
        (𝓝 (liminf (fun t => f t) F - ε / 2)) := ht.sub tendsto_const_nhds
    have hext := extrema g hp hm (Eventually.of_forall fun t => by
      have hb := abs_le.mp (hval t).le
      constructor <;> linarith)
      (hr.mono fun t h => by rw [hg, if_neg h])
      (hi.mono fun t h => by rw [hg, if_pos h])
    change limsup (fun t => g t) F - liminf (fun t => g t) F = ε
    rw [hext.1, hext.2]
    ring

abbrev RationalPerturbationCreatesFullRadiusOscillation := @p929_l32

theorem p930_l04_corrected (hab : a < b) (f : IntervalSupMaps a b) {ε : ℝ} (hε : 0 < ε) :
    let F := 𝓝[≠] (⟨a, le_rfl, hab.le⟩ : Icc a b)
    let γ := limsup (fun t => f t) F - liminf (fun t => f t) F
    let g := if γ = 0 then p929_l25 f ε else f
    let δ := if γ = 0 then ε / 3 else min ε (γ / 3)
    0 < δ ∧ ball g δ ⊆ ball f ε ∧
      ball g δ ∩ {h : IntervalSupMaps a b | Continuous (fun t => h t)} = ∅ := by
  let x : Icc a b := ⟨a, le_rfl, hab.le⟩
  let F := 𝓝[≠] x
  let γ := limsup (fun t => f t) F - liminf (fun t => f t) F
  let g := if γ = 0 then p929_l25 f ε else f
  let δ := if γ = 0 then ε / 3 else min ε (γ / 3)
  letI : F.NeBot := endpointNeBot hab
  have bounds : 0 < δ ∧ δ + dist g f ≤ ε ∧
      2 * δ < limsup (fun t => g t) F - liminf (fun t => g t) F := by
    by_cases h : γ = 0
    · have hp := p929_l32 hab f hε (sub_eq_zero.mp h)
      simp only [δ, g, if_pos h]
      exact ⟨by positivity, by linarith [hp.1], by rw [hp.2.2]; linarith⟩
    · have hγ : 0 < γ := lt_of_le_of_ne
        (sub_nonneg.mpr (liminf_le_limsup (boundedAbove f F) (boundedBelow f F))) (Ne.symm h)
      simp only [δ, g, if_neg h, dist_self, add_zero]
      refine ⟨lt_min hε (by positivity), min_le_left _ _, ?_⟩
      change 2 * min ε (γ / 3) < γ
      linarith [min_le_right ε (γ / 3)]
  refine ⟨bounds.1, fun h hh => mem_ball.mpr ?_, eq_empty_iff_forall_notMem.mpr ?_⟩
  · exact (dist_triangle h g f).trans_lt ((add_lt_add_left (mem_ball.mp hh) _).trans_le
      bounds.2.1)
  · rintro h ⟨hh, hc⟩
    have ht : Tendsto (fun t => h t) F (𝓝 (h x)) :=
      (show Continuous (fun t => h t) from hc).continuousAt.continuousWithinAt
    exact (p930_l47 F (mem_ball.mp hh) bounds.2.2).2 ⟨_, ht⟩

abbrev OscillationHolesWithTheSecondRadiusCapped := @p930_l04_corrected

theorem example_13_106 (hab : a < b) :
    IsNowhereDense {f : IntervalSupMaps a b | Continuous (fun t => f t)} := by
  refine (p840_l07 _).mpr fun f ε hε => ?_
  exact ⟨_, _, p930_l04_corrected hab f hε⟩

abbrev ContinuousMapsAreNowhereDenseAmongBoundedMaps := @example_13_106

theorem exercise_13_13_8 (hab : a < b) :
    let S := {f : IntervalSupMaps a b | Continuous (fun t => f t)}
    IsClosed S ∧ Dense Sᶜ ∧ IsNowhereDense S := by
  let S := {f : IntervalSupMaps a b | Continuous (fun t => f t)}
  have hc : IsClosed S := exercise_13_5_12_a hab.le
  have hd : Dense Sᶜ := by
    intro f
    by_cases hf : f ∈ S
    · let x : Icc a b := ⟨a, le_rfl, hab.le⟩
      let F := 𝓝[≠] x
      letI : F.NeBot := endpointNeBot hab
      have ht : Tendsto (fun t => f t) F (𝓝 (f x)) :=
        (show Continuous (fun t => f t) from hf).continuousAt.continuousWithinAt
      refine Metric.mem_closure_iff.mpr fun ε hε => ?_
      have hp := p929_l32 hab f hε (ht.limsup_eq.trans ht.liminf_eq.symm)
      refine ⟨p929_l25 f ε, ?_, (dist_comm _ _).trans_lt (hp.1.trans_lt (half_lt_self hε))⟩
      intro hg
      have hl : Tendsto (fun t => p929_l25 f ε t) F (𝓝 (p929_l25 f ε x)) :=
        (show Continuous (fun t => p929_l25 f ε t) from hg).continuousAt.continuousWithinAt
      have he := hp.2.2
      change limsup (fun t => p929_l25 f ε t) F - liminf (fun t => p929_l25 f ε t) F = ε at he
      rw [hl.limsup_eq, hl.liminf_eq, sub_self] at he
      exact hε.ne he
    · exact subset_closure hf
  exact ⟨hc, hd, (exercise_13_13_6_b hc).mpr hd⟩

abbrev ClosedContinuousMapsAndDenseDiscontinuousMaps := @exercise_13_13_8

theorem p931_l06 (hab : a < b) :
    IsClosed {f : IntervalSupMaps a b | Continuous (fun t => f t)} ∧
      Dense {f : IntervalSupMaps a b | ¬ Continuous (fun t => f t)} :=
  ⟨(exercise_13_13_8 hab).1, (exercise_13_13_8 hab).2.1⟩

abbrev AlternativeClosedSetTestForContinuousMaps := @p931_l06

theorem p930_l04_counterexample :
    let F := 𝓝[≠] (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)
    ∃ f : IntervalSupMaps 0 1,
      limsup (fun t => f t) F - liminf (fun t => f t) F = 6 ∧
      ¬ ball f (6 / 3) ⊆ ball f 1 := by
  let F := 𝓝[≠] (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)
  letI : F.NeBot := endpointNeBot (zero_lt_one : (0 : ℝ) < 1)
  let z : IntervalSupMaps 0 1 := 0
  have hz : Tendsto (fun t => z t) F (𝓝 0) := tendsto_const_nhds
  let f := p929_l25 z 6
  let x : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let u : IntervalSupMaps 0 1 := lp.single (E := fun _ : Icc (0 : ℝ) 1 => ℝ) ∞ x 1
  have hd : dist (f + u) f = 1 := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (lp.norm_single (E := fun _ : Icc (0 : ℝ) 1 => ℝ)
      (by simp : 0 < (∞ : ℝ≥0∞)) x (1 : ℝ)).trans norm_one
  refine ⟨f, (p929_l32 zero_lt_one z (by norm_num : (0 : ℝ) < 6)
    (hz.limsup_eq.trans hz.liminf_eq.symm)).2.2, fun hs => ?_⟩
  have hh := mem_ball.mp (hs (show f + u ∈ ball f (6 / 3) by rw [mem_ball, hd]; norm_num))
  rw [hd] at hh
  exact (lt_irrefl (1 : ℝ)) hh

abbrev UncappedThirdGapRadiusCanLeaveTheOriginalBall := p930_l04_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter13
