import Bartle.RealAnalysis.Chapter04.Squeeze

/-! §4.3.1–4. A one-sided approach intersects the actual domain with an open ray. -/
namespace Bartle.RealAnalysis.Chapter04
noncomputable section
open Set Filter Topology Real Chapter03

variable {A : Set ℝ} {c L M : ℝ} {f : ℝ → ℝ}
abbrev fromRight (A : Set ℝ) (c : ℝ) := approach (A ∩ Ioi c) c
abbrev fromLeft (A : Set ℝ) (c : ℝ) := approach (A ∩ Iio c) c

theorem rightWindow {P : ℝ → Prop} :
    (∀ᶠ x in fromRight A c, P x) ↔ ∃ δ > 0, ∀ x ∈ A, 0 < x-c → x-c < δ → P x := by
  change {x | P x} ∈ 𝓝[(A ∩ Ioi c) \ {c}] c ↔ _
  rw [Metric.mem_nhdsWithin_iff]
  constructor
  · rintro ⟨δ,hd,H⟩
    refine ⟨δ,hd,fun x hx hp h => H ⟨?_,⟨hx,sub_pos.mp hp⟩,(sub_pos.mp hp).ne'⟩⟩
    rwa [Metric.mem_ball,Real.dist_eq,abs_of_pos hp]
  · rintro ⟨δ,hd,H⟩
    refine ⟨δ,hd,?_⟩
    rintro x ⟨e,⟨hx,hp⟩,_⟩
    apply H x hx (sub_pos.mpr hp)
    rwa [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hp)] at e

theorem leftWindow {P : ℝ → Prop} :
    (∀ᶠ x in fromLeft A c, P x) ↔ ∃ δ > 0, ∀ x ∈ A, 0 < c-x → c-x < δ → P x := by
  change {x | P x} ∈ 𝓝[(A ∩ Iio c) \ {c}] c ↔ _
  rw [Metric.mem_nhdsWithin_iff]
  constructor
  · rintro ⟨δ,hd,H⟩
    refine ⟨δ,hd,fun x hx hp h => H ⟨?_,⟨hx,sub_pos.mp hp⟩,(sub_pos.mp hp).ne⟩⟩
    rwa [Metric.mem_ball,dist_comm,Real.dist_eq,abs_of_pos hp]
  · rintro ⟨δ,hd,H⟩
    refine ⟨δ,hd,?_⟩
    rintro x ⟨e,⟨hx,hp⟩,_⟩
    apply H x hx (sub_pos.mpr hp)
    rwa [Metric.mem_ball,dist_comm,Real.dist_eq,abs_of_pos (sub_pos.mpr hp)] at e

theorem definition_4_3_1_i (_hc : Accum (A ∩ Ioi c) c) :
    Tendsto f (fromRight A c) (𝓝 L) ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, 0 < x-c → x-c < δ → |f x-L| < ε := by
  simp only [Metric.tendsto_nhds,Real.dist_eq,rightWindow]

theorem definition_4_3_1_ii (_hc : Accum (A ∩ Iio c) c) :
    Tendsto f (fromLeft A c) (𝓝 L) ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, 0 < c-x → c-x < δ → |f x-L| < ε := by
  simp only [Metric.tendsto_nhds,Real.dist_eq,leftWindow]

theorem rightRay (c : ℝ) : approach (Ioi c) c = 𝓝[>] c := by
  have e : Ioi c \ {c} = Ioi c :=
    Subset.antisymm diff_subset (fun _ h => ⟨h,ne_of_gt h⟩)
  rw [approach,e]

theorem leftRay (c : ℝ) : approach (Iio c) c = 𝓝[<] c := by
  have e : Iio c \ {c} = Iio c :=
    Subset.antisymm diff_subset (fun _ h => ⟨h,ne_of_lt h⟩)
  rw [approach,e]

theorem leftAccum (c : ℝ) : Accum (Iio c) c := by
  apply accPt_principal_iff_nhdsWithin.mpr
  change (approach (Iio c) c).NeBot
  rw [leftRay]
  infer_instance

theorem p124_l20 (_hc : Accum A c) :
    (A ⊆ Ici c → (Has A c f L ↔ Tendsto f (fromRight A c) (𝓝 L))) ∧
    (A ⊆ Iic c → (Has A c f L ↔ Tendsto f (fromLeft A c) (𝓝 L))) := by
  constructor
  · intro h
    have e : (A ∩ Ioi c) \ {c} = A \ {c} :=
      Subset.antisymm (fun _ hx => ⟨hx.1.1,hx.2⟩)
        (fun _ hx => ⟨⟨hx.1,lt_of_le_of_ne (h hx.1) (Ne.symm hx.2)⟩,hx.2⟩)
    simp only [Has,p110_l46,approach,fromRight,e]
  · intro h
    have e : (A ∩ Iio c) \ {c} = A \ {c} :=
      Subset.antisymm (fun _ hx => ⟨hx.1.1,hx.2⟩)
        (fun _ hx => ⟨⟨hx.1,lt_of_le_of_ne (h hx.1) hx.2⟩,hx.2⟩)
    simp only [Has,p110_l46,approach,fromLeft,e]

theorem p124_l29 :
    (Accum (A ∩ Ioi c) c → Tendsto f (fromRight A c) (𝓝 L) →
      Tendsto f (fromRight A c) (𝓝 M) → L = M) ∧
    (Accum (A ∩ Iio c) c → Tendsto f (fromLeft A c) (𝓝 L) →
      Tendsto f (fromLeft A c) (𝓝 M) → L = M) :=
  ⟨fun hc => theorem_4_1_5 hc,fun hc => theorem_4_1_5 hc⟩

theorem theorem_4_3_2 (hc : Accum (A ∩ Ioi c) c) :
    Tendsto f (fromRight A c) (𝓝 L) ↔
      ∀ u : SeqR, Lim u c → (∀ n ≥ 1, u n ∈ A ∧ c < u n) → Lim (f ∘ u) L :=
  ⟨fun h _ t e => h.comp (alongPath ⟨t,fun n hn => ⟨e n hn,(e n hn).2.ne'⟩⟩),
    fun h => (theorem_4_1_8 hc).mpr fun u hu => h u hu.1 fun n hn => (hu.2 n hn).1⟩

theorem p124_l43 (hc : Accum (A ∩ Iio c) c) :
    Tendsto f (fromLeft A c) (𝓝 L) ↔
      ∀ u : SeqR, Lim u c → (∀ n ≥ 1, u n ∈ A ∧ u n < c) → Lim (f ∘ u) L :=
  ⟨fun h _ t e => h.comp (alongPath ⟨t,fun n hn => ⟨e n hn,(e n hn).2.ne⟩⟩),
    fun h => (theorem_4_1_8 hc).mpr fun u hu => h u hu.1 fun n hn => (hu.2 n hn).1⟩

theorem theorem_4_3_3 (_hr : Accum (A ∩ Ioi c) c) (_hl : Accum (A ∩ Iio c) c) :
    Has A c f L ↔ Tendsto f (fromLeft A c) (𝓝 L) ∧ Tendsto f (fromRight A c) (𝓝 L) := by
  refine ⟨fun h => ⟨h.mono_left (narrow inter_subset_left),h.mono_left (narrow inter_subset_left)⟩,?_⟩
  rintro ⟨l,r⟩
  apply radius.mpr
  intro ε he
  obtain ⟨s,hs,p⟩ := radius.mp (show Has (A ∩ Iio c) c f L from l) ε he
  obtain ⟨t,ht,q⟩ := radius.mp (show Has (A ∩ Ioi c) c f L from r) ε he
  refine ⟨min s t,lt_min hs ht,fun x hx hn e => ?_⟩
  rcases hn.lt_or_gt with a|b
  · exact p x ⟨hx,a⟩ hn (lt_min_iff.mp e).1
  · exact q x ⟨hx,b⟩ hn (lt_min_iff.mp e).2

theorem p123_l57 : Has (Ioi 0) 0 Real.sign 1 ∧ Has (Iio 0) 0 Real.sign (-1) :=
  ⟨tendsto_nhds_of_eventually_eq ((inputs (Ioi 0) 0).mono fun _ h => Real.sign_of_pos h.1),
    tendsto_nhds_of_eventually_eq ((inputs (Iio 0) 0).mono fun _ h => Real.sign_of_neg h.1)⟩

theorem example_4_3_4_a : Has (Ioi 0) 0 Real.sign 1 ∧ Has (Iio 0) 0 Real.sign (-1) ∧
    NoLimit univ 0 Real.sign := by
  refine ⟨p123_l57.1,p123_l57.2,?_⟩
  rintro ⟨L,h⟩
  have r := rightAccum (le_refl (0:ℝ))
  have l := leftAccum 0
  have pair := (theorem_4_3_3 (A := univ) (by simpa using r) (by simpa using l)).mp h
  simp only [fromLeft,fromRight,univ_inter] at pair
  have hl := theorem_4_1_5 l p123_l57.2 pair.1
  have hr := theorem_4_1_5 r p123_l57.1 pair.2
  linarith

theorem exercise_4_3_1 (hc : Accum (A ∩ Ioi c) c) :
    Tendsto f (fromRight A c) (𝓝 L) ↔
      ∀ u : SeqR, Lim u c → (∀ n ≥ 1, u n ∈ A ∧ c < u n) → Lim (f ∘ u) L :=
  theorem_4_3_2 hc

theorem negativeTrace {u : SeqR} (hu : PathTo (Ioi 0) 0 u) : PathTo (Iio 0) 0 (-u) := by
  refine ⟨by simpa [Chapter03.Lim,Pi.neg_def] using hu.1.neg,fun n hn => ?_⟩
  have h := neg_lt_zero.mpr (show 0 < u n from (hu.2 n hn).1)
  exact ⟨h,h.ne⟩

theorem leftWaves (h : ∀ x < 0, f x = waves x) : NoLimit (Iio 0) 0 f := by
  refine p115_l24 (L := 0) (M := -1) (negativeTrace p115_l40.1) (negativeTrace p115_l42.1)
    (constImage ?_) (constImage ?_) (by norm_num)
  · intro n hn
    rw [h _ ((negativeTrace p115_l40.1).2 n hn).1,Pi.neg_apply,(figure_4_1_3.1 _).2,
      p115_l40.2,neg_zero]
  · intro n hn
    rw [h _ ((negativeTrace p115_l42.1).2 n hn).1,Pi.neg_apply,(figure_4_1_3.1 _).2,p115_l42.2]

theorem p124_l15 : NoLimit (Ioi 0) 0 waves ∧ NoLimit (Iio 0) 0 waves :=
  ⟨p115_l24 p115_l40.1 p115_l42.1 (constImage fun n _ => p115_l40.2 n)
    (constImage fun n _ => p115_l42.2 n) zero_ne_one,leftWaves fun _ _ => rfl⟩

def halfWave (x : ℝ) := if x < 0 then waves x else 0

theorem hint_4_3_2 : (∀ x < 0, halfWave x = sin (1/x)) ∧ ∀ x > 0, halfWave x = 0 :=
  ⟨fun _ h => if_pos h,fun _ h => if_neg h.not_gt⟩

theorem exercise_4_3_2 : Has (Ioi 0) 0 halfWave 0 ∧ NoLimit (Iio 0) 0 halfWave :=
  ⟨tendsto_nhds_of_eventually_eq ((inputs (Ioi 0) 0).mono fun x h => hint_4_3_2.2 x h.1),
    leftWaves hint_4_3_2.1⟩

abbrev RightHandLimit := @definition_4_3_1_i
abbrev LeftHandLimit := @definition_4_3_1_ii
abbrev EndpointReduction := @p124_l20
abbrev UniqueSideLimits := @p124_l29
abbrev RightSequenceCriterion := @theorem_4_3_2
abbrev LeftSequenceCriterion := @p124_l43
abbrev MatchingSides := @theorem_4_3_3
abbrev SignOnRays := @p123_l57
abbrev SignSidesDiffer := @example_4_3_4_a
abbrev ProveRightCriterion := @exercise_4_3_1
abbrev NeitherSideExists := @p124_l15
abbrev HalfWaveBranches := @hint_4_3_2
abbrev OnlyRightExists := @exercise_4_3_2

end
end Bartle.RealAnalysis.Chapter04
