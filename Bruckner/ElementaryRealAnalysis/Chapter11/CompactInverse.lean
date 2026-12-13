import Bruckner.ElementaryRealAnalysis.Chapter11.CompactContinuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-! Exercises 11.9.4–5 and Note 273. Inverse continuity is relative to the
image. For the maximum, restrict both variables before using a compact fiber. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Filter Set Topology
open scoped Real

theorem exercise_11_9_4 {n m : ℕ} {E : Set (Rn n)} {f : Rn n → Rn m}
    (hE : IsCompact E) (hf : ContinuousOn f E) (hi : InjOn f E) :
    ContinuousOn (Function.invFunOn f E) (f '' E) := by
  apply continuousOn_iff_isClosed.mpr
  intro T hT
  have hc := (hE.inter_left hT).image_of_continuousOn (hf.mono inter_subset_right)
  refine ⟨f '' (T ∩ E), hc.isClosed, ?_⟩
  have hsub : f '' (T ∩ E) ⊆ f '' E := image_mono inter_subset_right
  rw [inter_eq_self_of_subset_left hsub]
  exact hi.leftInvOn_invFunOn.image_inter'.symm

abbrev CompactInjectionHasContinuousInverseOnImage := @exercise_11_9_4

private theorem continuousPlanePair {X : Type*} [TopologicalSpace X]
    {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => (!₂[a x, b x] : Rn 2)) := by
  have hp : Continuous (fun x => ![a x, b x]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact ha
    · exact hb
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hp

abbrev note_273_map (t : ℝ) : Rn 2 := !₂[Real.cos t, Real.sin t]

abbrev HalfOpenCircleParametrization := note_273_map

theorem note_273 :
    let I := Ico (0 : ℝ) (2 * π)
    ¬ IsCompact I ∧ ContinuousOn note_273_map I ∧ InjOn note_273_map I ∧
      ∀ g : Rn 2 → ℝ, LeftInvOn g note_273_map I →
        ¬ ContinuousWithinAt g (note_273_map '' I) (note_273_map 0) := by
  intro I
  have hc : Continuous note_273_map := continuousPlanePair Real.continuous_cos Real.continuous_sin
  have h₀ : (0 : ℝ) ∈ I := ⟨le_rfl, Real.two_pi_pos⟩
  refine ⟨?_, hc.continuousOn, ?_, ?_⟩
  · intro hI
    have hmem : 2 * π ∈ closure I := by
      change 2 * π ∈ closure (Ico (0 : ℝ) (2 * π))
      rw [closure_Ico Real.two_pi_pos.ne]
      exact right_mem_Icc.mpr Real.two_pi_pos.le
    rw [hI.isClosed.closure_eq] at hmem
    exact (lt_irrefl _) hmem.2
  · intro x hx y hy he
    have hcos : Real.cos x = Real.cos y := congrArg (fun v : Rn 2 => v 0) he
    have hsin : Real.sin x = Real.sin y := congrArg (fun v : Rn 2 => v 1) he
    have hlo : -(2 * π) < x - y := by linarith [hx.1, hy.2]
    have hhi : x - y < 2 * π := by linarith [hx.2, hy.1]
    apply sub_eq_zero.mp
    apply (Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).mp
    rw [Real.cos_sub, hcos, hsin]
    simpa only [sq] using Real.cos_sq_add_sin_sq y
  · intro g hg hcont
    have hend : note_273_map (2 * π) = note_273_map 0 := by
      simp only [note_273_map, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    have ht : Tendsto note_273_map (𝓝[I] (2 * π)) (𝓝[note_273_map '' I] (note_273_map 0)) := by
      rw [← hend]
      exact hc.continuousWithinAt.tendsto_nhdsWithin_image
    have hlim := hcont.tendsto.comp ht
    rw [hg.eq h₀] at hlim
    have hz : Tendsto id (𝓝[I] (2 * π)) (𝓝 (0 : ℝ)) :=
      hlim.congr' hg.eqOn.eventuallyEq_nhdsWithin
    haveI : NeBot (𝓝[I] (2 * π)) := right_nhdsWithin_Ico_neBot Real.two_pi_pos
    have hr : Tendsto id (𝓝[I] (2 * π)) (𝓝 (2 * π)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact Real.two_pi_pos.ne (tendsto_nhds_unique hz hr)

abbrev CircleInverseFailsAtTheJoinedEndpoints := note_273

/-- Transfer the scalar parameter to a one-dimensional Euclidean vector. -/
theorem exercise_11_9_4_counterexample :
    ∃ (E : Set (Rn 1)) (f : Rn 1 → Rn 2), Bornology.IsBounded E ∧ ¬ IsCompact E ∧
      ContinuousOn f E ∧ InjOn f E ∧ ¬ ContinuousOn (Function.invFunOn f E) (f '' E) := by
  let I := Ico (0 : ℝ) (2 * π)
  let e : ℝ → Rn 1 := fun t => !₂[t]
  let p : Rn 1 → ℝ := fun v => v 0
  let f := note_273_map ∘ p
  have hp : Continuous p := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have he : Continuous e := by
    have h : Continuous (fun t : ℝ => ![t]) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      exact continuous_id
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp h
  have hpe : LeftInvOn p e I := fun _ _ => rfl
  obtain ⟨hn, hc, hi, hbad⟩ := note_273
  have hi' : InjOn f (e '' I) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    exact congrArg e (hi hx hy h)
  refine ⟨e '' I, f, ?_, ?_, hc.comp hp.continuousOn (hpe.mapsTo (surjOn_image _ _)), hi', ?_⟩
  · have hK : IsCompact (Icc (0 : ℝ) (2 * π)) := isCompact_Icc
    exact (hK.image he).isBounded.subset (image_mono Ico_subset_Icc_self)
  · intro hK
    have hI := hK.image hp
    rw [hpe.image_image] at hI
    exact hn hI
  · intro hcont
    let g := Function.invFunOn f (e '' I)
    have hleft : LeftInvOn (p ∘ g) note_273_map I := by
      intro t ht
      exact congrArg p (hi'.leftInvOn_invFunOn (mem_image_of_mem e ht))
    have hsub : note_273_map '' I ⊆ f '' (e '' I) := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨e t, mem_image_of_mem e ht, rfl⟩
    exact hbad _ hleft ((hp.comp_continuousOn hcont).mono hsub _
      (mem_image_of_mem note_273_map (show (0 : ℝ) ∈ I from ⟨le_rfl, Real.two_pi_pos⟩)))

abbrev BoundedNoncompactInjectionWithDiscontinuousInverse := exercise_11_9_4_counterexample

abbrev exercise_11_9_5_square : Set (Rn 2) :=
  {v | v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 ∈ Icc (0 : ℝ) 1}

abbrev ClosedEuclideanUnitSquare := exercise_11_9_5_square

theorem exercise_11_9_5_max {f : Rn 2 → ℝ} (hf : ContinuousOn f exercise_11_9_5_square) :
    ∀ x ∈ Icc (0 : ℝ) 1, IsGreatest ((fun y => f !₂[x, y]) '' Icc (0 : ℝ) 1)
      (sSup ((fun y => f !₂[x, y]) '' Icc (0 : ℝ) 1)) := by
  intro x hx
  have hline : Continuous (fun y : ℝ => (!₂[x, y] : Rn 2)) :=
    continuousPlanePair continuous_const continuous_id
  have hslice : ContinuousOn (fun y => f !₂[x, y]) (Icc (0 : ℝ) 1) :=
    hf.comp hline.continuousOn fun _ hy => ⟨hx, hy⟩
  exact (isCompact_Icc.image_of_continuousOn hslice).isGreatest_sSup
    ((nonempty_Icc.mpr zero_le_one).image _)

abbrev EveryVerticalSliceAttainsItsSupremum := @exercise_11_9_5_max

theorem exercise_11_9_5 {f : Rn 2 → ℝ} {g : ℝ → ℝ}
    (hf : ContinuousOn f exercise_11_9_5_square)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, IsGreatest ((fun y => f !₂[x, y]) '' Icc (0 : ℝ) 1) (g x)) :
    ContinuousOn g (Icc (0 : ℝ) 1) := by
  let I := Icc (0 : ℝ) 1
  let F : I → I → ℝ := fun x y => f !₂[(x : ℝ), (y : ℝ)]
  have hP : Continuous (fun z : I × I => (!₂[(z.1 : ℝ), (z.2 : ℝ)] : Rn 2)) :=
    continuousPlanePair (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
  have hF : Continuous (Function.uncurry F) :=
    hf.comp_continuous hP fun z => ⟨z.1.property, z.2.property⟩
  have hK : IsCompact (Set.univ : Set I) := isCompact_univ
  have hG := hK.continuous_sSup (f := F) hF
  have heq : I.restrict g = fun x : I => sSup (F x '' (Set.univ : Set I)) := by
    funext x
    rw [image_univ]
    have hr : range (F x) = (fun y : ℝ => f !₂[(x : ℝ), y]) '' I :=
      range_restrict (fun y : ℝ => f !₂[(x : ℝ), y]) I
    rw [hr]
    exact (hg x x.property).csSup_eq.symm
  apply continuousOn_iff_continuous_restrict.mpr
  change Continuous (I.restrict g)
  rw [heq]
  exact hG

abbrev ContinuousMaximumOverTheVerticalUnitInterval := @exercise_11_9_5

end Bruckner.ElementaryRealAnalysis.Chapter11
