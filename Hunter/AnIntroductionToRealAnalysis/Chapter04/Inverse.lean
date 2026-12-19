import Hunter.AnIntroductionToRealAnalysis.Chapter04.Rules
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.CompleteLatticeIntervals

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter04

open Filter Set Topology

variable {A : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}

theorem p053_l03 (hinv : LeftInvOn g f A) (hc : c ∈ interior A)
    (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g (f c)) :
    deriv g (f c) * deriv f c = 1 := by
  have he : id =ᶠ[𝓝 c] g ∘ f :=
    mem_of_superset (mem_interior_iff_mem_nhds.mp hc) fun _ hx => (hinv hx).symm
  exact ((hg.hasDerivAt.comp c hf.hasDerivAt).congr_of_eventuallyEq he).unique
    (hasDerivAt_id c)

abbrev InverseSlopeProduct := @p053_l03

theorem proposition_4_22 (hinv : LeftInvOn g f A) (hc : c ∈ interior A)
    (_hy : f c ∈ interior (f '' A)) (hf : DifferentiableAt ℝ f c) (hne : deriv f c ≠ 0)
    (hg : DifferentiableAt ℝ g (f c)) : deriv g (f c) = 1 / deriv f c :=
  (eq_div_iff hne).mpr (p053_l03 hinv hc hf hg)

abbrev InverseDerivativeFormula := @proposition_4_22

theorem p053_l09 (hinv : LeftInvOn g f A) (hc : c ∈ interior A) (hf : HasDerivAt f 0 c) :
    ¬ DifferentiableAt ℝ g (f c) := by
  intro hg
  have h := p053_l03 hinv hc hf.differentiableAt hg
  simp [hf.deriv] at h

abbrev HorizontalTangentPrecludesInverseDerivative := @p053_l09

theorem p053_l12 (hinv : LeftInvOn g f A) (hc : c ∈ interior A)
    (hy : f c ∈ interior (f '' A)) (hf : DifferentiableAt ℝ f c) (hne : deriv f c ≠ 0)
    (hg : DifferentiableAt ℝ g (f c)) : deriv g (f c) = 1 / deriv f (g (f c)) := by
  rw [hinv (interior_subset hc)]
  exact proposition_4_22 hinv hc hy hf hne hg

abbrev InverseSlopeAtImagePoint := @p053_l12

theorem example_4_23 :
    StrictMono (fun x : ℝ => x ^ 3) ∧ Function.Bijective (fun x : ℝ => x ^ 3) ∧
    Function.LeftInverse cubeRoot (fun x : ℝ => x ^ 3) ∧
    Function.RightInverse cubeRoot (fun x : ℝ => x ^ 3) ∧
    HasDerivAt (fun x : ℝ => x ^ 3) 0 0 ∧ ¬ DifferentiableAt ℝ cubeRoot 0 ∧
    ∀ x : ℝ, x ≠ 0 → HasDerivAt cubeRoot (1 / (3 * x ^ 2)) (x ^ 3) := by
  refine ⟨cubeStrict, ⟨cubeStrict.injective, cubeOnto⟩, root_cube, cube_root,
    by simpa using hasDerivAt_pow 3 (0 : ℝ), example_4_7.2.1, fun x hx => ?_⟩
  simpa only [root_cube] using example_4_7.1 (x ^ 3) (pow_ne_zero 3 hx)

abbrev InvertingTheCube := example_4_23

lemma intervalDirection (ha : A.OrdConnected) (hf : ContinuousOn f A) (hi : InjOn f A) :
    StrictMonoOn f A ∨ StrictAntiOn f A := by
  rcases A.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · subst A; left; intro y hy; exact False.elim hy
  letI : Inhabited A := ⟨⟨x, hx⟩⟩
  letI : A.OrdConnected := ha
  have h := Continuous.strictMono_of_inj hf.restrict hi.injective
  exact h.imp strictMono_restrict.mp strictAntiOn_iff_strictAnti.mpr

theorem p053_l35 (ha : A.OrdConnected) (hf : ContinuousOn f A) (hi : InjOn f A)
    (hinv : LeftInvOn g f A) :
    ((StrictMonoOn f A ∧ StrictMonoOn g (f '' A)) ∨
     (StrictAntiOn f A ∧ StrictAntiOn g (f '' A))) ∧ ContinuousOn g (f '' A) := by
  letI : A.OrdConnected := ha
  letI : (f '' A).OrdConnected := (ha.isPreconnected.image f hf).ordConnected
  let e : A ≃ (f '' A) := hi.bijOn_image.equiv _
  have he (x : A) : (e x : ℝ) = f x := rfl
  have hg (y : f '' A) : g y = (e.symm y : ℝ) := by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [he, hinv x.property, e.symm_apply_apply]
  rcases intervalDirection ha hf hi with hm | hm
  · let iso : A ≃o (f '' A) :=
      { toEquiv := e, map_rel_iff' := fun {x y} => hm.le_iff_le x.property y.property }
    refine ⟨.inl ⟨hm, ?_⟩, continuousOn_iff_continuous_restrict.mpr ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      rw [hinv hx, hinv hy]
      exact (hm.lt_iff_lt hx hy).mp h
    · have h : (f '' A).restrict g = fun y => (iso.symm y : ℝ) := funext hg
      rw [h]
      exact continuous_subtype_val.comp iso.symm.continuous
  · let iso : A ≃o (f '' A)ᵒᵈ :=
      { toEquiv := e, map_rel_iff' := fun {x y} => hm.le_iff_ge y.property x.property }
    refine ⟨.inr ⟨hm, ?_⟩, continuousOn_iff_continuous_restrict.mpr ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      rw [hinv hx, hinv hy]
      exact (hm.lt_iff_gt hx hy).mp h
    · have h : (f '' A).restrict g = fun y => (iso.symm (OrderDual.toDual y) : ℝ) := funext hg
      rw [h]
      exact continuous_subtype_val.comp iso.symm.continuous

abbrev ContinuousInjectiveIntervalInverse := @p053_l35

theorem p053_l37 (ha : A.OrdConnected) (hf : ContinuousOn f A) (hi : InjOn f A)
    (hinv : LeftInvOn g f A) (hc : c ∈ interior A) (hd : DifferentiableAt ℝ f c)
    (hn : deriv f c ≠ 0) :
    f c ∈ interior (f '' A) ∧ HasDerivAt g (1 / deriv f c) (f c) := by
  obtain ⟨hm, hg⟩ := p053_l35 ha hf hi hinv
  have H : (f '' A).OrdConnected := (ha.isPreconnected.image f hf).ordConnected
  have hc' := interior_subset hc
  obtain ⟨l, u, ⟨hl, hu⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨p, hlp, hpc⟩ := exists_between hl
  obtain ⟨q, hcq, hqu⟩ := exists_between hu
  have hp : p ∈ A := hs ⟨hlp, hpc.trans hu⟩
  have hq : q ∈ A := hs ⟨hl.trans hcq, hqu⟩
  have hy : f '' A ∈ 𝓝 (f c) := by
    rcases hm with ⟨h, _⟩ | ⟨h, _⟩
    · exact mem_of_superset (Icc_mem_nhds (h hp hc' hpc) (h hc' hq hcq))
        (H.out (mem_image_of_mem _ hp) (mem_image_of_mem _ hq))
    · exact mem_of_superset (Icc_mem_nhds (h hc' hq hcq) (h hp hc' hpc))
        (H.out (mem_image_of_mem _ hq) (mem_image_of_mem _ hp))
  refine ⟨mem_interior_iff_mem_nhds.mpr hy, ?_⟩
  rw [one_div]
  refine HasDerivAt.of_local_left_inverse (hg.continuousAt hy) (f := f) ?_ hn ?_
  · rw [hinv hc']; exact hd.hasDerivAt
  · filter_upwards [hy] with y hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    rw [hinv hx]

abbrev IntervalInverseDifferentiability := @p053_l37

theorem p053_l39 (hd : ∀ᶠ x in 𝓝 c, DifferentiableAt ℝ f x)
    (hn : deriv f c ≠ 0) (hc : ContinuousAt (deriv f) c) :
    ∃ g : ℝ → ℝ, (∀ᶠ x in 𝓝 c, g (f x) = x) ∧ (∀ᶠ y in 𝓝 (f c), f (g y) = y) ∧
      HasDerivAt g (1 / deriv f c) (f c) := by
  have h := hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (hd.mono fun _ hx => hx.hasDerivAt) hc
  rw [one_div]
  exact ⟨_, h.eventually_left_inverse hn, h.eventually_right_inverse hn,
    (h.to_localInverse hn).hasDerivAt⟩

abbrev LocalInverseAtContinuousDerivative := @p053_l39

end Hunter.AnIntroductionToRealAnalysis.Chapter04
