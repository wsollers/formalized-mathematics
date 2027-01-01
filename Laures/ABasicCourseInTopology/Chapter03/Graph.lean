import Laures.ABasicCourseInTopology.Chapter03.Components

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter03
open Set Filter Topology

private theorem intervalLocal {I : Set ℝ} (h : I.OrdConnected) : LocallyConnectedSpace I := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hx
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hx
  refine ⟨_,Metric.ball_mem_nhds x hε,?_,hb⟩
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  change IsPreconnected (Subtype.val '' ((Subtype.val : I → ℝ) ⁻¹' Metric.ball x.val ε))
  rw [image_preimage_eq_inter_range,Subtype.range_val,Real.ball_eq_Ioo]
  exact (ordConnected_Ioo.inter h).isPreconnected

-- A connected graph cannot have a one-sided open patch at an interior abscissa.
private theorem lowerSide {G D : Type*} [TopologicalSpace G] [PreconnectedSpace G]
    [TopologicalSpace D] (g : G → ℝ) (hg : Continuous g) (hi : Function.Injective g)
    (j : D → G) (hj : Continuous (g ∘ j)) (x : D) {U : Set G} (ho : IsOpen U)
    (hx : j x ∈ U) (hc : IsConnected U) :
    ∀ᶠ y in 𝓝 x, g (j y) ≤ g (j x) → j y ∈ U := by
  by_cases h : ∃ z ∈ U, g z < g (j x)
  · obtain ⟨z,hz,hlt⟩ := h
    filter_upwards [hj.continuousAt (Ioi_mem_nhds hlt)] with y hy hle
    obtain ⟨w,hw,he⟩ := (hc.2.image g hg.continuousOn).Icc_subset
      (mem_image_of_mem g hz) (mem_image_of_mem g hx) (show g (j y) ∈ Icc (g z) (g (j x))
        from ⟨le_of_lt hy,hle⟩)
    exact hi he ▸ hw
  · filter_upwards with y hy
    rcases hy.eq_or_lt with e|lt
    · rwa [hi e]
    have cover : (univ : Set G) ⊆ (U ∪ g ⁻¹' Ioi (g (j x))) ∪ g ⁻¹' Iio (g (j x)) := by
      intro z _
      rcases lt_trichotomy (g z) (g (j x)) with l|e|r
      · exact Or.inr l
      · exact Or.inl (Or.inl (hi e ▸ hx))
      · exact Or.inl (Or.inr r)
    obtain ⟨z,_,hz,hz'⟩ := isPreconnected_univ _ _ (ho.union (isOpen_Ioi.preimage hg))
      (isOpen_Iio.preimage hg) cover ⟨j x,trivial,Or.inl hx⟩ ⟨j y,trivial,lt⟩
    rcases hz with hu|hu
    · exact (h ⟨z,hu,hz'⟩).elim
    · exact (lt_asymm (show g (j x) < g z from hu) hz').elim

def RealGraph {I : Set ℝ} (f : I → ℝ) : Set (ℝ × ℝ) := range fun x => (x.val,f x)

theorem exercise_3_1_53_counterexample :
    ∃ f : (∅ : Set ℝ) → ℝ, RealInterval ∅ ∧ Continuous f ∧ ¬ IsConnected (RealGraph f) := by
  refine ⟨fun _ => 0,example_3_1_3_counterexample.1,continuous_const,?_⟩
  rintro ⟨⟨_,x,_⟩,_⟩
  exact x.property
abbrev EmptyGraph := exercise_3_1_53_counterexample

-- `I.Nonempty` added because of Errata Laures-003.
theorem exercise_3_1_53_corrected {I : Set ℝ} (f : I → ℝ) :
    (I.Nonempty ∧ RealInterval I ∧ Continuous f) ↔
      (IsConnected (RealGraph f) ∧ LocallyConnectedSpace (RealGraph f)) := by
  let j : I → RealGraph f := fun x => ⟨(x.val,f x),x,rfl⟩
  let g : RealGraph f → ℝ := fun z => z.val.1
  have hg : Continuous g := continuous_subtype_val.fst
  have hs : Function.Surjective j := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have hi : Function.Injective g := by
    intro p q
    obtain ⟨x,rfl⟩ := hs p
    obtain ⟨y,rfl⟩ := hs q
    exact fun h => congrArg j (Subtype.ext h)
  constructor
  · rintro ⟨hne,hI,hf⟩
    haveI := intervalLocal hI
    have h : Continuous j := (continuous_subtype_val.prodMk hf).rangeFactorization
    let e : I ≃ₜ RealGraph f :=
      { toFun := j
        invFun := fun z => ⟨g z,by obtain ⟨x,rfl⟩ := hs z; exact x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => hi rfl
        continuous_toFun := h
        continuous_invFun := by apply Continuous.subtype_mk; exact hg }
    exact ⟨isConnected_iff_connectedSpace.mpr
      (e.connectedSpace_iff.mp (Subtype.connectedSpace ⟨hne,hI.isPreconnected⟩)),
      e.symm.isOpenEmbedding.locallyConnectedSpace⟩
  · rintro ⟨hc,hl⟩
    haveI := Subtype.connectedSpace hc
    have hr : range g = I := by
      ext a
      constructor
      · rintro ⟨p,rfl⟩
        obtain ⟨x,rfl⟩ := hs p
        exact x.property
      · exact fun ha => ⟨j ⟨a,ha⟩,rfl⟩
    have hI := isConnected_range hg
    rw [hr] at hI
    have hj : Continuous j := by
      apply continuous_iff_continuousAt.mpr
      intro x V hV
      obtain ⟨U,hsub,ho,hx,hu⟩ :=
        locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp hl (j x) V hV
      have l := lowerSide g hg hi j continuous_subtype_val x ho hx hu
      have r := lowerSide (fun z => -g z) hg.neg (fun _ _ he => hi (neg_injective he))
        j continuous_subtype_val.neg x ho hx hu
      change ∀ᶠ y in 𝓝 x, j y ∈ V
      filter_upwards [l,r] with y hy hy'
      exact hsub ((le_total (g (j y)) (g (j x))).elim hy (fun h => hy' (neg_le_neg h)))
    exact ⟨hI.1,hI.2.ordConnected,hj.subtype_val.snd⟩
abbrev LocallyConnectedGraphCriterion := @exercise_3_1_53_corrected

end Laures.ABasicCourseInTopology.Chapter03
