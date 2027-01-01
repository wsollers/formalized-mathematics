import Wilansky.TopologyForAnalysis.Chapter04.Retractions
import Mathlib.Topology.DenseEmbedding

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology Chapter03
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {D : Set X} {f : X → Y}

theorem lemma_4_3_1 [T2Space X] (dense : Dense D) (continuous : Continuous f)
    (embedding : HomeomorphismInto (D.restrict f)) : Disjoint (f '' Dᶜ) (f '' D) := by
  apply disjoint_left.2
  rintro _ ⟨x,outside,rfl⟩ ⟨y,inside,equal⟩
  obtain ⟨I,order,directed,inhabited,net,belongs,limit⟩ := (theorem_3_4_2 D x).1 (dense x)
  let lift : I → D := fun i => ⟨net i,belongs i⟩
  have second : Tendsto lift atTop (𝓝 (⟨y,inside⟩ : D)) := by
    apply embedding.tendsto_nhds_iff.2
    change Tendsto (f ∘ net) atTop (𝓝 (f y))
    rw [equal]
    exact (continuous.tendsto x).comp limit
  have other : Tendsto net atTop (𝓝 y) := (continuous_subtype_val.tendsto _).comp second
  exact outside ((tendsto_nhds_unique limit other).symm ▸ inside)
abbrev EmbeddedDenseRestrictionSeparatesImages := @lemma_4_3_1

theorem problem_4_3_104 : ∃ (D : Set ℝ) (f : ℝ → ℝ), Dense D ∧ Continuous[inferInstance,⊤] f ∧
    InjOn f D ∧ ¬ Disjoint (f '' Dᶜ) (f '' D) := by
  classical
  let f := fun x : ℝ => if x = 0 then (1 : ℝ) else x
  refine ⟨{0}ᶜ,f,dense_compl_singleton _,problem_4_2_2_b _,?_,?_⟩
  · intro x first y second equal
    simpa [f,show x ≠ 0 from first,show y ≠ 0 from second] using equal
  · exact not_disjoint_iff.2 ⟨1,⟨0,by simp,by simp [f]⟩,⟨1,by simp,by simp [f]⟩⟩
abbrev InjectiveDenseRestrictionInsufficient := problem_4_3_104
theorem problem_4_3_105 : ∃ (t : TopologicalSpace ℕ), @T1Space ℕ t ∧
    letI := t
    ∃ D : Set ℕ, ∃ f : ℕ → D, Dense D ∧ Continuous f ∧ IsEmbedding (D.restrict f) ∧
      ¬ Disjoint (f '' Dᶜ) (f '' D) := by
  letI : TopologicalSpace ℕ := .cofinite
  let D : Set ℕ := {0}ᶜ
  obtain ⟨r,continuous,fixes⟩ := problem_4_2_28_b.2.1
  have dense : Dense D := by
    have infinite : D.Infinite := fun finite =>
      problem_4_2_28_b.2.2 ((Chapter02.example_2_1_9 _).2 (.inr finite))
    rcases (Chapter02.example_2_1_9 _).1 (isClosed_closure (s := D)) with full | small
    · exact dense_iff_closure_eq.2 full
    · exact (infinite (small.subset subset_closure)).elim
  refine ⟨.cofinite,p067_l08 _,D,r,dense,continuous,?_,?_⟩
  · rw [show D.restrict r = id from funext fixes]
    exact IsEmbedding.id
  · exact not_disjoint_iff.2 ⟨r 0,⟨0,by simp [D],rfl⟩,⟨_,(r 0).property,fixes (r 0)⟩⟩
abbrev ClosedPointsDoNotSufficeForDenseEmbedding := problem_4_3_105

theorem problem_4_2_203_counterexample : Dense (univ : Set ℝ) ∧
    ¬ Continuous (RealIndicator rationals) ∧
    ¬ ∃ x ∉ (univ : Set ℝ), ¬ Continuous ((insert x univ).restrict (RealIndicator rationals)) :=
  ⟨dense_univ,fun continuous => problem_4_2_16.2 0 zeroRational continuous.continuousAt,by simp⟩
abbrev DenseWholeDomainHasNoExtraPoint := problem_4_2_203_counterexample
-- `D ≠ univ` added because of Errata Wilansky-018.
theorem problem_4_2_203_corrected [RegularSpace Y] (failure : ¬ Continuous f)
    (dense : Dense D) (proper : D ≠ univ) : ∃ x ∉ D, ¬ Continuous ((insert x D).restrict f) := by
  by_contra! allContinuous
  have within (x : X) : ContinuousWithinAt f D x := by
    by_cases inside : x ∈ D
    · obtain ⟨y,outside⟩ := (ne_univ_iff_exists_notMem _).1 proper
      exact (continuousOn_iff_continuous_restrict.2 (allContinuous y outside) x
        (subset_insert y D inside)).mono (subset_insert y D)
    · exact (continuousOn_iff_continuous_restrict.2 (allContinuous x inside) x
        (mem_insert _ _)).mono (subset_insert x D)
  apply failure
  rw [continuous_iff_continuousAt]
  intro x V around
  obtain ⟨C,near,closed,smaller⟩ := exists_mem_nhds_isClosed_subset around
  obtain ⟨U,opened,member,inside⟩ := mem_nhdsWithin.1 ((within x) near)
  apply mem_of_superset (opened.mem_nhds member)
  intro y belongs
  haveI : NeBot (𝓝[D] y) := mem_closure_iff_nhdsWithin_neBot.1 (dense y)
  apply smaller
  apply closed.mem_of_tendsto (within y)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (opened.mem_nhds belongs),self_mem_nhdsWithin]
    with z inU inD
  exact inside ⟨inU,inD⟩
abbrev ProperDenseOnePointTest := @problem_4_2_203_corrected

-- Adding D to one point cannot reveal the failure at zero, because D
-- already lies in the distinguished open set of the target.
theorem problem_4_2_203_b :
    let usual : TopologicalSpace ℝ := inferInstance
    ∃ t : TopologicalSpace ℝ,
      letI := usual
      ∃ D : Set ℝ, Dense D ∧ D ≠ univ ∧ ¬ Continuous[usual,t] (@id ℝ) ∧
        ∀ x ∉ D, Continuous[inferInstance,t] ((insert x D).restrict (@id ℝ)) := by
  intro usual
  let D := rationalsᶜ
  let U := insert (0 : ℝ) D
  obtain ⟨t,opens⟩ := (Chapter02.p029_l20 _).1 (Chapter02.problem_2_1_2 U)
  letI : TopologicalSpace ℝ := usual
  have dense : Dense D := dense_irrational
  have proper : D ≠ univ := fun full => (show 0 ∈ D by rw [full]; trivial) zeroRational
  refine ⟨t,D,dense,proper,fun continuous => ?_,fun x outside => ?_⟩
  · have opened : IsOpen[usual] U :=
      (@continuous_def ℝ ℝ usual t id).mp continuous U ((opens U).1 (.inr (.inl rfl)))
    obtain ⟨r,positive,inside⟩ := Metric.isOpen_iff.1 opened 0 (mem_insert _ _)
    obtain ⟨q,above,below⟩ := exists_rat_btwn positive
    have belongs := inside (show (q : ℝ) ∈ Metric.ball (0 : ℝ) r by
      rw [Real.ball_eq_Ioo]; constructor <;> linarith)
    exact (belongs.resolve_left above.ne') ⟨q,rfl⟩
  · apply (@continuous_def ↥(insert x D) ℝ inferInstance t ((insert x D).restrict id)).mpr
    intro V opened
    rcases (opens V).2 opened with rfl | rfl | rfl
    · simp
    · by_cases zero : x = 0
      · subst x
        have full : (insert (0 : ℝ) D).restrict (@id ℝ) ⁻¹' U = univ :=
          eq_univ_of_forall fun y => y.property
        rw [full]; exact isOpen_univ
      · have equal : (insert x D).restrict (@id ℝ) ⁻¹' U =
            Subtype.val ⁻¹' ({x}ᶜ : Set ℝ) := by
          ext y
          change y.val ∈ U ↔ y.val ≠ x
          rcases y.property with same | irr
          · rw [same]; simp [U,zero,outside]
          · exact ⟨fun _ same => outside (same ▸ irr),fun _ => .inr irr⟩
        rw [equal]; exact isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
    · simp
abbrev IrregularTargetDefeatsOnePointTest := problem_4_2_203_b

end Wilansky.TopologyForAnalysis.Chapter04
