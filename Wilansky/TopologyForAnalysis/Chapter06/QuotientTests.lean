import Wilansky.TopologyForAnalysis.Chapter06.Quotients
import Wilansky.TopologyForAnalysis.Chapter06.SimpleExtensions
import Wilansky.TopologyForAnalysis.Chapter04.Maps
import Mathlib.Topology.MetricSpace.Isometry

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Function Set Metric Topology Filter TopologicalSpace

section Distances
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
theorem problem_6_5_1 (preserves : Isometry f) (onto : Surjective f) : IsOpenMap f :=
  preserves.isUniformInducing.isInducing.isOpenMap (by rw [onto.range_eq]; exact isOpen_univ)
abbrev SurjectiveIsometryOpen := @problem_6_5_1
theorem example_6_5_2 (preserves : Isometry f) (onto : Surjective f) :
    IsQuotientMap f ∧ IsClosedMap f :=
  ⟨theorem_6_5_1 preserves.continuous (problem_6_5_1 preserves onto) onto,
   preserves.isUniformInducing.isInducing.isClosedMap (by rw [onto.range_eq]; exact isClosed_univ)⟩
abbrev SurjectiveIsometryClosedQuotient := @example_6_5_2
theorem problem_6_5_2 : Isometry (Subtype.val : Ico (0:ℝ) 1 → ℝ) ∧
    ¬ IsOpenMap (Subtype.val : Ico (0:ℝ) 1 → ℝ) ∧
    ¬ IsClosedMap (Subtype.val : Ico (0:ℝ) 1 → ℝ) := by
  refine ⟨fun _ _ => rfl,fun opened => ?_,fun closed => ?_⟩
  · have image := opened.isOpen_range
    rw [Subtype.range_coe,← interior_eq_iff_isOpen,interior_Ico] at image
    exact lt_irrefl (0:ℝ) (show (0:ℝ) ∈ Ioo 0 1 by rw [image]; exact ⟨le_rfl,zero_lt_one⟩).1
  have image := closed.isClosed_range
  rw [Subtype.range_coe,← closure_eq_iff_isClosed,closure_Ico zero_ne_one] at image
  exact lt_irrefl (1:ℝ) (show (1:ℝ) ∈ Ico 0 1 by rw [← image]; exact ⟨zero_le_one,le_rfl⟩).2
abbrev IsometricInclusionNeitherOpenNorClosed := problem_6_5_2
end Distances

private theorem identityNotQuotient (source : TopologicalSpace Bool)
    (opened : IsOpen[source] ({true} : Set Bool)) :
    ¬ @IsQuotientMap Bool Bool source ⊤ id := by
  rintro ⟨⟨same⟩,_⟩
  rw [@coinduced_id Bool source] at same
  rw [← same] at opened
  rcases (isOpen_top_iff _).mp opened with empty | full
  · exact (singleton_nonempty _).ne_empty empty
  exact Bool.false_ne_true (show false ∈ ({true} : Set Bool) by rw [full]; trivial)

theorem problem_6_5_3 : @CompactSpace Bool ⊥ ∧ Continuous[⊥,⊤] (@id Bool) ∧
    Surjective (@id Bool) ∧ ¬ @IsQuotientMap Bool Bool ⊥ ⊤ id := by
  exact ⟨by letI : TopologicalSpace Bool := ⊥; infer_instance,continuous_bot,surjective_id,
    identityNotQuotient ⊥ (by trivial)⟩
abbrev CompactSurjectionWithoutHausdorffTarget := problem_6_5_3

abbrev isolatedOrigin := SimpleExtension (inferInstance : TopologicalSpace (ℝ × ℝ)) {(0,0)}
theorem problem_6_5_8 : @IsQuotientMap _ _ isolatedOrigin inferInstance
    (Prod.fst : ℝ × ℝ → ℝ) ∧ ¬ @IsOpenMap _ _ isolatedOrigin inferInstance
    (Prod.fst : ℝ × ℝ → ℝ) ∧ ¬ @IsClosedMap _ _ isolatedOrigin inferInstance
    (Prod.fst : ℝ × ℝ → ℝ) := by
  have refines : isolatedOrigin ≤ (inferInstance : TopologicalSpace (ℝ × ℝ)) := inf_le_left
  have sectionMap : Continuous[inferInstance,isolatedOrigin] (fun x : ℝ => (x,(1:ℝ))) := by
    apply (@continuous_iff_continuousAt ℝ (ℝ × ℝ) inferInstance isolatedOrigin
      (fun x => (x,(1:ℝ)))).mpr
    intro x
    unfold ContinuousAt
    rw [p111_l37 (show (x,(1:ℝ)) ∉ ({(0,0)} : Set (ℝ × ℝ)) by simp)]
    exact (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨problem_6_5_10 (source := isolatedOrigin) (f := Prod.fst)
    (continuous_le_dom refines continuous_fst) sectionMap (fun _ => rfl),
    fun opened => ?_,fun closed => ?_⟩
  · have image := opened _ (extraOpen inferInstance ({(0,0)} : Set (ℝ × ℝ)))
    rw [image_singleton] at image
    exact not_isOpen_singleton (0:ℝ) image
  have image := closed hyperbola (p121_l13.1.mono refines)
  rw [p121_l13.2] at image
  exact not_isOpen_singleton (0:ℝ) (isClosed_compl_iff.mp image)
abbrev IsolatedOriginProjectionQuotientOnly := problem_6_5_8

theorem problem_6_5_206 : ∃ t u : TopologicalSpace (ℝ × ℝ), t ≠ u ∧
    @T2Space _ t ∧ @T2Space _ u ∧
    @IsQuotientMap _ _ t inferInstance (Prod.fst : ℝ × ℝ → ℝ) ∧
    @IsQuotientMap _ _ u inferInstance (Prod.fst : ℝ × ℝ → ℝ) := by
  exact ⟨inferInstance,isolatedOrigin,fun same => problem_6_5_8.2.1 (same ▸ isOpenMap_fst),
    inferInstance,t2Space_antitone inf_le_left (inferInstance : T2Space (ℝ × ℝ)),
    problem_6_5_7_a.1,problem_6_5_8.1⟩
abbrev HausdorffSourcesForOneInfiniteQuotient := problem_6_5_206

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
def collapse (S : Set X) : Setoid X where
  r x y := x = y ∨ x ∈ S ∧ y ∈ S
  iseqv := ⟨fun _ => .inl rfl,fun {_ _} h => h.imp Eq.symm And.symm,by
    rintro x y z (rfl|⟨first,_⟩) h
    · exact h
    rcases h with rfl | ⟨_,last⟩
    · exact .inr ⟨first,by assumption⟩
    exact .inr ⟨first,last⟩⟩
theorem problem_6_5_107_a {S : Set X} {a b : X} (limit : a ∈ closure S) (inside : b ∈ S) :
    Tendsto (fun _ : ℕ => ClassProjection (collapse S) b) atTop
      (𝓝 (ClassProjection (collapse S) a)) := by
  apply tendsto_def.mpr
  intro V near
  obtain ⟨x,member,hx⟩ := mem_closure_iff_nhds.mp limit _
    (((p125_l13 (collapse S)).continuous.tendsto a) near)
  have same : ClassProjection (collapse S) x = ClassProjection (collapse S) b :=
    Quotient.sound (.inr ⟨hx,inside⟩)
  change ClassProjection (collapse S) x ∈ V at member
  rw [same] at member
  exact mem_of_superset univ_mem (fun _ _ => member)
abbrev CollapsedClassConstantSequenceConverges := @problem_6_5_107_a
theorem problem_6_5_107_b {S : Set X} {a b : X} (inside : b ∈ S)
    (noLimit : ¬ ∃ u : ℕ → X, (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 a)) :
    ¬ ∃ u : ℕ → X, (∀ n, ClassProjection (collapse S) (u n) =
      ClassProjection (collapse S) b) ∧ Tendsto u atTop (𝓝 a) := by
  rintro ⟨u,same,limit⟩
  refine noLimit ⟨u,fun n => ?_,limit⟩
  rcases Quotient.exact (same n) with equal | both
  · rwa [equal]
  exact both.1
abbrev NoSequenceOfRepresentatives := @problem_6_5_107_b

theorem problem_6_5_205 : Continuous[inferInstance,⊤] (@id Bool) ∧ Surjective (@id Bool) ∧
    @Chapter04.AlmostOpen Bool Bool inferInstance ⊤ id ∧
    ¬ @IsQuotientMap Bool Bool inferInstance ⊤ id := by
  refine ⟨continuous_top,surjective_id,fun x U near => ?_,
    identityNotQuotient inferInstance (isOpen_discrete _)⟩
  suffices full : @closure Bool ⊤ (id '' U) = univ by rw [full]; exact univ_mem
  apply eq_univ_of_forall
  intro y
  apply (@_root_.mem_closure_iff Bool ⊤ _ _).mpr
  intro V opened member
  rcases (isOpen_top_iff _).mp opened with empty | full
  · simp [empty] at member
  exact ⟨x,by rw [full]; trivial,mem_image_of_mem id (mem_of_mem_nhds near)⟩
abbrev AlmostOpenSurjectionNotQuotient := problem_6_5_205

def problem_6_5_212_def (f : X → Y) := ∀ y ∈ range f, ∀ U ∈ 𝓝ˢ (f ⁻¹' {y}), f '' U ∈ 𝓝 y
abbrev PseudoOpen := @problem_6_5_212_def
theorem problem_6_5_212_a (opened : IsOpenMap f) : PseudoOpen f := by
  rintro _ ⟨x,rfl⟩ U near
  exact opened.image_mem_nhds (mem_nhdsSet_iff_forall.mp near x rfl)
abbrev OpenImpliesPseudoOpen := @problem_6_5_212_a
-- `Surjective f` added because of Errata Wilansky-030.
theorem problem_6_5_212_b_corrected (onto : Surjective f) (closed : IsClosedMap f) :
    PseudoOpen f := by
  intro y _ U near
  have notMember : y ∉ f '' (interior U)ᶜ := by
    rintro ⟨x,outside,rfl⟩
    exact outside (mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp near x rfl))
  apply mem_of_superset ((closed _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds notMember)
  intro z outside
  obtain ⟨x,rfl⟩ := onto z
  exact ⟨x,interior_subset (Classical.byContradiction fun no => outside ⟨x,no,rfl⟩),rfl⟩
abbrev ClosedSurjectionPseudoOpen := @problem_6_5_212_b_corrected
theorem problem_6_5_212_b_counterexample : IsClosedMap (fun _ : Unit => (0:ℝ)) ∧
    ¬ PseudoOpen (fun _ : Unit => (0:ℝ)) := by
  refine ⟨fun S closed => (closed.isCompact.image continuous_const).isClosed,fun pseudo => ?_⟩
  have near := pseudo 0 ⟨(),rfl⟩ univ univ_mem
  have singleton : ({0} : Set ℝ) ∈ 𝓝 0 := mem_of_superset near (by simp)
  exact not_isOpen_singleton (0:ℝ) (isOpen_iff_mem_nhds.mpr (by rintro _ rfl; exact singleton))
abbrev ClosedConstantMapNotPseudoOpen := problem_6_5_212_b_counterexample
theorem problem_6_5_213 (continuous : Continuous f) (onto : Surjective f) (pseudo : PseudoOpen f) :
    IsQuotientMap f := by
  refine ⟨isCoinducing_iff.mpr fun S => ⟨fun opened => ?_,fun opened => opened.preimage continuous⟩,
    onto⟩
  apply isOpen_iff_mem_nhds.mpr
  intro y member
  have near := pseudo y (onto y) (f ⁻¹' S)
    (mem_nhdsSet_iff_forall.mpr fun x hx => opened.mem_nhds
      (show f x ∈ S by rw [show f x = y from hx]; exact member))
  rwa [image_preimage_eq _ onto] at near
abbrev PseudoOpenSurjectionQuotient := @problem_6_5_213

end Wilansky.TopologyForAnalysis.Chapter06
