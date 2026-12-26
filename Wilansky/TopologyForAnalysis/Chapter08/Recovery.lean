import Wilansky.TopologyForAnalysis.Chapter08.RealTargets

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter Chapter03 Chapter04 Chapter05
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem deltaOfCountable [T1Space X] {x : X} (small : FirstCountableAt x) :
    IsGδ ({x} : Set X) := by
  obtain ⟨V,_,near,refines⟩ := problem_3_1_7 small
  have equal : ({x} : Set X) = ⋂ n, interior (V n) := by
    ext y
    constructor
    · rintro rfl
      exact mem_iInter.mpr fun n => mem_interior_iff_mem_nhds.mpr (near _ ⟨n,rfl⟩)
    · intro member
      by_contra different
      obtain ⟨_,⟨n,rfl⟩,smallSet⟩ := refines _ (isOpen_compl_singleton.mem_nhds
        (show x ∉ ({y} : Set X) from Ne.symm different))
      exact smallSet (interior_subset (mem_iInter.mp member n)) rfl
  rw [equal]; exact IsGδ.iInter_of_isOpen fun _ => isOpen_interior

theorem p168_l28 [T35Space X] {z : Beta X} (outside : z ∉ range eta) :
    ¬ FirstCountableAt z := by
  intro countable
  obtain ⟨F,zeros⟩ := (problem_4_3_5 z).mpr (deltaOfCountable countable)
  let D : Set ℝ := {0}ᶜ
  have inside (x : X) : F (eta x) ∈ D := by
    intro zero
    exact outside ⟨x,show eta x ∈ ({z} : Set (Beta X)) by rw [zeros]; exact zero⟩
  let test : C(X,D) := ⟨fun x => ⟨_,inside x⟩,(F.continuous.comp etaContinuous).subtype_mk _⟩
  let G := extendCompact (⟨eta ∘ test,etaContinuous.comp test.continuous⟩ : C(X,Beta D))
  have agrees (x : X) : G (eta x) = eta (test x) := extendCompact_eta _ _
  obtain ⟨u,original,limit⟩ := (theorem_3_1_1 countable).mp (etaDense z)
  choose a values using original
  have projected : Tendsto (eta ∘ (test ∘ a)) atTop (𝓝 (G z)) :=
    ((G.continuous.tendsto z).comp limit).congr' (.of_forall fun n =>
      (congrArg G (values n).symm).trans (agrees _))
  have old : G z ∈ range eta := by
    by_contra missing
    exact theorem_8_3_2_b missing (test ∘ a) projected
  obtain ⟨y,equal⟩ := old
  rw [← equal] at projected
  have realLimit : Tendsto (F ∘ u) atTop (𝓝 y.val) :=
    ((continuous_subtype_val.tendsto y).comp (etaEmbedding.tendsto_nhds_iff.mpr projected)).congr'
      (.of_forall fun n => congrArg F (values n))
  have root : F z = 0 := show z ∈ {y | F y = 0} by rw [← zeros]; exact mem_singleton _
  exact y.property ((tendsto_nhds_unique realLimit ((F.continuous.tendsto z).comp limit)).trans root)
abbrev TychonoffBetaRemainderNoCountableCharacter := @p168_l28

theorem problem_8_3_112_general [T35Space X] {z : Beta X} (outside : z ∉ range eta) :
    ¬ IsGδ ({z} : Set (Beta X)) :=
  fun delta => p168_l28 outside (problem_5_4_201 delta univ_mem isCompact_univ)
abbrev TychonoffBetaRemainderNotGDelta := @problem_8_3_112_general

theorem problem_8_3_112_zero [T35Space X] {z : Beta X} (outside : z ∉ range eta) :
    ¬ IsContinuousZeroSet {z} := fun zero => problem_8_3_112_general outside (problem_4_3_4 zero)
abbrev TychonoffBetaRemainderNotZeroSingleton := @problem_8_3_112_zero

theorem problem_8_6_5 [T35Space X] {z : Upsilon X} (outside : z ∉ range upsilonMap) :
    ¬ FirstCountableAt z := fun small => corollary_8_6_1 outside (deltaOfCountable small)
abbrev NoCountableCharacterAtNewRealPoints := @problem_8_6_5

theorem problem_8_6_105 [T35Space X] (x : X) (zero : IsContinuousZeroSet {x}) :
    IsContinuousZeroSet {upsilonMap x} := by
  obtain ⟨f,zeros⟩ := zero
  obtain ⟨F,agrees⟩ := upsilonExtends f
  have original (y : X) : F (upsilonMap y) = 0 ↔ y = x := by
    rw [show F (upsilonMap y) = f y from congrFun agrees y]
    exact (Set.ext_iff.mp zeros y).symm
  refine ⟨F,?_⟩
  ext z
  constructor
  · rintro rfl; exact (original x).mpr rfl
  · intro vanishes
    by_cases old : z ∈ range upsilonMap
    · obtain ⟨y,rfl⟩ := old
      exact congrArg upsilonMap ((original y).mp vanishes)
    · have infinite := problem_8_5_11 upsilonEmbedding upsilonDense upsilonExtends old
        (F := F) vanishes
      exact (infinite ((finite_singleton x).subset (fun y hit => (original y).mp hit))).elim
abbrev SingletonZerosPersistInRealcompactification := @problem_8_6_105

theorem problem_8_6_106 [T35Space X] (x : X) (delta : IsGδ ({x} : Set X)) :
    IsGδ ({upsilonMap x} : Set (Upsilon X)) :=
  problem_4_3_4 (problem_8_6_105 x ((problem_4_3_5 x).mpr delta))
abbrev SingletonGDeltaPersistsInRealcompactification := @problem_8_6_106

private theorem mapSingletonDelta {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (g : M ≃ₜ N) (a : M) (delta : IsGδ ({a} : Set M)) : IsGδ ({g a} : Set N) := by
  have equality : g.symm ⁻¹' {a} = {g a} := by ext y; simp [g.symm_apply_eq]
  rw [← equality]
  exact delta.preimage g.symm.continuous

theorem recoverByDelta {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {i : X → A} {j : Y → B} (source : IsEmbedding i) (target : IsEmbedding j)
    (left : ∀ z, z ∈ range i ↔ IsGδ ({z} : Set A))
    (right : ∀ z, z ∈ range j ↔ IsGδ ({z} : Set B)) (h : A ≃ₜ B) :
    Nonempty (X ≃ₜ Y) := by
  obtain ⟨forward,valid⟩ := liftThrough target (⟨h ∘ i,h.continuous.comp source.continuous⟩ : C(X,B))
    (fun x => (right _).mpr (mapSingletonDelta h (i x) ((left _).mp (mem_range_self x))))
  obtain ⟨back,returns⟩ := liftThrough source (⟨h.symm ∘ j,h.symm.continuous.comp target.continuous⟩ : C(Y,A))
    (fun y => (left _).mpr (mapSingletonDelta h.symm (j y) ((right _).mp (mem_range_self y))))
  exact ⟨⟨⟨forward,back,
    fun x => source.injective ((returns _).trans ((congrArg h.symm (valid x)).trans (h.symm_apply_apply _))),
    fun y => target.injective ((valid _).trans ((congrArg h (returns y)).trans (h.apply_symm_apply _)))⟩,
    forward.continuous,back.continuous⟩⟩

variable [T35Space X] [T35Space Y]

theorem betaPoints [FirstCountableTopology X] (z : Beta X) :
    z ∈ range eta ↔ IsGδ ({z} : Set (Beta X)) := by
  constructor
  · rintro ⟨x,rfl⟩; exact deltaOfCountable (problem_8_3_117 (x := x) inferInstance)
  · exact fun delta => Classical.byContradiction fun missing => problem_8_3_112_general missing delta

theorem problem_8_3_119 [FirstCountableTopology X] [FirstCountableTopology Y]
    (h : Beta X ≃ₜ Beta Y) : Nonempty (X ≃ₜ Y) :=
  recoverByDelta etaEmbedding etaEmbedding betaPoints betaPoints h
abbrev FirstCountableSpacesRecoveredFromBeta := @problem_8_3_119

theorem realPoints (points : ∀ x : X, IsGδ ({x} : Set X)) (z : Upsilon X) :
    z ∈ range upsilonMap ↔ IsGδ ({z} : Set (Upsilon X)) := by
  constructor
  · rintro ⟨x,rfl⟩; exact problem_8_6_106 x (points x)
  · exact fun delta => Classical.byContradiction fun missing => corollary_8_6_1 missing delta

theorem problem_8_6_107 (left : ∀ x : X, IsGδ ({x} : Set X))
    (right : ∀ y : Y, IsGδ ({y} : Set Y)) (h : ↥(Upsilon X) ≃ₜ ↥(Upsilon Y)) :
    Nonempty (X ≃ₜ Y) :=
  recoverByDelta upsilonEmbedding upsilonEmbedding (realPoints left) (realPoints right) h
abbrev SingletonGDeltaSpacesRecoveredFromUpsilon := @problem_8_6_107

theorem problem_8_6_104 [FirstCountableTopology X] [FirstCountableTopology Y]
    (h : ↥(Upsilon X) ≃ₜ ↥(Upsilon Y)) : Nonempty (X ≃ₜ Y) :=
  problem_8_6_107 IsGδ.singleton IsGδ.singleton h
abbrev FirstCountableSpacesRecoveredFromUpsilon := @problem_8_6_104

theorem problem_8_6_4 (real : Realcompact X) (points : ∀ x : X, IsGδ ({x} : Set X))
    (D : Set X) : Realcompact D := by
  obtain ⟨F,agrees⟩ := extendFromUpsilon real (⟨Subtype.val,continuous_subtype_val⟩ : C(D,X))
  have inside (z : Upsilon D) : F z ∈ D := by
    obtain ⟨g,zeros⟩ := (problem_4_3_5 (F z)).mpr (points _)
    have zero : g (F z) = 0 := show F z ∈ {x | g x = 0} by rw [← zeros]; exact mem_singleton _
    obtain ⟨x,hit⟩ := problem_8_5_9 upsilonEmbedding upsilonDense upsilonExtends
      (F := g.comp F) (y := z) zero
    have equality : x.val = F z := by
      rw [← show F (upsilonMap x) = x.val from congrFun agrees x]
      exact (Set.ext_iff.mp zeros _).mpr hit
    rw [← equality]; exact x.property
  exact realcompactFromInverse ⟨fun z => ⟨_,inside z⟩,F.continuous.subtype_mk _⟩
    (fun x => Subtype.ext (congrFun agrees x))
abbrev GDeltaRealcompactHeredity := @problem_8_6_4

end Wilansky.TopologyForAnalysis.Chapter08
