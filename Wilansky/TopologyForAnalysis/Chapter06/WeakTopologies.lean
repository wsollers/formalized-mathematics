import Wilansky.TopologyForAnalysis.Chapter06.Suprema
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Analysis.Real.Cardinality

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Function Filter Topology TopologicalSpace
variable {X Y I D : Type*} {Z : I → Type*}

section Single
variable [target : TopologicalSpace Y] (f : X → Y)
abbrev definition_6_3_1 := induced f target
abbrev WeakBy := @definition_6_3_1

theorem p114_l12 (t : TopologicalSpace X) : Continuous[t,target] f ↔ t ≤ WeakBy f :=
  continuous_iff_le_induced
abbrev WeakBySingleUniversalProperty := @p114_l12

theorem lemma_6_3_1_filter (F : Filter X) (x : X) :
    F ≤ @nhds X (WeakBy f) x ↔ map f F ≤ 𝓝 (f x) := by
  rw [WeakBy,definition_6_3_1,nhds_induced,map_le_iff_le_comap]
abbrev WeakFilterViaImage := @lemma_6_3_1_filter

theorem lemma_6_3_1_net [Preorder D] [IsDirectedOrder D] [Nonempty D] (u : D → X) (x : X) :
    Tendsto u atTop (@nhds X (WeakBy f) x) ↔ Tendsto (f ∘ u) atTop (𝓝 (f x)) := by
  simpa only [Tendsto,map_map] using lemma_6_3_1_filter f (map u atTop) x
abbrev WeakNetViaComposition := @lemma_6_3_1_net

theorem problem_6_3_1 : Chapter02.IsTopology (preimage f '' {U | IsOpen U}) :=
  (Chapter02.p029_l20 _).mpr ⟨WeakBy f,fun _ => Iff.rfl⟩
abbrev InverseImagesFormTopology := @problem_6_3_1
theorem problem_6_3_3 (F : Set X) :
    IsClosed[WeakBy f] F ↔ ∃ K : Set Y, IsClosed K ∧ f ⁻¹' K = F := isClosed_induced_iff
abbrev WeakClosedSets := @problem_6_3_3
theorem problem_6_3_4 (S : Set Y) :
    WeakBy (Subtype.val : S → Y) = (inferInstance : TopologicalSpace S) := rfl
abbrev InclusionInducesSubspace := @problem_6_3_4
theorem problem_6_3_5 : IsLeast {t | Continuous[t,target] f} ⊥ :=
  ⟨continuous_bot,fun _ _ => bot_le⟩
abbrev FinestSourceIsDiscrete := @problem_6_3_5
theorem problem_6_3_101 (value : Y) : WeakBy (fun _ : X => value) = ⊤ := induced_const
abbrev ConstantInducesIndiscrete := @problem_6_3_101
theorem problem_6_3_102_a (onto : Surjective f) : @IsOpenMap X Y (WeakBy f) target f := by
  letI := WeakBy f
  exact (IsInducing.induced f).isOpenMap (by rw [onto.range_eq]; exact isOpen_univ)
abbrev OntoWeakMapIsOpen := @problem_6_3_102_a
theorem problem_6_3_102_b (onto : Surjective f) : @IsClosedMap X Y (WeakBy f) target f := by
  letI := WeakBy f
  exact (IsInducing.induced f).isClosedMap (by rw [onto.range_eq]; exact isClosed_univ)
abbrev OntoWeakMapIsClosed := @problem_6_3_102_b
end Single

section Family
variable [spaces : ∀ i, TopologicalSpace (Z i)] (tests : ∀ i, X → Z i)
def definition_6_3_2 := SupTopology (fun i => WeakBy (tests i))
abbrev WeakFamily := @definition_6_3_2

theorem p114_l42 [TopologicalSpace Y] (f : X → Y) :
    WeakFamily (Z := fun _ : Unit => Y) (fun _ => f) = WeakBy f := by
  simp [WeakFamily,definition_6_3_2,SupTopology,p109_l21]
abbrev SingletonTestFamily := @p114_l42

theorem theorem_6_3_1_filter (F : Filter X) (x : X) :
    F ≤ @nhds X (WeakFamily tests) x ↔ ∀ i, map (tests i) F ≤ 𝓝 (tests i x) :=
  (theorem_6_2_1_filter _ _ _).trans (forall_congr' fun i =>
    lemma_6_3_1_filter (tests i) F x)
abbrev FilterConvergenceByTests := @theorem_6_3_1_filter
theorem theorem_6_3_1_net [Preorder D] [IsDirectedOrder D] [Nonempty D] (u : D → X) (x : X) :
    Tendsto u atTop (@nhds X (WeakFamily tests) x) ↔
      ∀ i, Tendsto (tests i ∘ u) atTop (𝓝 (tests i x)) := by
  simpa only [Tendsto,map_map] using theorem_6_3_1_filter tests (map u atTop) x
abbrev NetConvergenceByTests := @theorem_6_3_1_net

def p114_l54 := ∀ ⦃x y⦄, x ≠ y → ∃ i, tests i x ≠ tests i y
abbrev SeparatingTests := @p114_l54

theorem p115_l04 (distinguishes : @T0Space X (WeakFamily tests)) : SeparatingTests tests := by
  letI := WeakFamily tests
  haveI : T0Space X := distinguishes
  have diagonal : IsInducing (fun x i => tests i x) := inducing_iInf_to_pi tests
  intro x y different
  by_contra! same
  exact different (diagonal.injective (funext same))
abbrev WeakKolmogorovForcesSeparation := @p115_l04

theorem theorem_6_3_2 [∀ i, T2Space (Z i)] :
    @T2Space X (WeakFamily tests) ↔ SeparatingTests tests := by
  letI := WeakFamily tests
  refine ⟨fun separated => p115_l04 tests inferInstance,fun separates =>
    T2Space.of_injective_continuous ?_ (inducing_iInf_to_pi tests).continuous⟩
  intro x y same
  by_contra different
  obtain ⟨i,distinguish⟩ := separates different
  exact distinguish (congrFun same i)
abbrev WeakHausdorffIffSeparating := @theorem_6_3_2
theorem theorem_6_3_3 [∀ i, T2Space (Z i)] (kolmogorov : @T0Space X (WeakFamily tests)) :
    @T2Space X (WeakFamily tests) := (theorem_6_3_2 tests).mpr (p115_l04 tests kolmogorov)
abbrev WeakHausdorffFromKolmogorov := @theorem_6_3_3
theorem problem_6_3_2 (t : TopologicalSpace X) :
    t ≤ WeakFamily tests ↔ ∀ i, Continuous[t,spaces i] (tests i) :=
  le_iInf_iff.trans (forall_congr' fun i => (p114_l12 (tests i) t).symm)
abbrev WeakFamilyUniversalProperty := @problem_6_3_2
end Family

variable {Yₙ : ℕ → Type*} [∀ n, TopologicalSpace (Yₙ n)] (coordinates : ∀ n, X → Yₙ n)
theorem theorem_6_3_4_a [∀ n, PseudoMetrizableSpace (Yₙ n)] :
    @PseudoMetrizableSpace X (WeakFamily coordinates) := pseudoFamily coordinates
abbrev CountableWeakPseudometrization := @theorem_6_3_4_a
theorem theorem_6_3_4_b [∀ n, MetrizableSpace (Yₙ n)] :
    @MetrizableSpace X (WeakFamily coordinates) ↔ SeparatingTests coordinates := by
  letI := WeakFamily coordinates
  haveI := theorem_6_3_4_a coordinates
  rw [← theorem_6_3_2]
  exact ⟨fun _ => inferInstance,fun _ => inferInstance⟩
abbrev CountableWeakMetricCriterion := @theorem_6_3_4_b
theorem p115_l26 [PseudoMetricSpace Y] (f : X → Y) (x y : X) :
    letI := PseudoMetricSpace.induced f inferInstance
    dist x y = dist (f x) (f y) ∧ (inferInstance : TopologicalSpace X) = WeakBy f :=
  ⟨rfl,rfl⟩
abbrev PullbackDistanceTopology := @p115_l26

theorem problem_6_3_102_c :
    ∃ spaces : Bool → TopologicalSpace Bool, ∃ tests : Bool → Bool → Bool,
      (∀ i, Surjective (tests i)) ∧
      ¬ @IsOpenMap Bool Bool (⨅ i, induced (tests i) (spaces i)) (spaces false) (tests false) := by
  let spaces : Bool → TopologicalSpace Bool := fun i => if i then ⊥ else ⊤
  refine ⟨spaces,fun _ => id,fun _ => surjective_id,fun opened => ?_⟩
  have first : IsOpen[⨅ i, induced id (spaces i)] {true} :=
    iInf_le (fun i => induced id (spaces i)) true _ (by rw [induced_id]; trivial)
  have bad : IsOpen[⊤] ({true} : Set Bool) := by simpa [spaces] using opened _ first
  rcases (isOpen_top_iff _).mp bad with empty | full
  · simp at empty
  · have : false ∈ ({true} : Set Bool) := full.symm ▸ mem_univ _
    simp at this
abbrev OntoFamilyMemberNeedNotBeOpen := problem_6_3_102_c

theorem problem_6_3_201 (f : ℝ → ℝ) : WeakBy f ≠ ⊥ := by
  intro discrete
  have countable := secondCountableTopology_induced ℝ ℝ f
  rw [show induced f inferInstance = ⊥ from discrete] at countable
  letI : TopologicalSpace ℝ := ⊥
  haveI : SecondCountableTopology ℝ := countable
  haveI : DiscreteTopology ℝ := ⟨rfl⟩
  have impossible : Countable ℝ := separableSpace_iff_countable.mp (inferInstance : SeparableSpace ℝ)
  exact not_countable impossible
abbrev RealTestCannotInduceDiscrete := problem_6_3_201

end Wilansky.TopologyForAnalysis.Chapter06
