import Wilansky.TopologyForAnalysis.Chapter10.Stone
import Wilansky.TopologyForAnalysis.Chapter10.Summable
import Wilansky.TopologyForAnalysis.Chapter06.RealTests

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Filter Topology TopologicalSpace Chapter05 Chapter08
variable {X : Type*} [TopologicalSpace X]

theorem p217_l36 : SeparableSpace (ℕ → ℝ) ∧ SeparableSpace (ℕ → unitInterval) :=
  ⟨inferInstance,inferInstance⟩
abbrev CountableRealAndIntervalProductsSeparable := p217_l36

theorem p217_l38 {ι : Type*} [Countable ι] {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, SecondCountableTopology (Y i)]
    {tests : X → ∀ i, Y i} (induces : IsInducing tests) : SeparableSpace X := by
  haveI := induces.secondCountableTopology
  infer_instance
abbrev CountableProductTestsForceSeparability := @p217_l38

theorem p217_l40 [CompletelyRegularSpace X] :
    IsInducing (fun x : X => fun f : C(X,ℝ) => f x) := by
  have induced := inducing_iInf_to_pi (A := fun _ : C(X,ℝ) => ℝ) (fun f => (f : X → ℝ))
  change @IsInducing _ _ (Chapter06.realTests X) _ _ at induced
  rw [← Chapter06.problem_6_3_6_a X] at induced
  exact induced
abbrev RealPowerEvaluationInducesTopology := @p217_l40

theorem p217_l41 [T35Space X] :
    IsEmbedding (fun x : X => fun f : C(X,ℝ) => f x) :=
  (p217_l40 (X := X)).isEmbedding
abbrev TychonoffRealPowerEmbedding := @p217_l41

abbrev p217_l42 := p205_l09
abbrev ArbitraryRealPowerNeedNotBePseudometrizable := p217_l42

theorem p217_l47 (layers : ℕ → Type*) :
    MetrizableSpace (∀ n, SummableSpace (layers n)) ∧
      ∃ f : (∀ n, SummableSpace (layers n)) → (Σ n, layers n) → ℝ,
        Continuous f ∧ Function.Injective f := by
  refine ⟨inferInstance,fun u p => u p.1 p.2,continuous_pi ?_,?_⟩
  · intro p
    exact (lp.lipschitzWith_one_eval (E := fun _ : layers p.1 => ℝ) 1 p.2).continuous.comp
      (continuous_apply p.1)
  · intro u v same
    exact funext fun n => lp.ext (funext fun i => congrFun same ⟨n,i⟩)
abbrev SummableProductMapsInjectivelyIntoRealPower := p217_l47

theorem p219_l04 [RegularSpace X] {layers : ℕ → Set (Set X)}
    (generates : IsTopologicalBasis (⋃ n, layers n))
    (finite : ∀ n, LocallyFinite (Subtype.val : layers n → Set X)) :
    ∃ H : ∀ pair : ℕ × ℕ, C(X,SummableSpace (layers pair.2)),
      ∀ pair (V : layers pair.2) (x : X),
        (x ∈ core (layers pair.1) V.val → H pair x V = 1) ∧
        (x ∉ V.val → H pair x V = 0) := by
  haveI := lemma_10_2_2 generates ⟨layers,rfl,finite⟩
  have separator (pair : ℕ × ℕ) (V : layers pair.2) :
      ∃ f : C(X,ℝ), EqOn f 1 (core (layers pair.1) V.val) ∧ EqOn f 0 V.valᶜ := by
    obtain ⟨f,zero,one,_⟩ := exists_continuous_zero_one_of_isClosed
      (generates.isOpen (mem_iUnion.mpr ⟨pair.2,V.property⟩)).isClosed_compl
      isClosed_closure (disjoint_compl_left.mono_right (p219_l03 (finite pair.1) V.val))
    exact ⟨f,fun _ hit => one (subset_closure hit),zero⟩
  choose coordinate onCore outside using separator
  let zero (pair : ℕ × ℕ) := fun (V : layers pair.2) (x : X) (missing : x ∉ V.val) =>
    outside pair V missing
  exact ⟨fun pair => ⟨_, lemma_10_3_1 (finite pair.2) (coordinate pair) (zero pair)⟩,
    fun pair V _ => ⟨fun hit => onCore pair V hit,fun missing => outside pair V missing⟩⟩
abbrev LayerPairCoordinateMaps := @p219_l04

theorem p219_l08 [RegularSpace X] {layers : ℕ → Set (Set X)}
    (generates : IsTopologicalBasis (⋃ n, layers n))
    (finite : ∀ n, LocallyFinite (Subtype.val : layers n → Set X)) :
    ∃ H : X → ∀ pair : ℕ × ℕ, SummableSpace (layers pair.2), IsInducing H ∧
      ∀ x F, IsClosed F → x ∉ F → ∃ pair, ∀ y ∈ F, 1 ≤ dist (H x pair) (H y pair) := by
  obtain ⟨tests,values⟩ := p219_l04 generates finite
  let H := fun x : X => fun pair : ℕ × ℕ => tests pair x
  have continuous : Continuous H := continuous_pi fun pair => (tests pair).continuous
  have separates (x : X) (F : Set X) (closed : IsClosed F) (outside : x ∉ F) :
      ∃ pair, ∀ y ∈ F, 1 ≤ dist (H x pair) (H y pair) := by
    obtain ⟨V,basic,contains,inside⟩ := generates.mem_nhds_iff.mp
      (closed.isOpen_compl.mem_nhds outside)
    obtain ⟨n,member⟩ := mem_iUnion.mp basic
    obtain ⟨m,inCore⟩ := coreCover generates ((generates.isOpen basic).mem_nhds contains)
    let index : layers n := ⟨V,member⟩
    refine ⟨(m,n),fun y hit => ?_⟩
    have left : H x (m,n) index = 1 := (values (m,n) index x).1 inCore
    have right : H y (m,n) index = 0 := (values (m,n) index y).2 (fun h => inside h hit)
    have estimate := lp.norm_apply_le_norm one_ne_zero (H x (m,n) - H y (m,n)) index
    change ‖H x (m,n) index - H y (m,n) index‖ ≤ _ at estimate
    rw [dist_eq_norm]
    simpa [left,right] using estimate
  refine ⟨H,isInducing_iff_nhds.mpr fun x =>
    le_antisymm (map_le_iff_le_comap.mp (continuous.tendsto x)) ?_,separates⟩
  intro N near
  have hit := mem_interior_iff_mem_nhds.mpr near
  obtain ⟨pair,far⟩ := separates x _ isOpen_interior.isClosed_compl (not_not.mpr hit)
  refine mem_comap.mpr ⟨(fun f : ∀ p : ℕ × ℕ, SummableSpace (layers p.2) => f pair) ⁻¹'
    Metric.ball (H x pair) 1, (continuous_apply pair).continuousAt
    (Metric.ball_mem_nhds _ zero_lt_one), ?_⟩
  intro y member
  apply interior_subset
  by_contra outside
  exact (far y outside).not_gt ((dist_comm _ _).trans_lt (Metric.mem_ball.mp member))
abbrev CountableSummableTestsInduceTopology := @p219_l08

theorem theorem_10_3_1 : PseudoMetrizableSpace X ↔ RegularSpace X ∧
    ∃ basis : Set (Set X), IsTopologicalBasis basis ∧ SigmaLocallyFinite basis := by
  constructor
  · intro compatible
    letI := pseudoMetrizableSpacePseudoMetric X
    exact ⟨inferInstance,theorem_10_2_6 X⟩
  · rintro ⟨regular,basis,generates,layers,rfl,finite⟩
    obtain ⟨_,induces,_⟩ := p219_l08 generates finite
    exact induces.pseudoMetrizableSpace
abbrev NagataSmirnovPseudometrization := @theorem_10_3_1

theorem corollary_10_3_1 [T3Space X] {basis : Set (Set X)}
    (generates : IsTopologicalBasis basis) (layered : SigmaLocallyFinite basis) :
    ∃ (indices : ℕ × ℕ → Set (Set X)) (e : X → ∀ i, SummableSpace (indices i)), IsEmbedding e := by
  obtain ⟨layers,rfl,finite⟩ := layered
  obtain ⟨H,induces,_⟩ := p219_l08 generates finite
  exact ⟨fun pair => layers pair.2,H,induces.isEmbedding⟩
abbrev LayeredTThreeSummableProductEmbedding := @corollary_10_3_1

abbrev problem_10_3_1 := @corollary_10_3_1
abbrev EmbeddingFromSummableTests := @problem_10_3_1

theorem problem_10_3_2_a : T4Space (Beta ℕ) ∧ LindelofSpace (Beta ℕ) ∧
    ¬ ∃ basis : Set (Set (Beta ℕ)), IsTopologicalBasis basis ∧ SigmaLocallyFinite basis := by
  refine ⟨inferInstance,inferInstance,fun layered => ?_⟩
  haveI := theorem_10_3_1.mpr (And.intro (inferInstanceAs (RegularSpace (Beta ℕ))) layered)
  exact p206_l59.2.2.2.2 inferInstance
abbrev LindelofWithoutLayeredBasis := problem_10_3_2_a

theorem problem_10_3_2_b : letI : TopologicalSpace ℝ := ⊥
    T4Space ℝ ∧ ¬ LindelofSpace ℝ ∧
      ∃ basis : Set (Set ℝ), IsTopologicalBasis basis ∧ SigmaLocallyFinite basis := by
  letI : TopologicalSpace ℝ := ⊥
  haveI : DiscreteTopology ℝ := ⟨rfl⟩
  exact ⟨inferInstance,problem_5_3_5,(theorem_10_3_1.mp inferInstance).2⟩
abbrev LayeredBasisWithoutLindelof := problem_10_3_2_b

theorem problem_10_3_4 [SecondCountableTopology X] [RegularSpace X] :
    PseudoMetrizableSpace X := by
  classical
  obtain ⟨basis,small,_,generates⟩ := exists_countable_basis X
  haveI := small.to_subtype
  let code := Countable.exists_injective_nat basis
  obtain ⟨index,distinct⟩ := code
  let layers := fun n => {U : Set X | ∃ member : U ∈ basis, index ⟨U,member⟩ = n}
  refine theorem_10_3_1.mpr ⟨inferInstance,basis,generates,layers,?_,?_⟩
  · ext U
    exact ⟨fun member => mem_iUnion.mpr ⟨_,member,rfl⟩,fun belongs => by
      obtain ⟨_,member,_⟩ := mem_iUnion.mp belongs; exact member⟩
  · intro n
    have one : (layers n).Subsingleton := by
      rintro U ⟨member,equal⟩ V ⟨other,same⟩
      exact congrArg Subtype.val (distinct (equal.trans same.symm))
    haveI := one.finite.to_subtype
    exact locallyFinite_of_finite _
abbrev CountableBasisCaseOfNagataSmirnov := @problem_10_3_4

end Wilansky.TopologyForAnalysis.Chapter10
