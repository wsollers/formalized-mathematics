import Wilansky.TopologyForAnalysis.Chapter12.OpenImages
import Wilansky.TopologyForAnalysis.Chapter12.RealEndomorphisms
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology TopologicalSpace Real

theorem p273_l21 : ∃ f : ℝ ≃+ ℝ, (∀ r : ℚ, f r = r) ∧ ¬ Continuous f := by
  obtain ⟨coordinate,_,unit⟩ := (0 : (⊥ : Submodule ℚ ℝ) →ₗ[ℚ] ℚ).exists_extend_of_notMem
    (v := (1 : ℝ)) (by simp) 1
  have fixed (r : ℚ) : coordinate (r : ℝ) = r := by
    simpa [unit] using map_smul coordinate r (1 : ℝ)
  let reflect : ℝ →+ ℝ := {
    toFun := fun x => 2*(coordinate x : ℝ)-x
    map_zero' := by simp
    map_add' := fun x y => by rw [map_add,Rat.cast_add]; ring }
  have involutive : Function.Involutive reflect := by
    intro x
    have preserved : coordinate (reflect x) = coordinate x := by
      change coordinate (2*(coordinate x : ℝ)-x) = coordinate x
      rw [two_mul,map_sub,map_add,fixed,add_sub_cancel_right]
    change 2*(coordinate (reflect x) : ℝ)-reflect x = x
    rw [preserved]
    exact sub_sub_cancel _ _
  refine ⟨{ reflect with invFun := reflect, left_inv := involutive, right_inv := involutive },
    fun r => ?_,fun continuousReflect => ?_⟩
  · change 2*(coordinate (r : ℝ) : ℝ)-r = r
    rw [fixed]
    ring
  have one : reflect 1 = 1 := by change 2*(coordinate 1 : ℝ)-1 = 1; norm_num [unit]
  have value := (p273_l07 reflect).mp continuousReflect (√2)
  rw [one,mul_one] at value
  change 2*(coordinate (√2) : ℝ)-√2 = √2 at value
  exact irrational_sqrt_two.ne_rat (coordinate (√2)) (by linarith)
abbrev DiscontinuousRationalFixingRealAutomorphism := p273_l21 -- 273:21-23

def realProjection (f : ℝ →+ ℝ) : f.graph →+ ℝ := (AddMonoidHom.fst ℝ ℝ).comp f.graph.subtype

theorem problem_12_2_120 :
    ∃ f : ℝ ≃+ ℝ, SeparableSpace f.toAddMonoidHom.graph ∧
      Continuous (realProjection f.toAddMonoidHom) ∧ Function.Bijective (realProjection f.toAddMonoidHom) ∧
      ¬ IsOpenMap (realProjection f.toAddMonoidHom) := by
  obtain ⟨f,_,irregular⟩ := p273_l21
  let g := f.toAddMonoidHom
  have regular : Continuous (realProjection g) := continuous_fst.comp continuous_subtype_val
  have bijective : Function.Bijective (realProjection g) := by
    refine ⟨fun p q same => Subtype.ext (Prod.ext same ?_),fun x => ⟨⟨(x,g x),rfl⟩,rfl⟩⟩
    exact (show g p.val.1 = p.val.2 from p.property).symm.trans
      ((congrArg g same).trans q.property)
  refine ⟨f,inferInstance,regular,bijective,fun opened => irregular ?_⟩
  apply (opened.isQuotientMap regular bijective.2).continuous_iff.mpr
  rw [show f ∘ realProjection g = fun p : g.graph => p.val.2 from funext fun p => p.property]
  exact continuous_snd.comp continuous_subtype_val
abbrev SeparableMetricGraphProjectionNeedNotBeOpen := problem_12_2_120 -- 280:12-18

theorem problem_12_2_124_complete :
    ∃ f : ℝ ≃+ ℝ, SeparableSpace f.toAddMonoidHom.graph ∧
      ¬ CompleteSpace f.toAddMonoidHom.graph ∧ Continuous (realProjection f.toAddMonoidHom) ∧
      Function.Bijective (realProjection f.toAddMonoidHom) ∧
      ¬ IsHomeomorph (realProjection f.toAddMonoidHom) := by
  obtain ⟨f,separable,regular,bijective,notOpen⟩ := problem_12_2_120
  refine ⟨f,separable,fun complete => notOpen ?_,regular,bijective,fun homeo => notOpen homeo.isOpenMap⟩
  haveI : SeparableSpace (Multiplicative ↥f.toAddMonoidHom.graph) := separable
  haveI : CompleteSpace (Multiplicative ↥f.toAddMonoidHom.graph) := complete
  exact (problem_12_2_123 (realProjection f.toAddMonoidHom).toMultiplicative regular bijective).isOpenMap
abbrev InverseMappingCanFailForIncompleteGraph := problem_12_2_124_complete -- 280:39-40

private theorem discreteDomain (G : Type*) [AddGroup G] :
    @LocallyCompactSpace G ⊥ ∧ @IsTopologicalAddGroup G ⊥ _ ∧ @IsCompletelyMetrizableSpace G ⊥ := by
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  exact ⟨inferInstance,inferInstance,inferInstance⟩

theorem problem_12_2_119_separable :
    @LocallyCompactSpace ℝ ⊥ ∧ @IsTopologicalAddGroup ℝ ⊥ _ ∧
    @Continuous ℝ ℝ ⊥ inferInstance id ∧ ¬ @IsOpenMap ℝ ℝ ⊥ inferInstance id := by
  refine ⟨(discreteDomain ℝ).1,(discreteDomain ℝ).2.1,continuous_id_of_le bot_le,fun opened => ?_⟩
  exact not_isOpen_singleton (0 : ℝ) (by simpa using opened {0} trivial)
abbrev DiscreteRealDomainDefeatsOpenMapping := problem_12_2_119_separable -- 279:66-280:10
theorem problem_12_2_124_separable :
    @IsCompletelyMetrizableSpace ℝ ⊥ ∧ @Continuous ℝ ℝ ⊥ inferInstance id ∧
    ¬ @IsHomeomorph ℝ ℝ ⊥ inferInstance id :=
  ⟨(discreteDomain ℝ).2.2,problem_12_2_119_separable.2.2.1,
    mt (@IsHomeomorph.isOpenMap ℝ ℝ ⊥ inferInstance id) problem_12_2_119_separable.2.2.2⟩
abbrev CompleteDiscreteRealDomainDefeatsInverseMapping := problem_12_2_124_separable -- 280:39-40
theorem problem_12_2_119_separated :
    @IsTopologicalAddGroup ℝ ⊤ _ ∧ @BaireSpace ℝ ⊤ ∧
    @Continuous ℝ ℝ inferInstance ⊤ id ∧ ¬ @IsOpenMap ℝ ℝ inferInstance ⊤ id := by
  refine ⟨by letI : TopologicalSpace ℝ := ⊤; infer_instance,
    by letI : TopologicalSpace ℝ := ⊤; infer_instance,continuous_id_of_le le_top,fun opened => ?_⟩
  have ray := opened (Ioi 0) isOpen_Ioi
  rw [image_id] at ray
  letI : TopologicalSpace ℝ := ⊤
  rcases (IndiscreteTopology.isOpen_iff _).mp ray with empty | full
  · exact nonempty_Ioi.ne_empty empty
  exact lt_irrefl (0 : ℝ) (show (0 : ℝ) ∈ Ioi 0 by rw [full]; trivial)
abbrev IndiscreteRealTargetDefeatsOpenMapping := problem_12_2_119_separated -- 280:10-11
theorem problem_12_2_124_separated :
    @BaireSpace ℝ ⊤ ∧ @Continuous ℝ ℝ inferInstance ⊤ id ∧
    ¬ @IsHomeomorph ℝ ℝ inferInstance ⊤ id :=
  ⟨problem_12_2_119_separated.2.1,problem_12_2_119_separated.2.2.1,
    mt (@IsHomeomorph.isOpenMap ℝ ℝ inferInstance ⊤ id) problem_12_2_119_separated.2.2.2⟩
abbrev IndiscreteBaireTargetDefeatsInverseMapping := problem_12_2_124_separated -- 280:39-40
theorem problem_12_2_119_baire :
    @LocallyCompactSpace ℚ ⊥ ∧ @SeparableSpace ℚ ⊥ ∧ @IsTopologicalAddGroup ℚ ⊥ _ ∧
    @Continuous ℚ ℚ ⊥ inferInstance id ∧ ¬ @IsOpenMap ℚ ℚ ⊥ inferInstance id := by
  refine ⟨(discreteDomain ℚ).1,by letI : TopologicalSpace ℚ := ⊥; infer_instance,
    (discreteDomain ℚ).2.1,continuous_id_of_le bot_le,fun opened => ?_⟩
  exact not_isOpen_singleton (0 : ℚ) (by simpa using opened {0} trivial)
abbrev RationalTargetDefeatsOpenMapping := problem_12_2_119_baire -- 280:10-11
theorem problem_12_2_124_baire :
    @IsCompletelyMetrizableSpace ℚ ⊥ ∧ @SeparableSpace ℚ ⊥ ∧
    @Continuous ℚ ℚ ⊥ inferInstance id ∧ ¬ @IsHomeomorph ℚ ℚ ⊥ inferInstance id :=
  ⟨(discreteDomain ℚ).2.2,problem_12_2_119_baire.2.1,problem_12_2_119_baire.2.2.2.1,
    mt (@IsHomeomorph.isOpenMap ℚ ℚ ⊥ inferInstance id) problem_12_2_119_baire.2.2.2.2⟩
abbrev RationalTargetDefeatsInverseMapping := problem_12_2_124_baire -- 280:39-40

theorem problem_12_4_105 :
    ∃ χ : Characters (Multiplicative ℝ), IsClosed (χ.ker : Set (Multiplicative ℝ)) ∧
      ¬ Continuous χ := by
  obtain ⟨f,fixed,irregular⟩ := p273_l21
  let turn (x : ℝ) := Circle.exp (x * (2*π))
  have continuousTurn : Continuous turn := by unfold turn; fun_prop
  have kernel (x : ℝ) : turn x = 1 ↔ x ∈ range ((↑) : ℤ → ℝ) := by
    unfold turn
    rw [Circle.exp_eq_one]
    exact ⟨fun ⟨z,equal⟩ => ⟨z,(mul_right_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) equal).symm⟩,
      fun ⟨z,equal⟩ => ⟨z,by rw [equal]⟩⟩
  let χ : Characters (Multiplicative ℝ) := MonoidHom.mk' (fun x => turn (f x.toAdd))
    (by intro x y; change turn (f (x.toAdd+y.toAdd)) = _; rw [map_add]; simp [turn,add_mul,Circle.exp_add])
  refine ⟨χ,?_,fun regular => ?_⟩
  · change IsClosed {x : ℝ | turn (f x) = 1}
    have same : {x : ℝ | turn (f x) = 1} = range ((↑) : ℤ → ℝ) := by
      ext x
      have integers (z : ℤ) : f z = z := by simpa using fixed (z : ℚ)
      change turn (f x) = 1 ↔ _
      rw [kernel]
      exact ⟨fun ⟨z,equal⟩ => ⟨z,f.injective ((integers z).trans equal)⟩,
        fun ⟨z,equal⟩ => ⟨z,(integers z).symm.trans (congrArg f equal)⟩⟩
    rw [same]
    exact Real.isClosed_range_intCast
  have equal : (fun x : ℝ => turn (f x)) = turn := by
    change Continuous (fun x : ℝ => turn (f x)) at regular
    refine Continuous.ext_on Rat.denseRange_cast regular continuousTurn ?_
    rintro _ ⟨r,rfl⟩
    exact congrArg turn (fixed r)
  have full := problem_12_2_107 f.toAddMonoidHom irregular
  have periodic : Chapter06.Graph f ⊆ {p : ℝ × ℝ | turn p.1 = turn p.2} := by
    intro p hit
    exact (congrFun equal p.1).symm.trans (congrArg turn (Eq.symm hit))
  have wrong : turn 0 = turn (1/2) :=
    closure_minimal periodic
      (isClosed_eq (continuousTurn.comp continuous_fst) (continuousTurn.comp continuous_snd))
      (full (0,1/2))
  obtain ⟨z,zHalf⟩ := (kernel (1/2)).mp (by rw [← wrong]; simp [turn])
  rcases le_or_gt z 0 with low | high
  · linarith [show (z : ℝ) ≤ 0 by exact_mod_cast low]
  linarith [show (1 : ℝ) ≤ z by exact_mod_cast (show 1 ≤ z by omega)]
abbrev ClosedKernelDoesNotEnsureCharacterContinuity := problem_12_4_105 -- 295:24-26 Circle.exp_eq_one

end Wilansky.TopologyForAnalysis.Chapter12
