import Wilansky.TopologyForAnalysis.Chapter14.UniversalProducts
import Wilansky.TopologyForAnalysis.Chapter04.Retractions
import Wilansky.TopologyForAnalysis.Chapter05.Reversibility
import Wilansky.TopologyForAnalysis.Chapter06.InfiniteProducts

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open CategoryTheory Set Topology Chapter04 Chapter05
universe u
variable {X Y : HausdorffCategory.{u}}

theorem problem_14_3_6 (f : X ⟶ Y) : Mono f ↔ Function.Injective f.hom := by
  constructor
  · intro monic x y same
    let point (z : X.obj) : X ⟶ X := ObjectProperty.homMk (TopCat.const z)
    have equal : point x ≫ f = point y ≫ f := by
      apply ObjectProperty.hom_ext; ext; exact same
    exact congrArg (fun g : X ⟶ X => g.hom x) ((cancel_mono f).mp equal)
  intro one
  constructor
  intro Z a b same
  apply ObjectProperty.hom_ext
  ext z
  exact one (congrArg (fun g : Z ⟶ Y => g.hom z) same)
abbrev HausdorffMonosInjective := @problem_14_3_6 -- 333:32 | Constant endomorphisms detect distinct input points.

theorem epicOfDense {f : X ⟶ Y} (dense : DenseRange f.hom) : Epi f := by
  constructor
  intro Z a b same
  haveI : T2Space Z.obj := Z.property
  apply ObjectProperty.hom_ext
  apply TopCat.hom_ext
  exact ContinuousMap.ext (congrFun (dense.equalizer a.hom.hom.continuous b.hom.hom.continuous
    (funext fun x => congrArg (fun g : X ⟶ Z => g.hom x) same)))

theorem example_14_3_3 {T : Type u} [TopologicalSpace T] [T2Space T] {S : Set T}
    (dense : Dense S) (proper : S ≠ univ) :
    let i : asHaus S ⟶ asHaus T := ObjectProperty.homMk (TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
    Epi i ∧ ¬ Function.Surjective i.hom := by
  intro i
  refine ⟨epicOfDense (show DenseRange (Subtype.val : S → T) by
    rw [DenseRange,Subtype.range_val]; exact dense),fun onto => proper (eq_univ_of_forall ?_)⟩
  intro t
  obtain ⟨s,rfl⟩ := onto t
  exact s.property
abbrev DenseProperInclusionEpic := @example_14_3_3 -- 329:40-45 | A dense proper subspace detects equality of maps to Hausdorff spaces.
theorem example_14_3_5_a :
    ∃ f g : C(ℝ,ℝ), Function.RightInverse g f ∧ ¬ EqOn f id (range f) := by
  refine ⟨⟨fun x => x+1,continuous_id.add continuous_const⟩,
    ⟨fun x => x-1,continuous_id.sub continuous_const⟩,fun x => sub_add_cancel _ _,fun fixes => ?_⟩
  have impossible : (0:ℝ)+1+1 = 0+1 := fixes (mem_range_self 0)
  norm_num at impossible
abbrev TranslationSplitsWithoutFixingRange := example_14_3_5_a -- 330:20-25 | Translation splits but does not act identically on its image.
abbrev example_14_3_5_b := @Chapter04.problem_4_2_32
abbrev SplitMapsRepresentTopologicalRetracts := @example_14_3_5_b -- 330:25-33 | A split continuous map realizes its target as a homeomorphic retract.

def discreteHaus (T : Type u) : HausdorffCategory :=
  ⟨TopCat.discrete.obj T,inferInstanceAs (T2Space (TopCat.discrete.obj T))⟩
def ordinaryIdentity : discreteHaus ℝ ⟶ asHaus ℝ :=
  ObjectProperty.homMk (TopCat.ofHom (X := TopCat.discrete.obj ℝ)
    (Y := ℝ) ⟨id,continuous_of_discreteTopology⟩)
theorem problem_14_3_2 (f : asHaus ℝ ⟶ discreteHaus ℝ) : ¬ Mono f := by
  intro monic
  have one := (problem_14_3_6 f).mp monic
  have opened : IsOpen ({(0:ℝ)} : Set ℝ) := by
    have discrete : IsOpen ({f.hom 0} : Set (TopCat.discrete.obj ℝ)) := isOpen_discrete _
    have same : f.hom ⁻¹' {f.hom 0} = ({0} : Set ℝ) := by
      ext x; exact one.eq_iff
    rw [← same]
    exact discrete.preimage f.hom.hom.continuous
  exact dense_compl_singleton_iff_not_open.mp (dense_compl_singleton (0:ℝ)) opened
abbrev NoOrdinaryLineMonoIntoDiscreteLine := problem_14_3_2 -- 333:17-20 | Injectivity into a discrete space would isolate zero.
theorem ordinaryMono : Mono ordinaryIdentity := (problem_14_3_6 _).mpr Function.injective_id
theorem ordinaryEpic : Epi ordinaryIdentity := epicOfDense Function.surjective_id.denseRange
theorem problem_14_3_3 : Epi ordinaryIdentity ∧ ¬ IsSplitEpi ordinaryIdentity := by
  refine ⟨ordinaryEpic,fun splits => ?_⟩
  exact problem_14_3_2 (section_ ordinaryIdentity) inferInstance
abbrev DiscreteToOrdinaryEpicNotSplit := problem_14_3_3 -- 333:21-22 | The underlying identity is onto but has no continuous section.
theorem problem_14_3_7_b : Mono ordinaryIdentity ∧ ¬ IsSplitMono ordinaryIdentity := by
  refine ⟨ordinaryMono,fun split => ?_⟩
  haveI := ordinaryEpic
  haveI := isIso_of_epi_of_isSplitMono ordinaryIdentity
  exact problem_14_3_3.2 inferInstance
abbrev MonicNeedNotSplit := problem_14_3_7_b -- 333:33-34 | A left inverse would also invert this epimorphism.
theorem problem_14_3_9 :
    Epi ordinaryIdentity ∧ Mono ordinaryIdentity ∧ ¬ IsIso ordinaryIdentity :=
  ⟨ordinaryEpic,ordinaryMono,fun iso => problem_14_3_3.2 inferInstance⟩
abbrev HausdorffNoninvertibleBimorphism := problem_14_3_9 -- 333:41-42 | Both cancellation properties can hold without invertibility.
theorem problem_14_3_11 : ProperSubobjectBy ordinaryIdentity := problem_14_3_9.2
abbrev DiscreteLineProperSubobject := problem_14_3_11 -- 333:45-50 | A monic identity on carriers exhibits a proper subobject.
theorem problem_14_3_101_haus : ¬ Balanced HausdorffCategory.{0} := by
  intro balanced
  haveI := ordinaryMono
  haveI := ordinaryEpic
  exact problem_14_3_9.2.2 (isIso_of_mono_of_epi ordinaryIdentity)
abbrev HausdorffNotBalanced := problem_14_3_101_haus -- 334:18-21 | The two line topologies disprove balance.
theorem problem_14_3_5 : ¬ Chapter04.Retract (Ioo (0:ℝ) 1) ∧
    CategoricalRetract (asHaus (Ioo (0:ℝ) 1)) (asHaus ℝ) := by
  let r : asHaus ℝ ⟶ asHaus (Ioo (0:ℝ) 1) :=
    ObjectProperty.homMk (TopCat.ofHom ⟨unitChart,unitChart.continuous⟩)
  let i : asHaus (Ioo (0:ℝ) 1) ⟶ asHaus ℝ :=
    ObjectProperty.homMk (TopCat.ofHom ⟨unitChart.symm,unitChart.symm.continuous⟩)
  refine ⟨fun retract => zero_lt_one.not_ge (isClosed_Ioo_iff.mp (problem_4_2_27 retract)),
    r,⟨⟨⟨i,?_⟩⟩⟩⟩
  apply ObjectProperty.hom_ext
  apply TopCat.hom_ext
  exact ContinuousMap.ext unitChart.apply_symm_apply
abbrev OpenIntervalRetractDistinction := problem_14_3_5 -- 333:29-31 | The given inclusion has nonclosed image; a different section is available by a chart.

theorem problem_14_3_102_forward (T : Type u) [TopologicalSpace T] [T2Space T]
    (reversible : ReversibleObject (asHaus T)) : Reversible T := by
  intro permutation cont
  let f : asHaus T ⟶ asHaus T := ObjectProperty.homMk (TopCat.ofHom ⟨permutation,cont⟩)
  haveI : IsIso f := reversible f (epicOfDense permutation.surjective.denseRange)
    ((problem_14_3_6 f).mpr permutation.injective)
  have same : (fun t : T => (inv f).hom t) = permutation.symm := by
    ext t
    apply permutation.injective
    rw [permutation.apply_symm_apply]
    exact congrArg (fun g : asHaus T ⟶ asHaus T => g.hom t) (IsIso.inv_hom_id f)
  rw [← same]
  exact (inv f).hom.hom.continuous
abbrev CategoricalReversibleImpliesReversible := @problem_14_3_102_forward -- 334:22-24 | Every continuous permutation is an epic monic endomorphism.
theorem problem_14_3_103_a :
    ∃ f : asHaus ℝ ⟶ asHaus ℝ, ProperSubobjectBy f := by
  let f : asHaus ℝ ⟶ asHaus ℝ := ObjectProperty.homMk
    (TopCat.ofHom ⟨fun x => (unitChart x).val,continuous_subtype_val.comp unitChart.continuous⟩)
  refine ⟨f,(problem_14_3_6 f).mpr (Subtype.val_injective.comp unitChart.injective),fun iso => ?_⟩
  have eq : (unitChart ((inv f).hom 0)).val = 0 :=
    congrArg (fun g : asHaus ℝ ⟶ asHaus ℝ => g.hom 0) (IsIso.inv_hom_id f)
  exact (unitChart _).property.1.ne eq.symm
abbrev RealLineProperSelfSubobject := problem_14_3_103_a -- 334:25-26 | The interval chart regarded as a self-map is monic but misses zero.
abbrev problem_14_3_103_topological := Chapter05.problem_5_1_207_c
abbrev RealLineContinuousPermutationsInvertible := problem_14_3_103_topological -- 334:25-26 | Real continuous permutations are homeomorphisms.

theorem realEpiOnto (f : asHaus ℝ ⟶ asHaus ℝ) (epic : Epi f) : Function.Surjective f.hom := by
  intro x
  have low : ∃ t : ℝ, f.hom t ≤ x := by
    by_contra missing
    have above (t : ℝ) : x ≤ f.hom t := le_of_not_ge fun h => missing ⟨t,h⟩
    let clamp : asHaus ℝ ⟶ asHaus ℝ := ObjectProperty.homMk
      (TopCat.ofHom (X := ℝ) (Y := ℝ) ⟨fun t => max t x,continuous_id.max continuous_const⟩)
    have agrees : f ≫ clamp = f ≫ 𝟙 _ := by
      apply ObjectProperty.hom_ext; ext t; exact max_eq_left (above t)
    have impossible : max (x-1) x = x-1 :=
      congrArg (fun g : asHaus ℝ ⟶ asHaus ℝ => g.hom (x-1)) ((cancel_epi f).mp agrees)
    exact (sub_lt_self x zero_lt_one).not_ge (max_eq_left_iff.mp impossible)
  have high : ∃ t : ℝ, x ≤ f.hom t := by
    by_contra missing
    have below (t : ℝ) : f.hom t ≤ x := le_of_not_ge fun h => missing ⟨t,h⟩
    let clamp : asHaus ℝ ⟶ asHaus ℝ := ObjectProperty.homMk
      (TopCat.ofHom (X := ℝ) (Y := ℝ) ⟨fun t => min t x,continuous_id.min continuous_const⟩)
    have agrees : f ≫ clamp = f ≫ 𝟙 _ := by
      apply ObjectProperty.hom_ext; ext t; exact min_eq_left (below t)
    have impossible : min (x+1) x = x+1 :=
      congrArg (fun g : asHaus ℝ ⟶ asHaus ℝ => g.hom (x+1)) ((cancel_epi f).mp agrees)
    exact (lt_add_one x).not_ge (min_eq_left_iff.mp impossible)
  obtain ⟨a,left⟩ := low
  obtain ⟨b,right⟩ := high
  exact intermediate_value_univ a b f.hom.hom.continuous ⟨left,right⟩

theorem problem_14_3_103_b : ReversibleObject (asHaus ℝ) := by
  intro f epic monic
  let perm : ℝ ≃ ℝ := Equiv.ofBijective f.hom
    ⟨(problem_14_3_6 f).mp monic,realEpiOnto f epic⟩
  let back : asHaus ℝ ⟶ asHaus ℝ := ObjectProperty.homMk (TopCat.ofHom
    (X := ℝ) (Y := ℝ) ⟨perm.symm,problem_14_3_103_topological perm f.hom.hom.continuous⟩)
  refine ⟨⟨back,?_,?_⟩⟩
  · apply ObjectProperty.hom_ext; ext x; exact perm.symm_apply_apply x
  apply ObjectProperty.hom_ext; ext x; exact perm.apply_symm_apply x
abbrev OrdinaryLineCategoricallyReversible := problem_14_3_103_b -- 334:25-26 | Clamping detects missing tails; the intermediate value theorem fills the interval.

theorem problem_14_3_204 (f : X ⟶ Y) : Function.Surjective f.hom ↔
    ∀ (Z : HausdorffCategory.{u}) (g : X ⟶ Z) (i : Z ⟶ Y), Mono i → g ≫ i = f → Epi g := by
  constructor
  · intro onto Z g i monic factors
    apply epicOfDense
    apply Function.Surjective.denseRange
    intro z
    obtain ⟨x,hit⟩ := onto (i.hom z)
    exact ⟨x,(problem_14_3_6 i).mp monic
      ((congrArg (fun h : X ⟶ Y => h.hom x) factors).trans hit)⟩
  intro condition y
  by_contra missed
  haveI : T2Space Y.obj := Y.property
  let pieces := (range f.hom) ⊕ PUnit.{u+1}
  let g : X ⟶ asHaus pieces := ObjectProperty.homMk
    (TopCat.ofHom (X := X.obj) (Y := pieces)
      ⟨fun x => Sum.inl ⟨f.hom x,mem_range_self x⟩,
        continuous_inl.comp (f.hom.hom.continuous.subtype_mk _)⟩)
  let join : pieces → Y.obj := Sum.elim Subtype.val (fun _ => y)
  let i : asHaus pieces ⟶ Y := ObjectProperty.homMk (TopCat.ofHom (X := pieces) (Y := Y.obj)
    ⟨join,continuous_sum_dom.mpr ⟨continuous_subtype_val,continuous_const⟩⟩)
  have one : Function.Injective join := by
    rintro (⟨_,x,rfl⟩ | ⟨⟩) (⟨_,z,rfl⟩ | ⟨⟩) same
    · exact congrArg Sum.inl (Subtype.ext same)
    · exact False.elim (missed ⟨x,same⟩)
    · exact False.elim (missed ⟨z,same.symm⟩)
    · rfl
  haveI := condition _ g i ((problem_14_3_6 i).mpr one) rfl
  let mark : asHaus pieces ⟶ asHaus (ULift.{u} Bool) := ObjectProperty.homMk
    (TopCat.ofHom (X := pieces) (Y := ULift.{u} Bool)
      ⟨Sum.elim (fun _ => ⟨false⟩) (fun _ => ⟨true⟩),
        continuous_sum_dom.mpr ⟨continuous_const,continuous_const⟩⟩)
  let zero : asHaus pieces ⟶ asHaus (ULift.{u} Bool) := ObjectProperty.homMk (TopCat.const ⟨false⟩)
  have agree : g ≫ mark = g ≫ zero := rfl
  have impossible : true = false := congrArg
    (fun h : asHaus pieces ⟶ asHaus (ULift.{u} Bool) => (h.hom (Sum.inr PUnit.unit)).down)
    ((cancel_epi g).mp agree)
  cases impossible
abbrev SurjectivityByMonicFactorizations := @problem_14_3_204 -- 335:59-62 | A missed point can be made an isolated summand in a monic factorization.

end Wilansky.TopologyForAnalysis.Chapter14
