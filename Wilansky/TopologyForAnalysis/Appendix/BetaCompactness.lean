import Wilansky.TopologyForAnalysis.Chapter08.BetaSubsets
import Wilansky.TopologyForAnalysis.Chapter08.ZeroFamilies
import Wilansky.TopologyForAnalysis.Chapter10.Finiteness

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology Chapter04 Chapter05 Chapter08 Chapter10

-- A comparison need not preserve the remainder, but no original point
-- can map onto a point of the target remainder.
private theorem finiteRemainderImage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T35Space Y] (f : X → Y) (regular : Continuous f)
    (onto : Function.Surjective f) (finite : (range (eta (X := X)))ᶜ.Finite) :
    LocallyCompactSpace Y := by
  let j : C(X,Beta Y) := ⟨eta ∘ f,etaContinuous.comp regular⟩
  let F := extendCompact j
  have agrees : F ∘ eta = j := funext (extendCompact_eta j)
  have dense : DenseRange j := by
    change DenseRange (eta ∘ f)
    rw [DenseRange,range_comp,onto.range_eq,image_univ]
    exact etaDense
  have small : (range (eta (X := Y)))ᶜ.Finite := by
    apply (finite.image F).subset
    intro y outside
    obtain ⟨z,rfl⟩ := ontoOfDense F dense agrees y
    refine ⟨z,?_,rfl⟩
    rintro ⟨x,rfl⟩
    exact outside ⟨f x,(congrFun agrees x).symm⟩
  exact problem_8_3_105.mpr (isClosed_compl_iff.mp small.isClosed)

theorem p367_l50 {X : Type*} {t s : TopologicalSpace X}
    (original : @T35Space X s) (finer : t ≤ s)
    (finite : (range (@eta X t))ᶜ.Finite) : @LocallyCompactSpace X s :=
  @finiteRemainderImage X X t s original id (continuous_id_of_le finer)
    Function.surjective_id finite
abbrev FiniteBetaRemainderOfRefinementGivesLocalCompactness := @p367_l50

variable {X : Type*} [TopologicalSpace X] [T35Space X]

theorem p372_l55 {G : Set X} (openG : IsOpen G)
    (compact : IsCompact (closure (upsilonMap '' G))) : Pseudocompact (closure G) := by
  by_contra failure
  obtain ⟨U,opened,nonempty,discrete,apart⟩ := problem_10_2_110 failure
  choose V openV trace using fun n => isOpen_induced_iff.mp (opened n)
  let W := fun n => V n ∩ G
  have inhabited (n) : (W n).Nonempty := by
    obtain ⟨x,hit⟩ := nonempty n
    rw [← trace n] at hit
    exact mem_closure_iff.mp x.property (V n) (openV n) hit
  choose x hit using inhabited
  have lift (n) {y : X} (member : y ∈ W n) :
      (⟨y,subset_closure member.2⟩ : closure G) ∈ U n := by
    rw [← trace n]
    exact member.1
  have separate : Pairwise (fun i j => Disjoint (W i) (W j)) :=
    fun i j different => disjoint_left.mpr fun _ left right =>
      disjoint_left.mp (apart different) (lift i left) (lift j right)
  -- Cutting down to G makes the sets open in X. Their local finiteness
  -- holds even at the boundary because U was chosen on the whole closure.
  have finite : LocallyFinite W := by
    intro y
    by_cases member : y ∈ closure G
    · let z : closure G := ⟨y,member⟩
      obtain ⟨N,near,few⟩ := discreteFinite discrete z
      obtain ⟨O,around,inside⟩ := (mem_nhds_subtype _ z N).mp near
      refine ⟨O,around,few.subset ?_⟩
      rintro i ⟨a,inW,inO⟩
      exact ⟨_,lift i inW,inside inO⟩
    · refine ⟨_,isClosed_closure.isOpen_compl.mem_nhds member,(finite_empty.subset ?_)⟩
      rintro i ⟨a,inW,outside⟩
      exact (outside (subset_closure inW.2)).elim
  obtain ⟨f,values⟩ := p212_l14 finite (fun n => (openV n).inter openG) separate hit
    (fun n => (n : ℝ))
  obtain ⟨F,agrees⟩ := upsilonExtends f
  obtain ⟨b,upper⟩ := (compact.image F.continuous).bddAbove
  obtain ⟨n,large⟩ := exists_nat_gt b
  have bound : F (upsilonMap (x n)) ≤ b := upper
    (mem_image_of_mem F (subset_closure (mem_image_of_mem upsilonMap (hit n).2)))
  exact large.not_ge (((congrFun agrees (x n)).trans (values n)).symm.trans_le bound)
abbrev CompactRealcompactificationClosureOfOpenSet := @p372_l55

theorem p372_l58 [LocallyCompactSpace X] {S : Set (Beta X)}
    (outside : S ⊆ (range eta)ᶜ) (dense : (range eta)ᶜ ⊆ closure S) :
    Pseudocompact ↥(range eta ∪ S) := by
  let D := range (eta (X := X)) ∪ S
  have originals : range eta ⊆ D := subset_union_left
  by_contra failure
  obtain ⟨U,opened,nonempty,discrete,_⟩ := problem_10_2_110 (X := ↥D) failure
  let V := fun n => U n ∩ (Subtype.val : D → Beta X) ⁻¹' range eta
  have openV (n) : IsOpen (V n) :=
    (opened n).inter (etaOpen.isOpen_range.preimage continuous_subtype_val)
  have inhabited (n) : (V n).Nonempty := by
    obtain ⟨z,hit⟩ := nonempty n
    obtain ⟨_,inside,x,rfl⟩ := mem_closure_iff.mp (liftDense originals etaDense z) _ (opened n) hit
    exact ⟨_,inside,mem_range_self x⟩
  choose x hit using inhabited
  obtain ⟨bump,peak,supported,bounds⟩ := p212_l12 openV hit
  have finite := discreteFinite discrete
  have limited : LocallyFinite (fun n => Function.support (bump n)) :=
    finite.subset fun n => (supported n).trans inter_subset_left
  let sum : C(D,ℝ) := ⟨fun y => ∑ᶠ n, bump n y,
    continuous_finsum (f := fun n => ⇑(bump n)) (fun n => (bump n).continuous) limited⟩
  let test : C(D,ℝ) := ⟨fun y => min 1 (max 0 (sum y)),
    continuous_const.min (continuous_const.max sum.continuous)⟩
  have bounded : test ∈ BoundedContinuousFunctions D := by
    refine ⟨⟨1,?_⟩,⟨0,?_⟩⟩
    · rintro _ ⟨y,rfl⟩
      exact min_le_left _ _
    · rintro _ ⟨y,rfl⟩
      exact le_min zero_le_one (le_max_left _ _)
  obtain ⟨F,agrees⟩ := intermediateExtension originals test bounded
  -- The extension vanishes on S, hence on the entire remainder. Its
  -- compact level set at one would meet infinitely many members of U.
  have vanishes : closure S ⊆ {z | F z = 0} := by
    apply closure_minimal _ (isClosed_eq F.continuous continuous_const)
    intro z member
    let y : D := ⟨z,Or.inr member⟩
    have zero (n) : bump n y = 0 := by
      by_contra active
      exact outside member (supported n active).2
    exact (congrFun agrees y).trans (by simp [test,sum,zero])
  let K := {z | F z = 1}
  have inside : K ⊆ D := by
    intro z value
    refine originals (Classical.byContradiction fun missing => ?_)
    exact zero_ne_one ((show F z = 0 from vanishes (dense missing)).symm.trans value)
  have compact : IsCompact ((Subtype.val : D → Beta X) ⁻¹' K) := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact inside)]
    exact (isClosed_eq F.continuous (continuous_const (y := (1 : ℝ)))).isCompact
  apply (infinite_univ : (univ : Set ℕ).Infinite)
  refine (finite.finite_nonempty_inter_compact compact).subset fun n _ => ⟨x n,(hit n).1,?_⟩
  have lower : bump n (x n) ≤ sum (x n) :=
    single_le_finsum n (limited.point_finite _) (fun i => (bounds i _).1)
  rw [peak n] at lower
  exact (congrFun agrees (x n)).trans (min_eq_left (lower.trans (le_max_right _ _)))
abbrev DenseRemainderAugmentationPseudocompact := @p372_l58

theorem p372_l85 : ∃ S : Set (Beta RationalCopy), S ⊆ (range eta)ᶜ ∧
    (range eta)ᶜ ⊆ closure S ∧ ¬ Pseudocompact ↥(range eta ∪ S) := by
  haveI : Countable RationalCopy := (countable_range _).to_subtype
  have missing : ¬ Upsilon RationalCopy = univ := by
    intro full
    haveI := problem_8_6_1_pseudo theorem_8_6_3 (problem_8_6_1.mp full)
    exact p104_l51.2 theorem_5_4_11_b
  obtain ⟨z,absent⟩ := not_forall.mp (mt eq_univ_of_forall missing)
  obtain ⟨F,root,nowhere⟩ := remainderZero (X := RationalCopy) (z := z) absent
  let S := (range (eta (X := RationalCopy)))ᶜ ∩ {p | F p ≠ 0}
  have reaches : range eta ⊆ closure S := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨u,new,limit⟩ := problem_8_3_110 x
    have near := limit.eventually ((isOpen_ne_fun F.continuous
      (continuous_const (y := (0 : ℝ)))).mem_nhds (nowhere x))
    exact mem_closure_of_tendsto limit (near.mono fun n nonzero => ⟨new n,nonzero⟩)
  refine ⟨S,inter_subset_left,fun p _ => closure_minimal reaches isClosed_closure (etaDense p),?_⟩
  intro bounded
  let D := range (eta (X := RationalCopy)) ∪ S
  have originals : range eta ⊆ D := subset_union_left
  have real : CEmbedded (Subtype.val : D → Beta RationalCopy) :=
    fun f => intermediateExtension originals f (bounded f)
  obtain ⟨y,zero⟩ := problem_8_5_9 IsEmbedding.subtypeVal
    (denseRange_subtype_val.mpr (Dense.mono originals etaDense)) real (F := F) (y := z) root
  rcases y.property with ⟨x,equal⟩ | member
  · exact nowhere x ((congrArg F equal).trans zero)
  exact member.2 zero
abbrev DenseRemainderAugmentationCanFail := p372_l85

open Cardinal
open scoped Cardinal

-- Separate two points of βℕ by extending their distinguishing coordinate
-- from the selected points. Closedness keeps the boundary out of X.
private theorem largeBoundary {Y : Type} [TopologicalSpace Y] [T35Space Y]
    (failure : ¬ Pseudocompact Y) : 2 ^ 𝔠 ≤ #((range (eta (X := Y)))ᶜ : Set (Beta Y)) := by
  obtain ⟨U,opened,inhabited,discrete,apart⟩ := problem_10_2_110 failure
  choose x hit using inhabited
  have finite := discreteFinite discrete
  have singles : LocallyFinite (fun n => ({x n} : Set Y)) :=
    finite.subset fun n => singleton_subset_iff.mpr (hit n)
  have closed : IsClosed (range x) := by
    rw [← iUnion_singleton_eq_range]
    exact singles.isClosed_iUnion fun _ => isClosed_singleton
  have real : CEmbedded x := by
    intro g
    obtain ⟨G,agrees⟩ := p212_l14 finite opened apart hit g
    exact ⟨G,funext agrees⟩
  let j : C(ℕ,Beta Y) := ⟨eta ∘ x,continuous_of_discreteTopology⟩
  obtain ⟨F,agrees⟩ := lemma_8_3_2 j
  have injective : Function.Injective F := by
    intro z w equal
    apply Subtype.ext
    funext test
    obtain ⟨g,extendsTest⟩ := extendInterval (example_8_5_2_a real) test
    have coordinate : (fun p : Beta ℕ => (F p).val g) = fun p => p.val test := by
      apply etaDense.equalizer
        ((continuous_apply g).comp (continuous_subtype_val.comp F.continuous))
        ((continuous_apply test).comp continuous_subtype_val)
      funext n
      change (F (eta n)).val g = test n
      rw [show F (eta n) = eta (x n) from congrFun agrees n]
      exact congrFun extendsTest n
    exact (congrFun coordinate z).symm.trans
      ((congrArg (fun y : Beta Y => y.val g) equal).trans (congrFun coordinate w))
  let D := (range (eta (X := ℕ)))ᶜ
  let E := (range (eta (X := Y)))ᶜ
  have outside (p : D) : F p.val ∈ E := by
    rintro ⟨y,equal⟩
    have near : eta y ∈ closure (eta '' range x) := by
      rw [← range_comp,← extensionRange F (show F ∘ eta = eta ∘ x from agrees),equal]
      exact mem_range_self _
    have member : y ∈ closure (range x) := by
      rw [etaEmbedding.closure_eq_preimage_closure_image]
      exact near
    obtain ⟨n,rfl⟩ := closed.closure_eq ▸ member
    exact p.property ⟨n,injective ((congrFun agrees n).trans equal)⟩
  have count : #(range (eta (X := ℕ))) < 2 ^ 𝔠 :=
    mk_range_le.trans_lt (by rw [mk_nat]; exact aleph0_lt_continuum.trans (Cardinal.cantor 𝔠))
  have large : 2 ^ 𝔠 ≤ #D := by
    by_contra! small
    have impossible := Cardinal.add_lt_of_lt
      (aleph0_le_continuum.trans (Cardinal.cantor 𝔠).le) count small
    rw [show #(range (eta (X := ℕ))) + #D = 2 ^ 𝔠 from
      (mk_sum_compl _).trans problem_8_3_108] at impossible
    exact lt_irrefl _ impossible
  exact large.trans (mk_le_of_injective (f := fun p : D => (⟨F p.val,outside p⟩ : E))
    fun _ _ same => Subtype.ext (injective (congrArg Subtype.val same)))

-- Passing to the range of the unbounded test avoids assuming the
-- original evaluation map is an embedding.
theorem p373_l09 {Y : Type*} [TopologicalSpace Y]
    (small : #((range (eta (X := Y)))ᶜ : Set (Beta Y)) < 2 ^ 𝔠) : Pseudocompact Y := by
  by_contra failure
  obtain ⟨f,unbounded⟩ := p212_l45 failure
  have escapes : ¬ Pseudocompact (range f) := by
    intro bounded
    obtain ⟨b,upper⟩ := (bounded ⟨Subtype.val,continuous_subtype_val⟩).1
    obtain ⟨y,high⟩ := unbounded b
    exact high.not_ge (upper (mem_range_self (⟨f y,mem_range_self y⟩ : range f)))
  let g : Y → range f := fun y => ⟨f y,mem_range_self y⟩
  let j : C(Y,Beta (range f)) := ⟨eta ∘ g,etaContinuous.comp (f.continuous.subtype_mk _)⟩
  let F := extendCompact j
  have dense : DenseRange j := by
    have onto : Function.Surjective g := by rintro ⟨_,y,rfl⟩; exact ⟨y,rfl⟩
    change DenseRange (eta ∘ g)
    rw [DenseRange,range_comp,onto.range_eq,image_univ]
    exact etaDense
  have covers : (range (eta (X := range f)))ᶜ ⊆ F '' (range eta)ᶜ := by
    intro z outside
    obtain ⟨p,rfl⟩ := ontoOfDense F dense (funext (extendCompact_eta j)) z
    refine ⟨p,?_,rfl⟩
    rintro ⟨y,rfl⟩
    exact outside ⟨g y,(extendCompact_eta j y).symm⟩
  have bound := (largeBoundary escapes).trans (mk_le_mk_of_subset covers)
  have lifted := (Cardinal.lift_le.mpr bound).trans (mk_image_le_lift (f := F)
    (s := (range (eta (X := Y)))ᶜ))
  rw [lift_power,lift_ofNat,lift_continuum,lift_uzero] at lifted
  exact small.not_ge lifted
abbrev SmallStoneCechRemainderForcesPseudocompactness := @p373_l09

end Wilansky.TopologyForAnalysis.Appendix
