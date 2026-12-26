import Wilansky.TopologyForAnalysis.Chapter08.FunctionRings
import Wilansky.TopologyForAnalysis.Chapter08.SeparationTests
import Wilansky.TopologyForAnalysis.Chapter08.Products
import Wilansky.TopologyForAnalysis.Chapter08.RealPowers

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology TopologicalSpace Chapter04 Chapter05
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [T35Space X] [T35Space Y]

private theorem realOnto (real : Realcompact X) :
    Function.Surjective (upsilonMap (X := X)) := by
  intro z
  obtain ⟨x,equal⟩ := (show Upsilon X ⊆ range eta from
    (show Upsilon X = range eta from real).le) z.property
  exact ⟨x,Subtype.ext equal⟩

theorem p183_l27 :
    ∃ D : Set (Beta ℕ), (∀ x : D, IsGδ ({x} : Set D)) ∧
      Nonempty (Beta ℕ ≃ₜ Beta (↥D)) ∧
      ¬ Nonempty (↥(Upsilon (↥D)) ≃ₜ ↥(Upsilon ℕ)) := by
  obtain ⟨D,points,same,different⟩ := problem_8_3_119_note
  exact ⟨D,points,same,fun ⟨change⟩ =>
    different (problem_8_6_107 points IsGδ.singleton change)⟩
abbrev RealcompactificationDistinguishesEqualBetaExamples := p183_l27

theorem problem_8_6_201_sigma_converse :
    letI : TopologicalSpace ℝ := ⊥
    FSigmaSet (range (upsilonMap (X := ℝ))) ∧ ¬ SigmaCompactSpace ℝ := by
  letI : TopologicalSpace ℝ := ⊥
  haveI : DiscreteTopology ℝ := ⟨rfl⟩
  have real : Realcompact ℝ := problem_8_6_111 Cardinal.mk_real.le
  rw [(realOnto real).range_eq]
  exact ⟨⟨{univ},countable_singleton _,by rintro _ rfl; exact isClosed_univ,
    sUnion_singleton _⟩,example_8_1_4_discrete⟩
abbrev ClosedRealcompactCopyNeedNotBeSigmaCompact := problem_8_6_201_sigma_converse

theorem problem_8_6_201_ring [FirstCountableTopology X] [FirstCountableTopology Y]
    (classification : ∀ (K : Type u) (L : Type v) [TopologicalSpace K] [TopologicalSpace L]
      [T35Space K] [T35Space L], Realcompact K → Realcompact L →
      (C(K,ℝ) ≃+* C(L,ℝ)) → Nonempty (K ≃ₜ L))
    (iso : C(X,ℝ) ≃+* C(Y,ℝ)) : Nonempty (X ≃ₜ Y) :=
  problem_8_6_108 IsGδ.singleton IsGδ.singleton classification iso
abbrev FirstCountableRecoveryFromAllRealTests := @problem_8_6_201_ring

private theorem punctureRealModel {z : Beta ℕ} (outside : z ∉ range eta) :
    let D : Set (Beta ℕ) := {z}ᶜ
    EquivalentOver (Subtype.val : D → Beta ℕ) upsilonMap := by
  intro D
  have inside : range eta ⊆ D := by rintro _ hit equal; exact outside (equal ▸ hit)
  obtain ⟨change,agrees⟩ := (example_8_5_3 inside).2.2
  have bounded : Pseudocompact D := by
    apply problem_8_6_121_b.mpr
    rintro A subset ⟨f,zeros⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro p member
    have only {q : Beta ℕ} (hit : change q ∈ A) : q = z := by
      by_contra different
      exact subset hit ⟨⟨q,different⟩,(congrFun agrees ⟨q,different⟩).symm⟩
    have preimage : change ⁻¹' A = {z} := by
      have same := only (q := change.symm p) (by simpa using member)
      refine Subset.antisymm (fun q hit => only hit) (singleton_subset_iff.mpr ?_)
      rw [← same,mem_preimage,change.apply_symm_apply]; exact member
    apply problem_8_3_112 outside
    rw [← preimage,zeros]
    exact ((IsGδ.singleton (0 : ℝ)).preimage f.continuous).preimage change.continuous
  have full : Upsilon (↥D) = univ := problem_8_6_1.mpr bounded
  let includeAll := (Homeomorph.setCongr full).trans (Homeomorph.Set.univ _)
  refine ⟨change.trans includeAll.symm,funext fun x => ?_⟩
  apply includeAll.injective
  exact (includeAll.apply_symm_apply _).trans (congrFun agrees x)

theorem problem_8_6_201_one {z : Beta ℕ} (outside : z ∉ range eta) :
    let D : Set (Beta ℕ) := {z}ᶜ
    LocallyCompactSpace D ∧ T2Space D ∧
      EquivalentOver (upsilonMap (X := ↥D)) ((↑) : D → OnePoint D) := by
  intro D
  have inside : range eta ⊆ D := by rintro _ hit equal; exact outside (equal ▸ hit)
  obtain ⟨toReal,realAgrees⟩ := punctureRealModel outside
  obtain ⟨toBeta,betaAgrees⟩ := (example_8_5_3 inside).2.2
  obtain ⟨localSpace,hausdorff,h,fixes⟩ := problem_8_5_8 outside
  refine ⟨localSpace,hausdorff,(toReal.symm.trans toBeta).trans h,funext fun x => ?_⟩
  have inverse : toReal.symm (upsilonMap x) = x.val :=
    (congrArg toReal.symm (congrFun realAgrees x).symm).trans (toReal.symm_apply_apply _)
  exact (congrArg h ((congrArg toBeta inverse).trans (congrFun betaAgrees x))).trans
    (congrFun fixes x)
abbrev PuncturedBetaHasOnePointRealcompactification := @problem_8_6_201_one

def realProduct : X × Y → ↥(Upsilon X) × ↥(Upsilon Y) := Prod.map upsilonMap upsilonMap

theorem problem_8_6_201_naturals : CEmbedded (realProduct (X := ℕ) (Y := ℕ)) := by
  have onto := realOnto (show Realcompact ℕ from theorem_8_6_3)
  have homeo : IsHomeomorph (realProduct (X := ℕ) (Y := ℕ)) :=
    isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨upsilonEmbedding.prodMap upsilonEmbedding,onto.prodMap onto⟩
  let h := homeo.homeomorph _
  exact fun f => ⟨⟨f ∘ h.symm,f.continuous.comp h.symm.continuous⟩,
    funext fun x => congrArg f (h.symm_apply_apply x)⟩
abbrev NaturalSquareDoesExtendToProductOfRealcompactifications := problem_8_6_201_naturals

private theorem realPair (left : Realcompact X) (right : Realcompact Y) : Realcompact (X × Y) := by
  obtain ⟨first,a⟩ := extendFromUpsilon left (⟨Prod.fst,continuous_fst⟩ : C(X × Y,X))
  obtain ⟨second,b⟩ := extendFromUpsilon right (⟨Prod.snd,continuous_snd⟩ : C(X × Y,Y))
  exact realcompactFromInverse ⟨fun z => (first z,second z),first.continuous.prodMk second.continuous⟩
    (fun p => Prod.ext (congrFun a p) (congrFun b p))

theorem problem_8_6_201_comparison :
    ∃ h : C(↥(Upsilon (X × Y)),↥(Upsilon X) × ↥(Upsilon Y)),
      DenseRange h ∧ h ∘ upsilonMap = realProduct ∧
      ∀ g : C(↥(Upsilon (X × Y)),↥(Upsilon X) × ↥(Upsilon Y)),
        g ∘ upsilonMap = realProduct → g = h := by
  obtain ⟨h,agrees⟩ := extendFromUpsilon (realPair theorem_8_6_1 theorem_8_6_1)
    (⟨realProduct,upsilonContinuous.prodMap upsilonContinuous⟩ :
      C(X × Y,↥(Upsilon X) × ↥(Upsilon Y)))
  refine ⟨h,?_,agrees,fun g also => ContinuousMap.ext (congrFun
    (upsilonDense.equalizer g.continuous h.continuous (also.trans agrees.symm)))⟩
  have dense : DenseRange (h ∘ upsilonMap) := by
    rw [agrees]; exact upsilonDense.prodMap upsilonDense
  exact fun z => closure_mono (range_comp_subset_range upsilonMap h) (dense z)
abbrev CanonicalRealProductComparisonHasDenseRange := @problem_8_6_201_comparison

theorem problem_8_6_201_slice (real : Realcompact X ∨ Realcompact Y)
    (h : C(↥(Upsilon (X × Y)),↥(Upsilon X) × ↥(Upsilon Y)))
    (agrees : h ∘ upsilonMap = realProduct) : Function.Surjective h := by
  rintro ⟨a,b⟩
  rcases real with left | right
  · obtain ⟨x,rfl⟩ := realOnto left a
    let row : C(Y,↥(Upsilon (X × Y))) :=
      ⟨fun y => upsilonMap (x,y),upsilonContinuous.comp (continuous_const.prodMk continuous_id)⟩
    obtain ⟨lift,fixes⟩ := extendFromUpsilon theorem_8_6_1 row
    have equality : h ∘ lift = fun t => (upsilonMap x,t) :=
      upsilonDense.equalizer (h.continuous.comp lift.continuous)
        (continuous_const.prodMk continuous_id)
        (funext fun y => (congrArg h (congrFun fixes y)).trans (congrFun agrees (x,y)))
    exact ⟨lift b,congrFun equality b⟩
  · obtain ⟨y,rfl⟩ := realOnto right b
    let column : C(X,↥(Upsilon (X × Y))) :=
      ⟨fun x => upsilonMap (x,y),upsilonContinuous.comp (continuous_id.prodMk continuous_const)⟩
    obtain ⟨lift,fixes⟩ := extendFromUpsilon theorem_8_6_1 column
    have equality : h ∘ lift = fun t => (t,upsilonMap y) :=
      upsilonDense.equalizer (h.continuous.comp lift.continuous)
        (continuous_id.prodMk continuous_const)
        (funext fun x => (congrArg h (congrFun fixes x)).trans (congrFun agrees (x,y)))
    exact ⟨lift a,congrFun equality a⟩
abbrev RealProductComparisonOntoWithOneRealcompactFactor := @problem_8_6_201_slice

theorem problem_8_6_201_criterion :
    EquivalentOver (realProduct (X := X) (Y := Y)) upsilonMap ↔
      CEmbedded (realProduct (X := X) (Y := Y)) := by
  refine ⟨?_,problem_8_6_103 (realPair theorem_8_6_1 theorem_8_6_1)
    (upsilonEmbedding.prodMap upsilonEmbedding) (upsilonDense.prodMap upsilonDense)⟩
  rintro ⟨h,commutes⟩ f
  obtain ⟨F,agrees⟩ := upsilonExtends f
  exact ⟨⟨F ∘ h,F.continuous.comp h.continuous⟩,funext fun p =>
    (congrArg F (congrFun commutes p)).trans (congrFun agrees p)⟩
abbrev RealProductEquivalenceExactlyRealExtension := @problem_8_6_201_criterion

theorem problem_8_6_201_strict {z : Beta ℕ} (outside : z ∉ range eta) :
    let D : Set (Beta ℕ) := {z}ᶜ
    ¬ EquivalentOver (realProduct (X := ↥D) (Y := ↥(AddedNaturalPoint z))) upsilonMap := by
  classical
  intro D equivalent
  let A := AddedNaturalPoint z
  let diagonal := {p : D × A | p.1.val = p.2.val}
  have clopen : IsClopen diagonal := by
    refine ⟨isClosed_eq (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd),isOpen_iff_mem_nhds.mpr ?_⟩
    intro p same
    have equal : p.1.val = p.2.val := same
    obtain special | ⟨n,hit⟩ := p.2.property
    · exact (p.1.property (equal.trans special)).elim
    have opened := problem_8_3_107 n
    exact Filter.mem_of_superset (Filter.inter_mem
      ((opened.preimage (continuous_subtype_val.comp continuous_fst)).mem_nhds
        (show p.1.val = eta n from equal.trans hit.symm))
      ((opened.preimage (continuous_subtype_val.comp continuous_snd)).mem_nhds
        (show p.2.val = eta n from hit.symm))) fun q member =>
          (show q.1.val = eta n from member.1).trans (show q.2.val = eta n from member.2).symm
  let test : C(D × A,ℝ) := ⟨diagonal.indicator (fun _ => 1),
    clopen.continuous_indicator continuous_const⟩
  obtain ⟨F,agrees⟩ := problem_8_6_201_criterion.mp equivalent test
  obtain ⟨change,fixes⟩ := punctureRealModel outside
  let G : C(Beta ℕ × A,ℝ) := ⟨fun p => F (change p.1,upsilonMap p.2),
    F.continuous.comp (change.continuous.prodMap upsilonContinuous)⟩
  have original (x : D) (y : A) : G (x.val,y) = test (x,y) := by
    change F (change x.val,upsilonMap y) = _
    rw [show change x.val = upsilonMap x from congrFun fixes x]
    exact congrFun agrees (x,y)
  have along : ∀ y : A, G (y.val,y) = 1 := by
    intro y
    have dense : DenseRange (naturalIn z) := liftDense (subset_insert z _) etaDense
    apply dense.induction_on y (p := fun t => G (t.val,t) = 1)
      (isClosed_eq (G.continuous.comp (continuous_subtype_val.prodMk continuous_id)) continuous_const)
    intro n
    let x : D := ⟨eta n,fun same => outside ⟨n,same⟩⟩
    change G (x.val,naturalIn z n) = 1
    rw [original]
    exact indicator_of_mem (show (x,naturalIn z n) ∈ diagonal from rfl) (fun _ => (1 : ℝ))
  have across : G (z,added z) = 0 := by
    apply (etaDense (X := ℕ)).induction_on z (p := fun t => G (t,added z) = 0)
      (isClosed_eq (G.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const)
    intro n
    let x : D := ⟨eta n,fun same => outside ⟨n,same⟩⟩
    change G (x.val,added z) = 0
    rw [original]
    exact indicator_of_notMem (show (x,added z) ∉ diagonal from x.property) (fun _ => (1 : ℝ))
  exact zero_ne_one (across.symm.trans (along (added z)))
abbrev RealProductComparisonNeedNotBeEquivalence := @problem_8_6_201_strict

theorem p178_l66_counterexample :
    EquivalentOver eta (productMap (X := ℕ) (Y := Unit)) ∧ ¬ Pseudocompact (ℕ × Unit) := by
  refine ⟨problem_8_5_106.mpr ?_,fun bounded => ?_⟩
  · intro f bounds
    let g : C(ℕ,ℝ) := ⟨fun n => f (n,()),continuous_of_discreteTopology⟩
    have subset : range g ⊆ range f := by rintro _ ⟨n,rfl⟩; exact ⟨(n,()),rfl⟩
    obtain ⟨G,agrees⟩ := problem_8_3_1 g ⟨bounds.1.mono subset,bounds.2.mono subset⟩
    exact ⟨⟨fun p => G p.1,G.continuous.comp continuous_fst⟩,funext fun ⟨n,()⟩ => congrFun agrees n⟩
  · let test : C(ℕ × Unit,ℝ) := ⟨fun p => p.1,continuous_of_discreteTopology⟩
    obtain ⟨bound,upper⟩ := (bounded test).1
    obtain ⟨n,large⟩ := exists_nat_gt bound
    exact large.not_ge (upper (mem_range_self (f := test) (n,())))
abbrev SingletonFactorInvalidatesUnrestrictedProductCriterion := p178_l66_counterexample

end Wilansky.TopologyForAnalysis.Chapter08
