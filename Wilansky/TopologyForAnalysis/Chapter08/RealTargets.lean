import Wilansky.TopologyForAnalysis.Chapter08.ZeroFamilies

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology OnePoint Chapter04
universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {e : X → Y}

def p182_l21 (e : X → Y) :=
  ∀ (K : Type w) [TopologicalSpace K] [T35Space K], Realcompact K →
    ∀ f : C(X,K), ∃ F : C(Y,K), F ∘ e = f
abbrev RKEmbedded := @p182_l21.{u,v,w}

theorem p182_l23 (targets : RKEmbedded.{u,v,0} e) : CEmbedded e :=
  targets ℝ problem_8_6_2
abbrev RealcompactExtensionImpliesRealExtension := @p182_l23

theorem theorem_8_6_4 [T35Space Y] (embedding : IsEmbedding e)
    (dense : DenseRange e) (real : CEmbedded e) : RKEmbedded.{u,v,w} e := by
  intro K top separated finite f
  let included : C(X,Beta K) := ⟨eta ∘ f,etaContinuous.comp f.continuous⟩
  obtain ⟨F,agrees⟩ := theorem_8_5_1 embedding dense (example_8_5_2_a real) (Beta K) included
  have inside (y : Y) : F y ∈ range eta := by
    rw [← show Upsilon K = range eta from finite]
    intro test
    obtain ⟨H,extendsTest⟩ := real (test.comp f)
    have equality : ExtendedRealTest test ∘ F = ((↑) : ℝ → OnePoint ℝ) ∘ H := by
      apply dense.equalizer ((ExtendedRealTest test).continuous.comp F.continuous)
        (continuous_coe.comp H.continuous)
      funext x
      have hit : F (e x) = eta (f x) := congrFun agrees x
      simp only [Function.comp_apply,hit,testAtOriginal]
      exact congrArg _ (congrFun extendsTest x).symm
    exact fun infinity => coe_ne_infty _ ((congrFun equality y).symm.trans infinity)
  obtain ⟨G,values⟩ := liftThrough etaEmbedding F inside
  exact ⟨G,funext fun x => etaEmbedding.injective ((values _).trans (congrFun agrees x))⟩
abbrev DenseRealExtensionExtendsRealcompactTargets := @theorem_8_6_4

theorem realcompactFromInverse [T35Space X] (inverse : C(↥(Upsilon X),X))
    (fixes : ∀ x, inverse (upsilonMap x) = x) : Realcompact X := by
  have equality : upsilonMap ∘ inverse = id :=
    upsilonDense.equalizer (upsilonContinuous.comp inverse.continuous) continuous_id
      (funext fun x => congrArg upsilonMap (fixes x))
  exact Subset.antisymm (fun z finite =>
    ⟨inverse ⟨z,finite⟩,congrArg Subtype.val (congrFun equality ⟨z,finite⟩)⟩) p180_l43

theorem extendFromUpsilon [T35Space X] [T35Space Y] (real : Realcompact Y)
    (f : C(X,Y)) : ∃ F : C(↥(Upsilon X),Y), F ∘ upsilonMap = f :=
  theorem_8_6_4 upsilonEmbedding upsilonDense upsilonExtends Y real f

theorem lemma_8_6_3 [T35Space X] [T35Space Y] (real : Realcompact Y)
    (i : C(X,Y)) (r : C(Y,X)) (fixes : ∀ x, r (i x) = x) : Realcompact X := by
  obtain ⟨I,agrees⟩ := extendFromUpsilon real i
  exact realcompactFromInverse (r.comp I) (fun x => (congrArg r (congrFun agrees x)).trans (fixes x))
abbrev RealcompactRetracts := @lemma_8_6_3

theorem theorem_8_6_5 {ι : Type*} {A : ι → Type u} [∀ i, TopologicalSpace (A i)]
    [∀ i, T35Space (A i)] (real : ∀ i, Realcompact (A i)) : Realcompact (∀ i, A i) := by
  choose projection agrees using fun i => extendFromUpsilon (real i)
    (⟨fun x => x i,continuous_apply i⟩ : C((∀ i, A i),A i))
  exact realcompactFromInverse
    ⟨fun y i => projection i y,continuous_pi fun i => (projection i).continuous⟩
    (fun x => funext fun i => congrFun (agrees i) x)
abbrev ProductsOfRealcompactSpaces := @theorem_8_6_5

theorem problem_8_6_8 : Realcompact (ℝ → ℕ) ∧ ¬ NormalSpace (ℝ → ℕ) :=
  ⟨theorem_8_6_5 (fun _ => theorem_8_6_3),Chapter06.problem_6_7_202⟩
abbrev RealcompactNonnormalNaturalPower := problem_8_6_8

theorem problem_8_6_6 : CEmbedded (Subtype.val : endpoints → unitInterval) ∧
    ¬ Dense endpoints ∧ ¬ RKEmbedded.{0,0,0} (Subtype.val : endpoints → unitInterval) :=
  ⟨problem_8_5_6.1,problem_8_5_5.2.2,fun targets =>
    problem_8_5_6.2 (fun K _ _ _ => targets K p180_l53)⟩
abbrev DensityNeededForRealcompactTargets := problem_8_6_6

theorem problem_8_6_101 (targets : RKEmbedded.{u,v,w} e) : KEmbedded.{u,v,w} e :=
  fun K _ _ _ => targets K p180_l53
abbrev RealcompactTargetsIncludeCompactTargets := @problem_8_6_101

theorem problem_8_6_101_converse : KEmbedded.{0,0,0} (eta (X := ℝ)) ∧
    ¬ RKEmbedded.{0,0,0} (eta (X := ℝ)) :=
  ⟨fun _ _ _ _ => lemma_8_3_2,fun targets => example_8_5_2_c.2 (p182_l23 targets)⟩
abbrev CompactTargetsDoNotSufficeForRealcompactTargets := problem_8_6_101_converse

theorem problem_8_6_102 {ι : Type*} {A : ι → Type u} [∀ i, TopologicalSpace (A i)]
    [∀ i, T2Space (A i)] [∀ i, CompactSpace (A i)] : CompactSpace (∀ i, A i) := by
  choose projection agrees using fun i => lemma_8_3_2
    (⟨fun x => x i,continuous_apply i⟩ : C((∀ i, A i),A i))
  let r : Beta (∀ i, A i) → (∀ i, A i) := fun y i => projection i y
  have onto : Function.Surjective r := fun x => ⟨eta x,funext fun i => congrFun (agrees i) x⟩
  exact onto.compactSpace (continuous_pi fun i => (projection i).continuous)
abbrev HausdorffProductViaBetaProjections := @problem_8_6_102

theorem problem_8_6_103 [T35Space X] [T35Space Y] (real : Realcompact Y)
    (embedding : IsEmbedding e) (dense : DenseRange e) (extension : CEmbedded e) :
    EquivalentOver e upsilonMap := by
  obtain ⟨forward,agrees⟩ := theorem_8_6_4 embedding dense extension _ theorem_8_6_1
    (⟨upsilonMap,upsilonContinuous⟩ : C(X,↥(Upsilon X)))
  obtain ⟨back,returns⟩ := extendFromUpsilon real (⟨e,embedding.continuous⟩ : C(X,Y))
  exact equivalentFromDense dense upsilonDense forward back agrees returns
abbrev UniqueDenseRealcompactRealExtension := @problem_8_6_103

theorem problem_8_6_110 [T35Space Y] (real : Realcompact Y) {D : Set Y}
    (closed : IsClosed D) : Realcompact D := by
  obtain ⟨F,agrees⟩ := extendFromUpsilon real (⟨Subtype.val,continuous_subtype_val⟩ : C(D,Y))
  have inside (z : Upsilon D) : F z ∈ D := upsilonDense.induction_on z
    (closed.preimage F.continuous) (fun x => by
      rw [show F (upsilonMap x) = x.val from congrFun agrees x]; exact x.property)
  exact realcompactFromInverse ⟨fun z => ⟨F z,inside z⟩,F.continuous.subtype_mk _⟩
    (fun x => Subtype.ext (congrFun agrees x))
abbrev ClosedSubspacesOfRealcompactSpaces := @problem_8_6_110

-- `[Nonempty ι]` added because of Errata Wilansky-048.
theorem problem_8_6_109_nonempty [T35Space Y] {ι : Type*} [Nonempty ι]
    (D : ι → Set Y) (real : ∀ i, Realcompact (D i)) : Realcompact (↥(⋂ i, D i)) := by
  let A := ⋂ i, D i
  let incl (i : ι) : C(A,D i) := ⟨Set.inclusion (iInter_subset D i),continuous_subtype_val.subtype_mk _⟩
  choose F agrees using fun i => extendFromUpsilon (real i) (incl i)
  let extend (i : ι) : C(↥(Upsilon A),Y) := ⟨fun z => F i z,continuous_subtype_val.comp (F i).continuous⟩
  have same (i j : ι) : (extend i : ↥(Upsilon A) → Y) = extend j := by
    apply upsilonDense.equalizer (extend i).continuous (extend j).continuous
    exact funext fun x => (congrArg Subtype.val (congrFun (agrees i) x)).trans
      (congrArg Subtype.val (congrFun (agrees j) x)).symm
  let j := Classical.arbitrary ι
  have inside (z : Upsilon A) : extend j z ∈ A := mem_iInter.mpr fun i =>
    by rw [same j i]; exact (F i z).property
  exact realcompactFromInverse ⟨fun z => ⟨_,inside z⟩,(extend j).continuous.subtype_mk _⟩
    (fun x => Subtype.ext (congrArg (Subtype.val : D j → Y) (congrFun (agrees j) x)))
abbrev NonemptyIntersectionsOfRealcompactSpaces := @problem_8_6_109_nonempty

end Wilansky.TopologyForAnalysis.Chapter08
