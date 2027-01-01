import Laures.ABasicCourseInTopology.Chapter08.Sheets

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Set Topology Chapter02
variable {X Y B D T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace D] [TopologicalSpace T]

theorem remark_8_1_4 {p : C(X,B)} (coveringMap : Covering p) (g : C(T,B)) :
    Covering (BaseChange p g) := by
  intro t
  obtain ⟨_,_,U,centerInDomain,openDomain,chart,chartOverBase⟩ := p162_l23 coveringMap (g t)
  let V := g ⁻¹' U
  let forgetParameter : ↥((BaseChange p g) ⁻¹' V) → ↥(p ⁻¹' U) :=
    fun z => ⟨z.val.val.2,by rw [mem_preimage,← z.val.property]; exact z.property⟩
  let baseMap : V → U := fun v => ⟨_,v.property⟩
  let pullbackSection (y : V × Fiber p (g t)) := chart.symm (baseMap y.1,y.2)
  have projectsToParameter (y : V × Fiber p (g t)) : g y.1.val = p (pullbackSection y).val := by
    rw [← chartOverBase]; simp [pullbackSection,baseMap]
  let pullbackChart : ↥((BaseChange p g) ⁻¹' V) ≃ₜ V × Fiber p (g t) := {
    toFun := fun z => (⟨z.val.val.1,z.property⟩,(chart (forgetParameter z)).2)
    invFun := fun y => ⟨⟨(y.1.val,(pullbackSection y).val),projectsToParameter y⟩,y.1.property⟩
    left_inv := fun z => by
      have chartCoordinates : (baseMap ⟨z.val.val.1,z.property⟩,(chart (forgetParameter z)).2) = chart (forgetParameter z) :=
        Prod.ext (Subtype.ext (z.val.property.trans (chartOverBase (forgetParameter z)).symm)) rfl
      exact Subtype.ext (Subtype.ext (Prod.ext rfl (congrArg Subtype.val
        ((congrArg chart.symm chartCoordinates).trans (chart.symm_apply_apply _)))))
    right_inv := fun y => by
      apply Prod.ext
      · rfl
      · have coordinates := congrArg Prod.snd (chart.apply_symm_apply (baseMap y.1, y.2))
        exact coordinates
    continuous_toFun := by unfold forgetParameter; fun_prop
    continuous_invFun := by unfold pullbackSection baseMap; fun_prop }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Fiber p (g t))
    ⟨(coveringMap _).1,V,centerInDomain,openDomain.preimage g.continuous,
      (openDomain.preimage g.continuous).preimage (BaseChange p g).continuous,pullbackChart,fun _ => rfl⟩
abbrev PullbackCovering := @remark_8_1_4

def p164_l19 (g : C(T,B)) (F : Type*) [TopologicalSpace F] :
    FiberProduct g (⟨Prod.fst,continuous_fst⟩ : C(B × F,B)) ≃ₜ T × F where
  toFun z := (z.val.1,z.val.2.2)
  invFun z := ⟨(z.1,g z.1,z.2),rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl (Prod.ext z.property rfl))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
abbrev PullbackOfProduct := @p164_l19

-- The trivialising neighbourhood is the smaller one because of Errata Laures-021.
theorem theorem_8_1_5 {p : X → B} {f : B → D} (coveringMap : Covering p) (outerCovering : Covering f)
    (finiteFibers : ∀ d, Finite (Fiber f d)) : Covering (f ∘ p) := by
  intro d
  obtain ⟨V,centerInDomain,openDomain,⟨sheets⟩⟩ := sheetsAt outerCovering d
  letI := finiteFibers d
  let sheetCenter (i : Fiber f d) := sheets.branch i ⟨d,centerInDomain⟩
  choose U centerInPatch openPatches localCharts using fun i => sheetsAt coveringMap (sheetCenter i)
  let innerSheets (i) := (localCharts i).some
  let commonDomain := ⋂ i, sheets.branch i ⁻¹' U i
  have openIntersection : IsOpen commonDomain := isOpen_iInter_of_finite fun i => (openPatches i).preimage (sheets.continuousBranch i)
  let commonImage := (Subtype.val : V → D) '' commonDomain
  have openImage : IsOpen commonImage := openDomain.isOpenMap_subtype_val _ openIntersection
  have centerInImage : d ∈ commonImage := ⟨⟨d,centerInDomain⟩,mem_iInter.mpr centerInPatch,rfl⟩
  let inclusion : commonImage → V := fun a => ⟨a.val,by obtain ⟨v,_,e⟩ := a.property; rw [← e]; exact v.property⟩
  have inIntersection (a) : inclusion a ∈ commonDomain := by
    obtain ⟨v,inCommonDomain,representsPoint⟩ := a.property
    rw [show inclusion a = v from Subtype.ext representsPoint.symm]
    exact inCommonDomain
  let restrictedBranch (i) : commonImage → U i := fun a => ⟨sheets.branch i (inclusion a),mem_iInter.mp (inIntersection a) i⟩
  have continuousBranch (i) : Continuous (restrictedBranch i) := ((sheets.continuousBranch i).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  let sheetLabels := Σ i, Fiber p (sheetCenter i)
  let compositeBranch (l : sheetLabels) (a : commonImage) := (innerSheets l.1).branch l.2 (restrictedBranch l.1 a)
  have over (l : sheetLabels) (a : commonImage) : (f ∘ p) (compositeBranch l a) = a.val := by
    unfold compositeBranch; rw [Function.comp_apply,(innerSheets _).over]; exact sheets.over _ _
  have continuousComposite (l : sheetLabels) : Continuous (compositeBranch l) := ((innerSheets l.1).continuousBranch _).comp (continuousBranch _)
  have openComposite (l : sheetLabels) : IsOpenMap (compositeBranch l) := by
    apply ((outerCovering.isLocalHomeomorph.comp coveringMap.isLocalHomeomorph).isOpenEmbedding_of_comp
      _ (continuousComposite l)).isOpenMap
    rw [show (f ∘ p) ∘ compositeBranch l = Subtype.val from funext (over l)]
    exact openImage.isOpenEmbedding_subtypeVal
  suffices localCharts : Nonempty (Sheets (f ∘ p) commonImage sheetLabels) from
    localCharts.some.even openImage (outerCovering.continuous.comp coveringMap.continuous) centerInImage
  refine ⟨⟨compositeBranch,continuousComposite,openComposite,over,?_⟩⟩
  intro x a overPoint
  obtain ⟨i,outerValue,outerUnique⟩ := sheets.unique (p x) (inclusion a) overPoint
  obtain ⟨l,innerValue,innerUnique⟩ := (innerSheets i).unique x (restrictedBranch i a) outerValue.symm
  refine ⟨⟨i,l⟩,innerValue,?_⟩
  rintro ⟨i',l'⟩ sameValue
  have sameOuterLabel : i' = i := outerUnique i'
    (((innerSheets i').over l' (restrictedBranch i' a)).symm.trans (congrArg p sameValue))
  subst i'
  exact congrArg (Sigma.mk i) (innerUnique l' sameValue)
abbrev TransferAlongFiniteCover := @theorem_8_1_5

abbrev definition_8_1_6 (p : X → B) (f : B → D) := f ∘ p
abbrev Transfer := @definition_8_1_6

theorem p165_l08 : Covering (id : Bool → Bool) ∧ Covering (fun _ : Bool => ()) ∧
    ∀ u : Unit, Finite (Fiber (fun _ : Bool => ()) u) ∧
    Nat.card (Fiber (id : Bool → Bool) true) ≠
      Nat.card (Fiber (Transfer (id : Bool → Bool) (fun _ => ())) u) := by
  refine ⟨IsCoveringMap.of_discreteTopology _,IsCoveringMap.of_discreteTopology _,?_⟩
  rintro ⟨⟩
  let fiberEquivalence : Fiber (Transfer (id : Bool → Bool) (fun _ => ())) () ≃ Bool :=
    ⟨Subtype.val,fun x => ⟨x,rfl⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_congr fiberEquivalence]
  change Nat.card ↥({true} : Set Bool) ≠ _
  simp
abbrev TransferChangesDegree := p165_l08

theorem remark_8_1_7_prod {p : X → B} {q : Y → D} (coveringMap : Covering p) (secondCovering : Covering q) :
    Covering (Prod.map p q) := by
  rintro ⟨b,d⟩
  obtain ⟨U,baseInDomain,openDomain,⟨sheets⟩⟩ := sheetsAt coveringMap b
  obtain ⟨V,secondCenter,openSecondDomain,⟨secondSheets⟩⟩ := sheetsAt secondCovering d
  let productChart := Homeomorph.Set.prod U V
  let productSheets : Sheets (Prod.map p q) (U ×ˢ V) (Fiber p b × Fiber q d) := {
    branch := fun i => Prod.map (sheets.branch i.1) (secondSheets.branch i.2) ∘ productChart
    continuousBranch := fun i => ((sheets.continuousBranch _).prodMap (secondSheets.continuousBranch _)).comp productChart.continuous
    openBranch := fun i => ((sheets.openBranch _).prodMap (secondSheets.openBranch _)).comp productChart.isOpenMap
    over := fun i u => Prod.ext (sheets.over _ (productChart u).1) (secondSheets.over _ (productChart u).2)
    unique := fun x u overBase => by
      obtain ⟨i,leftValue,leftUnique⟩ := sheets.unique x.1 (productChart u).1 (congrArg Prod.fst overBase)
      obtain ⟨j,rightValue,rightUnique⟩ := secondSheets.unique x.2 (productChart u).2 (congrArg Prod.snd overBase)
      exact ⟨(i,j),Prod.ext leftValue rightValue,fun k sameValue =>
        Prod.ext (leftUnique _ (congrArg Prod.fst sameValue)) (rightUnique _ (congrArg Prod.snd sameValue))⟩ }
  exact productSheets.even (openDomain.prod openSecondDomain) (coveringMap.continuous.prodMap secondCovering.continuous) ⟨baseInDomain,secondCenter⟩
abbrev ProductCovering := @remark_8_1_7_prod

private theorem evenlyCoveredImage {p : X → B} {q : Y → D} (coveringMap : Covering p) (continuousTarget : Continuous q)
    {i : X → Y} {j : B → D} (sourceEmbedding : IsOpenEmbedding i) (baseEmbedding : IsOpenEmbedding j)
    (commutes : ∀ x, q (i x) = j (p x)) (saturated : ∀ y b, q y = j b → y ∈ range i) (b : B) :
    IsEvenlyCovered q (j b) (Fiber q (j b)) := by
  obtain ⟨U,baseInDomain,openDomain,⟨sheets⟩⟩ := sheetsAt coveringMap b
  let imageChart := baseEmbedding.toIsEmbedding.homeomorphImage U
  let imageSheets : Sheets q (j '' U) (Fiber p b) := {
    branch := fun a => i ∘ sheets.branch a ∘ imageChart.symm
    continuousBranch := fun a => sourceEmbedding.continuous.comp ((sheets.continuousBranch a).comp imageChart.symm.continuous)
    openBranch := fun a => sourceEmbedding.isOpenMap.comp ((sheets.openBranch a).comp imageChart.symm.isOpenMap)
    over := fun a u => by
      simp only [Function.comp_apply,commutes,sheets.over]
      exact congrArg Subtype.val (imageChart.apply_symm_apply u)
    unique := fun y u overBase => by
      obtain ⟨v,rfl⟩ := imageChart.surjective u
      obtain ⟨x,rfl⟩ := saturated y v.val overBase
      obtain ⟨a,branchValue,uniqueBranch⟩ := sheets.unique x v (baseEmbedding.injective ((commutes x).symm.trans overBase))
      simp only [Function.comp_apply,imageChart.symm_apply_apply,sourceEmbedding.injective.eq_iff]
      exact ⟨a,branchValue,uniqueBranch⟩ }
  exact imageSheets.even (baseEmbedding.isOpenMap U openDomain) continuousTarget (mem_image_of_mem j baseInDomain)

theorem remark_8_1_7_sum {p : X → B} {q : Y → D} (coveringMap : Covering p) (secondCovering : Covering q) :
    Covering (Sum.map p q) := by
  have continuousSum := coveringMap.continuous.sumMap secondCovering.continuous
  rintro (b|d)
  · apply evenlyCoveredImage coveringMap continuousSum .inl .inl (fun _ => rfl) _ b
    rintro (x|y) _ mapsLeft
    · exact ⟨x,rfl⟩
    · cases mapsLeft
  · apply evenlyCoveredImage secondCovering continuousSum .inr .inr (fun _ => rfl) _ d
    rintro (x|y) _ mapsRight
    · cases mapsRight
    · exact ⟨y,rfl⟩
abbrev SumCovering := @remark_8_1_7_sum

end Laures.ABasicCourseInTopology.Chapter08
