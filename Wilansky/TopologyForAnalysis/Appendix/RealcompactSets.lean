import Wilansky.TopologyForAnalysis.Chapter08.RealPowers
import Mathlib.MeasureTheory.MeasurableSpace.Defs

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology Chapter04 Chapter08
variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]

private theorem allOriginal [T35Space X] (points : ∀ z : Upsilon X, z ∈ range upsilonMap) :
    Realcompact X := by
  refine Subset.antisymm (fun z finite => ?_) p180_l43
  obtain ⟨x,equal⟩ := points ⟨z,finite⟩
  exact ⟨x,congrArg Subtype.val equal⟩

private theorem originalInDelta [T35Space X] {z : Upsilon X} {G : Set (↥(Upsilon X))}
    (delta : IsGδ G) (hit : z ∈ G) : ∃ x : X, upsilonMap x ∈ G := by
  obtain ⟨f,zero,inside⟩ := zeroInsideGDelta hit delta
  obtain ⟨x,root⟩ := problem_8_5_9 upsilonEmbedding upsilonDense upsilonExtends
    (F := f) (y := z) zero
  exact ⟨x,inside _ root⟩

-- A Baire set and its complement are both unions of Gδ sets, not necessarily countable unions.
private theorem bairePatch {S : Set X}
    (baire : MeasurableSpace.GenerateMeasurable {A : Set X | IsContinuousZeroSet A} S)
    (x : X) : ∃ G : Set X, IsGδ G ∧ x ∈ G ∧ ∀ y ∈ G, (y ∈ S ↔ x ∈ S) := by
  induction baire with
  | basic A zero =>
    by_cases hit : x ∈ A
    · exact ⟨A,problem_4_3_4 zero,hit,fun _ member => iff_of_true member hit⟩
    have closed : IsClosed A := by
      obtain ⟨f,rfl⟩ := (show IsContinuousZeroSet A from zero)
      exact isClosed_eq f.continuous continuous_const
    exact ⟨Aᶜ,closed.isOpen_compl.isGδ,hit,fun _ miss => iff_of_false miss hit⟩
  | empty => exact ⟨univ,isOpen_univ.isGδ,trivial,fun _ _ => Iff.rfl⟩
  | compl A _ ih =>
    obtain ⟨G,delta,hit,agree⟩ := ih
    exact ⟨G,delta,hit,fun y member => not_congr (agree y member)⟩
  | iUnion A _ ih =>
    choose G delta hit agree using ih
    refine ⟨⋂ n, G n,IsGδ.iInter delta,mem_iInter.mpr hit,fun y member => ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun n => agree n y (mem_iInter.mp member n)

open scoped MeasureTheory in
theorem p374_l11 [T35Space X] (real : Realcompact X) {S : Set X}
    (baire : MeasurableSet[MeasurableSpace.generateFrom {A : Set X | IsContinuousZeroSet A}] S) :
    Realcompact S := by
  obtain ⟨F,agrees⟩ := extendFromUpsilon real (⟨Subtype.val,continuous_subtype_val⟩ : C(S,X))
  have inside (z : Upsilon S) : F z ∈ S := by
    obtain ⟨G,delta,hit,agree⟩ := bairePatch baire (F z)
    obtain ⟨x,member⟩ := originalInDelta (z := z) (delta.preimage F.continuous) hit
    apply (agree (F (upsilonMap x)) member).mp
    rw [show F (upsilonMap x) = x.val from congrFun agrees x]
    exact x.property
  exact realcompactFromInverse ⟨fun z => ⟨_,inside z⟩,F.continuous.subtype_mk _⟩
    (fun x => Subtype.ext (congrFun agrees x))
abbrev BaireSubsetsOfRealcompactSpaces := @p374_l11

theorem p374_l61 [T35Space X] (real : Realcompact X) {S : Set X} (cozero : CozeroSet S) :
    Realcompact S := by
  apply p374_l11 real
  exact (MeasurableSpace.measurableSet_generateFrom
    (s := {A : Set X | IsContinuousZeroSet A}) (t := Sᶜ) cozero).of_compl
abbrev CozeroSubspacesOfRealcompactSpaces := @p374_l61

theorem p374_l66 [T35Space X] [T2Space Y] (real : Realcompact X) (f : C(X,Y))
    {S : Set Y} [T35Space S] (target : Realcompact S) : Realcompact ↥(f ⁻¹' S) := by
  let A := f ⁻¹' S
  let r : C(A,S) := ⟨fun x => ⟨f x.val,x.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨F,left⟩ := extendFromUpsilon real (⟨Subtype.val,continuous_subtype_val⟩ : C(A,X))
  obtain ⟨R,right⟩ := extendFromUpsilon target r
  have equal : f ∘ F = Subtype.val ∘ R := by
    apply upsilonDense.equalizer (f.continuous.comp F.continuous)
      (continuous_subtype_val.comp R.continuous)
    exact funext fun x => (congrArg f (congrFun left x)).trans
      (congrArg (Subtype.val : S → Y) (congrFun right x)).symm
  have inside (z : Upsilon A) : F z ∈ A := by
    change f (F z) ∈ S
    rw [show f (F z) = (R z).val from congrFun equal z]
    exact (R z).property
  exact realcompactFromInverse ⟨fun z => ⟨_,inside z⟩,F.continuous.subtype_mk _⟩
    (fun x => Subtype.ext (congrFun left x))
abbrev RealcompactPreimagesInRealcompactDomains := @p374_l66

-- It suffices to extend the real coordinates of the target on the indicated trace.
private theorem targetAtLimit [T35Space X] [T35Space D] [T2Space Y]
    (real : Realcompact D) (i : C(D,Y)) (g : C(↥(Upsilon X),Y)) {A : Set X}
    (a : A → D) (matchValues : ∀ x : A, i (a x) = g (upsilonMap x.val))
    (extend : ∀ f : C(D,ℝ), ∃ F : C(X,ℝ), ∀ x : A, F x.val = f (a x))
    {z : Upsilon X} (near : z ∈ closure (upsilonMap '' A)) : g z ∈ range i := by
  obtain ⟨I,e,closed⟩ := problem_8_6_122.mp real
  choose f agrees using fun j : I => extend
    ⟨fun d => e d j,(continuous_apply j).comp closed.continuous⟩
  choose F extendsF using fun j => upsilonExtends (f j)
  let pair (p : Upsilon X) := (fun j => F j p,g p)
  have regular : Continuous pair :=
    (continuous_pi fun j => (F j).continuous).prodMk g.continuous
  let graph := {p : D × Y | i p.1 = p.2}
  have closedGraph : IsClosed graph := isClosed_eq (i.continuous.comp continuous_fst) continuous_snd
  have closedImage := (closed.prodMap (IsClosedEmbedding.id (X := Y))).isClosedMap _ closedGraph
  have onTrace : upsilonMap '' A ⊆ pair ⁻¹' (Prod.map e id '' graph) := by
    rintro _ ⟨x,hx,rfl⟩
    let b : A := ⟨x,hx⟩
    refine ⟨(a b,i (a b)),rfl,Prod.ext (funext fun j => ?_) (matchValues b)⟩
    exact ((congrFun (extendsF j) x).trans (agrees j b)).symm
  obtain ⟨p,hp,equal⟩ := closure_minimal onTrace (closedImage.preimage regular) near
  exact ⟨p.1,(show i p.1 = p.2 from hp).trans (congrArg Prod.snd equal)⟩

theorem p374_l64 [T4Space X] (A : ℕ → Set X) (closed : ∀ n, IsClosed (A n))
    (real : ∀ n, Realcompact (A n)) (cover : ∀ x, ∃ n, x ∈ A n) : Realcompact X := by
  apply allOriginal
  intro z
  by_contra outside
  have miss (n : ℕ) : z ∉ closure (upsilonMap '' A n) := by
    intro near
    have hit := targetAtLimit (real n)
      (⟨upsilonMap ∘ Subtype.val,upsilonContinuous.comp continuous_subtype_val⟩ :
        C(A n,↥(Upsilon X))) (ContinuousMap.id _) (A := A n) id (fun _ => rfl)
      (fun f => by
        obtain ⟨F,agrees⟩ := theorem_8_5_3 (closed n) f
        exact ⟨F,congrFun agrees⟩) near
    obtain ⟨x,equal⟩ := hit
    exact outside ⟨x.val,equal⟩
  obtain ⟨x,avoids⟩ := originalInDelta (z := z)
    (IsGδ.iInter fun n => (isClosed_closure (s := upsilonMap '' A n)).isOpen_compl.isGδ)
    (mem_iInter.mpr miss)
  obtain ⟨n,member⟩ := cover x
  exact mem_iInter.mp avoids n (subset_closure (mem_image_of_mem _ member))
abbrev NormalCountableClosedRealcompactCover := @p374_l64

-- Cut off before the edge of the open set, since the test there need not be bounded.
private theorem cutOffTest (h : C(X,ℝ)) (f : C(↥{x | h x < 1},ℝ)) :
    ∃ F : C(X,ℝ), ∀ x (hx : h x < 1/2), F x = f ⟨x,hx.trans (by norm_num)⟩ := by
  classical
  let U := {x | h x < 1}
  let weight (x : X) := max (min (3 - 4 * h x) 1) 0
  have regular : Continuous weight :=
    ((continuous_const.sub (continuous_const.mul h.continuous)).min continuous_const).max
      continuous_const
  let test (x : X) := if hx : x ∈ U then weight x * f ⟨x,hx⟩ else 0
  have onU : ContinuousOn test U := by
    apply continuousOn_iff_continuous_restrict.mpr
    have formula : U.restrict test = fun x : U => weight x.val * f x := by
      funext x
      exact dif_pos x.property
    rw [formula]
    exact (regular.comp continuous_subtype_val).mul f.continuous
  have cont : Continuous test := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hit : h x < 1
    · exact onU.continuousAt ((isOpen_lt h.continuous continuous_const).mem_nhds hit)
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    have near : ∀ᶠ y in 𝓝 x, 3/4 < h y :=
      (isOpen_lt continuous_const h.continuous).mem_nhds
        (show 3/4 < h x from lt_of_lt_of_le (by norm_num) (le_of_not_gt hit))
    filter_upwards [near] with y large
    have zero : weight y = 0 := max_eq_right ((min_le_left _ _).trans (by linarith))
    simp [test,zero]
  refine ⟨⟨test,cont⟩,fun x hx => ?_⟩
  have hit : x ∈ U := hx.trans (by norm_num)
  have one : weight x = 1 := by
    unfold weight
    rw [min_eq_right (by linarith : 1 ≤ 3 - 4 * h x),max_eq_left zero_le_one]
  change test x = _
  simp [test,hit,one]

private theorem localTarget [T35Space X] [T35Space D] [T2Space Y] (real : Realcompact D)
    (i : C(D,Y)) (g : C(↥(Upsilon X),Y)) {z : Upsilon X}
    (H : C(↥(Upsilon X),ℝ)) (zero : H z = 0)
    (a : C(↥{x : X | H (upsilonMap x) < 1},D))
    (matchValues : ∀ x, i (a x) = g (upsilonMap x.val)) : g z ∈ range i := by
  let h : C(X,ℝ) := ⟨H ∘ upsilonMap,H.continuous.comp upsilonContinuous⟩
  let A := {x | h x < 1/2}
  let incl (x : A) : ↥{x : X | H (upsilonMap x) < 1} :=
    ⟨x.val,(show h x.val < 1/2 from x.property).trans (by norm_num)⟩
  apply targetAtLimit real i g (A := A) (a ∘ incl) (fun x => matchValues (incl x))
  · intro f
    obtain ⟨F,agrees⟩ := cutOffTest h (f.comp a)
    exact ⟨F,fun x => agrees x.val x.property⟩
  · have opened : IsOpen {p | H p < 1/2} := isOpen_lt H.continuous continuous_const
    have hit : H z < 1/2 := by rw [zero]; norm_num
    exact (upsilonDense (X := X)).subset_closure_image_preimage_of_isOpen opened hit

theorem p374_l42 [T35Space X] {R K : Set X} (real : Realcompact R) (compact : IsCompact K)
    (cover : ∀ x, x ∈ R ∨ x ∈ K) : Realcompact X := by
  apply allOriginal
  intro z
  by_contra outside
  obtain ⟨H,zero,one,_⟩ := p081_l10.mp (inferInstanceAs (CompletelyRegularSpace (↥(Upsilon X))))
    z _ (compact.image upsilonContinuous).isClosed (fun hit => outside (image_subset_range _ _ hit))
  let U := {x : X | H (upsilonMap x) < 1}
  have inside (x : U) : x.val ∈ R := (cover _).resolve_right fun member =>
    (show H (upsilonMap x.val) < 1 from x.property).ne (one (mem_image_of_mem _ member))
  obtain ⟨x,equal⟩ := localTarget real
    (⟨upsilonMap ∘ Subtype.val,upsilonContinuous.comp continuous_subtype_val⟩ : C(R,↥(Upsilon X)))
    (ContinuousMap.id _) H (z := z) (zero rfl)
    ⟨fun x => ⟨x.val,inside x⟩,continuous_subtype_val.subtype_mk _⟩ (fun _ => rfl)
  exact outside ⟨x.val,equal⟩
abbrev RealcompactUnionWithCompact := @p374_l42

theorem realcompactOfInjection [T35Space X] [T35Space Y] (f : C(X,Y))
    (injective : Function.Injective f)
    (hereditary : ∀ S : Set Y, Realcompact S) : Realcompact X := by
  have real : Realcompact Y := lemma_8_6_3 (hereditary univ)
    ⟨fun y => ⟨y,trivial⟩,continuous_id.subtype_mk _⟩ ⟨Subtype.val,continuous_subtype_val⟩
    (fun _ => rfl)
  obtain ⟨g,agrees⟩ := extendFromUpsilon real f
  apply allOriginal
  intro z
  by_contra outside
  let K := f ⁻¹' {g z}
  have compact : IsCompact K := ((finite_singleton _).preimage injective.injOn).isCompact
  obtain ⟨H,zero,one,_⟩ := p081_l10.mp (inferInstanceAs (CompletelyRegularSpace (↥(Upsilon X))))
    z _ (compact.image upsilonContinuous).isClosed (fun hit => outside (image_subset_range _ _ hit))
  let U := {x : X | H (upsilonMap x) < 1}
  have inside (x : U) : f x.val ∈ ({g z}ᶜ : Set Y) := fun equal =>
    (show H (upsilonMap x.val) < 1 from x.property).ne
      (one (mem_image_of_mem upsilonMap (show x.val ∈ K from equal)))
  obtain ⟨y,equal⟩ := localTarget (hereditary {g z}ᶜ)
    ⟨Subtype.val,continuous_subtype_val⟩ g H (z := z) (zero rfl)
    ⟨fun x => ⟨_,inside x⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩
    (fun x => (congrFun agrees x.val).symm)
  exact y.property equal

theorem p374_l49 {X : Type*} {t s : TopologicalSpace X}
    (fine : @T35Space X t) (original : @T35Space X s) (finer : t ≤ s)
    (hereditary : ∀ S : Set X, @Realcompact S (.induced Subtype.val s)) :
    @Realcompact X t :=
  @realcompactOfInjection X X t s fine original
    (@ContinuousMap.mk X X t s id (continuous_id_iff_le.mpr finer)) Function.injective_id hereditary
abbrev TychonoffRefinementOfHereditarilyRealcompact := @p374_l49

end Wilansky.TopologyForAnalysis.Appendix
