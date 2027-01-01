import Wilansky.TopologyForAnalysis.Chapter08.Realcompact
import Wilansky.TopologyForAnalysis.Chapter05.Countability

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology TopologicalSpace OnePoint Chapter04 Chapter05
universe u
variable {X : Type u} [TopologicalSpace X] [T35Space X]

def definition_8_6_1_e (z : Upsilon X) : Set C(X,ℝ) :=
  {f | ExtendedRealTest f z.val = ↑(0 : ℝ)}
abbrev VanishingTests := @definition_8_6_1_e
def definition_8_6_1_z (z : Upsilon X) : Set (Set X) :=
  {A | ∃ f ∈ VanishingTests z, A = {x | f x = 0}}
abbrev ZeroFamily := @definition_8_6_1_z

theorem extensionValue (f : C(X,ℝ)) (F : C(↥(Upsilon X),ℝ))
    (agrees : F ∘ upsilonMap = f) (z : Upsilon X) :
    ExtendedRealTest f z.val = ↑(F z) :=
  congrFun (upsilonDense.equalizer
    ((ExtendedRealTest f).continuous.comp (continuous_subtype_val (p := fun x => x ∈ Upsilon X)))
    (continuous_coe.comp F.continuous)
    (funext fun x => (testAtOriginal f x).trans (congrArg _ (congrFun agrees x).symm))) z

theorem p181_l48 {z : Upsilon X} (F : ℕ → C(↥(Upsilon X),ℝ)) (zero : ∀ n, F n z = 0) :
    ∃ x : X, ∀ n, F n (upsilonMap x) = 0 := by
  let term (n : ℕ) (y : Upsilon X) := min |F n y| ((1/2 : ℝ)^n)
  have positive (n : ℕ) (y : Upsilon X) : 0 ≤ term n y := le_min (abs_nonneg _) (by positivity)
  have bound (n : ℕ) (y : Upsilon X) : ‖term n y‖ ≤ (1/2 : ℝ)^n := by
    rw [Real.norm_eq_abs,abs_of_nonneg (positive n y)]; exact min_le_right ..
  let sum : C(↥(Upsilon X),ℝ) := ⟨fun y => ∑' n, term n y,
    continuous_tsum (f := term) (fun n => (F n).continuous.abs.min continuous_const)
      summable_geometric_two bound⟩
  have vanishes (n : ℕ) : term n z = 0 := by
    simp [term,zero,min_eq_left (by positivity : (0 : ℝ) ≤ (1/2)^n)]
  have root : sum z = 0 := by change ∑' n, term n z = 0; simp [vanishes]
  obtain ⟨x,hit⟩ := problem_8_5_9 upsilonEmbedding upsilonDense upsilonExtends root
  refine ⟨x,fun n => ?_⟩
  by_contra nonzero
  have strict : 0 < term n (upsilonMap x) := lt_min (abs_pos.mpr nonzero) (by positivity)
  have finite : Summable (fun k => term k (upsilonMap x)) :=
    Summable.of_norm_bounded summable_geometric_two (fun k => bound k _)
  exact strict.not_ge ((finite.le_tsum n fun k _ => positive k _).trans hit.le)
abbrev CountableCommonZerosMeetOriginalSpace := @p181_l48

-- The zero-set is shown to be empty because of Errata Wilansky-047.
theorem p181_l28 {A : Set (↥(Upsilon X))} (zeroSet : IsContinuousZeroSet A)
    (outside : A ⊆ (range upsilonMap)ᶜ) : A = ∅ := by
  obtain ⟨F,rfl⟩ := zeroSet
  apply eq_empty_iff_forall_notMem.mpr
  intro z zero
  obtain ⟨x,hit⟩ := problem_8_5_9 upsilonEmbedding upsilonDense upsilonExtends
    (F := F) (y := z) zero
  exact outside hit (mem_range_self x)
abbrev RealcompactificationRemainderContainsNoNonemptyZeroSet := @p181_l28

theorem p181_l28_empty :
    (∅ : Set (↥(Upsilon Unit))) ⊆ (range upsilonMap)ᶜ ∧
      IsContinuousZeroSet (∅ : Set (↥(Upsilon Unit))) :=
  ⟨empty_subset _,ContinuousMap.const _ 1,by ext; simp⟩
abbrev EmptyZeroSetInsideRealcompactificationRemainder := p181_l28_empty

theorem lemma_8_6_1 (z : Upsilon X) :
    CountableIntersectionProperty (Subtype.val : ZeroFamily z → Set X) := by
  intro J small
  rcases J.eq_empty_or_nonempty with empty | inhabited
  · have original := etaDense z.val
    obtain ⟨_,_,x,rfl⟩ := mem_closure_iff_nhds.mp original univ Filter.univ_mem
    exact ⟨x,by simp [empty]⟩
  haveI : Countable ↥J := small.to_subtype
  haveI : Nonempty ↥J := inhabited.to_subtype
  obtain ⟨list,onto⟩ := exists_surjective_nat ↥J
  choose f test fiber using fun n => (list n).val.property
  choose F agrees using fun n => upsilonExtends (f n)
  have zero (n : ℕ) : F n z = 0 :=
    coe_injective ((extensionValue _ _ (agrees n) z).symm.trans (test n))
  obtain ⟨x,roots⟩ := p181_l48 F zero
  refine ⟨x,mem_iInter.mpr fun A => mem_iInter.mpr fun member => ?_⟩
  obtain ⟨n,equal⟩ := onto ⟨A,member⟩
  have trace : A.val = {y | f n y = 0} := by
    simpa only [equal] using fiber n
  rw [trace]; exact (congrFun (agrees n) x).symm.trans (roots n)
abbrev ZeroFamilyCountableIntersections := @lemma_8_6_1

theorem lemma_8_6_2 (z : Upsilon X) (outside : z ∉ range upsilonMap) :
    (⋂ A : ZeroFamily z, A.val) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x member
  obtain ⟨F,zero,one,_⟩ := p081_l10.mp (inferInstanceAs (CompletelyRegularSpace (↥(Upsilon X))))
    z {upsilonMap x} isClosed_singleton (fun equal => outside ⟨x,Eq.symm equal⟩)
  let f : C(X,ℝ) := ⟨F ∘ upsilonMap,F.continuous.comp upsilonContinuous⟩
  have vanishes : f ∈ VanishingTests z :=
    (extensionValue f F rfl z).trans (congrArg _ (show F z = 0 from zero rfl))
  have root : F (upsilonMap x) = 0 := mem_iInter.mp member ⟨_,f,vanishes,rfl⟩
  exact zero_ne_one (root.symm.trans (one rfl))
abbrev ExteriorZeroFamilyEmptyIntersection := @lemma_8_6_2

theorem theorem_8_6_3 [LindelofSpace X] : Realcompact X := by
  refine Subset.antisymm (fun point finite => ?_) p180_l43
  let z : Upsilon X := ⟨point,finite⟩
  by_contra outside
  have absent : z ∉ range upsilonMap := by
    rintro ⟨x,equal⟩; exact outside ⟨x,congrArg Subtype.val equal⟩
  have closed (A : ZeroFamily z) : IsClosed A.val := by
    obtain ⟨f,_,equal⟩ := A.property
    rw [equal]; exact isClosed_eq f.continuous continuous_const
  obtain ⟨x,member⟩ := problem_5_3_9.mp (inferInstanceAs (LindelofSpace X)) _
    closed (lemma_8_6_1 z)
  rw [lemma_8_6_2 z absent] at member; exact member
abbrev LindelofTychonoffRealcompact := @theorem_8_6_3

theorem corollary_8_6_2_metric {M : Type*} [MetricSpace M] [SeparableSpace M] (D : Set M) :
    Realcompact D := theorem_8_6_3
abbrev SeparableMetricHereditarilyRealcompact := @corollary_8_6_2_metric

theorem corollary_8_6_2_countable {M : Type*} [TopologicalSpace M] [Countable M] [T3Space M]
    (D : Set M) : Realcompact D := by
  haveI : CompletelyRegularSpace M := theorem_5_3_5.2
  exact theorem_8_6_3
abbrev CountableRegularHereditarilyRealcompact := @corollary_8_6_2_countable

theorem problem_8_6_2 : Realcompact ℝ := by
  refine Subset.antisymm (fun z finite => ?_) p180_l43
  let F := ExtendedRealTest (ContinuousMap.id ℝ)
  have equality : F ∘ eta = ((↑) : ℝ → OnePoint ℝ) := funext (testAtOriginal _)
  have restricted : IsEmbedding ((range eta).restrict F) := by
    have same : (range eta).restrict F = ((↑) : ℝ → OnePoint ℝ) ∘ etaEmbedding.toHomeomorph.symm := by
      funext y
      obtain ⟨x,rfl⟩ := etaEmbedding.toHomeomorph.surjective y
      rw [Function.comp_apply,Homeomorph.symm_apply_apply]; exact congrFun equality x
    rw [same]; exact isOpenEmbedding_coe.isEmbedding.comp (Homeomorph.isEmbedding _)
  obtain ⟨x,value⟩ := ne_infty_iff_exists.mp (finite (ContinuousMap.id ℝ))
  by_contra outside
  exact disjoint_left.mp (lemma_4_3_1 etaDense F.continuous restricted)
    (mem_image_of_mem F outside) ⟨eta x,mem_range_self x,(congrFun equality x).trans value⟩
abbrev RealLineRealcompactByIdentityExtension := problem_8_6_2

theorem problem_8_6_117_filter : ¬ Chapter03.IsProperFilter (ZeroFamily (upsilonMap (0 : ℝ))) := by
  intro proper
  have root : ({0} : Set ℝ) ∈ ZeroFamily (upsilonMap (0 : ℝ)) :=
    ⟨ContinuousMap.id ℝ,testAtOriginal _ _,rfl⟩
  obtain ⟨f,_,fiber⟩ := proper.2.2.2 _ root (Iio 1)
    (singleton_subset_iff.mpr (show (0 : ℝ) < 1 from zero_lt_one))
  have closed : IsClosed (Iio (1 : ℝ)) := fiber.symm ▸ isClosed_eq f.continuous continuous_const
  have member : (1 : ℝ) ∈ closure (Iio (1 : ℝ)) := by rw [closure_Iio]; exact mem_Iic.mpr le_rfl
  exact lt_irrefl (1 : ℝ) (closed.closure_subset member)
abbrev ZeroFamilyNeedNotBeUpwardClosed := problem_8_6_117_filter

theorem problem_8_6_117 {z : Upsilon X} {n : ℕ} (f : Fin n → C(X,ℝ)) (h : C(X,ℝ))
    (zero : h ∈ VanishingTests z) (cover : ∀ x, h x = 0 → ∃ i, f i x = 0) :
    ∃ i, f i ∈ VanishingTests z := by
  obtain ⟨H,agrees⟩ := upsilonExtends h
  choose F extendsF using fun i => upsilonExtends (f i)
  let detector : C(↥(Upsilon X),ℝ) :=
    ⟨fun y => |H y| + ∑ i, |F i y - F i z|,
      H.continuous.abs.add (continuous_finsetSum _ fun i _ => ((F i).continuous.sub continuous_const).abs)⟩
  have root : H z = 0 := coe_injective ((extensionValue _ _ agrees z).symm.trans zero)
  obtain ⟨x,hit⟩ := problem_8_5_9 upsilonEmbedding upsilonDense upsilonExtends
    (F := detector) (y := z) (by simp [detector,root])
  change |H (upsilonMap x)| + ∑ i, |F i (upsilonMap x) - F i z| = 0 at hit
  have nonnegative : 0 ≤ ∑ i, |F i (upsilonMap x) - F i z| := by positivity
  have vanishes : H (upsilonMap x) = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (H (upsilonMap x))])
  rw [vanishes,abs_zero,zero_add] at hit
  obtain ⟨i,sign⟩ := cover x ((congrFun agrees x).symm.trans vanishes)
  have bound := Finset.single_le_sum (f := fun j => |F j (upsilonMap x) - F j z|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have equality : F i (upsilonMap x) = F i z :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (bound.trans hit.le) (abs_nonneg _)))
  exact ⟨i,(extensionValue _ _ (extendsF i) z).trans
    (congrArg _ (equality.symm.trans ((congrFun (extendsF i) x).trans sign)))⟩
abbrev FiniteZeroCoverSelectsVanishingTest := @problem_8_6_117

end Wilansky.TopologyForAnalysis.Chapter08
