import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Wilansky.TopologyForAnalysis.Chapter02.RightHalfOpen

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Topology TopologicalSpace Cardinal MeasureTheory Chapter02
open scoped Cardinal

def p209_l24 {A : Type*} (S : Set A) (rel : A → A → Prop) :=
  (∀ x ∈ S, ∀ y ∈ S, rel x y ∨ rel y x) ∧
  (∀ x ∈ S, ∀ y ∈ S, rel x y → rel y x → x = y) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, rel x y → rel y z → rel x z) ∧
  ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, ∀ y ∈ T, rel x y
abbrev WellOrderedOn := @p209_l24

theorem theorem_10_2_1 (A : Type*) [Nonempty A] : ∃ (_ : LinearOrder A), WellFoundedLT A :=
  exists_wellFoundedLT A
abbrev EveryNonemptyCarrierAdmitsWellOrdering := theorem_10_2_1

structure p209_l31 (A : Type*) where
  domain : Set A
  rel : A → A → Prop
  supported : ∀ {x y}, rel x y → x ∈ domain ∧ y ∈ domain
  ordered : WellOrderedOn domain rel
abbrev OrderedPiece := p209_l31

variable {A : Type*}
def p209_l34 (first second : OrderedPiece A) :=
  first.domain ⊆ second.domain ∧ (∀ x y, first.rel x y → second.rel x y) ∧
    ∀ x y, second.rel x y → y ∈ first.domain → first.rel x y
abbrev EndExtends := @p209_l34

theorem p209_l32 (a : A) : ∃ piece : OrderedPiece A, piece.domain = {a} := by
  refine ⟨⟨{a},fun x y => x = a ∧ y = a,fun edge => edge,?_⟩,rfl⟩
  exact ⟨fun x left y right => Or.inl ⟨left,right⟩,
    fun x left y right _ _ => (mem_singleton_iff.mp left).trans (mem_singleton_iff.mp right).symm,
    fun x left _ _ z right _ _ => ⟨left,right⟩,
    fun _ inside ⟨x,hit⟩ => ⟨x,hit,fun _ member => ⟨inside hit,inside member⟩⟩⟩
abbrev SingletonWellOrderedPiece := @p209_l32

theorem problem_10_2_1_a : IsPartialOrder (OrderedPiece A) EndExtends where
  refl _ := ⟨Subset.rfl,fun _ _ edge => edge,fun _ _ edge _ => edge⟩
  trans _ _ _ left right :=
    ⟨left.1.trans right.1,
      fun x y edge => right.2.1 x y (left.2.1 x y edge),
      fun x y edge inside => left.2.2 x y (right.2.2 x y edge (left.1 inside)) inside⟩
  antisymm first second left right := by
    have domains := Subset.antisymm left.1 right.1
    have relations : first.rel = second.rel :=
      funext fun x => funext fun y => propext ⟨left.2.1 x y,right.2.1 x y⟩
    cases first; cases second; cases domains; cases relations; rfl
abbrev EndExtensionPartialOrder := @problem_10_2_1_a

theorem problem_10_2_1_b (chain : Set (OrderedPiece A))
    (compares : ∀ p ∈ chain, ∀ q ∈ chain, EndExtends p q ∨ EndExtends q p) :
    WellOrderedOn (⋃ p ∈ chain, p.domain) (fun x y => ∃ p ∈ chain, p.rel x y) := by
  have transfer {p q : OrderedPiece A} (hp : p ∈ chain) (hq : q ∈ chain)
      {x y} (edge : p.rel x y) (inside : y ∈ q.domain) : q.rel x y := by
    rcases compares p hp q hq with forward | back
    · exact forward.2.1 _ _ edge
    · exact back.2.2 _ _ edge inside
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨p,hp,xp⟩ := mem_iUnion₂.mp hx
    obtain ⟨q,hq,yq⟩ := mem_iUnion₂.mp hy
    rcases compares p hp q hq with extension | extension
    · exact (q.ordered.1 x (extension.1 xp) y yq).imp (fun h => ⟨q,hq,h⟩) (fun h => ⟨q,hq,h⟩)
    · exact (p.ordered.1 x xp y (extension.1 yq)).imp (fun h => ⟨p,hp,h⟩) (fun h => ⟨p,hp,h⟩)
  · rintro x _ y _ ⟨p,hp,xy⟩ ⟨q,hq,yx⟩
    exact p.ordered.2.1 x (p.supported xy).1 y (p.supported xy).2 xy
      (transfer hq hp yx (p.supported xy).1)
  · rintro x _ y _ z _ ⟨p,hp,xy⟩ ⟨q,hq,yz⟩
    have edge := transfer hp hq xy (q.supported yz).1
    exact ⟨q,hq,q.ordered.2.2.1 x (q.supported edge).1 y (q.supported yz).1 z
      (q.supported yz).2 edge yz⟩
  · rintro T inside ⟨a,ha⟩
    obtain ⟨p,hp,ap⟩ := mem_iUnion₂.mp (inside ha)
    obtain ⟨x,⟨xt,xp⟩,least⟩ := p.ordered.2.2.2 (T ∩ p.domain) inter_subset_right ⟨a,ha,ap⟩
    refine ⟨x,xt,fun y yt => ?_⟩
    by_cases yp : y ∈ p.domain
    · exact ⟨p,hp,least y ⟨yt,yp⟩⟩
    obtain ⟨q,hq,yq⟩ := mem_iUnion₂.mp (inside yt)
    have extension := (compares p hp q hq).resolve_right fun back => yp (back.1 yq)
    exact ⟨q,hq,(q.ordered.1 x (extension.1 xp) y yq).resolve_right fun edge =>
      yp (p.supported (transfer hq hp edge xp)).1⟩
abbrev ChainUnionTotallyAndWellOrdered := @problem_10_2_1_b

theorem p209_l63 (chain : Set (OrderedPiece A)) (maximal : IsMaxChain EndExtends chain) :
    ∃ upper : OrderedPiece A, upper.domain = ⋃ p ∈ chain, p.domain ∧
      (∀ p ∈ chain, EndExtends p upper) ∧ ∀ q, EndExtends upper q → q = upper := by
  have compares (p) (hp : p ∈ chain) (q) (hq : q ∈ chain) :
      EndExtends p q ∨ EndExtends q p := by
    by_cases same : p = q
    · subst q; exact .inl ⟨Subset.rfl,fun _ _ h => h,fun _ _ h _ => h⟩
    exact maximal.1 hp hq same
  let upper : OrderedPiece A :=
    ⟨_,_,by
      rintro x y ⟨p,member,edge⟩
      exact ⟨mem_iUnion₂.mpr ⟨p,member,(p.supported edge).1⟩,
        mem_iUnion₂.mpr ⟨p,member,(p.supported edge).2⟩⟩,
      problem_10_2_1_b chain compares⟩
  have extendsChain (p) (hp : p ∈ chain) : EndExtends p upper := by
    refine ⟨fun _ hit => mem_iUnion₂.mpr ⟨p,hp,hit⟩,fun _ _ edge => ⟨p,hp,edge⟩,?_⟩
    rintro x y ⟨q,hq,edge⟩ hit
    rcases compares p hp q hq with forward | backward
    · exact forward.2.2 x y edge hit
    · exact backward.2.1 x y edge
  refine ⟨upper,rfl,extendsChain,fun q extension => ?_⟩
  letI := problem_10_2_1_a (A := A)
  have augmented : IsChain EndExtends (insert q chain) := by
    rintro p (rfl | hp) r (rfl | hr) different
    · exact (different rfl).elim
    · exact Or.inr (Trans.trans (extendsChain _ hr) extension)
    · exact Or.inl (Trans.trans (extendsChain _ hp) extension)
    · exact compares _ hp _ hr
  have member : q ∈ chain := by
    rw [maximal.2 augmented (subset_insert _ _)]
    exact mem_insert q _
  exact antisymm_of EndExtends (extendsChain q member) extension
abbrev MaximalChainHasMaximalUnion := @p209_l63

theorem p210_l04 (piece : OrderedPiece A) (maximal : ∀ q, EndExtends piece q → q = piece) :
    piece.domain = Set.univ := by
  apply eq_univ_of_forall
  intro a
  by_contra missing
  let larger := insert a piece.domain
  let edge := fun x y => piece.rel x y ∨ x ∈ larger ∧ y = a
  have supported {x y} (related : edge x y) : x ∈ larger ∧ y ∈ larger := by
    rcases related with old | ⟨hit,rfl⟩
    · exact ⟨.inr (piece.supported old).1,.inr (piece.supported old).2⟩
    · exact ⟨hit,.inl rfl⟩
  have ordered : WellOrderedOn larger edge := by
    refine ⟨?_,?_,?_,?_⟩
    · rintro x (rfl | hx) y hy
      · exact .inr (.inr ⟨hy,rfl⟩)
      rcases hy with rfl | hy
      · exact .inl (.inr ⟨.inr hx,rfl⟩)
      exact (piece.ordered.1 _ hx _ hy).imp Or.inl Or.inl
    · rintro x _ y _ (xy | ⟨_,rfl⟩) (yx | ⟨_,rfl⟩)
      · exact piece.ordered.2.1 _ (piece.supported xy).1 _ (piece.supported xy).2 xy yx
      · exact (missing (piece.supported xy).1).elim
      · exact (missing (piece.supported yx).1).elim
      · rfl
    · rintro x hx y _ z _ xy (yz | ⟨_,rfl⟩)
      · rcases xy with xy | ⟨_,rfl⟩
        · exact .inl (piece.ordered.2.2.1 _ (piece.supported xy).1 _ (piece.supported xy).2
            _ (piece.supported yz).2 xy yz)
        exact (missing (piece.supported yz).1).elim
      exact .inr ⟨hx,rfl⟩
    · rintro S within ⟨x,hit⟩
      by_cases old : (S ∩ piece.domain).Nonempty
      · obtain ⟨y,member,least⟩ := piece.ordered.2.2.2 _ inter_subset_right old
        refine ⟨y,member.1,fun z hz => ?_⟩
        rcases within hz with same | previous
        · exact .inr ⟨within member.1,same⟩
        · exact .inl (least z ⟨hz,previous⟩)
      exact ⟨x,hit,fun y hy => .inr ⟨within hit,(within hy).resolve_right fun prev =>
        old ⟨y,hy,prev⟩⟩⟩
  let nextPiece : OrderedPiece A := ⟨larger,edge,supported,ordered⟩
  have extension : EndExtends piece nextPiece :=
    ⟨subset_insert _ _,fun _ _ old => Or.inl old,fun _ _ related hit =>
      related.resolve_right fun last => missing (last.2 ▸ hit)⟩
  have hit : a ∈ nextPiece.domain := mem_insert _ _
  exact missing ((maximal nextPiece extension) ▸ hit)
abbrev MaximalEndExtensionCoversCarrier := @p210_l04

theorem problem_10_2_5_real : ¬ WellOrderedOn (univ : Set ℝ) (· ≤ ·) := by
  intro order
  obtain ⟨x,_,least⟩ := order.2.2.2 univ Subset.rfl univ_nonempty
  exact (sub_lt_self x zero_lt_one).not_ge (least _ trivial)
abbrev RealOrderNotWellOrder := problem_10_2_5_real

theorem problem_10_2_5_nat : WellOrderedOn (univ : Set ℕ) (· ≤ ·) :=
  ⟨fun x _ y _ => le_total x y,fun _ _ _ _ => le_antisymm,
    fun _ _ _ _ _ _ => le_trans,fun T _ nonempty =>
    ⟨_,wellFounded_lt.min_mem T nonempty,fun _ hit => wellFounded_lt.min_le hit⟩⟩
abbrev NaturalOrderIsWellOrder := problem_10_2_5_nat

theorem problem_10_2_119_forward [TopologicalSpace A] [T1Space A] (x : A)
    (ordered : WellOrderedOn (𝓝 x).sets (· ⊆ ·)) : IsOpen {x} := by
  obtain ⟨V,near,least⟩ := ordered.2.2.2 _ Subset.rfl ⟨univ,Filter.univ_mem⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro _ rfl
  apply Filter.mem_of_superset near
  intro y member
  by_contra different
  exact least {y}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm different)) member rfl
abbrev WellOrderedNeighborhoodsForceIsolation := @problem_10_2_119_forward

theorem problem_10_2_119_counterexample :
    IsOpen {(0 : ℕ)} ∧ ¬ WellOrderedOn (𝓝 (0 : ℕ)).sets (· ⊆ ·) := by
  refine ⟨isOpen_discrete _, fun order => ?_⟩
  have compare := order.1 {0,1} ((isOpen_discrete _).mem_nhds (by simp))
    {0,2} ((isOpen_discrete _).mem_nhds (by simp))
  rcases compare with left | right
  · have := left (show 1 ∈ ({0,1} : Set ℕ) by simp); simp at this
  · have := right (show 2 ∈ ({0,2} : Set ℕ) by simp); simp at this
abbrev IsolatedPointMayHaveIncomparableNeighborhoods := problem_10_2_119_counterexample

-- A least neighborhood in place of a well ordering because of Errata Wilansky-070.
theorem problem_10_2_119_corrected [TopologicalSpace A] [T1Space A] (x : A) :
    (∃ V, IsLeast (𝓝 x).sets V) ↔ IsOpen {x} := by
  constructor
  · rintro ⟨V, near, least⟩
    apply isOpen_iff_mem_nhds.mpr
    intro point inSingleton
    rw [mem_singleton_iff.mp inSingleton]
    refine Filter.mem_of_superset near (fun y member => ?_)
    by_contra different
    exact least (show {y}ᶜ ∈ 𝓝 x from isOpen_compl_singleton.mem_nhds
      (Ne.symm different)) member rfl
  · exact fun opened => ⟨_,opened.mem_nhds rfl,fun _ near =>
      singleton_subset_iff.mpr (mem_of_mem_nhds near)⟩
abbrev IsolationIffLeastNeighborhood := @problem_10_2_119_corrected

def problem_10_2_202_def (X : Type*) [LinearOrder X] :=
  WellFoundedLT X ∧ ∀ a : X, #(Iio a) < #X
abbrev InitiallyOrdered := problem_10_2_202_def

theorem problem_10_2_202 (X : Type*) : ∃ (_ : LinearOrder X), InitiallyOrdered X := by
  obtain ⟨order, founded, typeEq⟩ := Cardinal.exists_ord_eq_type_lt X
  exact ⟨order,founded,fun a => Cardinal.mk_Iio_lt a typeEq⟩
abbrev WellOrderWithSmallInitialSegments := problem_10_2_202

theorem problem_10_2_203 (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ order : LinearOrder unitInterval, @WellFoundedLT unitInterval order.toLT ∧
      ∀ a : unitInterval, volume (Subtype.val '' {x : unitInterval | order.lt x a} : Set ℝ) = 0 := by
  obtain ⟨order,founded,small⟩ := problem_10_2_202 unitInterval
  refine ⟨order,founded,fun a => ?_⟩
  have countable : {x : unitInterval | order.lt x a}.Countable := by
    rw [countable_iff_lt_aleph_one, ← ch, ← Cardinal.mk_real]
    exact (small a).trans_le (mk_le_of_injective (Subtype.val_injective (p := (· ∈ unitInterval))))
  exact (countable.image _).measure_zero _
abbrev InitialSegmentsOfIntervalNullUnderCH := problem_10_2_203

theorem problem_10_2_205_forward (S : Set ℝ) (ordered : WellOrderedOn S (· ≤ ·)) :
    @IsDiscrete ℝ RightHalfOpenTopology S := by
  letI := RightHalfOpenTopology
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x member
  obtain ⟨b,above,bound⟩ : ∃ b > x, ∀ y ∈ S, x < y → b ≤ y := by
    by_cases later : (S ∩ Ioi x).Nonempty
    · obtain ⟨b,hb,least⟩ := ordered.2.2.2 _ inter_subset_left later
      exact ⟨b,hb.2,fun y hy greater => least y ⟨hy,greater⟩⟩
    · exact ⟨x+1,lt_add_one _,fun y hy greater => (later ⟨y,hy,greater⟩).elim⟩
  refine ⟨Ico x b,(p044_l09 _ _).2,Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨⟨le_rfl,above⟩,member⟩)⟩
  rintro y ⟨inside,hit⟩
  exact le_antisymm (le_of_not_gt fun greater => (bound y hit greater).not_gt inside.2) inside.1
abbrev WellOrderedRealSubsetHalfOpenDiscrete := problem_10_2_205_forward

theorem problem_10_2_205_reverse :
    ∃ S : Set ℝ, @IsDiscrete ℝ RightHalfOpenTopology S ∧ ¬ WellOrderedOn S (· ≤ ·) := by
  refine ⟨range (fun z : ℤ => (z : ℝ)),?_,?_⟩
  · letI := RightHalfOpenTopology
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro _ ⟨z,rfl⟩
    refine ⟨Ico (z : ℝ) (z+1), (p044_l09 _ _).2, Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨⟨le_rfl,lt_add_one _⟩,mem_range_self z⟩)⟩
    rintro _ ⟨inside, w,rfl⟩
    change (z : ℝ) ≤ (w : ℝ) ∧ (w : ℝ) < (z : ℝ) + 1 at inside
    have lower : z ≤ w := by exact_mod_cast inside.1
    have upper : w < z+1 := by exact_mod_cast inside.2
    exact congrArg Int.cast (show w = z by omega)
  · intro ordered
    obtain ⟨_,⟨z,rfl⟩,least⟩ := ordered.2.2.2 _ Subset.rfl ⟨_,mem_range_self (0 : ℤ)⟩
    have bound : (z : ℝ) ≤ ((z-1 : ℤ) : ℝ) := least _ (mem_range_self _)
    push_cast at bound; linarith
abbrev HalfOpenDiscreteIntegersNotWellOrdered := problem_10_2_205_reverse

end Wilansky.TopologyForAnalysis.Chapter10
