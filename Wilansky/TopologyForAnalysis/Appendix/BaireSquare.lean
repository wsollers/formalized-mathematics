import Wilansky.TopologyForAnalysis.Chapter06.Products
import Wilansky.TopologyForAnalysis.Chapter09.Category

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Chapter06 Chapter09

namespace RangeColors
variable {A : Type} [TopologicalSpace A] [DiscreteTopology A]

private def occurs (a : A) : Set (ℤ → A) := {x | a ∈ range x}

private lemma coordinate (i : ℤ) : Continuous (fun x : ℤ → A => x i) :=
  continuous_apply i

private lemma cylinder (i : ℤ) (a : A) : IsOpen {x : ℤ → A | x i = a} :=
  (isOpen_discrete {a}).preimage (coordinate i)

private lemma occursOpen (a : A) : IsOpen (occurs a) := by
  have description : occurs a = ⋃ i : ℤ, {x : ℤ → A | x i = a} := by
    ext x
    simp [occurs,Set.mem_range]
  rw [description]
  exact isOpen_iUnion fun i => cylinder i a

private lemma occursDense (a : A) : Dense (occurs a) := by
  apply dense_iff_inter_open.mpr
  rintro U opened ⟨x,inside⟩
  obtain ⟨F,few,controls⟩ := p119_l36 (opened.mem_nhds inside)
  obtain ⟨j,fresh⟩ := few.exists_notMem
  refine ⟨Function.update x j a,controls _ (fun i hi => ?_),j,Function.update_self ..⟩
  exact Function.update_of_ne (show i ≠ j from fun h => fresh (h ▸ hi)) _ _

-- Label each countable range independently. If every label class were
-- meagre or residual, the residual labels would inject the alphabet into ℕ.
private theorem splitRanges (A : Type) [TopologicalSpace A] [DiscreteTopology A]
    [Uncountable A] :
    ∃ S : Set (ℤ → A), ¬ IsMeagre S ∧ ¬ IsMeagre Sᶜ ∧
      ∀ x y : ℤ → A, range x = range y → (x ∈ S ↔ y ∈ S) := by
  classical
  have chooseLabels (R : Set A) : ∃ f : A → ℕ, R.Countable → InjOn f R := by
    by_cases few : R.Countable
    · obtain ⟨f,h⟩ := Set.countable_iff_exists_injOn.mp few
      exact ⟨f,fun _ => h⟩
    exact ⟨fun _ => 0,fun h => (few h).elim⟩
  choose label distinct using chooseLabels
  let part := fun a n => {x : ℤ → A | label (range x) a = n}
  have large (a : A) : ∃ n, ¬ IsMeagre (part a n) := by
    by_contra! small
    apply not_isMeagre_of_isOpen (show IsOpen (univ : Set (ℤ → A)) from isOpen_univ) univ_nonempty
    exact (isMeagre_iUnion small).mono fun x _ => mem_iUnion.mpr ⟨label (range x) a,rfl⟩
  choose number many using large
  by_contra impossible
  have tiny (a : A) : IsMeagre (part a (number a))ᶜ := by
    by_contra other
    apply impossible
    refine ⟨part a (number a),many a,other,fun x y same => ?_⟩
    simp only [part,mem_setOf_eq,same]
  have injective : Function.Injective number := by
    intro a b equal
    have both := (occursDense a).inter_of_isOpen_right (occursDense b) (occursOpen b)
    have big := not_isMeagre_of_mem_residual
      (residual_of_dense_open ((occursOpen a).inter (occursOpen b)) both)
    by_contra different
    apply big
    apply ((tiny a).union (tiny b)).mono
    rintro x ⟨ha,hb⟩
    by_cases first : label (range x) a = number a
    · exact Or.inr fun second => different
        (distinct _ (countable_range x) ha hb (first.trans (equal.trans (Eq.symm second))))
    exact Or.inl first
  exact not_countable injective.countable

private def shift (m : ℤ) : (ℤ → A) ≃ₜ (ℤ → A) where
  toFun x i := x (i + m)
  invFun x i := x (i - m)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  continuous_toFun := continuous_pi fun i => continuous_apply (i + m)
  continuous_invFun := continuous_pi fun i => continuous_apply (i - m)

-- Two finite coordinate requirements can always be shifted apart.
private theorem everywhere {S : Set (ℤ → A)} (large : ¬ IsMeagre S)
    (same : ∀ x y : ℤ → A, range x = range y → (x ∈ S ↔ y ∈ S))
    (U : Set (ℤ → A)) (opened : IsOpen U) (inhabited : U.Nonempty) :
    ¬ IsMeagre (U ∩ S) := by
  classical
  obtain ⟨x,hx⟩ := inhabited
  obtain ⟨F,few,fixes⟩ := p119_l36 (opened.mem_nhds hx)
  obtain ⟨lo,lower⟩ := few.bddBelow
  let D := ⋃ m : ℤ, shift m ⁻¹' U
  have openD : IsOpen D := isOpen_iUnion fun m => opened.preimage (shift m).continuous
  have denseD : Dense D := by
    apply dense_iff_inter_open.mpr
    rintro V openV ⟨y,hy⟩
    obtain ⟨G,finite,forces⟩ := p119_l36 (openV.mem_nhds hy)
    obtain ⟨hi,upper⟩ := finite.bddAbove
    let m := hi - lo + 1
    let z := fun i => if i ≤ hi then y i else x (i - m)
    refine ⟨z,forces z (fun i h => if_pos (upper h)),mem_iUnion.mpr ⟨m,fixes _ ?_⟩⟩
    intro i h
    have bound : lo ≤ i := lower h
    have far : ¬ i + m ≤ hi := by dsimp [m]; omega
    change z (i + m) = x i
    simp [z,far]
  intro small
  have missed : IsMeagre Dᶜ := by
    rw [IsMeagre,compl_compl]
    exact residual_of_dense_open openD denseD
  have shifted (m : ℤ) : IsMeagre (shift m ⁻¹' (U ∩ S)) :=
    small.preimage_of_isOpenMap (shift m).continuous (shift m).isOpenMap
  apply large
  apply (missed.union (isMeagre_iUnion shifted)).mono
  intro y hy
  by_cases hit : y ∈ D
  · obtain ⟨m,inside⟩ := mem_iUnion.mp hit
    refine Or.inr (mem_iUnion.mpr ⟨m,inside,(same y (shift m y) ?_).mp hy⟩)
    ext a
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i - m,by change y (i - m + m) = y i; rw [sub_add_cancel]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i + m,rfl⟩
  exact Or.inl hit

private theorem matchCoordinates {T : Set (ℤ → A)} (dense : Dense T) (i : ℤ) :
    IsOpen {p : T × T | p.1.val i ∈ range p.2.val} ∧
    Dense {p : T × T | p.1.val i ∈ range p.2.val} := by
  constructor
  · have description : {p : T × T | p.1.val i ∈ range p.2.val} =
        ⋃ j : ℤ, {p : T × T | p.2.val j = p.1.val i} := by
      ext p
      simp [Set.mem_range]
    rw [description]
    apply isOpen_iUnion
    intro j
    have eval (k : ℤ) : Continuous (fun x : T => x.val k) :=
      (coordinate k).comp continuous_subtype_val
    have pair : Continuous (fun p : T × T => (p.2.val j,p.1.val i)) :=
      ((eval j).comp continuous_snd).prodMk ((eval i).comp continuous_fst)
    exact (isOpen_discrete {q : A × A | q.1 = q.2}).preimage pair
  apply dense_iff_inter_open.mpr
  rintro W opened ⟨⟨x,y⟩,member⟩
  obtain ⟨U,V,_,hx,openV,hy,inside⟩ := mem_nhds_prod_iff'.mp (opened.mem_nhds member)
  obtain ⟨B,openB,rfl⟩ := isOpen_induced_iff.mp openV
  obtain ⟨z,⟨hz,hit⟩,belongs⟩ := dense_iff_inter_open.mp dense _
    (openB.inter (occursOpen (x.val i)))
    (dense_iff_inter_open.mp (occursDense (x.val i)) B openB ⟨y.val,hy⟩)
  exact ⟨(x,⟨z,belongs⟩),inside ⟨hx,hz⟩,hit⟩

private theorem witness (A : Type) [TopologicalSpace A] [DiscreteTopology A]
    [Uncountable A] (a b : A) (different : a ≠ b) :
    ∃ T : Set (ℤ → A), BaireSpace T ∧ ¬ BaireSpace (T × T) := by
  obtain ⟨S,large,other,same⟩ := splitRanges A
  let T := {x : ℤ → A | x 0 = a ↔ x ∈ S}
  have big (U : Set (ℤ → A)) (opened : IsOpen U) (inhabited : U.Nonempty) :
      ¬ IsMeagre (U ∩ T) := by
    obtain ⟨x,hx⟩ := inhabited
    let V := U ∩ {y : ℤ → A | y 0 = x 0}
    have openV : IsOpen V := opened.inter (cylinder 0 (x 0))
    have hit : V.Nonempty := ⟨x,hx,rfl⟩
    intro small
    by_cases h : x 0 = a
    · have sub : V ∩ S ⊆ U ∩ T := by
        rintro y ⟨⟨hy,first⟩,member⟩
        exact ⟨hy,iff_of_true (Eq.trans first h) member⟩
      exact everywhere large same V openV hit (small.mono sub)
    have sub : V ∩ Sᶜ ⊆ U ∩ T := by
      rintro y ⟨⟨hy,first⟩,outside⟩
      have ne : y 0 ≠ a := fun e => h (Eq.trans (Eq.symm first) e)
      exact ⟨hy,iff_of_false ne outside⟩
    exact everywhere other (fun u v eq => not_congr (same u v eq)) V openV hit (small.mono sub)
  have dense : Dense T := dense_iff_inter_open.mpr fun U opened inhabited =>
    nonempty_of_not_isMeagre (big U opened inhabited)
  refine ⟨T,theorem_9_3_3.mpr ?_,fun baire => ?_⟩
  · rintro V openV ⟨x,hx⟩ small
    obtain ⟨U,opened,rfl⟩ := isOpen_induced_iff.mp openV
    have imageSmall := (problem_9_3_8 dense ((Subtype.val : T → ℤ → A) ⁻¹' U)).mp small
    rw [image_preimage_eq_inter_range,Subtype.range_coe] at imageSmall
    exact big U opened ⟨x.val,hx⟩ imageSmall
  let test := fun i : ℤ => {p : T × T | p.1.val i ∈ range p.2.val}
  have common : Dense (⋂ i, test i ∩ Prod.swap ⁻¹' test i) := by
    apply dense_iInter_of_isOpen
    · intro i
      have h := (matchCoordinates dense i).1
      exact h.inter (h.preimage continuous_swap)
    intro i
    obtain ⟨ho,hd⟩ := matchCoordinates dense i
    exact hd.inter_of_isOpen_left (hd.preimage (Homeomorph.prodComm T T).isOpenMap) ho
  let start := fun c => {x : T | x.val 0 = c}
  have opened (c) : IsOpen (start c) :=
    (cylinder 0 c).preimage (continuous_subtype_val : Continuous (Subtype.val : T → ℤ → A))
  have existsStart (c) : (start c).Nonempty := by
    obtain ⟨x,hx,hit⟩ := dense_iff_inter_open.mp dense _
      (cylinder 0 c) ⟨fun _ => c,rfl⟩
    exact ⟨⟨x,hit⟩,hx⟩
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,matched⟩ := dense_iff_inter_open.mp common _
    ((opened a).prod (opened b)) ((existsStart a).prod (existsStart b))
  have ranges : range x.val = range y.val := by
    apply Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      exact (mem_iInter.mp matched i).1
    · rintro _ ⟨i,rfl⟩
      exact (mem_iInter.mp matched i).2
  have left : x.val 0 = a ↔ x.val ∈ S := x.property
  have right : y.val 0 = a ↔ y.val ∈ S := y.property
  exact different ((right.mpr ((same _ _ ranges).mp (left.mp hx))).symm.trans hy)

end RangeColors

-- Table 1, printed p. 333 (PDF 353:58). Equal ranges force equal
-- colors, whereas the two open cylinders require opposite colors.
theorem p353_l58 :
    ∃ X : Type, ∃ _ : TopologicalSpace X, T35Space X ∧ BaireSpace X ∧ ¬ BaireSpace (X × X) := by
  letI : TopologicalSpace ℝ := ⊥
  haveI : DiscreteTopology ℝ := ⟨rfl⟩
  obtain ⟨T,baire,square⟩ := RangeColors.witness ℝ 0 1 zero_ne_one
  exact ⟨T,inferInstance,inferInstance,baire,square⟩
abbrev TychonoffBaireSpaceWithNonBaireSquare := p353_l58

end Wilansky.TopologyForAnalysis.Appendix
