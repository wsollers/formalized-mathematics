import Laures.ABasicCourseInTopology.Chapter08.KleinTriples
import Laures.ABasicCourseInTopology.Chapter08.Counting
import Mathlib.GroupTheory.SpecificGroups.Cyclic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open CategoryTheory
attribute [local instance] KleinMotions.paths KleinMotions.localPaths

namespace KleinTriples
abbrev Triple := Cover.{0,0} Klein
abbrev SheetsAt (P : Triple) := Fiber P.p base
abbrev act (P : Triple) := P.covering.monodromyPerm base

-- Intertwining the two drawn moves suffices, since the compatible
-- loops form a subgroup.
lemma extend {P Q : Triple} (f : SheetsAt P → SheetsAt Q)
    (ha : ∀ x, f (act P a x) = act Q a (f x))
    (hb : ∀ x, f (act P b x) = act Q b (f x)) (g : Loop) :
    ∀ x, f (act P g x) = act Q g (f x) := by
  let H : Subgroup Loop := {
    carrier := {l | ∀ x, f (act P l x) = act Q l (f x)}
    one_mem' := fun x => by simp only [map_one,Equiv.Perm.one_apply]
    mul_mem' := fun {l k} hl hk x => by
      rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hl,hk]
    inv_mem' := fun {l} hl x => by
      apply (act Q l).injective
      rw [← hl]
      simp only [map_inv,Equiv.Perm.inv_def,Equiv.apply_symm_apply] }
  exact generators H ha hb g

lemma compare {P Q : Triple} {u v : SheetMap}
    (F : Diagram P a b u v) (G : Diagram Q a b u v) : Nonempty (P ≅ Q) := by
  let e := F.label.trans G.label.symm
  have labels (x) : G.label (e x) = F.label x := G.label.apply_symm_apply _
  have ha (x) : e (act P a x) = act Q a (e x) := by
    apply G.label.injective
    change G.label (e (P.covering.monodromy a x)) = G.label (Q.covering.monodromy a (e x))
    rw [labels,F.alongA,G.alongA,labels]
  have hb (x) : e (act P b x) = act Q b (e x) := by
    apply G.label.injective
    change G.label (e (P.covering.monodromy b x)) = G.label (Q.covering.monodromy b (e x))
    rw [labels,F.alongD,G.alongD,labels]
  let comparison : (fiberAt base).obj P ≅ (fiberAt base).obj Q :=
    NatIso.ofComponents (fun _ => e.toIso)
      (fun {_ _} g => ConcreteCategory.hom_ext _ _ fun x => extend (P := P) (Q := Q) e ha hb g x)
  letI := corollary_8_5_1 (universalImpliesSemilocal example_8_5_12_klein KleinMotions.planeOnto) base
  exact ⟨(fiberAt base).preimageIso comparison⟩

theorem classify (P : Triple) [PathConnectedSpace P.total] (size : Nat.card (SheetsAt P) = 3) :
    Nonempty (P ≅ left.object) ∨ Nonempty (P ≅ right.object) := by
  let e : SheetsAt P ≃ SheetLabel := (Nat.equivFinOfCardPos (show Nat.card (SheetsAt P) ≠ 0 by
    rw [size]; decide)).trans (finCongr size)
  let u := e.permCongr (act P a)
  let v := e.permCongr (act P b)
  have rel (i) : v (u (v i)) = u i := by
    have h := congrArg (act P) relation
    rw [map_mul,map_mul] at h
    simpa only [u,v,Equiv.permCongr_apply,e.symm_apply_apply,Equiv.Perm.mul_apply] using
      congrArg e (Equiv.Perm.congr_fun h (e.symm i))
  have moves (i) : u i ≠ i ∨ v i ≠ i := by
    by_contra! fixed
    let x := e.symm i
    letI := P.covering.fundamentalGroupMulAction base
    let H := MulAction.stabilizer Loop x
    have ha : a ∈ H := e.injective (fixed.1.trans (e.apply_symm_apply i).symm)
    have hb : b ∈ H := e.injective (fixed.2.trans (e.apply_symm_apply i).symm)
    obtain ⟨l,hl⟩ := (theorem_8_3_5_orbit P.covering x (e.symm (cycle i))).mpr
      (PathConnectedSpace.joined _ _)
    have same : P.covering.monodromy l x = x := generators H ha hb l
    exact (show ∀ i, cycle i ≠ i by decide) i (e.symm.injective (hl.symm.trans same))
  obtain ⟨f,bij,matchPair⟩ := p189_l07 u v rel moves
  let label := e.trans (Equiv.ofBijective f bij)
  have build (U V : SheetMap) (hu : intertwines f u U) (hv : intertwines f v V) :
      Nonempty (Diagram P a b U V) := by
    refine ⟨⟨label,fun x => ?_,fun x => ?_⟩⟩
    · change f (e (act P a x)) = U (f (e x))
      simpa only [u,Equiv.permCongr_apply,e.symm_apply_apply] using hu (e x)
    change f (e (act P b x)) = V (f (e x))
    simpa only [v,Equiv.permCongr_apply,e.symm_apply_apply] using hv (e x)
  rcases matchPair with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact .inl (compare (build _ _ hu hv).some leftDiagram)
  exact .inr (compare (build _ _ hu hv).some rightDiagram)

abbrev zeroSheet := leftDiagram.label.symm 0
abbrev image := imageAt left.cover zeroSheet

private lemma fixes (g : Loop) (x : SheetsAt left.object) :
    g ∈ imageAt left.cover x ↔ act left.object g x = x := by
  letI := left.cover.fundamentalGroupMulAction base
  rw [theorem_8_3_5_stabilizer]
  rfl

-- Lift the reverse cycle through the marked sheet. The label
-- permutation is determined everywhere by commutation with transport.
lemma backward : ∃ d : Deck left.p, ∀ x : SheetsAt left.object,
    d.val x.val = (leftDiagram.label.symm (inverseCycle (leftDiagram.label x))).val := by
  let F := leftDiagram
  let shift (x : SheetsAt left.object) := F.label.symm (inverseCycle (F.label x))
  have label (x) : F.label (shift x) = inverseCycle (F.label x) := F.label.apply_symm_apply _
  have ha (x) : shift (act left.object a x) = act left.object a (shift x) := by
    apply F.label.injective
    change F.label (shift (left.cover.monodromy a x)) = F.label (left.cover.monodromy a (shift x))
    rw [label,F.alongA,F.alongA,label]
    exact p184_l28.1 _
  have hb (x) : shift (act left.object b x) = act left.object b (shift x) := by
    apply F.label.injective
    change F.label (shift (left.cover.monodromy b x)) = F.label (left.cover.monodromy b (shift x))
    rw [label,F.alongD,F.alongD,label]
    rfl
  have commute := extend (P := left.object) (Q := left.object) shift ha hb
  have inj : Function.Injective shift := fun x y eq => F.label.injective
    ((show Function.Injective inverseCycle by unfold Function.Injective; decide)
      (F.label.symm.injective eq))
  have same : imageAt left.cover zeroSheet = imageAt left.cover (shift zeroSheet) := by
    ext l
    rw [fixes,fixes,← commute,inj.eq_iff]
  obtain ⟨d,hd⟩ := deckFromEqualImages left.cover (x := zeroSheet) (y := shift zeroSheet) same
  refine ⟨d,fun x => ?_⟩
  obtain ⟨l,hl⟩ := (theorem_8_3_5_orbit left.cover zeroSheet x).mpr (PathConnectedSpace.joined _ _)
  rw [← hl]
  have h := deckCommutesWithTransport left.cover d l zeroSheet
  rw [show (⟨d.val zeroSheet.val,(d.property _).trans zeroSheet.property⟩ : Fiber left.p base) =
      shift zeroSheet from Subtype.ext hd] at h
  exact (congrArg Subtype.val h).symm.trans (congrArg Subtype.val (commute l zeroSheet).symm)

lemma transitive : TransitiveAt left.p base := by
  obtain ⟨d,hd⟩ := backward
  intro x y
  let e := leftDiagram.label
  rcases p184_l28.2.2.2 (e x) (e y) with h|h|h
  · exact ⟨1,congrArg Subtype.val (e.injective h.symm)⟩
  · refine ⟨d,(hd x).trans ?_⟩
    exact congrArg Subtype.val ((congrArg e.symm h.symm).trans (e.symm_apply_apply y))
  let z := e.symm (inverseCycle (e x))
  have hz : e z = inverseCycle (e x) := e.apply_symm_apply _
  refine ⟨d * d,(congrArg d.val (hd x)).trans ((hd z).trans ?_)⟩
  change (e.symm (inverseCycle (e z))).val = y.val
  rw [hz,← h,e.symm_apply_apply]

theorem normal : image.Normal := (p184_l14 left.cover zeroSheet).mp transitive

lemma quotient :
    letI := normal
    Nonempty ((Loop ⧸ image) ≃* Multiplicative (ZMod 3)) ∧
      QuotientGroup.mk' image b = 1 ∧
      ∀ q : Loop ⧸ image, ∃ m : ℤ, q = QuotientGroup.mk' image a ^ m := by
  letI := normal
  have order : Nat.card (Loop ⧸ image) = 3 :=
    Nat.card_eq_of_equiv_fin ((exercise_8_3_139 left.cover zeroSheet).trans leftDiagram.label)
  have killed : QuotientGroup.mk' image b = 1 := by
    apply (QuotientGroup.eq_one_iff b).mpr
    exact (fixes b zeroSheet).mpr (leftDiagram.label.injective (leftDiagram.alongD zeroSheet))
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨⟨mulEquivOfPrimeCardEq order (by simp [Nat.card_eq_fintype_card])⟩,killed,?_⟩
  intro q
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨n,m,word⟩ := loopWord g
  refine ⟨m,?_⟩
  change QuotientGroup.mk' image g = _
  rw [word,map_mul,map_zpow,map_zpow,killed,one_zpow,one_mul]

end KleinTriples
open KleinTriples

theorem example_8_5_9_triple :
    Regular left.p ∧
    (∃ d : Deck left.p, ∀ x : SheetsAt left.object,
      d.val x.val = (leftDiagram.label.symm (inverseCycle (leftDiagram.label x))).val) ∧
    (letI := KleinTriples.normal
     Nonempty ((Loop ⧸ image) ≃* Multiplicative (ZMod 3)) ∧
       QuotientGroup.mk' image b = 1 ∧
       ∀ q : Loop ⧸ image, ∃ m : ℤ, q = QuotientGroup.mk' image a ^ m) :=
  ⟨⟨left.cover,inferInstance,transitiveOnEveryFiber left.cover transitive⟩,backward,KleinTriples.quotient⟩
abbrev FirstKleinTripleQuotient := example_8_5_9_triple

theorem exercise_8_5_145_exhaustive :
    ¬ Regular right.p ∧ IsEmpty (left.object ≅ right.object) ∧
    ∀ P : Cover.{0,0} Klein, PathConnectedSpace P.total → Nat.card (Fiber P.p base) = 3 →
      Nonempty (P ≅ left.object) ∨ Nonempty (P ≅ right.object) :=
  ⟨exercise_8_5_145_regular rightDiagram,exercise_8_4_142 leftDiagram rightDiagram,
    fun P connected size => @classify P connected size⟩
abbrev OnlyTwoKleinTriples := exercise_8_5_145_exhaustive

end Laures.ABasicCourseInTopology.Chapter08
