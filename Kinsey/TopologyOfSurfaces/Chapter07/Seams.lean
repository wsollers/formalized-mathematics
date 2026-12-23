import Kinsey.TopologyOfSurfaces.Chapter07.Bottle
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Set Topology Filter Chapter04
noncomputable section

abbrev p174_l07 (n : ℕ) := Equiv.Perm (Fin n)
abbrev SheetPermutation := p174_l07

/-- The body of a cut surface and the union of the collars of the cuts.
On the overlap `none` denotes a lower lip and `some i` the upper lip of cut i. -/
structure Cut (B I : Type) [TopologicalSpace B] where
  body : Set B
  collars : Set B
  bodyOpen : IsOpen body
  collarsOpen : IsOpen collars
  cover : ∀ x, x ∈ body ∨ x ∈ collars
  lip : B → Option I
  stable : ∀ x ∈ body ∩ collars, ∀ᶠ y in 𝓝 x, lip y = lip x

variable {B I : Type} [TopologicalSpace B] {n : ℕ}
  (S : Cut B I) (p : I → Equiv.Perm (Fin n))

def crossing (x : B) : Equiv.Perm (Fin n) :=
  match S.lip x with
  | none => Equiv.refl _
  | some i => p i

def changeLabel : Bool → Bool → B → Fin n → Fin n
  | false,true,x => crossing S p x
  | true,false,x => (crossing S p x).symm
  | _,_,_ => id

open Classical in
def example_7_20 : FiberBundleCore Bool B (Fin n) where
  baseSet b := if b then S.collars else S.body
  isOpen_baseSet := by intro b; cases b; exact S.bodyOpen; exact S.collarsOpen
  indexAt x := if x ∈ S.body then false else true
  mem_baseSet_at x := by
    by_cases hx : x ∈ S.body
    · simp [hx]
    · simp [hx,(S.cover x).resolve_left hx]
  coordChange := changeLabel S p
  coordChange_self := by intro i x h v; cases i <;> rfl
  coordChange_comp := by intro i j k x h v; cases i <;> cases j <;> cases k <;> simp [changeLabel]
  continuousOn_coordChange := by
    intro i j z hz
    by_cases e : i = j
    · subst j; cases i <;> exact continuous_snd.continuousWithinAt
    have hx : z.1 ∈ S.body ∩ S.collars := by
      cases i <;> cases j <;> simp_all [mem_prod,mem_inter_iff,and_comm]
    have hc : Continuous (fun y : B × Fin n => changeLabel S p i j z.1 y.2) :=
      continuous_of_discreteTopology.comp continuous_snd
    apply ContinuousAt.continuousWithinAt
    apply hc.continuousAt.congr
    filter_upwards [continuous_fst.continuousAt.eventually (S.stable z.1 hx)] with y hy
    cases i <;> cases j <;> simp [changeLabel,crossing,hy]
abbrev GlueBySheetPermutations := @example_7_20

theorem p174_l15 [NeZero n] :
    IsCoveringMap (example_7_20 S p).proj ∧ Function.Surjective (example_7_20 S p).proj ∧
    ∀ b, Nat.card ↥((example_7_20 S p).proj ⁻¹' {b}) = n := by
  let Z := example_7_20 S p
  have ev (x) : IsEvenlyCovered Z.proj x (Fin n) :=
    .of_trivialization (Z.mem_localTrivAt_baseSet x)
  refine ⟨fun b => (ev b).to_isEvenlyCovered_preimage,
    fun b => ⟨⟨b,(0 : Fin n)⟩,rfl⟩,fun b => ?_⟩
  rw [← Nat.card_congr (ev b).fiberHomeomorph.toEquiv,Nat.card_fin]
abbrev GluedSheetNumber := @p174_l15

/-- Individual collars must join the corresponding two lips. -/
structure Cut.Linked (S : Cut B I) : Prop where
  body : IsConnected S.body
  meet : ∀ x ∈ S.collars, ∃ W ⊆ S.collars, IsPreconnected W ∧ x ∈ W ∧
    ∃ y ∈ W, y ∈ S.body ∧ S.lip y = none
  cross : ∀ i, ∃ W ⊆ S.collars, IsPreconnected W ∧
    (∃ x ∈ W, x ∈ S.body ∧ S.lip x = some i) ∧
    ∃ y ∈ W, y ∈ S.body ∧ S.lip y = none

def TransitiveLabels (p : I → Equiv.Perm (Fin n)) :=
  ∀ g : Fin n → Bool, (∀ i j, g j = g (p i j)) → ∀ j k, g j = g k

lemma bodyConnection (h : S.Linked) (ht : TransitiveLabels p) [NeZero n] :
    ConnectedSpace (example_7_20 S p).TotalSpace := by
  let Z := example_7_20 S p
  obtain ⟨o,ho⟩ := h.body.1
  haveI : Nonempty Z.TotalSpace := ⟨⟨o,(0 : Fin n)⟩⟩
  refine { toPreconnectedSpace := preconnectedSpace_of_forall_constant ?_, toNonempty := inferInstance }
  intro f hf
  let a (i : Bool) (j : Fin n) (x : B) := (Z.localTriv i).toOpenPartialHomeomorph.symm (x,j)
  have same (i : Bool) (j : Fin n) {W : Set B} (hw : IsPreconnected W)
      (hs : W ⊆ Z.baseSet i) {x y} (hx : x ∈ W) (hy : y ∈ W) :
      f (a i j x) = f (a i j y) :=
    hw.constant (hf.comp_continuousOn
      ((Z.localTriv i).continuousOn_symm_prodMk_left (v := j) |>.mono hs)) hx hy
  let g := fun j => f (a false j o)
  have body (x) (hx : x ∈ S.body) (j) : f (a false j x) = g j :=
    same false j h.body.2 (fun _ h => h) hx ho
  have switch (x) (j) : a false j x = a true (crossing S p x j) x := by
    change (⟨x,changeLabel S p false (Z.indexAt x) x j⟩ : Z.TotalSpace) =
      ⟨x,changeLabel S p true (Z.indexAt x) x (crossing S p x j)⟩
    cases Z.indexAt x <;> simp [changeLabel]
  have lower (x) (hx : x ∈ S.body) (hl : S.lip x = none) (j) : f (a true j x) = g j := by
    have eq := body x hx j
    rw [switch] at eq
    simpa [crossing,hl] using eq
  have move (i j) : g j = g (p i j) := by
    obtain ⟨W,hs,hw,⟨x,hx,hb,hu⟩,y,hy,hc,hl⟩ := h.cross i
    rw [← body x hb j,switch,← lower y hc hl]
    simpa [crossing,hu] using same true (p i j) hw hs hx hy
  have value (z : Z.TotalSpace) : f z = g 0 := by
    rcases z with ⟨x,j⟩
    by_cases hx : x ∈ S.body
    · have eq : a false j x = ⟨x,j⟩ := by
        rw [show a false j x = _ from Z.localTriv_symm_apply false (x,j)]
        simp [Z,example_7_20,hx,changeLabel]
      rw [← eq,body x hx,ht g move j 0]
    · have eq : a true j x = ⟨x,j⟩ := by
        rw [show a true j x = _ from Z.localTriv_symm_apply true (x,j)]
        simp [Z,example_7_20,hx,changeLabel]
      obtain ⟨W,hs,hw,hwx,y,hy,hb,hl⟩ := h.meet x ((S.cover x).resolve_left hx)
      rw [← eq,same true j hw hs hwx hy,lower y hb hl,ht g move j 0]
  exact fun x y => (value x).trans (value y).symm

def fourCuts : Bool → Equiv.Perm (Fin 4)
  | false => ⟨![2,0,1,3],![1,2,0,3],by intro i; fin_cases i <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  | true => ⟨![1,0,3,2],![1,0,3,2],by intro i; fin_cases i <;> rfl,
      by intro i; fin_cases i <;> rfl⟩

def fiveCuts : Bool → Equiv.Perm (Fin 5)
  | false => ⟨![2,1,0,4,3],![2,1,0,4,3],by intro i; fin_cases i <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  | true => ⟨![4,3,2,1,0],![4,3,2,1,0],by intro i; fin_cases i <;> rfl,
      by intro i; fin_cases i <;> rfl⟩

def twoCuts : Bool → Equiv.Perm (Fin 2)
  | false => Equiv.swap 0 1
  | true => Equiv.refl _

def Drawing (S : Cut B Bool) (p : Bool → Equiv.Perm (Fin n)) :=
  IsCoveringMap (example_7_20 S p).proj ∧ (∀ x, Nat.card ↥((example_7_20 S p).proj ⁻¹' {x}) = n) ∧
  ConnectedSpace (example_7_20 S p).TotalSpace

lemma drawing (S : Cut B Bool) (h : S.Linked) (p : Bool → Equiv.Perm (Fin n))
    [NeZero n] (hp : TransitiveLabels p) : Drawing S p :=
  ⟨(p174_l15 S p).1,(p174_l15 S p).2.2,bodyConnection S p h hp⟩

theorem exercise_7_13 (S : Cut B Bool) (h : S.Linked) : Drawing S twoCuts := by
  apply drawing S h
  intro g hg j k
  have e : g 0 = g 1 := hg false 0
  fin_cases j <;> fin_cases k <;> first | rfl | exact e | exact e.symm
abbrev DoubleAcrossLeftCut := @exercise_7_13

theorem figure_7_23 (S : Cut B Bool) (h : S.Linked) : Drawing S fourCuts := by
  apply drawing S h
  intro g hg j k
  have a : g 0 = g 2 := hg false 0
  have b : g 1 = g 0 := hg false 1
  have c : g 2 = g 3 := hg true 2
  have eq (i : Fin 4) : g i = g 0 := by fin_cases i <;> first
    | rfl | exact b | exact a.symm | exact c.symm.trans a.symm
  exact (eq j).trans (eq k).symm
abbrev FourLabelDiagramConnected := @figure_7_23

theorem exercise_7_14 (S : Cut B Bool) (h : S.Linked) : Drawing S fiveCuts := by
  apply drawing S h
  intro g hg j k
  have a : g 0 = g 2 := hg false 0
  have b : g 0 = g 4 := hg true 0
  have c : g 3 = g 4 := hg false 3
  have d : g 1 = g 3 := hg true 1
  have eq (i : Fin 5) : g i = g 0 := by fin_cases i <;> first
    | rfl | exact a.symm | exact b.symm | exact c.trans b.symm | exact d.trans (c.trans b.symm)
  exact (eq j).trans (eq k).symm
abbrev FiveLabelDiagramConnected := @exercise_7_14

def circularCut (b : B → Circle) (hb : Continuous b) : Cut B Unit where
  body := {x | -1 < (b x : ℂ).re}
  collars := {x | (b x : ℂ).re < 1}
  bodyOpen := isOpen_lt continuous_const (by fun_prop)
  collarsOpen := isOpen_lt (by fun_prop) continuous_const
  cover := by
    intro x
    change -1 < (b x : ℂ).re ∨ (b x : ℂ).re < 1
    by_cases h : -1 < (b x : ℂ).re
    · exact .inl h
    · exact .inr (by linarith)
  lip x := if 0 < (b x : ℂ).im then some () else none
  stable := by
    intro x hx
    change -1 < (b x : ℂ).re ∧ (b x : ℂ).re < 1 at hx
    have hc : Continuous (fun y => (b y : ℂ).im) := by fun_prop
    have hn : (b x : ℂ).im ≠ 0 := by
      intro h
      have e := Circle.normSq_coe (b x)
      rw [Complex.normSq_apply,h] at e
      nlinarith [hx.1,hx.2]
    rcases lt_or_gt_of_ne hn with h|h
    · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with y hy
      simp [not_lt.mpr h.le,not_lt.mpr (show (b y : ℂ).im < 0 from hy).le]
    · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with y hy
      simp [h,show 0 < (b y : ℂ).im from hy]

def third : Unit → Equiv.Perm (Fin 3) :=
  fun _ => ⟨![1,2,0],![2,0,1],by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩

theorem exercise_7_15 :
    ∃ Z : FiberBundleCore Bool KleinBottle (Fin 3), IsCoveringMap Z.proj ∧
      Function.Surjective Z.proj ∧ ∀ x, Nat.card ↥(Z.proj ⁻¹' {x}) = 3 := by
  obtain ⟨e⟩ := exercise_7_10_model
  let S := circularCut (fun x => (e x).val.1) (continuous_subtype_val.fst.comp e.continuous)
  exact ⟨example_7_20 S third,p174_l15 S third⟩
abbrev ThreeLabelsAroundBottle := exercise_7_15

end
end Kinsey.TopologyOfSurfaces.Chapter07
