import Laures.ABasicCourseInTopology.Chapter02.SquareQuotients
import Mathlib.Topology.Connected.TotallyDisconnected

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Topology Function Set
open scoped unitInterval Classical

abbrev Band := Circle × ↥I
abbrev HalfStrips := Bool × ↥I × ↥I

-- The last coordinate measures distance from the cut, with a separate zero on each side.
def nextHalf (n : ℤ) (b : Bool) := if Even n then b else !b

inductive CutSeam (n : ℤ) : HalfStrips → HalfStrips → Prop where
  | join (b : Bool) (r : I) : CutSeam n (b,1,r) (nextHalf n b,0,r)

abbrev CutStrip (n : ℤ) := Quot (CutSeam n)

private theorem stripModel {n : ℤ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (F : HalfStrips → Y) (hc : Continuous F) (hs : Surjective F)
    (hj : ∀ b r, F (b,1,r) = F (nextHalf n b,0,r))
    (hk : ∀ x y, F x = F y → Quot.mk (CutSeam n) x = Quot.mk _ y) :
    Nonempty (CutStrip n ≃ₜ Y) := by
  have hr : ∀ x y, CutSeam n x y → F x = F y := by
    intro x y e
    cases e with
    | join b r => exact hj b r
  obtain ⟨e,_⟩ := equalFiberHomeomorph isQuotientMap_quot_mk (hc.isClosedMap.isQuotientMap hc hs)
    (fun x y => ⟨fun h => congrArg (Quot.lift F hr) h,hk x y⟩)
  exact ⟨e⟩

theorem exercise_2_4_43_even (n : ℤ) (hn : Even n) :
    ∃ e : CutStrip n ≃ₜ Bool × Band, ∀ x y, y ∈ connectedComponent x ↔
      (e y).1 = (e x).1 := by
  let F : HalfStrips → Bool × Band := fun p => (p.1,turn p.2.1,p.2.2)
  have hc : Continuous F := continuous_fst.prodMk
    ((turn_identification.continuous.comp continuous_snd.fst).prodMk continuous_snd.snd)
  have hs : Surjective F := by
    rintro ⟨b,z,r⟩
    obtain ⟨t,rfl⟩ := turn_identification.surjective z
    exact ⟨(b,t,r),rfl⟩
  have model : Nonempty (CutStrip n ≃ₜ Bool × Band) := by
    apply stripModel F hc hs
    · intro b r
      simp [F,nextHalf,hn,turn_ends]
    · rintro ⟨b,t,r⟩ ⟨c,s,u⟩ h
      obtain ⟨hb,ht,hr⟩ := (show b = c ∧ turn t = turn s ∧ r = u by
        simpa [F] using h)
      subst c
      subst u
      exact respectsTurn (fun a => Quot.mk (CutSeam n) (b,a,r))
        (by simpa [nextHalf,hn] using (Quot.sound (CutSeam.join (n := n) b r)).symm) ht
  obtain ⟨e⟩ := model
  refine ⟨e,fun x y => ?_⟩
  constructor
  · intro hy
    have h := (continuous_fst.comp e.continuous).image_connectedComponent_eq_singleton x
    have hm := mem_image_of_mem (Prod.fst ∘ e) hy
    rw [h] at hm
    exact hm
  · intro he
    let g : Band → CutStrip n := fun p => e.symm ((e x).1,p)
    have hg : Continuous g := e.symm.continuous.comp (continuous_const.prodMk continuous_id)
    apply (isConnected_range hg).subset_connectedComponent
      (show x ∈ range g from ⟨(e x).2, e.symm_apply_apply x⟩)
    exact ⟨(e y).2,by simp [g,← he]⟩
abbrev EvenCutTwoCylinders := exercise_2_4_43_even

private def phase (b : Bool) (t : I) : I :=
  if b then ⟨(t.val+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
  else ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

private lemma halfTurn (b : Bool) : turn (phase b 1) = turn (phase (!b) 0) := by
  cases b
  · exact congrArg turn (Subtype.ext (by norm_num [phase]))
  · rw [show phase true 1 = 1 by ext; norm_num [phase],
        show phase (!true) 0 = 0 by ext; norm_num [phase]]
    exact turn_ends.symm

private lemma halfKernel (b c : Bool) (t s : I) (h : turn (phase b t) = turn (phase c s)) :
    (b = c ∧ t = s) ∨ (c = !b ∧ t = 1 ∧ s = 0) ∨ (b = !c ∧ s = 1 ∧ t = 0) := by
  have ht₀ := t.property.1
  have ht₁ := t.property.2
  have hs₀ := s.property.1
  have hs₁ := s.property.2
  have he : (phase b t).val = (phase c s).val ∨
      ((phase b t).val = 0 ∨ (phase b t).val = 1) ∧
      ((phase c s).val = 0 ∨ (phase c s).val = 1) := by
    simpa only [mem_insert_iff,mem_singleton_iff,Subtype.ext_iff,
      Set.Icc.coe_zero,Set.Icc.coe_one] using (example_2_4_7_kernel _ _).mp h
  cases b <;> cases c <;>
    simp only [phase, Bool.false_eq_true, ↓reduceIte] at he <;>
    rcases he with e|⟨e|e,f|f⟩ <;>
    first
    | exact Or.inl ⟨rfl, Subtype.ext (by linarith)⟩
    | exact Or.inr (Or.inl ⟨rfl, Subtype.ext (by change t.val = 1; linarith),
        Subtype.ext (by change s.val = 0; linarith)⟩)
    | exact Or.inr (Or.inr ⟨rfl, Subtype.ext (by change s.val = 1; linarith),
        Subtype.ext (by change t.val = 0; linarith)⟩)

theorem exercise_2_4_43_odd (n : ℤ) (hn : ¬ Even n) :
    Nonempty (CutStrip n ≃ₜ Band) ∧ ConnectedSpace (CutStrip n) := by
  let F : HalfStrips → Band := fun p => (turn (phase p.1 p.2.1),p.2.2)
  have hc : Continuous F := by
    apply continuous_prod_of_discrete_left.mpr
    intro b
    have hp : Continuous (phase b) := by
      cases b
      · change Continuous (fun t : I => (⟨t.val / 2, by
          constructor <;> linarith [t.property.1, t.property.2]⟩ : I))
        apply Continuous.subtype_mk
        fun_prop
      · change Continuous (fun t : I => (⟨(t.val + 1) / 2, by
          constructor <;> linarith [t.property.1, t.property.2]⟩ : I))
        apply Continuous.subtype_mk
        fun_prop
    exact (turn_identification.continuous.comp (hp.comp continuous_fst)).prodMk continuous_snd
  have hs : Surjective F := by
    rintro ⟨z,r⟩
    obtain ⟨t,rfl⟩ := turn_identification.surjective z
    by_cases h : t.val ≤ 1/2
    · let s : I := ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
      exact ⟨(false,s,r),Prod.ext (congrArg turn (Subtype.ext
        (show (2*t.val)/2 = t.val by ring))) rfl⟩
    · let s : I := ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩
      exact ⟨(true,s,r),Prod.ext (congrArg turn (Subtype.ext
        (show (2*t.val-1+1)/2 = t.val by ring))) rfl⟩
  have model : Nonempty (CutStrip n ≃ₜ Band) := by
    apply stripModel F hc hs
    · intro b r
      simp [F,nextHalf,hn,halfTurn]
    · rintro ⟨b,t,r⟩ ⟨c,s,u⟩ h
      have e : r = u := congrArg Prod.snd h
      subst u
      rcases halfKernel b c t s (congrArg Prod.fst h) with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · rfl
      · simpa [nextHalf,hn] using Quot.sound (CutSeam.join (n := n) b r)
      · simpa [nextHalf,hn] using (Quot.sound (CutSeam.join (n := n) c r)).symm
  obtain ⟨e⟩ := model
  exact ⟨⟨e⟩,e.connectedSpace_iff.mpr inferInstance⟩
abbrev OddCutOneCylinder := exercise_2_4_43_odd

theorem exercise_2_4_43_type : Nonempty (MappingTorus (Homeomorph.refl ↥I) ≃ₜ Band) := by
  let F : ↥I × ↥I → Band := fun p => (turn p.1,p.2)
  have hc : Continuous F := (turn_identification.continuous.comp continuous_fst).prodMk continuous_snd
  have hs : Surjective F := by
    rintro ⟨z,r⟩
    obtain ⟨t,rfl⟩ := turn_identification.surjective z
    exact ⟨(t,r),rfl⟩
  let h := Homeomorph.refl ↥I
  have hr : ∀ x y, EndSeam h x y → F x = F y := by
    intro x y a
    cases a
    exact Prod.ext turn_ends.symm rfl
  have hk : ∀ x y, Quot.mk (EndSeam h) x = Quot.mk _ y ↔ F x = F y := by
    rintro ⟨s,r⟩ ⟨t,u⟩
    refine ⟨fun e => congrArg (Quot.lift F hr) e,fun e => ?_⟩
    have eu : r = u := congrArg Prod.snd e
    subst u
    exact respectsTurn (fun a => Quot.mk (EndSeam h) (a,r))
      (Quot.sound (EndSeam.glue (h := h) r)).symm (congrArg Prod.fst e)
  obtain ⟨e,_⟩ := equalFiberHomeomorph isQuotientMap_quot_mk (hc.isClosedMap.isQuotientMap hc hs) hk
  exact ⟨e⟩
abbrev CylinderIsUntwistedBand := exercise_2_4_43_type

end Laures.ABasicCourseInTopology.Chapter02
