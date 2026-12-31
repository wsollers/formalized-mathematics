import Laures.ABasicCourseInTopology.Chapter08.Klein
import Laures.ABasicCourseInTopology.Chapter07.TwoArcs

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08.KleinMotions
open Chapter06 Chapter07 Topology

-- The two moves of Figure 8.9 act on the plane, not on a formal word.
def across : Deck planeProjection :=
  ⟨{ toFun := fun p => (p.1 + 1/2,-p.2)
     invFun := fun p => (p.1 - 1/2,-p.2)
     left_inv := by rintro ⟨x,y⟩; simp
     right_inv := by rintro ⟨x,y⟩; simp
     continuous_toFun := by fun_prop
     continuous_invFun := by fun_prop },fun p => (figure_8_9 p.1 p.2).2⟩

def up : Deck planeProjection :=
  ⟨{ toFun := fun p => (p.1,p.2 + 1)
     invFun := fun p => (p.1,p.2 - 1)
     left_inv := by rintro ⟨x,y⟩; simp
     right_inv := by rintro ⟨x,y⟩; simp
     continuous_toFun := by fun_prop
     continuous_invFun := by fun_prop },fun p => (figure_8_9 p.1 p.2).1⟩

lemma slide : across * up = up⁻¹ * across := by
  apply deckDeterminedAt example_8_5_12_klein.1 (0,0)
  change ((0 : ℝ) + 1/2,-((0 : ℝ) + 1)) = (0 + 1/2,-0 - 1)
  norm_num

lemma different : across * up ≠ up * across := by
  intro e
  have atZero := congrArg (fun g : Deck planeProjection => (g.val (0,0)).2) e
  change -((0 : ℝ) + 1) = -0 + 1 at atZero
  norm_num at atZero

lemma planeOnto : Function.Surjective planeProjection :=
  (show IsQuotientMap fold from isQuotientMap_quotient_mk').surjective.comp
    (wrap_surj.prodMap wrap_surj)

theorem localPaths : LocallyPathConnectedSpace Klein :=
  p177_l31 example_8_5_12_klein.1 planeOnto

theorem paths : PathConnectedSpace Klein :=
  planeOnto.pathConnectedSpace example_8_5_12_klein.1.continuous

attribute [local instance] localPaths paths

def loops (b : Klein) : FundamentalGroup Klein b ≃* Deck planeProjection :=
  p187_l09 example_8_5_12_klein (b := b) ⟨(planeOnto b).choose,(planeOnto b).choose_spec⟩

lemma acrossOrigin (m : ℤ) : (across ^ m : Deck planeProjection).val (0,0) = ((m : ℝ)/2,0) := by
  induction m using Int.induction_on with
  | zero => rw [zpow_zero]; change ((0 : ℝ),(0 : ℝ)) = _; simp
  | succ i ih =>
    rw [add_comm (i : ℤ),zpow_add,zpow_one]
    change across.val ((across ^ (i : ℤ) : Deck planeProjection).val (0,0)) = _
    rw [ih]
    change ((i : ℝ)/2 + 1/2,-(0 : ℝ)) = _
    apply Prod.ext <;> simp <;> ring
  | pred i ih =>
    rw [sub_eq_add_neg,add_comm (-(i : ℤ)),zpow_add,zpow_neg_one]
    change (across⁻¹ : Deck planeProjection).val
      ((across ^ (-(i : ℤ)) : Deck planeProjection).val (0,0)) = _
    rw [ih]
    change (((-(i : ℤ) : ℤ) : ℝ)/2 - 1/2,-(0 : ℝ)) = _
    apply Prod.ext <;> simp <;> ring

lemma upOrigin (n : ℤ) (x : ℝ) : (up ^ n : Deck planeProjection).val (x,0) = (x,(n : ℝ)) := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero]; change (x,(0 : ℝ)) = _; simp
  | succ i ih =>
    rw [add_comm (i : ℤ),zpow_add,zpow_one]
    change up.val ((up ^ (i : ℤ) : Deck planeProjection).val (x,0)) = _
    rw [ih]
    change (x,(i : ℝ) + 1) = _
    simp [add_comm]
  | pred i ih =>
    rw [sub_eq_add_neg,add_comm (-(i : ℤ)),zpow_add,zpow_neg_one]
    change (up⁻¹ : Deck planeProjection).val
      ((up ^ (-(i : ℤ)) : Deck planeProjection).val (x,0)) = _
    rw [ih]
    change (x,((-(i : ℤ) : ℤ) : ℝ) - 1) = _
    simp [sub_eq_add_neg,add_comm]

lemma readWord (n m : ℤ) :
    (up ^ n * across ^ m : Deck planeProjection).val (0,0) = ((m : ℝ)/2,(n : ℝ)) := by
  change (up ^ n : Deck planeProjection).val ((across ^ m : Deck planeProjection).val (0,0)) = _
  rw [acrossOrigin,upOrigin]

-- The other lift to the torus shifts the first coordinate by a half
-- period. Reflection leaves the second coordinate of the origin fixed.
lemma originFiber (p : ℝ × ℝ) (same : planeProjection p = planeProjection (0,0)) :
    ∃ n m : ℤ, p = ((m : ℝ)/2,(n : ℝ)) := by
  change fold (Wrap p.1,Wrap p.2) = fold (Wrap 0,Wrap 0) at same
  have split : (Wrap p.1 = Wrap 0 ∨ Wrap p.1 = Wrap (1/2)) ∧ Wrap p.2 = Wrap 0 := by
    rcases (glide.same _ _).mp same with h|h
    · exact ⟨.inl (congrArg Prod.fst h),congrArg Prod.snd h⟩
    · change (Wrap p.1,Wrap p.2) = (-Wrap 0,(Wrap 0)⁻¹) at h
      rw [wrap_zero,inv_one] at h
      rw [turns_half,wrap_zero]
      exact ⟨.inr (congrArg Prod.fst h),congrArg Prod.snd h⟩
  obtain ⟨n,hn⟩ := (p125_l36 _ _).mp split.2
  have horiz : ∃ m : ℤ, p.1 = (m : ℝ)/2 := by
    rcases split.1 with h|h
    · obtain ⟨k,hk⟩ := (p125_l36 _ _).mp h
      exact ⟨2*k,by push_cast; linarith⟩
    · obtain ⟨k,hk⟩ := (p125_l36 _ _).mp h
      exact ⟨2*k+1,by push_cast; linarith⟩
  obtain ⟨m,hm⟩ := horiz
  exact ⟨n,m,Prod.ext hm (by change p.2 = (n : ℝ); linarith)⟩

lemma generate (g : Deck planeProjection) : ∃ n m : ℤ, g = up ^ n * across ^ m := by
  obtain ⟨n,m,h⟩ := originFiber _ (g.property (0,0))
  refine ⟨n,m,deckDeterminedAt example_8_5_12_klein.1 (0,0) ?_⟩
  exact h.trans (readWord n m).symm

end Laures.ABasicCourseInTopology.Chapter08.KleinMotions
