import Lebl.BasicAnalysis2.Chapter09.Square
import Lebl.BasicAnalysis2.Chapter09.Examples

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Chapter08 Lebl.BasicAnalysis1.Chapter05

theorem p074_l16_counterexample : ∃ β : ℝ → E 2,
    Pieces square 0 4 ∧ Pieces β 0 4 ∧ SimplePath square 0 4 ∧ SimplePath β 0 4 ∧
    Trace square 0 4 = Trace β 0 4 ∧ ¬∃ h, Change h 0 4 0 4 ∧ EqOn β (square ∘ h) (Icc 0 4) := by
  let β := splice (square ∘ shift 0 1) (square ∘ shift 3 0) 3
  have A : Change (shift 0 1) 0 3 1 4 := by
    convert shiftChange 0 (show (1:ℝ) < 4 by norm_num) using 1; norm_num
  have B : Change (shift 3 0) 3 4 0 1 := by
    convert shiftChange 3 zero_lt_one using 1; norm_num
  obtain ⟨k,l,u⟩ := example_9_2_2
  have e : (square ∘ shift 0 1) 3 = (square ∘ shift 3 0) 3 := by
    norm_num [shift]; exact Eq.symm l
  have i : Pieces square 1 4 := k.restrict zero_le_one (by norm_num) le_rfl
  have j : Pieces square 0 1 := k.restrict le_rfl zero_lt_one (by norm_num)
  refine ⟨β,k,(exercise_9_2_12 (proposition_9_2_6 i A) (proposition_9_2_6 j B) e).1,
    .inr ⟨u,l⟩,.inr ⟨?_,by norm_num [ClosedPath,p071_l37,β,splice,shift]⟩,?_,?_⟩
  · let h := fun t : ℝ => if t < 3 then t+1 else t-3
    have t (x) (hx : x ∈ Ico (0:ℝ) 4) : h x ∈ Ico 0 4 ∧ β x = square (h x) := by
      rcases lt_trichotomy x 3 with s|rfl|s
      · simp [h,β,splice,shift,s,s.le]; constructor <;> linarith [hx.1]
      · norm_num [h,β,splice,shift]; exact Eq.symm l
      simp [h,β,splice,shift,s.not_ge,s.not_gt]; constructor <;> linarith [hx.2]
    intro x hx y hy E
    have R := u (t x hx).1 (t y hy).1 (((t _ hx).2.symm.trans E).trans (t _ hy).2)
    unfold h at R; split_ifs at R <;> linarith [hx.1,hx.2,hy.1,hy.2]
  · unfold β
    rw [spliceImage A.1.1 B.1.1 e,p073_l35 A,p073_l35 B]
    unfold Trace p072_l12
    rw [← image_union,union_comm,Icc_union_Icc_eq_Icc zero_le_one (by norm_num : (1:ℝ) ≤ 4)]
  rintro ⟨h,H,eqβ⟩
  have Z := eqβ (left_mem_Icc.mpr k.1.le)
  have D : h 0 = 0 ∨ h 0 = 4 :=
    (em (Preserves h 0 4)).imp (fun a => ((endpoints H k.1).1 a).1)
      (fun a => ((endpoints H k.1).2 a).2.1)
  have Q := congrArg (fun z : E 2 => z 0) Z
  rcases D with r|r <;> norm_num [β,splice,shift,square,plane,r] at Q
abbrev DifferentSquareSeams := p074_l16_counterexample -- 74:16-17 A square started at a different vertex cannot be obtained by a bijective change of the entire closed parameter interval.

private theorem formY (U : Set (E 2)) : OneFormOn ydx U := by
  intro i; fin_cases i <;> simp [ydx] <;> fun_prop

private theorem squareWork : Work ydx square 0 4 = -1 := by
  have edge {a b c : ℝ} {v : E 2} (p : a ≤ b) (j : Velocity square (fun _ => v) a b)
      (e : ∀ t ∈ Icc a b, square t 1*v 0 = c) : Work ydx square a b = c*(b-a) := by
    have E (t) (ht : t ∈ Icc a b) : pairing ydx (square t) v = c := by
      simpa [pairing,Fin.sum_univ_two,ydx] using e t ht
    exact (p077_l53 (L := pairing ydx) p j (continuousOn_const.congr E)).2.trans
      ((p188_l43 (example_5_1_11 p c).1 (fun t ht => (E t ht).symm)).2.trans
        (example_5_1_11 p c).2)
  have I := p074_l73 example_9_2_2.1 (workOn (formY univ)) (fun _ _ => mem_univ _)
  have cut (x y : ℝ) (l : x ∈ Icc (0:ℝ) 4) (r : y ∈ Icc (0:ℝ) 4) :
      Work ydx square 0 y = Work ydx square 0 x + Work ydx square x y :=
    exercise_5_2_8 I (by norm_num) l r
  rw [cut 3 4 (by norm_num) (by norm_num),cut 2 3 (by norm_num) (by norm_num),
    cut 1 2 (by norm_num) (by norm_num),
    edge (c := 0) zero_le_one p071_l54.1 (fun t ht => by rw [squareSides.1 ht]; simp [plane]),
    edge (c := 0) (by norm_num) p071_l54.2.1 (by simp [plane]),
    edge (c := -1) (by norm_num) p071_l54.2.2.1
      (fun t ht => by rw [squareSides.2.2.1 ht]; norm_num [plane]),
    edge (c := 0) (by norm_num) p071_l54.2.2.2 (by simp [plane])]
  norm_num

private theorem opposite : Pieces (-square) 0 4 ∧ Work ydx (-square) 0 4 = -1 := by
  have P : Pieces (-square) 0 4 := by
    obtain ⟨p,s,i,h⟩ := example_9_2_2.1
    refine ⟨p,s,i,fun x y l e r m => ?_⟩
    obtain ⟨_,v,d,z⟩ := h x y l e r m
    exact ⟨e,-v,⟨fun t ht => (d.1 t ht).neg,d.2.neg⟩,fun t ht => neg_ne_zero.mpr (z _ ht)⟩
  have I := p074_l73 example_9_2_2.1 (workOn (formY univ)) (fun _ _ => mem_univ _)
  refine ⟨P,Eq.trans ?_ squareWork⟩
  exact (p188_l43 I (g := pull (pairing ydx) (-square)) fun t _ => by
    simp [pull,pairing,ydx,Fin.sum_univ_two,deriv.neg]).2

def NearlyInjective (γ : ℝ → E 2) (a b : ℝ) :=
  ∃ S ⊆ Icc a b, S.Finite ∧ InjOn γ (Icc a b \ S)

private theorem twoSquares {h : ℝ → ℝ} (c : Change h 4 8 0 4) :
    let γ := splice square ((-square) ∘ h) 4
    Pieces γ 0 8 ∧ NearlyInjective γ 0 8 ∧
    Trace γ 0 8 = Trace square 0 4 ∪ Trace (-square) 0 4 ∧
    Work ydx γ 0 8 = -1 + Work ydx ((-square) ∘ h) 4 8 := by
  intro γ
  have k := example_9_2_2.1
  have X : square 4 = ((-square) ∘ h) 4 := by
    rcases em (Preserves h 4 8) with i|i
    · rw [Function.comp_apply,((endpoints c k.1).1 i).1]
      ext j; fin_cases j <;> norm_num [square,plane]
    rw [Function.comp_apply,((endpoints c k.1).2 i).2.1]
    ext j; fin_cases j <;> norm_num [square,plane]
  have L := exercise_9_2_12 k (proposition_9_2_6 opposite.1 c) X
  refine ⟨L.1,?_,(spliceImage k.1 c.1.1 X).trans (congrArg (Trace square 0 4 ∪ ·)
    (p073_l35 c (-square))),(L.2 _ (formY _)).trans (by rw [squareWork])⟩
  have Y (x) (hx : x ∈ Ioo (4:ℝ) 8) : h x ∈ Ioo 0 4 := by
    have A := (exercise_9_2_1 c.1)
    rcases em (Preserves h 4 8) with i|i
    · obtain ⟨l,r⟩ := (endpoints c k.1).1 i
      rw [← r,← l,← A.image_Ioo_of_strictMonoOn c.1.1.le i]
      exact mem_image_of_mem _ hx
    obtain ⟨u,l,r⟩ := (endpoints c k.1).2 i
    rw [← l,← r,← A.image_Ioo_of_strictAntiOn c.1.1.le u]
    exact mem_image_of_mem _ hx
  have Z (t) (ht : t ∈ Ioo (0:ℝ) 4) : 0 < square t 0+square t 1 := by
    unfold square; split_ifs <;> simp [plane] <;> linarith [ht.1,ht.2]
  let S : Set ℝ := {0,4,8}
  have cases' (x) (hx : x ∈ Icc 0 8 \ S) :
      (x ∈ Ioo (0:ℝ) 4 ∧ γ x = square x) ∨ (x ∈ Ioo (4:ℝ) 8 ∧ γ x = -square (h x)) := by
    simp [S] at hx
    rcases le_or_gt x 4 with l|l
    · exact .inl ⟨by rw [mem_Ioo]; grind,if_pos l⟩
    exact .inr ⟨by rw [mem_Ioo]; grind,if_neg l.not_ge⟩
  have disj (x y) (a : x ∈ Ioo (0:ℝ) 4) (b : y ∈ Ioo (4:ℝ) 8) :
      square x ≠ -square (h y) := by
    intro e
    have t := Z x a
    rw [e] at t; simp at t; linarith [Z _ (Y _ b)]
  refine ⟨S,by norm_num [S,insert_subset_iff],by simp [S],?_⟩
  intro x hx y hy e
  rcases cases' x hx with ⟨a,u⟩|⟨a,u⟩ <;> rcases cases' y hy with ⟨b,v⟩|⟨b,v⟩ <;>
    rw [u,v] at e
  · exact example_9_2_2.2.2 (Ioo_subset_Ico_self a) (Ioo_subset_Ico_self b) e
  · exact False.elim (disj x y a b e)
  · exact False.elim (disj y x b a e.symm)
  exact c.2.injOn (Ioo_subset_Icc_self a) (Ioo_subset_Icc_self b)
    (example_9_2_2.2.2 (Ioo_subset_Ico_self (Y _ a)) (Ioo_subset_Ico_self (Y _ b)) (neg_injective e))

theorem exercise_9_2_14_counterexample :
    ∃ γ β, Pieces γ 0 8 ∧ Pieces β 0 8 ∧ NearlyInjective γ 0 8 ∧ NearlyInjective β 0 8 ∧
      Trace γ 0 8 = Trace β 0 8 ∧ OneFormOn ydx (Trace γ 0 8) ∧
      Work ydx γ 0 8 = -2 ∧ Work ydx β 0 8 = 0 := by
  let h := fun t : ℝ => 8-t
  have A : Change (shift 4 0) 4 8 0 4 := by
    convert shiftChange 4 (show (0:ℝ) < 4 by norm_num) using 1; norm_num
  have B : Change h 4 8 0 4 := by
    have p : Regular h 4 8 := ⟨by norm_num,fun _ => -1,⟨fun t _ =>
      ((hasDerivAt_id' t).const_sub 8).hasDerivWithinAt,continuousOn_const⟩,by simp⟩
    refine ⟨p.pieces,?_,?_,?_⟩
    · intro t ht; unfold h; constructor <;> linarith [ht.1,ht.2]
    · intro x _ y _ e; unfold h at e; linarith
    intro t ht; exact ⟨8-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,by unfold h; ring⟩
  have L := twoSquares A
  have R := twoSquares B
  refine ⟨_,_,L.1,R.1,L.2.1,R.2.1,L.2.2.1.trans R.2.2.1.symm,formY _,?_,?_⟩
  · rw [L.2.2.2,exercise_9_2_4_b opposite.1 A (formY _)]
    norm_num [shift,opposite.2]
  rw [R.2.2.2,exercise_9_2_4_a opposite.1 B ?_ (formY _),opposite.2]
  · norm_num
  intro i
  have l := i (left_mem_Icc.mpr B.1.1.le) (right_mem_Icc.mpr B.1.1.le) B.1.1
  norm_num [h] at l
abbrev IndependentLoopReversal := exercise_9_2_14_counterexample -- 82:43-64 Two opposite squares meet only at zero. Reversing just one square changes the cost from negative two to zero.

end Lebl.BasicAnalysis2.Chapter09
