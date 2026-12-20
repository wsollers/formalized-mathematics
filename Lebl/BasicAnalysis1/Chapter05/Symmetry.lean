import Lebl.BasicAnalysis1.Chapter05.Primitives
import Lebl.BasicAnalysis1.Chapter03.Jumps

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Set Filter Real
open scoped Topology
variable {a b c : ℝ} {f : ℝ → ℝ}

def p206_l03 (f : ℝ → ℝ) := ((∀ x, f x = -f (-x)), (∀ x, f x = f (-x)))
abbrev OddAndEvenConditions := p206_l03

theorem zeroPrimitive (e : a < b) (h : ContinuousOn f (Icc a b))
    (w : ∀ x ∈ Icc a b, area f a x = 0) : ∀ x ∈ Icc a b, f x = 0 := by
  intro x hx
  have u := (exercise_5_3_4 h (left_mem_Icc.mpr e.le) x hx)
  have v := (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt (s := Icc a b)
  have t := v.congr (f₁ := area f a) w (w _ hx)
  exact (u.derivWithin (uniqueDiffOn_Icc e x hx)).symm.trans (t.derivWithin (uniqueDiffOn_Icc e x hx))

theorem exercise_5_3_8 (e : a < b) (h : ContinuousOn f (Icc a b))
    (w : ∀ x ∈ Icc a b, area f a x = area f x b) : ∀ x ∈ Icc a b, f x = 0 := by
  refine zeroPrimitive e h fun x hx => ?_
  linarith [w x hx,w a (left_mem_Icc.mpr e.le),(point f a).2,
    (proposition_5_2_2 hx.1 hx.2).2 (lemma_5_2_7 e.le h)]
abbrev EqualAreasAtEveryCut := @exercise_5_3_8

theorem exercise_5_3_9 (e : a < b) (h : ContinuousOn f (Icc a b))
    (w : ∀ x ∈ Icc a b, x ∈ Chapter03.rationals → area f a x = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  refine zeroPrimitive e h fun x hx => ?_
  by_contra n
  obtain ⟨δ,i,k⟩ := Metric.continuousWithinAt_iff.mp
    ((theorem_5_3_3 (lemma_5_2_7 e.le h)).1 x hx) _ (abs_pos.mpr n)
  obtain ⟨q,u,v⟩ := exists_rat_btwn
    (show max a (x-δ) < min b (x+δ) by
      rw [max_lt_iff,lt_min_iff,lt_min_iff]; exact ⟨⟨e,by linarith [hx.1]⟩,by constructor <;> linarith [hx.2]⟩)
  obtain ⟨l,r⟩ := max_lt_iff.mp u
  obtain ⟨m,s⟩ := lt_min_iff.mp v
  have t := k (show (q:ℝ) ∈ Icc a b from ⟨l.le,m.le⟩)
    (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  simpa [Real.dist_eq,w _ ⟨l.le,m.le⟩ ⟨q,rfl⟩] using t
abbrev RationalCutsDetermineIntegrand := @exercise_5_3_9

theorem reflection (h : RI f (-b) (-a)) (k : RI (fun x => f (-x)) a b) :
    area (fun x => f (-x)) a b = area f (-b) (-a) := by
  apply k.determine
  intro p
  have t : ∃ q : Part (-b) (-a), q.L f = p.L (fun x => f (-x)) ∧ q.U f = p.U (fun x => f (-x)) := by
    clear k h
    induction p with
    | point => exact ⟨.point _,rfl,rfl⟩
    | @cell x y e =>
      have i : f '' Icc (-y) (-x) = (fun t => f (-t)) '' Icc x y := by
        ext z
        constructor <;> rintro ⟨t,⟨l,r⟩,rfl⟩
        · exact ⟨-t,⟨by linarith,by linarith⟩,by simp⟩
        · exact ⟨-t,⟨by linarith,by linarith⟩,rfl⟩
      exact ⟨.cell (neg_lt_neg e),by simp [Part.L,Part.sum,lo,i,sub_eq_add_neg,add_comm],by simp [Part.U,Part.sum,hi,i,sub_eq_add_neg,add_comm]⟩
    | join p q l r =>
      obtain ⟨u,i,j⟩ := l
      obtain ⟨v,k,s⟩ := r
      exact ⟨v.join u,by simp [i,k,add_comm],by simp [j,s,add_comm]⟩
  obtain ⟨q,i,j⟩ := t
  rw [← i,← j]; exact h.bounds q

theorem oddCancel (e : 0 ≤ a) (i : RI f (-a) a) (w : ∀ x ∈ Icc (-a) a, f x = -f (-x)) :
    area f (-a) a = 0 := by
  have l := (exercise_5_2_1 i)
  have k := p188_l43 l.1 (g := fun x => f (-x)) fun x hx => by simp [w x hx]
  have t := reflection (a := -a) (b := a) (by simpa) k.1
  rw [neg_neg] at t; linarith [l.2,k.2]

theorem exercise_5_3_10_a (e : 0 < a) (h : ContinuousOn f (Icc (-a) a))
    (w : ∀ x, f x = -f (-x)) : area f (-a) a = 0 :=
  oddCancel e.le (lemma_5_2_7 (by linarith) h) fun x _ => w x
abbrev OddCancellation := @exercise_5_3_10_a

theorem exercise_5_3_10_b (e : 0 < a) (h : ContinuousOn f (Icc (-a) a))
    (w : ∀ x, f x = f (-x)) : area f (-a) a = 2*area f 0 a := by
  have t := proposition_5_2_2 (f := f) (neg_nonpos.mpr e.le) e.le
  have k := lemma_5_2_7 (by linarith) h
  obtain ⟨l,r⟩ := t.1.mp k
  have s := p188_l43 r (g := fun x => f (-x)) fun x _ => w x
  have i := reflection (a := 0) (b := a) (by simpa) s.1
  rw [neg_zero] at i; linarith [t.2 k,s.2]
abbrev EvenDoubling := @exercise_5_3_10_b

def rapid (x : ℝ) := sin (1/x)
theorem exercise_5_3_11_a (e : a ≤ b) (d : ℝ) :
    RI (fun x => if x = 0 then d else rapid x) a b := by
  have i : RI rapid a b := by
    apply theorem_5_2_9 e ⟨-1,1,fun x _ => ⟨neg_one_le_sin _,sin_le_one _⟩⟩
    apply (finite_singleton (0:ℝ)).subset
    intro x hx
    by_contra n
    exact hx.2 ((Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id (show x ≠ 0 from n))).continuousWithinAt)
  exact (proposition_5_2_10 i (finite_singleton 0) (fun _ hx => (if_neg hx.2).symm)).1
abbrev ArbitraryValueAtRapidOscillation := @exercise_5_3_11_a

theorem exercise_5_3_11_b (d : ℝ) :
    area (fun x => if x = 0 then d else rapid x) (-1) 1 = 0 := by
  have i : RI rapid (-1) 1 := (proposition_5_2_10
    (exercise_5_3_11_a (by norm_num : (-1:ℝ) ≤ 1) d) (finite_singleton 0)
    (g := rapid) (fun _ hx => if_neg hx.2)).1
  exact (proposition_5_2_10 i (finite_singleton 0)
    (g := fun x => if x = 0 then d else rapid x) (fun _ hx => (if_neg hx.2).symm)).2.trans
    (oddCancel zero_le_one i fun x _ => by simp [rapid])
abbrev RapidOscillationCancellation := exercise_5_3_11_b

end Lebl.BasicAnalysis1.Chapter05
