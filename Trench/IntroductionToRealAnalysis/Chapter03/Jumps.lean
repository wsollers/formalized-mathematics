import Trench.IntroductionToRealAnalysis.Chapter03.Stieltjes

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set
variable {a b c d u v r s x y : ℝ} {f g h k : ℝ → ℝ}

private theorem rs_split (p : Part a b) (e : ∀ x ∈ Icc a b, k x = g x+h x+c)
    (i : rsTag p f k v) : ∃ l r, rsTag p f g l ∧ rsTag p f h r ∧ v = l+r := by
  induction p generalizing v with
  | point => exact ⟨0,0,rfl,rfl,by rw [show v = 0 from i,add_zero]⟩
  | cell w =>
    obtain ⟨t,ht,rfl⟩ := i
    exact ⟨_,_,⟨t,ht,rfl⟩,⟨t,ht,rfl⟩,by rw [e _ (right_mem_Icc.mpr w.le),
      e _ (left_mem_Icc.mpr w.le)]; ring⟩
  | join p q l r =>
    obtain ⟨_,_,i,j,rfl⟩ := i
    obtain ⟨_,_,m,n,rfl⟩ := l (fun t ht => e t ⟨ht.1,ht.2.trans q.le⟩) i
    obtain ⟨_,_,s,t,rfl⟩ := r (fun t ht => e t ⟨p.le.trans ht.1,ht.2⟩) j
    exact ⟨_,_,⟨_,_,m,s,rfl⟩,⟨_,_,n,t,rfl⟩,by ring⟩

private theorem rs_add (l : HasStieltjes f g a b u) (r : HasStieltjes f h a b v)
    (e : ∀ x ∈ Icc a b, k x = g x+h x+c) : HasStieltjes f k a b (u+v) := by
  intro ε t
  obtain ⟨δ,i,L⟩ := l _ (half_pos t)
  obtain ⟨η,j,R⟩ := r _ (half_pos t)
  refine ⟨_,lt_min i j,fun p hp v hv => ?_⟩
  obtain ⟨_,_,m,n,rfl⟩ := rs_split p e hv
  obtain ⟨a,b⟩ := abs_lt.mp (L p (p.imp hp fun _ _ _ _ _ z => (lt_min_iff.mp z).1) _ m)
  obtain ⟨x,y⟩ := abs_lt.mp (R p (p.imp hp fun _ _ _ _ _ z => (lt_min_iff.mp z).2) _ n)
  rw [abs_lt]; constructor <;> linarith

private theorem jump (h : ContinuousWithinAt f (Icc a b) c)
    (l : ∀ x < c, g x = u) (r : ∀ x > c, g x = v)
    (m : g c = u ∨ g c = v) : HasStieltjes f g a b (f c*(g b-g a)) := by
  intro ε t
  obtain ⟨η,i,j⟩ := smallProduct |v-u| t
  obtain ⟨δ,w,H⟩ := Metric.continuousWithinAt_iff.mp h η i
  have aux {x y : ℝ} (p : Part x y) (hx : a ≤ x) (hy : y ≤ b)
      (hp : p.fine δ) (hv : rsTag p f g s) :
      |s-f c*(g y-g x)| ≤ η*|g y-g x| := by
    induction p generalizing s with
    | point => simp [show s = 0 from hv]
    | @cell x y e =>
      obtain ⟨z,hz,rfl⟩ := hv
      rw [← sub_mul,abs_mul]
      rcases lt_or_ge y c with k|k
      · simp [l y k,l x (e.trans k)]
      rcases lt_or_ge c x with q|q
      · simp [r x q,r y (q.trans e)]
      change y-x < δ at hp
      have t := H (show z ∈ Icc a b from ⟨hx.trans hz.1,hz.2.trans hy⟩)
        (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hz.1,hz.2])
      rw [Real.dist_eq] at t
      exact mul_le_mul_of_nonneg_right t.le (abs_nonneg _)
    | @join x y z p q L R =>
      obtain ⟨s,t,hs,ht,rfl⟩ := hv
      have same : g x = g y ∨ g y = g z := by
        rcases lt_trichotomy y c with k|rfl|k
        · exact Or.inl ((l x (p.le.trans_lt k)).trans (l y k).symm)
        · rcases p.le.eq_or_lt with w|w
          · exact Or.inl (congrArg g w)
          rcases q.le.eq_or_lt with z|z
          · exact Or.inr (congrArg g z)
          rw [l _ w,r _ z]; exact m.imp Eq.symm id
        · exact Or.inr ((r y k).trans (r z (k.trans_le q.le)).symm)
      rw [show s+t-f c*(g z-g x) = (s-f c*(g y-g x))+(t-f c*(g z-g y)) by ring]
      apply (abs_add_le _ _).trans
      apply (add_le_add (L hx (q.le.trans hy) hp.1 hs) (R (hx.trans p.le) hy hp.2 ht)).trans
      rcases same with e|e <;> simp [e]
  refine ⟨δ,w,fun p hp s hs => (aux p le_rfl le_rfl hp hs).trans_lt ?_⟩
  have values (x : ℝ) : g x = u ∨ g x = v := by
    rcases lt_trichotomy x c with h|rfl|h
    · exact Or.inl (l _ h)
    · exact m
    · exact Or.inr (r _ h)
  rcases values a with h|h <;> rcases values b with k|k <;>
    simp only [h,k,sub_self,abs_zero,mul_zero] <;> first | exact t | rwa [mul_comm] | rwa [abs_sub_comm,mul_comm]

inductive Plateau (f g : ℝ → ℝ) (a b : ℝ) : ℝ → ℝ → ℝ → Prop
  | cell {x y u} (l : a ≤ x) (e : x < y) (r : y ≤ b)
      (hx : ContinuousWithinAt f (Icc a b) x) (hy : ContinuousWithinAt f (Icc a b) y)
      (hg : ∀ t ∈ Ioo x y, g t = u) :
      Plateau f g a b x y (f x*(u-g x)+f y*(g y-u))
  | append {x y z l r} (i : x < y) (j : y < z) :
      Plateau f g a b x y l → Plateau f g a b y z r → Plateau f g a b x z (l+r)

private theorem plateaus (H : Plateau f g a b x y v) :
    HasStieltjes f (fun t => g (max x (min y t))) a b v := by
  induction H with
  | @cell x y u l e r hx hy hg =>
    let L := fun t => if x < t then u-g x else 0
    let R := fun t => if t < y then 0 else g y-u
    have i := jump (g := L) (u := 0) (v := u-g x) hx
      (fun t ht => if_neg ht.not_gt) (fun t ht => if_pos ht) (Or.inl (if_neg (lt_irrefl _)))
    have j := jump (g := R) (u := 0) (v := g y-u) hy
      (fun t ht => if_pos ht) (fun t ht => if_neg ht.not_gt) (Or.inr (if_neg (lt_irrefl _)))
    simp only [L,if_pos (e.trans_le r),if_neg l.not_gt,sub_zero] at i
    simp only [R,if_pos (l.trans_lt e),if_neg r.not_gt,sub_zero] at j
    apply rs_add (c := g x) i j
    intro t _
    rcases le_or_gt t x with k|k
    · rw [min_eq_right (k.trans e.le),max_eq_left k,if_neg k.not_gt,if_pos (k.trans_lt e)]; ring
    rcases lt_or_ge t y with h|h
    · rw [min_eq_right h.le,max_eq_right k.le,hg _ ⟨k,h⟩,if_pos k,if_pos h]; ring
    · rw [min_eq_left h,max_eq_right e.le,if_pos k,if_neg h.not_gt]; ring
  | @append x y z l r i j _ _ p q =>
    apply rs_add (c := -g y) p q
    intro t _
    rcases le_total t y with h|h
    · rw [min_eq_right (h.trans j.le),min_eq_right h,min_eq_right (h.trans j.le),max_eq_left h]; ring
    · rw [min_eq_left h,max_eq_right i.le,max_eq_right (le_min j.le h),
        max_eq_right (i.le.trans (le_min j.le h))]; ring

theorem exercise_3_1_15 (h : Plateau f g a b a b v) : HasStieltjes f g a b v := by
  have w (p : Part a b) (x : ℝ) (k : rsTag p f g x) :
      rsTag p f (fun t => g (max a (min b t))) x := by
    suffices ∀ {a' b' : ℝ}, a ≤ a' → b' ≤ b → ∀ p : Part a' b', ∀ v,
        rsTag p f g v → rsTag p f (fun t => g (max a (min b t))) v from this le_rfl le_rfl p x k
    intro a' b' l r q
    induction q with
    | point => exact fun _ t => t
    | cell e =>
      simp only [rsTag,min_eq_right r,min_eq_right (e.le.trans r),max_eq_right l,
        max_eq_right (l.trans e.le),imp_self,implies_true]
    | join p q i j =>
      rintro _ ⟨_,_,u,v,rfl⟩
      exact ⟨_,_,i l (q.le.trans r) _ u,j (l.trans p.le) r _ v,rfl⟩
  intro ε t
  obtain ⟨δ,i,H⟩ := plateaus h ε t
  exact ⟨δ,i,fun p hp v hv => H p hp v (w p v hv)⟩
abbrev FinitePlateausSumOneSidedJumps := @exercise_3_1_15 -- 136:58-64

theorem exercise_3_1_14_corrected (l : a < d) (r : d < b)
    (ha : ContinuousWithinAt f (Icc a b) a) (hd : ContinuousAt f d)
    (hb : ContinuousWithinAt f (Icc a b) b)
    (i : ∀ t ∈ Ioo a d, g t = u) (j : ∀ t ∈ Ioo d b, g t = v) :
    HasStieltjes f g a b (f a*(u-g a)+f d*(v-u)+f b*(g b-v)) := by
  convert exercise_3_1_15 (Plateau.append l r
    (.cell le_rfl l r.le ha hd.continuousWithinAt i)
    (.cell l.le r le_rfl hd.continuousWithinAt hb j)) using 1
  ring
abbrev TwoPlateausCancelArbitraryMiddleValue := @exercise_3_1_14_corrected -- 136:47-57

theorem exercise_3_1_14_counterexample :
    (0:ℝ) < 2 ∧ (2:ℝ) < 3 ∧ (0:ℝ) < 1 ∧ (2:ℝ) ∉ Ioo (0:ℝ) 1 := by norm_num
abbrev UnrelatedUpperBoundDoesNotLocateJump := exercise_3_1_14_counterexample -- 136:48-54

theorem exercise_3_1_14 (e : a < b) (l : a < d) (_ : d < c)
    (ha : ContinuousWithinAt f (Icc a b) a) (hd : ContinuousAt f d)
    (hb : ContinuousWithinAt f (Icc a b) b)
    (i : ∀ t ∈ Ioo a d, g t = u) (j : ∀ t ∈ Ioo d b, g t = v) :
    HasStieltjes f g a b (if d < b then f a*(u-g a)+f d*(v-u)+f b*(g b-v)
      else f a*(u-g a)+f b*(g b-u)) := by
  split
  · exact exercise_3_1_14_corrected l ‹d < b› ha hd hb i j
  · rename_i h
    exact exercise_3_1_15 (.cell le_rfl e le_rfl ha hb fun t ht =>
      i t ⟨ht.1,ht.2.trans_le (le_of_not_gt h)⟩)
abbrev StepIntegralIncludingExteriorCut := @exercise_3_1_14 -- 136:47-57

theorem answer_3_1_14_counterexample :
    let g := fun _ : ℝ => (1:ℝ)
    (∀ t ∈ Ioo (0:ℝ) 2, g t = 1) ∧ (∀ t ∈ Ioo (2:ℝ) 1, g t = 2) ∧
    HasStieltjes id g 0 1 0 ∧
    ¬ HasStieltjes id g 0 1 (id 0*(1-g 0)+id 2*(2-1)+id 1*(g 1-2)) := by
  intro g
  have Z := answer_3_1_16_a id 0 1
  refine ⟨fun _ _ => rfl,fun _ h => by linarith [h.1,h.2],Z,?_⟩
  intro H
  obtain ⟨δ,hδ,A⟩ := H (1/2) (by norm_num)
  obtain ⟨η,hη,B⟩ := Z (1/2) (by norm_num)
  obtain ⟨p,hp⟩ := smallGrid zero_le_one (lt_min hδ hη)
  obtain ⟨v,hv⟩ := rs_exists p id g
  obtain ⟨l,r⟩ := lt_min_iff.mp ((width_lt p (lt_min hδ hη)).mpr hp)
  have a := (abs_lt.mp (A p ((width_lt p hδ).mp l) v hv)).1
  have b := (abs_lt.mp (B p ((width_lt p hη).mp r) v hv)).2
  norm_num [g] at a b; linarith
abbrev VacuousSecondPlateauCannotContribute := answer_3_1_14_counterexample -- 563:73-73

end Trench.IntroductionToRealAnalysis.Chapter03
