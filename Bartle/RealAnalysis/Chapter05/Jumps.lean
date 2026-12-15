import Bartle.RealAnalysis.Chapter05.Monotone
import Bartle.RealAnalysis.Chapter03.Selections

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Chapter03 Chapter04
open scoped Classical
variable {A : Set ℝ} {a b c x y : ℝ} {f : ℝ → ℝ}

theorem theorem_5_6_4 (m : p161_l32 f A) : {x ∈ A | ¬ ContinuousWithinAt f A x}.Countable :=
  m.elim (fun h => h.countable_not_continuousWithinAt) fun h => h.countable_not_continuousWithinAt
theorem p163_l15 (i : OrdConnected A) (m : MonotoneOn f A) :
    {x ∈ A | ¬ ContinuousWithinAt f A x} = {x ∈ A | 0 < jump f A x} := by
  ext x
  exact and_congr_right fun h => by
    rw [theorem_5_6_3 i m h]
    exact ⟨fun e => lt_of_le_of_ne (figure_5_6_1 m h).2.2 (Ne.symm e),fun t => t.ne'⟩

theorem belowLow (m : MonotoneOn f A) (p : x ∈ A) (q : y ∈ A) (e : x < y) :
    f x ≤ low f A y := by
  have l : before A y := ⟨x,p,e⟩
  rw [low,if_pos l]
  exact le_csSup ⟨_,boundL m q⟩ ⟨x,⟨p,e⟩,rfl⟩
theorem aboveHigh (m : MonotoneOn f A) (p : x ∈ A) (q : y ∈ A) (e : x < y) :
    high f A x ≤ f y := by
  have r : after A x := ⟨y,q,e⟩
  rw [high,if_pos r]
  exact csInf_le ⟨_,boundR m p⟩ ⟨y,⟨q,e⟩,rfl⟩
theorem orderedJumps (i : OrdConnected A) (m : MonotoneOn f A) (p : x ∈ A) (q : y ∈ A) (e : x < y) :
    high f A x ≤ low f A y := by
  obtain ⟨z,l,r⟩ := exists_between e
  have h := i.out p q (show z ∈ Icc x y from ⟨l.le,r.le⟩)
  exact (aboveHigh m p h l).trans (belowLow m h q r)
theorem p163_l19 (l : a ≤ b) (m : MonotoneOn f (Icc a b)) (S : Finset ℝ)
    (h : ∀ x ∈ S, x ∈ Icc a b) :
    0 ≤ ∑ x ∈ S, jump f (Icc a b) x ∧ (∑ x ∈ S, jump f (Icc a b) x) ≤ f b-f a := by
  refine ⟨Finset.sum_nonneg fun x hx => (figure_5_6_1 m (h x hx)).2.2,?_⟩
  have aux (T : Finset ℝ) (u : ∀ x ∈ T, x ∈ Icc a b) (M : ℝ)
      (L : f a ≤ M) (H : ∀ x ∈ T, high f (Icc a b) x ≤ M) :
      (∑ x ∈ T, jump f (Icc a b) x) ≤ M-f a := by
    induction T using Finset.induction_on_max generalizing M with
    | empty => simpa using sub_nonneg.mpr L
    | insert x T k ih =>
      have t : x ∈ Icc a b := u x (by simp)
      have U (y : ℝ) (j : y ∈ T) := u y (Finset.mem_insert_of_mem j)
      have F : f a ≤ low f (Icc a b) x := by
        rcases t.1.eq_or_lt with e|e
        · subst x
          have n : ¬ before (Icc a b) a := fun ⟨_,j,r⟩ => j.1.not_gt r
          simp [low,n]
        exact belowLow m (left_mem_Icc.mpr l) t e
      have R := ih U _ F fun y j => orderedJumps ordConnected_Icc m (U y j) t (k y j)
      rw [Finset.sum_insert (show x ∉ T from fun j => (k x j).false)]
      change high f (Icc a b) x - low f (Icc a b) x + _ ≤ _
      linarith [H x (by simp)]
  exact aux S h _ (m (left_mem_Icc.mpr l) (right_mem_Icc.mpr l) l) fun x hx => by
    rcases (h x hx).2.eq_or_lt with e|e
    · subst x
      have n : ¬ after (Icc a b) b := fun ⟨_,j,r⟩ => (not_lt_of_ge j.2) r
      simp [high,n]
    exact aboveHigh m (h x hx) (right_mem_Icc.mpr l) e
theorem figure_5_6_2 (l : a ≤ b) (m : MonotoneOn f (Icc a b)) (S : Finset ℝ)
    (h : ∀ x ∈ S, x ∈ Icc a b) :
    f a ≤ f a + ∑ x ∈ S, jump f (Icc a b) x ∧ f a + (∑ x ∈ S, jump f (Icc a b) x) ≤ f b := by
  constructor <;> linarith [p163_l19 l m S h]
theorem p163_l26_corrected (l : a ≤ b) (m : MonotoneOn f (Icc a b)) (r : f a < f b)
    {k : ℕ} (hk : 0 < k) (S : Finset ℝ)
    (h : ∀ x ∈ S, x ∈ Icc a b ∧ (f b-f a)/k ≤ jump f (Icc a b) x) : S.card ≤ k := by
  have H := (Finset.sum_le_sum (s := S) (fun x hx => (h x hx).2)).trans
    (p163_l19 l m S (fun x hx => (h x hx).1)).2
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)] at H
  have t : (S.card:ℝ) ≤ k := le_of_mul_le_mul_right (by linarith) (sub_pos.mpr r)
  exact_mod_cast t
theorem p163_l26_counterexample :
    let f := fun _ : ℝ => (0:ℝ)
    MonotoneOn f (Icc 0 1) ∧ (1:ℕ) < ({0,1} : Finset ℝ).card ∧
      ∀ x ∈ ({0,1} : Finset ℝ), x ∈ Icc (0:ℝ) 1 ∧ (f 1-f 0)/1 ≤ jump f (Icc 0 1) x := by
  have m : MonotoneOn (fun _ : ℝ => (0:ℝ)) (Icc 0 1) := fun _ _ _ _ _ => le_rfl
  refine ⟨m,by norm_num,fun x hx => ?_⟩
  have i : x ∈ Icc (0:ℝ) 1 := by simp at hx; rcases hx with rfl|rfl <;> norm_num
  exact ⟨i,by simpa using (figure_5_6_1 m i).2.2⟩
theorem p164_l03 (m : p161_l32 f univ) (h : p141_l50 f) :
    Continuous f ∧ ∀ x, f x = f 1*x := by
  have e : ∃ x, ContinuousAt f x := by
    by_contra! k
    apply (not_countable_univ (α := ℝ))
    apply (theorem_5_6_4 m).mono
    intro x _
    exact ⟨mem_univ x,by simpa only [continuousWithinAt_univ] using k x⟩
  obtain ⟨x,p⟩ := e
  exact ⟨exercise_5_2_12 h p,exercise_5_2_13 h (exercise_5_2_12 h p)⟩

theorem exercise_5_6_5 (l : a < b) (m : MonotoneOn f (Icc a b)) :
    ContinuousWithinAt f (Icc a b) a ↔ f a = sInf (f '' Ioc a b) := by
  have t := p162_l25 ordConnected_Icc m ⟨left_mem_Icc.mpr l.le,fun _ hx => hx.1⟩
    ⟨b,right_mem_Icc.mpr l.le,l⟩
  have e : Icc a b ∩ Ioi a = Ioc a b := by ext x; simp; grind
  simpa [Rvals,e] using t.1
theorem hint_5_6_6 (m : MonotoneOn f A) (h : c ∈ A) (u : x ∈ A ∩ Iio c) (v : y ∈ A ∩ Ioi c) :
    0 ≤ jump f A c ∧ jump f A c ≤ f y-f x :=
  ⟨(figure_5_6_1 m h).2.2,sub_le_sub (aboveHigh m h v.1 v.2) (belowLow m u.1 h u.2)⟩
theorem exercise_5_6_6 (i : OrdConnected A) (m : MonotoneOn f A) (h : c ∈ A)
    (l : before A c) (r : after A c) :
    ContinuousWithinAt f A c ↔ ∃ u : SeqR, (∀ n ≥ 1, u n ∈ A) ∧
      (∀ n ≥ 1, u (2*n-1) < c ∧ c < u (2*n)) ∧ Lim u c ∧ Lim (f ∘ u) (f c) := by
  constructor
  · intro p
    obtain ⟨v,t,V⟩ := theorem_4_1_2.mp (approachingLeft i h l)
    obtain ⟨w,s,W⟩ := theorem_4_1_2.mp (approachingRight i h r)
    let u : SeqR := fun n => if n % 2 = 1 then v ((n+1)/2) else w (n/2)
    have L (n : ℕ) (hn : 1 ≤ n) : u (2*n-1) = v n := by
      simp only [u,if_pos (by omega : (2*n-1)%2=1),show (2*n-1+1)/2=n by omega]
    have R (n : ℕ) (_ : 1 ≤ n) : u (2*n) = w n := by simp [u]
    have M (n : ℕ) (hn : 1 ≤ n) : u n ∈ A := by
      unfold u; split
      · exact (V _ (by omega)).1.1
      · exact (W _ (by omega)).1.1
    have T := (exercise_3_4_5 L R).mpr ⟨t,s⟩
    exact ⟨u,M,fun n hn => by rw [L n hn,R n hn]; exact ⟨(V n hn).1.2,(W n hn).1.2⟩,
      T,(theorem_5_1_3 h).mp p u M T⟩
  · rintro ⟨u,U,E,T,F⟩
    have w := F.comp evenMono.tendsto_atTop
    have v := F.comp oddMono.tendsto_atTop
    have B : jump f A c ≤ f c-f c := ge_of_tendsto (w.sub v)
      ((eventually_ge_atTop 1).mono fun n hn => (hint_5_6_6 m h
        ⟨U _ (by omega : 1 ≤ 2*n-1),(E n hn).1⟩ ⟨U _ (by omega : 1 ≤ 2*n),(E n hn).2⟩).2)
    exact (theorem_5_6_3 i m h).mpr (le_antisymm (by simpa using B) (figure_5_6_1 m h).2.2)
theorem exercise_5_6_7 (m : MonotoneOn f A) (h : c ∈ A) (l : before A c) (r : after A c) :
    IsGLB {z | ∃ x ∈ A ∩ Iio c, ∃ y ∈ A ∩ Ioi c, z = f y-f x} (jump f A c) := by
  constructor
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (hint_5_6_6 m h hx hy).2
  intro z hz
  rw [jump,p162_l33,if_pos r,if_pos l]
  by_contra! t
  let ε := (z-(sInf (Rvals f A c)-sSup (Lvals f A c)))/3
  have he : 0 < ε := div_pos (sub_pos.mpr t) (by norm_num)
  obtain ⟨_,⟨x,hx,rfl⟩,u⟩ := exists_lt_of_lt_csSup (l.image f) (sub_lt_self _ he)
  obtain ⟨_,⟨y,hy,rfl⟩,v⟩ := exists_lt_of_csInf_lt (r.image f) (lt_add_of_pos_right _ he)
  have q : z ≤ f y-f x := hz ⟨x,hx,y,hy,rfl⟩
  dsimp only [ε,Lvals,Rvals] at *
  linarith

abbrev CountableFailures := @theorem_5_6_4
abbrev JumpLocus := @p163_l15
abbrev JumpSum := @p163_l19
abbrev StackedJumps := @figure_5_6_2
abbrev LargeJumps := @p163_l26_corrected
abbrev ConstantThreshold := @p163_l26_counterexample
abbrev MonotoneAdditive := @p164_l03
abbrev InitialInfimum := @exercise_5_6_5
abbrev AlternatingJumpBound := @hint_5_6_6
abbrev AlternatingContinuity := @exercise_5_6_6
abbrev JumpInfimum := @exercise_5_6_7

end
end Bartle.RealAnalysis.Chapter05
