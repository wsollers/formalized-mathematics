import Lebl.BasicAnalysis1.Chapter05.Continuity

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Set Filter
open scoped Topology
variable {a b c d δ : ℝ} {f g : ℝ → ℝ}

theorem endpoints (e : a ≤ b) (h : Bounds f a b c d)
    (l : c ∈ f '' Icc a b) (r : d ∈ f '' Icc a b) :
    lo f a b = c ∧ hi f a b = d := by
  obtain ⟨i,j⟩ := h.extrema e
  obtain ⟨x,hx,rfl⟩ := l
  obtain ⟨y,hy,rfl⟩ := r
  have w : Bd f a b := ⟨_,_,h⟩
  exact ⟨le_antisymm (w.localBounds x hx).1 i,le_antisymm j (w.localBounds y hy).2⟩

theorem increasingBounds (h : MonotoneOn f (Icc a b)) : Bounds f a b (f a) (f b) :=
  fun x hx => ⟨h ⟨le_rfl,hx.1.trans hx.2⟩ hx hx.1,h hx ⟨hx.1.trans hx.2,le_rfl⟩ hx.2⟩

theorem incEnds (e : a ≤ b) (h : MonotoneOn f (Icc a b)) :
    lo f a b = f a ∧ hi f a b = f b :=
  endpoints e (increasingBounds h) ⟨_,left_mem_Icc.mpr e,rfl⟩ ⟨_,right_mem_Icc.mpr e,rfl⟩

theorem p199_l07 (p : Part a b) (w : p.all fun x y => y-x = δ)
    (h : MonotoneOn f (Icc a b)) : p.U f - p.L f = (f b-f a)*δ := by
  induction p with
  | point => simp [Part.L,Part.U,Part.sum]
  | cell e =>
    obtain ⟨l,r⟩ := incEnds e.le h
    simp only [Part.L,Part.U,Part.sum,l,r,sub_mul]
    change _ - _ = δ at w
    rw [w]
  | join p q l r =>
    rw [Part.joinU,Part.joinL]
    linarith [l w.1 (h.mono (Icc_subset_Icc le_rfl q.le)),r w.2 (h.mono (Icc_subset_Icc p.le le_rfl))]
abbrev UniformIncreasingGap := @p199_l07

theorem exercise_5_2_14_a (e : a ≤ b) (h : MonotoneOn f (Icc a b)) : RI f a b := by
  rcases e.eq_or_lt with rfl|e
  · exact (point f a).1
  refine integrableOfSmallGaps ⟨_,_,increasingBounds h⟩ fun ε u => ?_
  obtain ⟨n,hn,t⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat ((f b-f a)*(b-a))).eventually (gt_mem_nhds u))).exists
  obtain ⟨p,w,_⟩ := grid e n hn
  exact ⟨p,by rw [p199_l07 p w h,← mul_div_assoc]; exact t⟩
abbrev IncreasingUniformTelescoping := @exercise_5_2_14_a

theorem exercise_5_2_14_b (e : a ≤ b) (h : AntitoneOn f (Icc a b)) : RI f a b := by
  have w : MonotoneOn (fun x => -f x) (Icc a b) := fun _ i _ j k => neg_le_neg (h i j k)
  simpa using (exercise_5_2_1 (exercise_5_2_14_a e w)).1
abbrev DecreasingByNegation := @exercise_5_2_14_b

theorem exercise_5_2_14_c (e : a ≤ b) (h : MonotoneOn f (Icc a b))
    (k : MonotoneOn g (Icc a b)) : RI (fun x => f x-g x) a b :=
  ((exercise_5_2_14_a e h).sub (exercise_5_2_14_a e k)).1
abbrev DifferencesOfIncreasingFunctions := @exercise_5_2_14_c

def p199_l53 (u : ℝ → ℝ) (a b : ℝ) := ∃ f g : ℝ → ℝ,
  MonotoneOn f (Icc a b) ∧ MonotoneOn g (Icc a b) ∧ EqOn u (fun t => f t - g t) (Icc a b)
abbrev DifferenceFormOfBoundedVariation := p199_l53

theorem proposition_5_2_11 (e : a ≤ b) (h : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    RI f a b := h.elim (exercise_5_2_14_a e) (exercise_5_2_14_b e)
abbrev MonotoneIntegrability := @proposition_5_2_11

theorem example_5_1_14 (e : 0 < b) :
    let f := fun x : ℝ => 1/(1+x)
    RI f 0 b ∧ ∀ n : ℕ, 0 < n → ∃ p : Part 0 b, Grid p n (b/n) ∧
      p.U f - p.L f = b^2/(n*(b+1)) := by
  intro f
  have h : AntitoneOn f (Icc 0 b) := fun x i y j k =>
    one_div_le_one_div_of_le (by linarith [i.1]) (by linarith)
  have gap {x y δ : ℝ} (p : Part x y) (w : p.all fun x y => y-x = δ) (l : 0 ≤ x) (r : y ≤ b) :
      p.U f - p.L f = (f x-f y)*δ := by
    induction p with
    | point => simp [Part.L,Part.U,Part.sum]
    | @cell x y t =>
      have k : Bounds f x y (f y) (f x) := fun z hz =>
        ⟨h (Icc_subset_Icc l r hz) ⟨l.trans t.le,r⟩ hz.2,h ⟨l,t.le.trans r⟩ (Icc_subset_Icc l r hz) hz.1⟩
      obtain ⟨i,j⟩ := endpoints t.le k ⟨_,right_mem_Icc.mpr t.le,rfl⟩ ⟨_,left_mem_Icc.mpr t.le,rfl⟩
      simp only [Part.L,Part.U,Part.sum,i,j,show y-x = δ from w,sub_mul]
    | join p q i j =>
      rw [Part.joinU,Part.joinL]
      linarith [i w.1 l (q.le.trans r),j w.2 (l.trans p.le) r]
  refine ⟨exercise_5_2_14_b e.le h,fun n hn => ?_⟩
  obtain ⟨p,hp⟩ := grid e n hn
  rw [sub_zero] at hp
  refine ⟨p,hp,?_⟩
  rw [gap p hp.1 le_rfl le_rfl]
  have u : (0:ℝ) < n := by exact_mod_cast hn
  dsimp [f]; field_simp; ring
abbrev UniformReciprocalGap := @example_5_1_14

theorem exercise_5_1_1 :
    let p := (Part.cell (show (0:ℝ) < 0.1 by norm_num)).join
      ((Part.cell (show (0.1:ℝ) < 0.4 by norm_num)).join (.cell (show (0.4:ℝ) < 1 by norm_num)))
    p.L (fun x => x^3) = 0.0387 ∧ p.U (fun x => x^3) = 0.6193 := by
  have t (x y : ℝ) (h : 0 ≤ x) (e : x ≤ y) :=
    incEnds e (f := fun z => z^3) fun u i v _ l => pow_le_pow_left₀ (h.trans i.1) l _
  obtain ⟨i,j⟩ := t 0 0.1 le_rfl (by norm_num)
  obtain ⟨k,l⟩ := t 0.1 0.4 (by norm_num) (by norm_num)
  obtain ⟨m,n⟩ := t 0.4 1 (by norm_num) (by norm_num)
  simp only [Part.L,Part.U,Part.sum,i,j,k,l,m,n]
  norm_num
abbrev CubicNonuniformSums := exercise_5_1_1

theorem exercise_5_1_2 : Has (fun x => x) 0 1 (1/2) := by
  have t : MonotoneOn (fun x : ℝ => x) (Icc 0 1) := fun _ _ _ _ k => k
  have h : RI (fun x => x) 0 1 := by
    refine integrableOfSmallGaps ⟨_,_,increasingBounds t⟩ fun ε u => ?_
    obtain ⟨n,hn,v⟩ := ((eventually_gt_atTop (0:ℕ)).and
      ((tendsto_const_div_atTop_nhds_zero_nat 1).eventually (gt_mem_nhds u))).exists
    obtain ⟨p,w,_⟩ := grid zero_lt_one n hn
    exact ⟨p,by rw [p199_l07 p w t]; simpa using v⟩
  refine ⟨h,h.determine fun p => ?_⟩
  have w {x y : ℝ} (p : Part x y) : p.tag (fun t => t) ((y^2-x^2)/2) := by
    induction p with
    | point x => exact show (x^2-x^2)/2 = (0:ℝ) by ring
    | @cell a b e => exact ⟨(a+b)/2,⟨by linarith,by linarith⟩,by ring⟩
    | join _ _ l r => exact ⟨_,_,l,r,by ring⟩
  simpa using p.sandwich h.2.1 (w p)
abbrev IdentityByMidpointSums := exercise_5_1_2

theorem exercise_5_1_10 :
    ∃ f : ℝ → ℝ, Bd f 0 1 ∧ ∀ p : ℕ → Part 0 1,
      (∀ n, 0 < n → Grid (p n) n (1/n)) →
      (p 1).L f < (p 2).L f ∧ (p 3).L f < (p 2).L f := by
  let f := fun x : ℝ => if x < 1/2 then (0:ℝ) else 1
  have k : Monotone f := by intro x y i; dsimp [f]; split_ifs <;> linarith
  refine ⟨f,⟨_,_,increasingBounds (k.monotoneOn _)⟩,fun p h => ?_⟩
  have t (n : ℕ) (hn : 0 < n) : (p n).L f = (p n).sum (fun x _ => f x) := by
    apply le_antisymm <;> apply Part.mono <;> apply Part.test <;> intro x y _ e _
    · exact (incEnds e.le (k.monotoneOn _)).1.le
    · exact (incEnds e.le (k.monotoneOn _)).1.ge
  rw [t 1 (by decide),t 2 (by decide),t 3 (by decide),
    (h 1 (by decide)).2,(h 2 (by decide)).2,(h 3 (by decide)).2]
  norm_num [Finset.sum_range_succ,f]
abbrev LowerGridReversal := exercise_5_1_10

theorem exercise_5_1_8 (h : RI f a b) (α β : ℝ) (e : 0 < α) :
    RI (fun x => f (α*x+β)) ((a-β)/α) ((b-β)/α) := by
  have trans {x y d v : ℝ} (p : Part x y) (hp : p.fine d)
      (t : p.tag (fun z => f (α*z+β)) v) :
      ∃ q : Part (α*x+β) (α*y+β), q.fine (α*d) ∧ q.tag f (α*v) := by
    induction p generalizing v with
    | point => exact ⟨.point _,trivial,by change α*v = 0; rw [show v = 0 from t,mul_zero]⟩
    | @cell x y u =>
      obtain ⟨z,hz,rfl⟩ := t
      have s : y-x < d := hp
      refine ⟨.cell (by nlinarith),?_,?_⟩
      · change α*y+β-(α*x+β) < α*d; nlinarith
      · refine ⟨α*z+β,⟨by nlinarith [hz.1],by nlinarith [hz.2]⟩,?_⟩
        ring
    | join p q l r =>
      obtain ⟨u,v,i,j,rfl⟩ := t
      obtain ⟨s,k,m⟩ := l hp.1 i
      obtain ⟨w,n,o⟩ := r hp.2 j
      exact ⟨s.join w,⟨k,n⟩,_,_,m,o,mul_add _ _ _⟩
  refine ((exercise_5_1_13 (show (a-β)/α ≤ (b-β)/α from
    div_le_div_of_nonneg_right (by linarith [h.1]) e.le) (area f a b/α)).mpr ?_).1
  intro ε u
  obtain ⟨d,hd,k⟩ := (exercise_5_1_13 h.1 _).mp ⟨h,rfl⟩ _ (mul_pos e u)
  refine ⟨d/α,div_pos hd e,fun p hp v t => ?_⟩
  have z := trans p hp t
  rw [mul_div_cancel₀ _ e.ne',mul_div_cancel₀ _ e.ne',mul_div_cancel₀ _ e.ne',
    sub_add_cancel,sub_add_cancel] at z
  obtain ⟨q,s,r⟩ := z
  have j := k q s _ r
  apply lt_of_mul_lt_mul_left _ e.le
  rwa [← abs_of_pos e,← abs_mul,abs_of_pos e,mul_sub,mul_div_cancel₀ _ e.ne']
abbrev PositiveAffineReparametrization := @exercise_5_1_8

end Lebl.BasicAnalysis1.Chapter05
