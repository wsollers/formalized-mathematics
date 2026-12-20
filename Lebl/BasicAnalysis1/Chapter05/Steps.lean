import Lebl.BasicAnalysis1.Chapter05.Grids

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Set
variable {a b c d : ℝ} {f : ℝ → ℝ}

-- Concatenate witnessing partitions, without using additivity or invariance
-- under finite changes in the elementary step calculations.
def Boxes (f : ℝ → ℝ) (a b v : ℝ) := a ≤ b ∧ Bd f a b ∧
  ∀ ε : ℝ, 0 < ε → ∃ p : Part a b, v-ε ≤ p.L f ∧ p.U f ≤ v+ε

theorem Boxes.has (h : Boxes f a b c) : Has f a b c := squeezeArea h.1 h.2.1 h.2.2

theorem Boxes.append {u v : ℝ} (l : Boxes f a b u) (r : Boxes f b c v) :
    Boxes f a c (u+v) := by
  refine ⟨l.1.trans r.1,l.2.1.join r.2.1,fun ε i => ?_⟩
  obtain ⟨p,s,t⟩ := l.2.2 _ (half_pos i)
  obtain ⟨q,w,z⟩ := r.2.2 _ (half_pos i)
  exact ⟨p.join q,by rw [Part.joinL]; linarith,by rw [Part.joinU]; linarith⟩

theorem boxesFlat (e : a ≤ b) (k : ℝ) (w : ∀ x ∈ Ioo a b, f x = k) :
    Boxes f a b (k*(b-a)) := by
  let m := min k (min (f a) (f b))
  let M := max k (max (f a) (f b))
  have h : Bounds f a b m M := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|l
    · unfold m M; constructor <;> grind
    rcases ht.2.eq_or_lt with rfl|r
    · unfold m M; constructor <;> grind
    rw [w t ⟨l,r⟩]
    exact ⟨min_le_left _ _,le_max_left _ _⟩
  refine ⟨e,⟨_,_,h⟩,fun ε i => ?_⟩
  rcases e.eq_or_lt with rfl|p
  · exact ⟨.point a,by simp [Part.L,Part.sum,i.le],by simp [Part.U,Part.sum,i.le]⟩
  obtain ⟨δ,j,t⟩ := smallProduct (2*(M-m)) i
  obtain ⟨r,u,v⟩ := exists_between (lt_min j (half_pos (sub_pos.mpr p)))
  obtain ⟨l,s⟩ := lt_min_iff.mp v
  have x : a < a+r := by linarith
  have y : a+r < b-r := by linarith
  have z : b-r < b := by linarith
  have mid : Bounds f (a+r) (b-r) k k := by
    intro q hq
    rw [w q ⟨x.trans_le hq.1,hq.2.trans_lt z⟩]; exact ⟨le_rfl,le_rfl⟩
  obtain ⟨l₁,_,r₁⟩ := proposition_5_1_2 (h.sub le_rfl (y.le.trans z.le)) (.cell x)
  obtain ⟨l₂,_,r₂⟩ := proposition_5_1_2 mid (.cell y)
  obtain ⟨l₃,_,r₃⟩ := proposition_5_1_2 (h.sub (x.le.trans y.le) le_rfl) (.cell z)
  have l' : m ≤ k := min_le_left _ _
  have r' : k ≤ M := le_max_left _ _
  have gap := mul_le_mul_of_nonneg_left l.le (sub_nonneg.mpr (l'.trans r'))
  refine ⟨(Part.cell x).join ((Part.cell y).join (.cell z)),?_,?_⟩
  · rw [Part.joinL,Part.joinL]
    linarith [mul_le_mul_of_nonneg_right r' u.le]
  rw [Part.joinU,Part.joinU]
  linarith [mul_le_mul_of_nonneg_right l' u.le]

theorem flat (e : a ≤ b) (k : ℝ) (w : ∀ x ∈ Ioo a b, f x = k) : Has f a b (k*(b-a)) :=
  (boxesFlat e k w).has

def halfStep (x : ℝ) : ℝ := if x < 1 then 1 else if x = 1 then 1/2 else 0

theorem example_5_1_12 : Has halfStep 0 2 1 := by
  have i := flat (f := halfStep) zero_le_one 1 fun x hx => if_pos hx.2
  have j := flat (f := halfStep) (show (1:ℝ) ≤ 2 by norm_num) 0 fun x hx => by
    simp [halfStep,not_lt.mpr hx.1.le,hx.1.ne']
  norm_num at i j
  simpa using i.join j
abbrev JumpWithMidpointValue := example_5_1_12

theorem p186_l28 (e : c ∈ Ioo (0:ℝ) 1) :
    ∃ p : Part 0 2, p.knots = {0,1-c,1+c,2} ∧ p.L halfStep = 1-c ∧ p.U halfStep = 1+c := by
  obtain ⟨i,j⟩ := e
  have l : 0 < 1-c := by linarith
  have m : 1-c < 1+c := by linarith
  have r : 1+c < 2 := by linarith
  have x : halfStep (1-c) = 1 := if_pos (by linarith)
  have y : halfStep (1+c) = 0 := by simp [halfStep,show ¬1+c < 1 by linarith,show 1+c ≠ 1 by linarith]
  have u : Bounds halfStep 0 (1-c) 1 1 := by
    intro z hz; simp [halfStep,show z < 1 by linarith [hz.2]]
  have v : Bounds halfStep (1+c) 2 0 0 := by
    intro z hz; simp [halfStep,show ¬z < 1 by linarith [hz.1],show z ≠ 1 by linarith [hz.1]]
  have w : Bounds halfStep (1-c) (1+c) 0 1 := by intro z _; unfold halfStep; split_ifs <;> norm_num
  obtain ⟨u₁,u₂⟩ := endpoints l.le u ⟨_,right_mem_Icc.mpr l.le,x⟩ ⟨_,right_mem_Icc.mpr l.le,x⟩
  obtain ⟨v₁,v₂⟩ := endpoints r.le v ⟨_,left_mem_Icc.mpr r.le,y⟩ ⟨_,left_mem_Icc.mpr r.le,y⟩
  obtain ⟨w₁,w₂⟩ := endpoints m.le w ⟨_,right_mem_Icc.mpr m.le,y⟩ ⟨_,left_mem_Icc.mpr m.le,x⟩
  refine ⟨(Part.cell l).join ((Part.cell m).join (.cell r)),?_,?_⟩
  · simp only [Part.join_knots,Part.cell_knots]; ext; simp; tauto
  · simp [Part.L,Part.U,Part.sum,u₁,u₂,v₁,v₂,w₁,w₂]
abbrev ThreeCellsAroundTheJump := @p186_l28

theorem exercise_5_1_5 : Has (fun x => if 0 < x then 1 else 0) (-1) 1 1 := by
  let f := fun x : ℝ => if 0 < x then (1:ℝ) else 0
  have l := boxesFlat (f := f) (show (-1:ℝ) ≤ 0 by norm_num) 0 fun x hx => if_neg (not_lt.mpr hx.2.le)
  have r := boxesFlat (f := f) zero_le_one 1 fun x hx => if_pos hx.1
  simpa using (l.append r).has
abbrev RightHalfIndicator := exercise_5_1_5

theorem exercise_5_1_6 (e : c ∈ Ioo a b) (d : ℝ) :
    Has (fun x => if x = c then d else 0) a b 0 := by
  let f := fun x => if x = c then d else 0
  have l := boxesFlat (f := f) e.1.le 0 fun x hx => if_neg hx.2.ne
  have r := boxesFlat (f := f) e.2.le 0 fun x hx => if_neg hx.1.ne'
  simpa using (l.append r).has
abbrev SingleSpike := @exercise_5_1_6

def p198_l81 (s : Set ℝ) := s.indicator fun _ => (1:ℝ)
abbrev ElementaryStep := p198_l81

def Shape (s : Set ℝ) (c d : ℝ) := c ≤ d ∧ Ioo c d ⊆ s ∧ s ⊆ Icc c d
def overlap (a b c d : ℝ) := max 0 (min b d - max a c)

theorem exercise_5_2_12 (e : a ≤ b) {s : Set ℝ} (h : Shape s c d) :
    Has (ElementaryStep s) a b (overlap a b c d) := by
  let x := max a c
  let y := min b d
  have out (z : ℝ) (i : z < c ∨ d < z) : ElementaryStep s z = 0 := by
    apply indicator_of_notMem
    intro t; obtain ⟨u,v⟩ := h.2.2 t; rcases i with i|i <;> linarith
  have cd := h.1
  by_cases q : c = d ∧ c ∈ Ioo a b
  · obtain ⟨rfl,l,r⟩ := q
    have u := boxesFlat (f := ElementaryStep s) l.le 0 fun z hz => out z (.inl hz.2)
    have v := boxesFlat (f := ElementaryStep s) r.le 0 fun z hz => out z (.inr hz.1)
    simpa [overlap,max_eq_right l.le,min_eq_right r.le] using (u.append v).has
  rcases le_or_gt y x with j|j
  · rw [overlap,max_eq_left (sub_nonpos.mpr j)]
    simpa using flat (f := ElementaryStep s) e 0 fun z hz => out z (by
      unfold x y at j; grind [mem_Ioo])
  have i : a ≤ x := le_max_left _ _
  have k : y ≤ b := min_le_left _ _
  have u := boxesFlat (f := ElementaryStep s) i 0 fun z hz => out z (.inl (by unfold x at hz; grind [mem_Ioo]))
  have v := boxesFlat (f := ElementaryStep s) k 0 fun z hz => out z (.inr (by unfold y at hz; grind [mem_Ioo]))
  have t := boxesFlat (f := ElementaryStep s) j.le 1 fun z hz =>
    indicator_of_mem (h.2.1 ⟨(le_max_right _ _).trans_lt hz.1,hz.2.trans_le (min_le_right _ _)⟩) _
  rw [overlap,max_eq_right (sub_nonneg.mpr j.le)]
  simpa [x,y] using ((u.append t).append v).has
abbrev ClippedIntervalLength := @exercise_5_2_12

def p198_l92 (f : ℝ → ℝ) := ∃ (n : ℕ) (s : ℕ → Set ℝ) (c d w : ℕ → ℝ),
  (∀ i < n, Shape (s i) (c i) (d i)) ∧
  f = fun x => ∑ i ∈ Finset.range n, w i * ElementaryStep (s i) x
abbrev StepFunction := p198_l92

theorem exercise_5_2_13 (e : a ≤ b) (n : ℕ) (s : ℕ → Set ℝ) (c d w : ℕ → ℝ)
    (h : ∀ i < n, Shape (s i) (c i) (d i)) :
    Has (fun x => ∑ i ∈ Finset.range n, w i * ElementaryStep (s i) x) a b
      (∑ i ∈ Finset.range n, w i * overlap a b (c i) (d i)) := by
  induction n with
  | zero => simpa using example_5_1_11 e 0
  | succ n ih =>
    have l := ih fun i hi => h i (by omega)
    have t := exercise_5_2_12 e (h n (by omega))
    have r := t.1.scale (w n)
    simpa only [Finset.sum_range_succ,l.2,r.2,t.2] using exercise_5_2_2 l.1 r.1
abbrev WeightedStepIntegral := @exercise_5_2_13

open scoped Classical in
theorem exercise_5_1_14 :
    ∃ f g, RI f 0 1 ∧ BijOn g (Icc 0 1) (Icc 0 1) ∧ ¬ RI (f ∘ g) 0 1 := by
  let f := fun x : ℝ => if x < 1/2 then (0:ℝ) else 1
  let g := fun x : ℝ => if Irrational x then x else 1-x
  have gq (q : ℚ) : g q = 1-q := if_neg fun h => h ⟨q,rfl⟩
  have s : MapsTo g (Icc 0 1) (Icc 0 1) := by
    intro x hx; unfold g; split
    · exact hx
    · exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have t (x : ℝ) : g (g x) = x := by
    by_cases h : Irrational x
    · simp [g,h]
    · obtain ⟨q,rfl⟩ := not_not.mp (show ¬ x ∉ range ((↑) : ℚ → ℝ) from h)
      rw [gq,show (1:ℝ)-q = ((1-q:ℚ):ℝ) by push_cast; rfl,gq]; push_cast; ring
  refine ⟨f,g,exercise_5_2_14_a zero_le_one ?_,
    ⟨s,fun x _ y _ e => by rw [← t x,← t y,e],fun y hy => ⟨g y,s hy,t y⟩⟩,fun h => ?_⟩
  · intro x _ y _ k; unfold f; split_ifs <;> linarith
  have k := corollary_5_2_3 h le_rfl (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)
  have w : Bounds (f ∘ g) 0 (1/4) 0 1 := by intro x _; simp only [Function.comp_apply,f]; split <;> norm_num
  have z := allSums k.1 (denseSums w fun x y _ e hy => by
    obtain ⟨u,i,j,l⟩ := exists_irrational_btwn e
    obtain ⟨q,m,n⟩ := exists_rat_btwn e
    exact ⟨⟨u,⟨j.le,l.le⟩,by simp [f,g,i,show u < 1/2 by linarith]; linarith⟩,
      ⟨q,⟨m.le,n.le⟩,by simp [f,gq,show ¬(1:ℝ)-q < 1/2 by linarith]; linarith⟩⟩)
  linarith [z.1,z.2,k.2.2]
abbrev RationalReflectionScramblesStep := exercise_5_1_14

theorem exercise_5_2_11 : Has Chapter03.popcorn 0 1 0 ∧
    ∀ x ∈ Icc (0:ℝ) 1, ContinuousWithinAt Chapter03.popcorn (Icc 0 1) x ↔ Irrational x := by
  classical
  have h : Bounds Chapter03.popcorn 0 1 0 1 := by
    intro x _
    unfold Chapter03.popcorn; split
    · rename_i w
      have k : (1:ℝ) ≤ w.choose.den := by exact_mod_cast w.choose.den_pos
      exact ⟨by positivity,one_div_le_one_div_of_le one_pos k |>.trans (by norm_num)⟩
    · norm_num
  refine ⟨squeezeArea zero_le_one ⟨0,1,h⟩ ?_,fun x hx =>
    Chapter03.popcornAtCluster (Chapter03.clusterMono Ioo_subset_Icc_self
      (Chapter03.clusterIoo zero_lt_one hx))⟩
  intro ε u
  obtain ⟨n,t⟩ := exists_nat_gt (1/(ε/2))
  let s := Ioo (-(2:ℝ)) 2 ∩ Chapter03.smallDen n
  have hs : s.Finite := by simpa [s] using Chapter03.boundedSmallDen n 2
  let g := s.indicator Chapter03.popcorn
  have k := proposition_5_2_10 (example_5_1_11 zero_le_one 0).1 hs (g := g)
    fun x hx => (indicator_of_notMem hx.2 _).symm
  obtain ⟨p,v⟩ := upperNear (f := g) zero_le_one (half_pos u)
  have z : upper g 0 1 = 0 := by
    rw [← k.1.2.2,← area_of_le k.1.1,k.2,(example_5_1_11 zero_le_one 0).2,zero_mul]
  rw [z] at v
  have w : ∀ x ∈ Icc (0:ℝ) 1, Chapter03.popcorn x ≤ g x + ε/2 := by
    intro x hx
    by_cases i : x ∈ s
    · rw [show g x = _ from indicator_of_mem i Chapter03.popcorn]; linarith
    rw [show g x = 0 from indicator_of_notMem i _,zero_add]
    by_cases q : x ∈ Chapter03.rationals
    · obtain ⟨q,rfl⟩ := q
      have j : n ≤ q.den := le_of_not_gt fun r => i ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,q,rfl,r⟩
      rw [Chapter03.popcorn_rat,div_le_iff₀ (by exact_mod_cast q.den_pos : (0:ℝ) < q.den),mul_comm]
      exact ((div_lt_iff₀ (half_pos u)).mp (t.trans_le (by exact_mod_cast j))).le
    simp [Chapter03.popcorn,q,u.le]; positivity
  have i := (example_5_1_11 zero_le_one (ε/2)).1
  have j := (p.add_bounds k.1.2.1 i.2.1).2
  have m := (proposition_5_2_6 zero_le_one ⟨_,_,h⟩ (k.1.2.1.add i.2.1) w).2.1
  have r := ((k.1.2.1.add i.2.1).inside p).2
  have y : p.U (fun _ => ε/2) ≤ ε/2 := by
    simpa using (proposition_5_1_2 (f := fun _ => ε/2) (m := ε/2) (M := ε/2)
      (fun _ _ => ⟨le_rfl,le_rfl⟩) p).2.2
  obtain ⟨q,b⟩ := upperNear (f := Chapter03.popcorn) zero_le_one
    (show 0 < ε-upper Chapter03.popcorn 0 1 by linarith)
  exact ⟨q,by linarith [(proposition_5_1_2 h q).1],by linarith⟩
abbrev PopcornZeroArea := exercise_5_2_11

end Lebl.BasicAnalysis1.Chapter05
