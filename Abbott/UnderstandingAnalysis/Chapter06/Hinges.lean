import Abbott.UnderstandingAnalysis.Chapter06.Polygonal
import Abbott.UnderstandingAnalysis.Chapter06.Approximation

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
noncomputable def hinge (a x : ℝ) := (|x-a|+(x-a))/2
theorem hingeZero (h : x ≤ a) : hinge a x = 0 := by
  rw [hinge,abs_of_nonpos (sub_nonpos.mpr h)]; ring
theorem hingeSlope (h : a ≤ x) : hinge a x = x-a := by
  rw [hinge,abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem exercise_6_7_8_a (h : a ∈ Icc (-1:ℝ) 1) : Polygonal (hinge a) (-1) 1 ∧
    ∀ y ∈ Icc (-1:ℝ) a, hinge a y = 0 := by
  refine ⟨?_,fun _ hy => hingeZero hy.2⟩
  have t : Polygonal (hinge a) (-1) a := by
    rcases h.1.eq_or_lt with k|k
    · exact ⟨0,k⟩
    exact ⟨1,-1,⟨le_rfl,k⟩,rfl,0,fun y hy => by rw [hingeZero hy.2,hingeZero h.1]; ring⟩
  rcases h.2.eq_or_lt with k|k
  · subst a; exact t
  obtain ⟨n,s⟩ := t
  exact ⟨n+1,a,⟨h.1,k⟩,s,1,fun y hy => by rw [hingeSlope hy.1,hingeZero le_rfl]; ring⟩
abbrev HingeSegments := @exercise_6_7_8_a

open Polynomial
theorem approxHinge (a b c : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ p, Near (Icc a b) (hinge c) ε p := by
  obtain ⟨p,h⟩ := exercise_6_7_7_b (a-c) (b-c) e
  refine ⟨(p.comp (X-C c)+(X-C c))*C (1/2),fun y hy => ?_⟩
  have t := abs_lt.mp (h (y-c) ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  simp only [eval_mul,eval_add,eval_comp,eval_sub,eval_X,eval_C,hinge,abs_lt]
  constructor <;> linarith

theorem exercise_6_7_8_b (_h : a ∈ Icc (-1:ℝ) 1) {ε : ℝ} (e : 0 < ε) :
    ∃ p, Near (Icc (-1) 1) (hinge a) ε p :=
  approxHinge _ _ _ e
abbrev HingeApproximation := @exercise_6_7_8_b

noncomputable def hingeSum (l : List (ℝ × ℝ)) (y : ℝ) :=
  (l.map (fun p => p.2*hinge p.1 y)).sum
theorem hingeRepresentation {n : ℕ} (h : segments F a n b) :
    ∃ l : List (ℝ × ℝ), l.length = n ∧ (∀ p ∈ l, p.1 ∈ Ico a b) ∧
      (∀ y ∈ Icc a b, F y = F a + hingeSum l y) ∧
      ∃ d : ℝ, ∀ y ≥ b, F a + hingeSum l y = F b + d*(y-b) := by
  induction n generalizing b with
  | zero =>
    change a = b at h
    subst b
    exact ⟨[],rfl,by simp,by simp [hingeSum],0,by simp [hingeSum]⟩
  | succ n ih =>
    obtain ⟨z,hz,s,m,q⟩ := h
    obtain ⟨l,hl,t,p,d,w⟩ := ih s
    let u := (z,m-d)::l
    have k (y : ℝ) : hingeSum u y = (m-d)*hinge z y + hingeSum l y := by simp [u,hingeSum]
    refine ⟨u,by simp [u,hl],?_,?_,m,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|r
      · exact hz
      exact ⟨(t _ r).1,(t _ r).2.trans hz.2⟩
    · intro y hy
      rw [k]
      rcases le_total y z with v|v
      · rw [hingeZero v,mul_zero,zero_add,p y ⟨hy.1,v⟩]
      rw [hingeSlope v,q y ⟨v,hy.2⟩]
      linarith [w y v]
    intro y hy
    have v := hz.2.le.trans hy
    rw [k,hingeSlope v,q b ⟨hz.2.le,le_rfl⟩]
    linarith [w y v]

theorem exercise_6_7_8_c (h : Polygonal F (-1) 1) : ∃ l : List (ℝ × ℝ),
    (∀ p ∈ l, p.1 ∈ Ico (-1:ℝ) 1) ∧ ∀ y ∈ Icc (-1:ℝ) 1, F y = F (-1) + hingeSum l y := by
  obtain ⟨_,s⟩ := h
  obtain ⟨l,_,p,q,_⟩ := hingeRepresentation s
  exact ⟨l,p,q⟩
abbrev HingeBasis := @exercise_6_7_8_c

theorem approxSum (a b : ℝ) (l : List (ℝ × ℝ)) {ε : ℝ} (e : 0 < ε) :
    ∃ p, Near (Icc a b) (hingeSum l) ε p := by
  induction l generalizing ε with
  | nil => exact ⟨0,by intro y _; simpa [hingeSum]⟩
  | cons i l ih =>
    obtain ⟨p,h⟩ := ih (half_pos e)
    obtain ⟨q,k⟩ := approxHinge a b i.1 (div_pos (half_pos e) (by positivity : 0 < |i.2|+1))
    refine ⟨C i.2*q+p,fun y hy => ?_⟩
    have t := (lt_div_iff₀ (by positivity : 0 < |i.2|+1)).mp (k y hy)
    have w : |i.2*(q.eval y-hinge i.1 y)| < ε/2 := by
      rw [abs_mul]; linarith [abs_nonneg (q.eval y-hinge i.1 y)]
    have u := abs_lt.mp (h y hy)
    simp only [hingeSum, List.map_cons,List.sum_cons,eval_add,eval_mul,eval_C,abs_lt]
    unfold hingeSum at u
    constructor <;> linarith [(abs_lt.mp w).1,(abs_lt.mp w).2]

theorem exercise_6_7_8_d {ε : ℝ} (h : ContinuousOn F (Icc a b)) (e : 0 < ε) :
    ∃ p, Near (Icc a b) F ε p := by
  rcases le_or_gt a b with ab|ab
  · obtain ⟨G,⟨n,s⟩,q⟩ := theorem_6_7_3 ab h (half_pos e)
    obtain ⟨l,_,_,p,_⟩ := hingeRepresentation s
    obtain ⟨w,t⟩ := approxSum a b l (half_pos e)
    refine ⟨C (G a)+w,fun y hy => ?_⟩
    rw [eval_add,eval_C,abs_lt]
    have k := abs_lt.mp (q y hy)
    rw [p y hy] at k
    constructor <;> linarith [(abs_lt.mp (t y hy)).1,(abs_lt.mp (t y hy)).2]
  exact ⟨0,fun y hy => False.elim (ab.not_ge (hy.1.trans hy.2))⟩
abbrev IntervalApproximation := @exercise_6_7_8_d

theorem theorem_P222L015 : Polygonal id 0 1 ∧ ¬ Polygonal (fun y => id y * id y) 0 1 := by
  refine ⟨⟨1,0,⟨le_rfl,zero_lt_one⟩,rfl,1,by simp⟩,?_⟩
  rintro ⟨n,h⟩
  cases n with
  | zero => exact zero_ne_one (show (0:ℝ) = 1 from h)
  | succ n =>
    obtain ⟨z,hz,_,m,q⟩ := h
    have p := q 1 ⟨hz.2.le,le_rfl⟩
    have k := q ((1+z)/2) ⟨by linarith [hz.2],by linarith [hz.2]⟩
    simp only [id] at p k
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hz.2.ne)]
abbrev PolygonalProductObstruction := @theorem_P222L015

end Abbott.UnderstandingAnalysis.Chapter06
