import Bridger.RealAnalysisConstructive.Chapter04.Examples
import Bridger.RealAnalysisConstructive.Chapter03.FunctionLimits

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set Filter Chapter02
open scoped Topology

variable {a b c d e : ℝ} {f g : ℝ → ℝ} {S : Set ℝ}

theorem exercise_4_1_1 (q : 0 < d) :
    Radius f (Icc a b) e d ↔ ∀ l x y : ℝ, x ∈ Icc a b → y ∈ Icc a b →
      x ∈ Ico l (l+d) → y ∈ Ico l (l+d) → f x ≤ f y+e := by
  constructor
  · intro h l x y i j u v
    linarith [(abs_le.mp (h.2 x i y j (abs_lt.mpr
      ⟨by linarith [u.1,v.2],by linarith [u.2,v.1]⟩))).2]
  · refine fun h => ⟨q,fun x i y j t => ?_⟩
    obtain ⟨u,v⟩ := abs_lt.mp t
    have l : x ∈ Ico (min x y) (min x y+d) :=
      ⟨min_le_left _ _,by rw [← sub_lt_iff_lt_add]; exact lt_min (by linarith) (by linarith)⟩
    have r : y ∈ Ico (min x y) (min x y+d) :=
      ⟨min_le_right _ _,by rw [← sub_lt_iff_lt_add]; exact lt_min (by linarith) (by linarith)⟩
    exact abs_le.mpr ⟨by linarith [h _ y x j i r l],by linarith [h _ x y i j l r]⟩

theorem exercise_4_1_1_figure :
    Radius (fun x => x^2) (Icc 0 (1/2)) (1/2) (1/2) ∧
    ¬ Radius (fun x => x^2) (Icc (3/2) 2) (1/2) (1/2) := by
  refine ⟨example_4_1_7 (K := 1) (by norm_num) (by norm_num) one_pos (by norm_num)
    (by norm_num) (by norm_num),fun h => ?_⟩
  have := h.2 (3/2) (by norm_num) (7/4) (by norm_num) (by norm_num)
  norm_num at this

lemma phase (p : 0 < c) (q : 0 < d) :
    ∃ t : ℝ, (∃ n : ℕ, t = n*(2*Real.pi)) ∧ 0 < t ∧
    ∀ u : ℝ, 0 ≤ u → c/(u+t) ∈ Ioo 0 1 ∧ c/(u+t) < d ∧ c/(c/(u+t)) = u+t := by
  have w : 0 < 2*Real.pi := by positivity
  obtain ⟨n,k⟩ := exists_nat_gt (max c (c/d)/(2*Real.pi))
  obtain ⟨h,l⟩ := max_lt_iff.mp ((div_lt_iff₀ w).mp k)
  have r := p.trans h
  refine ⟨_,⟨n,rfl⟩,r,fun u i => ⟨⟨by positivity,?_⟩,?_,?_⟩⟩
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ q).mp l]
  · field_simp

lemma nearOrigin {x y : ℝ} (u : x ∈ Ioo (0:ℝ) 1) (v : y ∈ Ioo (0:ℝ) 1)
    (l : x < d) (r : y < d) : |x-y| < d :=
  abs_lt.mpr ⟨by linarith [u.1],by linarith [v.1]⟩

theorem exercise_4_1_3_a : ¬ UC (fun x => Real.exp (1/x)) (Ioo 0 1) := by
  apply p157_l26 one_pos
  intro d p
  obtain ⟨t,_,w,h⟩ := phase one_pos p
  obtain ⟨i,l,u⟩ := h 1 zero_le_one
  obtain ⟨j,r,v⟩ := h 0 le_rfl
  refine ⟨_,i,_,j,nearOrigin i j l r,?_⟩
  rw [u,v,zero_add,Real.exp_add]
  exact le_trans (b := Real.exp 1*Real.exp t-Real.exp t)
    (by nlinarith [Real.add_one_le_exp 1,Real.add_one_le_exp t]) (le_abs_self _)

theorem exercise_4_1_3_b : ¬ UC (fun x => Real.sin (1/x)) (Ioo 0 1) := by
  apply p157_l26 one_pos
  intro d p
  obtain ⟨_,⟨n,rfl⟩,_,h⟩ := phase one_pos p
  obtain ⟨i,l,u⟩ := h (Real.pi/2) (by positivity)
  obtain ⟨j,r,v⟩ := h 0 le_rfl
  refine ⟨_,i,_,j,nearOrigin i j l r,?_⟩
  rw [u,v,Real.sin_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi,
    Real.sin_pi_div_two,Real.sin_zero,sub_zero,abs_one]

lemma cosPhase (p : 0 < c) (h : ∀ x ∈ Ioo (0:ℝ) 1, 1/2 ≤ f x) :
    ¬ UC (fun x => f x*Real.cos (c/x)) (Ioo 0 1) := by
  apply p157_l26 one_pos
  intro d q
  obtain ⟨_,⟨n,rfl⟩,_,k⟩ := phase p q
  obtain ⟨i,l,u⟩ := k 0 le_rfl
  obtain ⟨j,r,v⟩ := k Real.pi Real.pi_pos.le
  refine ⟨_,i,_,j,nearOrigin i j l r,?_⟩
  rw [u,v,Real.cos_add_nat_mul_two_pi,Real.cos_add_nat_mul_two_pi,Real.cos_zero,Real.cos_pi]
  exact le_trans (by linarith [h _ i,h _ j]) (le_abs_self _)

theorem exercise_4_1_3_c : ¬ UC (fun x => Real.exp x*Real.cos (1/x)) (Ioo 0 1) :=
  cosPhase one_pos (fun x i => by linarith [Real.add_one_le_exp x,i.1])
theorem exercise_4_1_3_d : ¬ UC (fun x => Real.cos x*Real.cos (Real.pi/x)) (Ioo 0 1) :=
  cosPhase Real.pi_pos (fun x i => by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := x),i.1,i.2])

theorem exercise_4_1_8_poly : UC (fun x => x^3-x+1) (Icc 2 5) :=
  proposition_4_1_11_1 (exercise_4_1_2_difference (p156_l12 _ _) (example_4_1_10_id _))
    (constantUC _ _)
lemma affineUC : UC (fun x => 2*x+3) (Icc 2 5) :=
  proposition_4_1_11_1 (proposition_4_1_11_2 (example_4_1_10_id _) _) (constantUC _ _)
theorem exercise_4_1_8_rat : UC (fun x => 1/(2*x+3)) (Icc 2 5) :=
  proposition_4_1_15_2 affineUC ⟨1,one_pos,fun x i => by linarith [i.1,le_abs_self (2*x+3)]⟩
theorem exercise_4_1_8_root : UC (fun x => Real.sqrt (2*x+3)) (Icc 2 5) := by
  have h : UC (root 2) (Ici 0) := fun _ q => ⟨_,p162_l10 (by decide) q⟩
  have m : MapsTo (fun x : ℝ => 2*x+3) (Icc 2 5) (Ici 0) := fun x i =>
    show (0:ℝ) ≤ 2*x+3 by linarith [i.1]
  simpa [Function.comp_def,Real.sqrt_eq_rpow,root,one_div] using proposition_4_1_12_corrected h affineUC m

theorem exercise_4_1_9_min (h : UC f S) (k : UC g S) : UC (fun x => min (f x) (g x)) S := by
  intro e p
  obtain ⟨d,u,l⟩ := h e p
  obtain ⟨r,v,m⟩ := k e p
  exact ⟨min d r,lt_min u v,fun x i y j t => (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (l x i y j (lt_min_iff.mp t).1) (m x i y j (lt_min_iff.mp t).2))⟩
theorem exercise_4_1_9_max (h : UC f S) (k : UC g S) : UC (fun x => max (f x) (g x)) S := by
  intro e p
  obtain ⟨d,u,l⟩ := h e p
  obtain ⟨r,v,m⟩ := k e p
  exact ⟨min d r,lt_min u v,fun x i y j t => (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (l x i y j (lt_min_iff.mp t).1) (m x i y j (lt_min_iff.mp t).2))⟩
theorem exercise_4_1_9_abs (h : UC f S) : UC (fun x => |f x|) S := by
  simpa [abs_eq_max_neg] using exercise_4_1_9_max h (proposition_4_1_11_2 h (-1))

theorem exercise_4_1_10_local (h : ∀ b ≥ a, UC f (Icc a b)) (l : Tendsto f atTop (𝓝 c)) :
    Bdd f (Ici a) ∧ UC f (Ici a) := by
  have tail (e : ℝ) (p : 0 < e) : ∃ b ≥ a, ∀ x ≥ b, |f x-c| < e := by
    obtain ⟨b,r⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp l e p)
    exact ⟨max a b,le_max_left _ _,fun x i => by
      simpa only [Real.dist_eq] using r x ((le_max_right _ _).trans i)⟩
  constructor
  · obtain ⟨b,o,r⟩ := tail 1 one_pos
    obtain ⟨K,u⟩ := closedBdd (h b o)
    refine ⟨max K (|c|+1),fun x i => ?_⟩
    rcases le_total x b with v|v
    · exact (u x ⟨i,v⟩).trans_le (le_max_left _ _)
    · exact lt_of_lt_of_le (by linarith [r x v,abs_sub_abs_le_abs_sub (f x) c]) (le_max_right _ _)
  · intro e p
    obtain ⟨b,o,r⟩ := tail _ (half_pos p)
    obtain ⟨d,q,u⟩ := h (b+1) (by linarith) e p
    refine ⟨min d 1,lt_min q one_pos,fun x i y j t => ?_⟩
    obtain ⟨v,w⟩ := lt_min_iff.mp t
    obtain ⟨s,z⟩ := abs_lt.mp w
    by_cases m : b ≤ x ∧ b ≤ y
    · have a₁ := abs_lt.mp (r x m.1)
      have b₁ := abs_lt.mp (r y m.2)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · push Not at m
      exact u x ⟨i,by by_contra! k; linarith [m (by linarith)]⟩ y
        ⟨j,by by_contra! k; linarith [m (by linarith)]⟩ v

theorem exercise_4_1_10 (h : UC f (Ici a)) (l : Tendsto f atTop (𝓝 c)) : Bdd f (Ici a) :=
  (exercise_4_1_10_local (a := a) (fun _ _ => restrictUC h (fun _ i => i.1)) l).1

theorem p163_l39 : (∀ a b : ℝ, UC (fun x => x^2) (Icc a b)) ∧
    ¬ Bdd (fun x => x^2) (Ici 0) ∧ ¬ UC (fun x => x^2) (Ici 0) := by
  refine ⟨squareUC,?_,p157_l26 one_pos ?_⟩
  · rintro ⟨K,r⟩
    have t := r (|K|+1) (by exact add_nonneg (abs_nonneg _) zero_le_one)
    nlinarith [le_abs_self K,abs_nonneg K,sq_nonneg |K|,le_abs_self ((|K|+1)^2)]
  · intro d p
    let x := 1/d
    have q : 0 < x := one_div_pos.mpr p
    refine ⟨x+d/2,(by exact (add_pos q (half_pos p)).le),x,q.le,?_,?_⟩
    · rw [add_sub_cancel_left,abs_of_pos (half_pos p)]; exact half_lt_self p
    · apply le_trans _ (le_abs_self _)
      nlinarith [show x*d = 1 from div_mul_cancel₀ _ p.ne',sq_nonneg d]

abbrev MovingRectangle := @exercise_4_1_1
abbrev SquareWindows := @exercise_4_1_1_figure
abbrev ExplodingReciprocal := @exercise_4_1_3_a
abbrev OscillatingSine := @exercise_4_1_3_b
abbrev ExponentialCosine := @exercise_4_1_3_c
abbrev CosineProduct := @exercise_4_1_3_d
abbrev CubicExercise := @exercise_4_1_8_poly
abbrev RationalExercise := @exercise_4_1_8_rat
abbrev RadicalExercise := @exercise_4_1_8_root
abbrev MinimumUniform := @exercise_4_1_9_min
abbrev MaximumUniform := @exercise_4_1_9_max
abbrev AbsoluteUniform := @exercise_4_1_9_abs
abbrev RayBound := @exercise_4_1_10
abbrev TailAndCompactPart := @exercise_4_1_10_local
abbrev LocalWithoutFiniteLimit := @p163_l39
end
end Bridger.RealAnalysisConstructive.Chapter04
