import Bartle.RealAnalysis.Chapter07.Means
import Mathlib.Algebra.BigOperators.Intervals

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Set Filter Topology Real Finset
variable {a b c d : ℝ} {f : ℝ → ℝ} {P : Panels}

def mirror (c : ℝ) (P : Panels) :=
  P.reverse.map fun I => (⟨c-I.r,c-I.l,c-I.tag⟩ : Panel)

theorem reflected (p : Chain a b P) (f : ℝ → ℝ) (c : ℝ) :
    Chain (c-b) (c-a) (mirror c P) ∧ mesh (mirror c P) = mesh P ∧
    S f (mirror c P) = S (fun x => f (c-x)) P := by
  induction p with
  | single l h =>
    refine ⟨.single (by linarith) ⟨by linarith [h.2],by linarith [h.1]⟩,?_,?_⟩
    · simp [mirror,mesh,sub_sub_sub_cancel_left]
    simp [mirror,sub_sub_sub_cancel_left]
  | join _ _ L R =>
    simp only [mirror,List.reverse_append,List.map_append,sAppend,mappend] at *
    exact ⟨.join R.1 L.1,by rw [L.2.1,R.2.1,max_comm],by rw [L.2.2,R.2.2,add_comm]⟩

theorem hint_7_2_19_a (h : ∀ x ∈ Icc 0 a, f (-x) = f x) {T} (t : Shrinking 0 a T)
    (r : R f 0 a) (l : 0 < a) :
    Shrinking (-a) a (fun n => mirror 0 (T n) ++ T n) ∧
    (∀ n, S f (mirror 0 (T n) ++ T n) = 2*S f (T n)) ∧
    Tendsto (fun n => S f (mirror 0 (T n) ++ T n)) atTop (𝓝 (2*J f 0 a)) := by
  have A (n) := reflected (t.1 n) f 0
  have E (n) : S f (mirror 0 (T n) ++ T n) = 2*S f (T n) := by
    rw [sAppend,(A n).2.2,two_mul]
    congr 1
    unfold S; congr 1; apply List.map_congr_left
    intro I i; simp only [zero_sub,h _ (tagIn (t.1 n) i)]
  refine ⟨⟨fun n => .join (by simpa using (A n).1) (t.1 n),?_⟩,E,?_⟩
  · simp only [mappend,fun n => (A n).2.1,max_self]; exact t.2
  simp only [E]; exact (exercise_7_1_9 (value l r) t).const_mul 2

theorem exercise_7_2_19_a (l : 0 < a) (r : R f (-a) a) (h : ∀ x ∈ Icc 0 a, f (-x) = f x) :
    J f (-a) a = 2*J f 0 a := by
  obtain ⟨T,t⟩ := shrink l
  obtain ⟨A,_,H⟩ := hint_7_2_19_a h t (corollary_7_2_9 r (by linarith) l le_rfl) l
  exact tendsto_nhds_unique (exercise_7_1_9 (value (by linarith) r) A) H

theorem exercise_7_2_19_b (l : 0 < a) (r : R f (-a) a) (h : ∀ x ∈ Icc 0 a, f (-x) = -f x) :
    J f (-a) a = 0 := by
  have E : J f (-a) 0 = -J f 0 a := by
    unfold J
    rw [← intervalIntegral.integral_neg]
    have V := intervalIntegral.integral_comp_sub_left (a := 0) (b := a) f 0
    rw [zero_sub,sub_zero] at V
    rw [← V]; apply intervalIntegral.integral_congr
    rw [uIcc_of_le l.le]; intro x hx; simpa using h x hx
  rw [((theorem_7_2_8 (by linarith : -a < 0) l).mp r).2.2,E,neg_add_cancel]

theorem exercise_7_2_21_counterexample :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc (-2) 2) ∧ ¬ R (fun x => f (x^2)) (-2) 2 := by
  let f := fun y : ℝ => if y ≤ 2 then 0 else 1/(4-y)
  refine ⟨f,continuousOn_const.congr (fun _ hx => if_pos hx.2),fun r => ?_⟩
  obtain ⟨M,p,B⟩ := theorem_7_1_5 (by norm_num) r
  let t := 1/(M+1)
  have a : 0 < t := by unfold t; positivity
  have b : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have z := sqrt_nonneg (4-t)
  have E := sq_sqrt (show 0 ≤ 4-t by linarith)
  have H := B (sqrt (4-t)) ⟨by linarith,by nlinarith⟩
  dsimp only [f] at H
  rw [E,if_neg (by linarith),sub_sub_cancel,abs_of_pos (by positivity)] at H
  simp [t] at H
  linarith

theorem exercise_7_2_21_corrected (l : 0 < a) (h : ContinuousOn f (Icc 0 (a^2))) :
    R (fun x => f (x^2)) (-a) a ∧ J (fun x => f (x^2)) (-a) a = 2*J (fun x => f (x^2)) 0 a := by
  have C : ContinuousOn (fun x => f (x^2)) (Icc (-a) a) :=
    h.comp (continuousOn_id.pow 2) fun x hx => ⟨sq_nonneg _,by
      change x^2 ≤ a^2; nlinarith [hx.1,hx.2]⟩
  have H := theorem_7_2_6 (by linarith) C
  exact ⟨H,exercise_7_2_19_a l H (by intro x _; simp)⟩

theorem hint_7_2_22 (f : ℝ → ℝ) (n : ℕ) :
    π/(2*n)*(∑ i ∈ range n, f (cos (i*(π/2)))) =
      π/(2*n)*(∑ i ∈ range n, f (sin ((i+1:ℝ)*(π/2)))) := by
  simp [add_mul,sin_add]

theorem hint_7_2_22_grid (f : ℝ → ℝ) (n : ℕ) (hn : 0 < n) :
    let h := π/(2*n)
    h*(∑ i ∈ range n, f (cos (i*h))) = h*(∑ i ∈ range n, f (sin ((i+1:ℝ)*h))) := by
  intro h
  rw [← sum_range_reflect (fun i : ℕ => f (sin ((i+1:ℝ)*h)))]
  congr 1; apply sum_congr rfl
  intro i hi
  have t := mem_range.mp hi
  rw [← sin_pi_div_two_sub]
  congr 2
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  unfold h; push_cast; field_simp; ring

theorem exercise_7_2_22 (h : ContinuousOn f (Icc (-1) 1)) :
    let g := fun x => f (sin x)
    J (fun x => f (cos x)) 0 (π/2) = J g 0 (π/2) ∧ J g 0 (π/2) = 1/2*J g 0 π := by
  intro g
  have l := half_pos pi_pos
  have H : R g 0 π := theorem_7_2_6 pi_pos (h.comp continuous_sin.continuousOn
    (fun _ _ => ⟨neg_one_le_sin _,sin_le_one _⟩))
  have C : R (fun x => f (cos x)) 0 (π/2) := theorem_7_2_6 l
    (h.comp continuous_cos.continuousOn (fun _ _ => ⟨neg_one_le_cos _,cos_le_one _⟩))
  obtain ⟨T,t⟩ := shrink l
  have A (n) := reflected (t.1 n) g (π/2)
  have B : Shrinking 0 (π/2) (fun n => mirror (π/2) (T n)) :=
    ⟨fun n => by simpa using (A n).1,by simp only [fun n => (A n).2.1]; exact t.2⟩
  obtain ⟨V,_,E⟩ := (theorem_7_2_8 l (by linarith)).mp H
  constructor
  · have L := exercise_7_1_9 (value l V) B
    simp only [fun n => (A n).2.2,g,sin_pi_div_two_sub] at L
    exact tendsto_nhds_unique (exercise_7_1_9 (value l C) t) L
  have w := intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2) g π
  rw [sub_zero,show π-π/2 = π/2 by ring] at w
  simp only [g,sin_pi_sub] at w
  unfold J g at *; linarith

abbrev EvenIntegral := @exercise_7_2_19_a
abbrev OddIntegral := @exercise_7_2_19_b
abbrev SquareRangeObstruction := @exercise_7_2_21_counterexample
abbrev SquareArgumentIntegral := @exercise_7_2_21_corrected
abbrev QuarterPeriodIntegrals := @exercise_7_2_22
abbrev SymmetricMeshSequence := @hint_7_2_19_a
abbrev QuarterTurnTagIdentity := @hint_7_2_22
abbrev ReflectedQuarterGrid := @hint_7_2_22_grid

end
end Bartle.RealAnalysis.Chapter07
