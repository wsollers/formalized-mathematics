import Bridger.RealAnalysisConstructive.Chapter06.BasicExercises

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Chapter04 Chapter05
variable {S T : Set ℝ} {f g F G h : ℝ → ℝ} {r s Q : ℝ → ℝ → ℝ} {a b c : ℝ}

theorem lemma_6_2_1_1 (u : Small r S) (v : Small s S) : Small (fun x y => r x y+s x y) S := by
  intro e p
  obtain ⟨d,t,k⟩ := u _ (half_pos p)
  obtain ⟨l,w,m⟩ := v _ (half_pos p)
  refine ⟨_,lt_min t w,fun x i y j n z => (abs_add_le _ _).trans ?_⟩
  linarith [k x i y j n (lt_min_iff.mp z).1,m x i y j n (lt_min_iff.mp z).2]

theorem lemma_6_2_1_2 (u : Small r S) (b : ∃ M, ∀ x ∈ S, ∀ y ∈ S, |Q x y| ≤ M) :
    Small (fun x y => Q x y*r x y) S := by
  obtain ⟨M,w⟩ := b
  intro e p
  have m : 0 < |M|+1 := by positivity
  obtain ⟨d,t,k⟩ := u _ (div_pos p m)
  refine ⟨d,t,fun x i y j n z => ?_⟩
  rw [abs_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left (show |Q x y| ≤ |M|+1 by linarith [w x i y j,le_abs_self M])
    (abs_nonneg _)).trans ((le_div_iff₀ m).mp (k x i y j n z))

theorem p208_l38 : Small (fun x y => y-x) (Icc 1 2) ∧
    ¬ Small (fun x y => 1/(y-x)*(y-x)) (Icc 1 2) := by
  refine ⟨fun _ p => ⟨_,p,fun _ _ _ _ _ h => h.le⟩,fun h => ?_⟩
  obtain ⟨d,p,k⟩ := h (1/2) (by norm_num)
  obtain ⟨t,q,r⟩ := exists_between (lt_min p one_pos)
  have l := k 1 (by constructor <;> norm_num) (1+t)
    ⟨by linarith,by linarith [(lt_min_iff.mp r).2]⟩ (by linarith)
    (by simpa [abs_of_pos q] using (lt_min_iff.mp r).1)
  norm_num [q.ne'] at l

theorem lemma_6_2_2 (w : ∀ x ∈ S, ∀ y ∈ S, f y-f x = Q x y*(y-x)+r x y*(y-x))
    (u : Small (fun x y => Q x y-F x) S) (v : Small r S) : UD f F S :=
  proposition_6_1_3.2.mpr ⟨_,lemma_6_2_1_1 u v,fun x i y j _ => by rw [w x i y j]; ring⟩

lemma smallCongr (h : Small r S) (k : ∀ x ∈ S, ∀ y ∈ S, y ≠ x → r x y = s x y) :
    Small s S := by
  intro e p
  obtain ⟨d,q,l⟩ := h e p
  exact ⟨d,q,fun x i y j n t => by rw [← k x i y j n]; exact l x i y j n t⟩

lemma smallInc (h : UC f S) : Small (fun x y => f y-f x) S := by
  intro e p
  obtain ⟨d,q,l⟩ := h e p
  exact ⟨d,q,fun x i y j _ => l y j x i⟩

lemma boundD (u : UD f F S) (l : Bdd F S) : UC f S := by
  obtain ⟨M,h⟩ := l
  exact proposition_6_1_13 u (fun x i => (h x i).le)

lemma err (u : UD f F S) : Small (fun x y => dq f x y-F x) S := u

lemma leftErr (u : Small r S) (v : Bdd f S) : Small (fun x y => f x*r x y) S := by
  obtain ⟨B,h⟩ := v
  exact lemma_6_2_1_2 u ⟨B,fun x i _ _ => (h x i).le⟩

lemma rightErr (u : Small r S) (v : Bdd f S) : Small (fun x y => f y*r x y) S := by
  obtain ⟨B,h⟩ := v
  exact lemma_6_2_1_2 u ⟨B,fun _ _ y j => (h y j).le⟩

theorem theorem_6_2_3_sum (u : UD f F S) (v : UD g G S) :
    UD (fun x => f x+g x) (fun x => F x+G x) S := by
  apply proposition_6_1_3.2.mpr
  refine ⟨_,lemma_6_2_1_1 (err u) (err v),fun x _ y _ _ => ?_⟩
  linarith [p202_l42 f F x y,p202_l42 g G x y]

theorem theorem_6_2_3_product (u : UD f F S) (v : UD g G S)
    (a : Bdd f S) (b : Bdd g S) (c : Bdd F S) (d : Bdd G S) :
    UD (fun x => f x*g x) (fun x => F x*g x+f x*G x) S := by
  apply lemma_6_2_2 (Q := fun x y => f y*G x+g x*F x) _
    (smallCongr (leftErr (smallInc (boundD u c)) d) (by intros; ring))
    (lemma_6_2_1_1 (rightErr (err v) a) (leftErr (err u) b))
  intro x _ y _
  linear_combination g x * p202_l42 f F x y + f y * p202_l42 g G x y

theorem p210_l09_counterexample : UD (fun _ => 2) (fun _ => 0) univ ∧
    (∀ x : ℝ, (fun _ : ℝ => (2:ℝ)) x ≠ 0) ∧ Bdd (fun _ => 1/2) univ ∧
    Bdd (fun _ => 0) univ ∧ ∃ x y : ℝ, x ≠ y ∧
      (fun _ : ℝ => (2:ℝ)) y-(fun _ : ℝ => (2:ℝ)) x = 0 :=
  ⟨exercise_6_1_1_a 2,by norm_num,⟨1,by norm_num⟩,⟨1,by norm_num⟩,
    0,1,zero_ne_one,sub_self _⟩

theorem p210_l09_corrected (x y : ℝ) (i : f x ≠ 0) (j : f y ≠ 0) :
    1/f y-1/f x = -(1/f y)*(1/f x)*(f y-f x) := by field_simp; ring

lemma recipBound (a : Away f S) : Bdd (fun x => 1/f x) S := by
  obtain ⟨m,p,h⟩ := a
  exact ⟨1/m,fun x i => by rw [abs_div,abs_one]; exact one_div_lt_one_div_of_lt p (h x i)⟩

lemma awayNe (a : Away f S) {x} (i : x ∈ S) : f x ≠ 0 := by
  obtain ⟨_,p,h⟩ := a
  exact abs_pos.mp (p.trans (h x i))

lemma awayOfBound (z : ∀ x ∈ S, f x ≠ 0) (b : Bdd (fun x => 1/f x) S) : Away f S := by
  obtain ⟨M,k⟩ := b
  refine ⟨_,one_div_pos.mpr (show 0 < |M|+1 by positivity),fun x i => ?_⟩
  have t := k x i
  rw [abs_div,abs_one,div_lt_iff₀ (abs_pos.mpr (z x i))] at t
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact t.trans (mul_lt_mul_of_pos_right (by linarith [le_abs_self M]) (abs_pos.mpr (z x i)))

theorem theorem_6_2_3_reciprocal (u : UD f F S) (z : ∀ x ∈ S, f x ≠ 0)
    (b : Bdd (fun x => 1/f x) S) (c : Bdd F S) :
    UD (fun x => 1/f x) (fun x => -F x/f x^2) S := by
  have k := smallInc (proposition_4_1_15_2 (boundD u c) (awayOfBound z b))
  have w := lemma_6_2_1_1 (leftErr (leftErr k c) b) (leftErr (rightErr (err u) b) b)
  apply proposition_6_1_3.2.mpr
  refine ⟨_,leftErr w (show Bdd (fun _ => -1) S from ⟨2,by norm_num⟩),fun x i y j _ => ?_⟩
  conv_lhs => rw [p210_l09_corrected x y (z x i) (z y j),p202_l42 f F x y]
  simp only [div_eq_mul_inv,inv_pow]
  ring

theorem corollary_6_2_4 (u : UD f F S) (v : UD g G S)
    (a : Bdd f S) (b : Away g S) (c : Bdd F S) (d : Bdd G S) :
    UD (fun x => f x/g x) (fun x => (g x*F x-f x*G x)/g x^2) S := by
  have R := recipBound b
  have W : Bdd (fun x => -G x/g x^2) S := by
    obtain ⟨M,k⟩ := d
    obtain ⟨N,h⟩ := R
    refine ⟨|M| * |N|^2+1,fun x i => ?_⟩
    rw [abs_div,abs_neg,abs_pow,show |G x|/|g x|^2 = |G x| * |1/g x|^2 by
      rw [abs_div,abs_one]; ring]
    exact lt_add_of_le_of_pos (mul_le_mul ((k x i).le.trans (le_abs_self _))
      (pow_le_pow_left₀ (abs_nonneg _) ((h x i).le.trans (le_abs_self _)) 2)
      (by positivity) (by positivity)) one_pos
  apply replaceD (theorem_6_2_3_product u
    (theorem_6_2_3_reciprocal v (fun _ => awayNe b) R d) a (recipBound b) c W)
  · intro x _; ring
  · intro x i; have := awayNe b i; field_simp; ring

theorem p210_l72 (u : UD f F T) (v : UC g S) (m : MapsTo g S T) :
    Small (fun x y => if g y = g x then 0 else dq f (g x) (g y)-F (g x)) S := by
  intro e p
  obtain ⟨d,q,k⟩ := u e p
  obtain ⟨l,w,r⟩ := v _ (half_pos q)
  refine ⟨l,w,fun x i y j _ t => ?_⟩
  dsimp only
  split
  · simpa using p.le
  · next n => exact k _ (m i) _ (m j) n ((r y j x i t).trans_lt (half_lt_self q))

lemma smallMul (u : Small r S) (v : Small s S) : Small (fun x y => r x y*s x y) S := by
  intro e p
  obtain ⟨d,q,k⟩ := u 1 one_pos
  obtain ⟨b,h,l⟩ := v e p
  refine ⟨_,lt_min q h,fun x i y j n t => ?_⟩
  rw [abs_mul]
  simpa using mul_le_mul (k x i y j n (lt_min_iff.mp t).1) (l x i y j n (lt_min_iff.mp t).2)
    (abs_nonneg _) one_pos.le

theorem proposition_6_2_5 (u : UD f F T) (v : UD g G S) (m : MapsTo g S T)
    (a : Bdd F T) (b : Bdd G S) : UD (f ∘ g) (fun x => F (g x)*G x) S := by
  have R := p210_l72 u (boundD v b) m
  obtain ⟨M,k⟩ := a
  have A : Bdd (F ∘ g) S := ⟨M,fun _ i => k _ (m i)⟩
  apply proposition_6_1_3.2.mpr
  refine ⟨_,lemma_6_2_1_1 (leftErr (err v) A)
    (lemma_6_2_1_1 (leftErr R b) (smallMul R (err v))),fun x i y j n => ?_⟩
  simp only [Function.comp_apply]
  split
  · next z => rw [z]; linear_combination F (g x) * p202_l42 g G x y - F (g x) * z
  · linear_combination p202_l42 f F (g x) (g y) + dq f (g x) (g y) * p202_l42 g G x y

theorem proposition_6_2_9 (u : UD f F T) (v : UC h S) (m : MapsTo h S T)
    (w : ∀ x ∈ S, f (h x) = x) (a : Away F T) : UD h (fun x => 1/F (h x)) S := by
  obtain ⟨c,p,k⟩ := a
  intro e q
  obtain ⟨d,r,l⟩ := u _ (lt_min (half_pos p) (show 0 < e*(c/2*c) by positivity))
  obtain ⟨b,t,z⟩ := v _ (half_pos r)
  refine ⟨b,t,fun x i y j n o => ?_⟩
  have N : h y ≠ h x := fun H => n (by rw [← w y j,H,w x i])
  have A := l _ (m i) _ (m j) N ((z y j x i o).trans_lt (half_lt_self r))
  let D := dq f (h x) (h y)
  have L := k _ (m i)
  have H : c/2 ≤ |D| := by
    have B := abs_sub_le (F (h x)) D 0
    rw [sub_zero,sub_zero,abs_sub_comm] at B
    linarith [(le_min_iff.mp A).1]
  have X := abs_pos.mp (p.trans L)
  have Y := abs_pos.mp ((half_pos p).trans_le H)
  have W : dq h x y = 1/D := by
    simp [D,dq,definition_6_1_1,w x i,w y j]
  rw [W,show 1/D-1/F (h x) = -(D-F (h x))/(D*F (h x)) by field_simp; ring,
    abs_div,abs_neg,abs_mul,div_le_iff₀ (by positivity)]
  exact (le_min_iff.mp A).2.trans (by gcongr)

abbrev exercise_6_2_1_1 := @lemma_6_2_1_1
abbrev exercise_6_2_1_2 := @lemma_6_2_1_2

abbrev SumOfErrors := @lemma_6_2_1_1
abbrev BoundedErrorMultiplier := @lemma_6_2_1_2
abbrev UnboundedErrorMultiplier := @p208_l38
abbrev MovingLinearFactor := @lemma_6_2_2
abbrev AddDerivatives := @theorem_6_2_3_sum
abbrev MultiplyDerivatives := @theorem_6_2_3_product
abbrev ReciprocalTypo := @p210_l09_counterexample
abbrev ReciprocalDenominator := @p210_l09_corrected
abbrev DifferentiateReciprocal := @theorem_6_2_3_reciprocal
abbrev DifferentiateQuotient := @corollary_6_2_4
abbrev ChainError := @p210_l72
abbrev UniformChainRule := @proposition_6_2_5
abbrev UniformInverseRule := @proposition_6_2_9
abbrev SumErrorExercise := @exercise_6_2_1_1
abbrev ProductErrorExercise := @exercise_6_2_1_2

end
end Bridger.RealAnalysisConstructive.Chapter06
