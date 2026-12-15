import Bartle.RealAnalysis.Chapter06.Hospital
import Mathlib.Analysis.Calculus.Taylor

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Filter Topology Finset

abbrev Jet := ℕ → ℝ → ℝ
variable {D : Jet} {I : Set ℝ} {n k : ℕ} {x y a b : ℝ}

def p196_l03 (D : Jet) (n : ℕ) (I : Set ℝ) :=
  ∀ k < n, ∀ x ∈ I, HasDerivWithinAt (D k) (D (k+1) x) I x

def p196_l21 (D : Jet) (n : ℕ) (a x : ℝ) :=
  ∑ k ∈ range (n+1), D k a / k.factorial * (x-a)^k

def p196_l30 (D : Jet) (n : ℕ) (a x : ℝ) := D 0 x - p196_l21 D n a x

abbrev shift (D : Jet) (m : ℕ) : Jet := fun j => D (m+j)

theorem evalCenter (D : Jet) (n : ℕ) (a : ℝ) : p196_l21 D n a a = D 0 a := by
  simp [p196_l21,sum_range_succ']

theorem differentiateTerm (n : ℕ) (c a x : ℝ) :
    HasDerivAt (fun t => c / (n+1).factorial * (t-a)^(n+1))
      (c / n.factorial * (x-a)^n) x := by
  convert (((hasDerivAt_id' x).sub_const a).pow (n+1)).const_mul (c/(n+1).factorial) using 1
  all_goals first | rfl | (simp [Nat.factorial_succ]; field_simp)

theorem evalDerivative (D : Jet) (n : ℕ) (a x : ℝ) :
    HasDerivAt (p196_l21 D (n+1) a) (p196_l21 (shift D 1) n a x) x := by
  have h := HasDerivAt.fun_sum (u := range (n+1)) (fun i _ => differentiateTerm i (D (i+1) a) a x)
  change HasDerivAt (fun t => ∑ i ∈ range (n+1+1), D i a / i.factorial * (t-a)^i) _ x
  simpa [p196_l21,sum_range_succ' (n := n+1),shift,add_comm 1] using h.add_const (D 0 a)

theorem p196_l26 (D : Jet) (h : k ≤ n) (a : ℝ) :
    iteratedDeriv k (p196_l21 D n a) a = D k a := by
  suffices E : iteratedDeriv k (p196_l21 D n a) = p196_l21 (shift D k) (n-k) a by
    rw [E,evalCenter]; simp [shift]
  induction k with
  | zero => rw [show shift D 0 = D by funext j; simp [shift]]; simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih (by omega),show n-k = (n-(k+1))+1 by omega]
    funext x
    rw [(evalDerivative _ _ _ x).deriv]
    simp [p196_l21,shift,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

abbrev SmoothSegment (D : Jet) (n : ℕ) (a b : ℝ) :=
  (∀ k ≤ n, ContinuousOn (D k) (Icc a b)) ∧
  ∀ k ≤ n, Slopes (D k) (D (k+1)) a b

theorem continuousCenter (H : ∀ k ≤ n, ContinuousOn (D k) I) (x : ℝ) :
    ContinuousOn (fun t => p196_l21 D n t x) I := by
  apply continuousOn_finsetSum
  intro k hk
  have u := H k (Nat.le_of_lt_succ (mem_range.mp hk))
  exact (u.div_const _).mul ((continuousOn_const.sub continuousOn_id).pow _)

theorem p196_l51 (H : ∀ k ≤ n, HasDerivAt (D k) (D (k+1) a) a) (x : ℝ) :
    HasDerivAt (fun t => p196_l21 D n t x) (D (n+1) a/n.factorial*(x-a)^n) a := by
  induction n with
  | zero => simpa [p196_l21] using H 0 le_rfl
  | succ n ih =>
    have h := ih fun k hk => H k (by omega)
    have u := ((H (n+1) le_rfl).div_const ((n+1).factorial:ℝ)).mul
      (((hasDerivAt_id' a).const_sub x).pow (n+1))
    have E (t : ℝ) : p196_l21 D (n+1) t x =
        p196_l21 D n t x + D (n+1) t / (n+1).factorial * (x-t)^(n+1) :=
      sum_range_succ _ _
    simp_rw [E]
    convert h.add u using 1
    all_goals first | rfl | (simp only [Pi.pow_apply,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]; field_simp; ring)

theorem betweenNe (h : a ∈ uIoo x y) : a ≠ x ∧ a ≠ y := by
  rcases le_total x y with l|l
  · simp [uIoo_of_le l] at h; exact ⟨h.1.ne',h.2.ne⟩
  simp [uIoo_of_ge l] at h; exact ⟨h.2.ne,h.1.ne'⟩

theorem lagrange (h : x ≠ y) (H : SmoothSegment D n (min x y) (max x y)) :
    ∃ c ∈ uIoo x y, p196_l30 D n x y = D (n+1) c / (n+1).factorial * (y-x)^(n+1) := by
  let P := fun t => p196_l21 D n t y
  let Q := fun t : ℝ => (y-t)^(n+1)
  let U := fun t => D (n+1) t/n.factorial*(y-t)^n
  let V := fun t : ℝ => -((n:ℝ)+1)*(y-t)^n
  have S : Slopes Q V (min x y) (max x y) := fun t _ => by
    convert ((hasDerivAt_id' t).const_sub y).pow (n+1) using 1 <;> first | rfl | (simp [Q,V]; ring)
  have Z : ∀ t ∈ uIoo x y, V t ≠ 0 := fun t ht =>
    mul_ne_zero (neg_ne_zero.mpr (by positivity)) (pow_ne_zero n (sub_ne_zero.mpr (betweenNe ht).2.symm))
  have L : min x y < max x y := by
    rcases h.lt_or_gt with p|p
    · rwa [min_eq_left p.le,max_eq_right p.le]
    rwa [min_eq_right p.le,max_eq_left p.le]
  obtain ⟨q,c,m,e⟩ := theorem_6_3_2 L (f := P) (D := U) (g := Q) (E := V)
    (continuousCenter H.1 y) (fun t ht => p196_l51 (fun k hk => H.2 k hk t ht) y)
    (by unfold Q; fun_prop) S Z
  have B := (div_eq_div_iff (sub_ne_zero.mpr q) (Z c m)).mp e
  have C : (P y-P x)*V c = U c*(Q y-Q x) := by
    rcases le_total x y with p|p
    · simpa [min_eq_left p,max_eq_right p] using B
    rw [min_eq_right p,max_eq_left p] at B; linarith
  refine ⟨c,m,?_⟩
  have z : y-c ≠ 0 := sub_ne_zero.mpr (betweenNe m).2.symm
  simp only [P,Q,U,V,evalCenter,sub_self,zero_pow (Nat.succ_ne_zero n),zero_sub] at C
  unfold p196_l30
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp at C ⊢
  linarith

theorem theorem_6_4_1_corrected (H : SmoothSegment D n a b) (u : x ∈ Icc a b) (v : y ∈ Icc a b)
    (h : x ≠ y) : ∃ c ∈ uIoo x y, D 0 y = p196_l21 D n x y +
      D (n+1) c / (n+1).factorial * (y-x)^(n+1) := by
  have l := le_min u.1 v.1
  have r := max_le u.2 v.2
  obtain ⟨c,m,e⟩ := lagrange (D := D) (n := n) h
    ⟨fun k p => (H.1 k p).mono (Icc_subset_Icc l r),
      fun k p t ht => H.2 k p t ⟨l.trans_lt ht.1,ht.2.trans_le r⟩⟩
  exact ⟨c,m,by unfold p196_l30 at e; linarith⟩

theorem p196_l35 (D : Jet) (n : ℕ) (x : ℝ) :
    p196_l30 D n x x = 0 ∧ uIoo x x = ∅ := by simp [p196_l30,evalCenter]

theorem theorem_6_4_1_counterexample :
    SmoothSegment (fun _ _ => 0) 1 0 1 ∧ (0:ℝ) ∈ Set.Icc 0 1 ∧
      ¬ ∃ c : ℝ, c ∈ uIoo (0:ℝ) 0 := by
  refine ⟨⟨fun _ _ => continuousOn_const,fun _ _ t _ => hasDerivAt_const t 0⟩,?_⟩
  simp

theorem localTaylor (i : OrdConnected I) (u : x ∈ I) (v : y ∈ I)
    (H : ∀ k ≤ n, ∀ x ∈ I, HasDerivAt (D k) (D (k+1) x) x) (h : x ≠ y) :
    ∃ c ∈ uIoo x y, p196_l30 D n x y = D (n+1) c / (n+1).factorial * (y-x)^(n+1) := by
  have B : uIcc x y ⊆ I := by
    rcases le_total x y with l|l
    · rw [uIcc_of_le l]; exact i.out u v
    rw [uIcc_of_ge l]; exact i.out v u
  exact lagrange h ⟨fun k p t ht => (H k p t (B ht)).continuousAt.continuousWithinAt,
    fun k p t ht => H k p t (B (Ioo_subset_Icc_self ht))⟩

abbrev jet₂ (f g h : ℝ → ℝ) : Jet
  | 0 => f
  | 1 => g
  | _ => h

theorem linearError {f g h : ℝ → ℝ} (i : OrdConnected I) (u : x ∈ I) (v : y ∈ I)
    (A : ∀ t ∈ I, HasDerivAt f (g t) t) (B : ∀ t ∈ I, HasDerivAt g (h t) t)
    (q : x ≠ y) : ∃ c ∈ uIoo x y, f y = f x + g x*(y-x) + h c/2*(y-x)^2 := by
  obtain ⟨c,m,e⟩ := localTaylor (D := jet₂ f g h) (n := 1) i u v (by
    intro k hk; interval_cases k
    · exact A
    exact B) q
  norm_num [p196_l30,p196_l21,sum_range_succ,Nat.factorial,jet₂] at e
  exact ⟨c,m,by linarith⟩

abbrev HigherDerivatives := @p196_l03
abbrev TaylorPolynomial := @p196_l21
abbrev TaylorError := @p196_l30
abbrev TaylorMatching := @p196_l26
abbrev MovingTaylorCenter := @p196_l51
abbrev TaylorLagrange := @theorem_6_4_1_corrected
abbrev TaylorDiagonal := @p196_l35

abbrev TaylorStrictObstruction := @theorem_6_4_1_counterexample

end
end Bartle.RealAnalysis.Chapter06
