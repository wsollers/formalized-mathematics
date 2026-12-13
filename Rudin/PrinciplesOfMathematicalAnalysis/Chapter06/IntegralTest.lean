import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.ExercisesZero

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

def exercise_6_8_infinite (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  (∀ b ≥ a, RiemannIntegrable f a b) ∧ Tendsto (fun b => RiemannIntegral f a b) atTop (𝓝 L)
noncomputable abbrev HasImproperIntegralAtInfinity := @exercise_6_8_infinite

def exercise_6_8_absolute (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ L, HasImproperIntegralAtInfinity (fun t => |f t|) a L
noncomputable abbrev AbsoluteConvergenceAtInfinity := @exercise_6_8_absolute

theorem helper_nonneg_infinite (H : ∀ b ≥ a, RiemannIntegrable f a b)
    (p : ∀ t ≥ a, 0 ≤ f t) :
    (∃ L, HasImproperIntegralAtInfinity f a L) ↔
      ∃ M, ∀ b ≥ a, RiemannIntegral f a b ≤ M := by
  have T (x y : ℝ) (hx : a ≤ x) (l : x ≤ y) :
      RiemannIntegral f a x ≤ RiemannIntegral f a y := by
    obtain ⟨K,E⟩ := theorem_6_20_diff (H y (hx.trans l)) hx l le_rfl
    exact sub_nonneg.mp (E.symm ▸ helper_integral_nonneg K
      (fun t ht => p t (hx.trans ht.1)) : 0 ≤ IntegralPrimitive f a y - IntegralPrimitive f a x)
  constructor
  · rintro ⟨L,_,K⟩
    exact ⟨L,fun b hb => ge_of_tendsto K ((eventually_ge_atTop b).mono (fun t ht => T b t hb ht))⟩
  rintro ⟨M,B⟩
  let F := fun t => RiemannIntegral f a (max a t)
  have G : Monotone F := fun _ _ l => T _ _ (le_max_left _ _) (max_le_max_left _ l)
  have K := tendsto_atTop_ciSup G ⟨M,forall_mem_range.mpr fun t => B _ (le_max_left _ _)⟩
  refine ⟨_,H,K.congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with t ht
  simp [F,max_eq_right ht]
noncomputable abbrev NonnegativeImproperIntegralCriterion := @helper_nonneg_infinite

theorem exercise_6_8_comparison (p : ∀ t ≥ 1, 0 ≤ f t) (h : AntitoneOn f (Ici 1)) (n : ℕ) :
    (∑ i ∈ Finset.range n, f ((i:ℝ)+2)) ≤ RiemannIntegral f 1 (n+1) ∧
    RiemannIntegral f 1 (n+1) ≤ ∑ i ∈ Finset.range n, f ((i:ℝ)+1) := by
  have H (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) : RiemannIntegrable f a b :=
    theorem_6_9 hab (monotone_id.monotoneOn _) continuousOn_id
      (Or.inr (h.mono (fun _ ht => ha.trans ht.1)))
  induction n with
  | zero =>
    have E : RiemannIntegral f 1 1 = 0 := (helper_singleton f id 1).2
    simp [E]
  | succ n ih =>
    let x := (n:ℝ)+1
    have hx : 1 ≤ x := by unfold x; simp
    have l : x ≤ x+1 := by linarith
    have K := H x (x+1) hx l
    have A := helper_constant l (monotone_id.monotoneOn _) (f (x+1))
    have B := helper_constant l (monotone_id.monotoneOn _) (f x)
    have L := theorem_6_12_b A.1 K (fun t ht => h (hx.trans ht.1) (hx.trans l) ht.2)
    have U := theorem_6_12_b K B.1 (fun t ht => h hx (hx.trans ht.1) ht.1)
    rw [A.2] at L
    rw [B.2] at U
    simp only [id_eq,add_sub_cancel_left,mul_one] at L U
    have T := (theorem_6_12_c (H 1 (x+1) le_rfl (hx.trans l)) hx l).2.2
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_succ,
      show (n:ℝ)+2 = x+1 by unfold x; ring]
    unfold RiemannIntegral definition_6_1_value at *
    change _ ≤ RSIntegral f id 1 (x+1) ∧ RSIntegral f id 1 (x+1) ≤ _
    rw [← T]
    exact ⟨add_le_add ih.1 L,add_le_add ih.2 U⟩
noncomputable abbrev IntegralTestRectangles := @exercise_6_8_comparison

theorem exercise_6_8 (p : ∀ t ≥ 1, 0 ≤ f t) (h : AntitoneOn f (Ici 1)) :
    (∃ L, HasImproperIntegralAtInfinity f 1 L) ↔ Summable (fun n : ℕ => f ((n:ℝ)+1)) := by
  have H (b : ℝ) (hb : 1 ≤ b) : RiemannIntegrable f 1 b :=
    theorem_6_9 hb (monotone_id.monotoneOn _) continuousOn_id
      (Or.inr (h.mono (fun _ ht => ht.1)))
  rw [helper_nonneg_infinite H p]
  constructor
  · rintro ⟨M,B⟩
    rw [← summable_nat_add_iff 1]
    apply summable_of_sum_range_le (c := M)
    · intro n; apply p; simp; positivity
    intro n
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using
      (exercise_6_8_comparison p h n).1.trans (B _ (by simp))
  intro S
  refine ⟨∑' n : ℕ, f ((n:ℝ)+1),fun b hb => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt b
  have l : b ≤ (n:ℝ)+1 := by linarith
  have K := (theorem_6_12_c (H _ (hb.trans l)) hb l)
  have D := helper_integral_nonneg K.2.1 (fun t ht => p t (hb.trans ht.1))
  exact (le_trans (le_add_of_nonneg_right D) K.2.2.le).trans
    ((exercise_6_8_comparison p h n).2.trans (S.sum_le_tsum _ (fun i _ => p _ (by simp))))
noncomputable abbrev NonnegativeDecreasingIntegralTest := @exercise_6_8


theorem helper_dominated_infinite (H : ∀ b ≥ a, RiemannIntegrable f a b)
    (K : ∀ b ≥ a, RiemannIntegrable g a b)
    (D : ∀ t ≥ a, |f t| ≤ g t) (B : ∀ b ≥ a, RiemannIntegral g a b ≤ M) :
    AbsoluteConvergenceAtInfinity f a ∧ ∃ L, HasImproperIntegralAtInfinity f a L := by
  have G := (helper_nonneg_infinite K (fun t ht => (abs_nonneg _).trans (D t ht))).mpr ⟨M,B⟩
  have A (b : ℝ) (hb : a ≤ b) := theorem_6_13_abs (H b hb)
  have U (b : ℝ) (hb : a ≤ b) :=
    (theorem_6_12_b (A b hb).1 (K b hb) (fun t ht => D t ht.1)).trans (B b hb)
  refine ⟨(helper_nonneg_infinite (fun b hb => (A b hb).1) (fun t _ => abs_nonneg _)).mpr
    ⟨M,U⟩,?_⟩
  have E (b : ℝ) (hb : a ≤ b) := theorem_6_12 (H b hb) (K b hb)
  obtain ⟨L,_,T⟩ := (helper_nonneg_infinite (fun b hb => (E b hb).1)
    (fun t ht => by linarith [(abs_le.mp (D t ht)).1])).mpr
    (show ∃ N, ∀ b ≥ a, RiemannIntegral (fun t => f t + g t) a b ≤ N from
      ⟨M+M,fun b hb => (E b hb).2.trans_le (add_le_add
        ((le_abs_self _).trans ((A b hb).2.trans (U b hb))) (B b hb))⟩)
  obtain ⟨R,_,S⟩ := G
  refine ⟨L-R,H,(T.sub S).congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with b hb
  exact sub_eq_of_eq_add (E b hb).2
noncomputable abbrev ImproperComparisonByPositiveMajorant := @helper_dominated_infinite

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
