import Abbott.UnderstandingAnalysis.Chapter06.Uniform
import Mathlib.Topology.Instances.CantorSet

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
noncomputable def stair : ℕ → ℝ → ℝ
  | 0 => fun y => max 0 (min 1 y)
  | n+1 => fun y => (stair n (3*y)+stair n (3*y-2))/2
theorem stairEnds (n : ℕ) : (∀ x ≤ 0, stair n x = 0) ∧ ∀ x ≥ 1, stair n x = 1 := by
  induction n with
  | zero =>
    exact ⟨fun y hy => by simp [stair,max_eq_left ((min_le_right _ _).trans hy)],
      fun y hy => by simp [stair,min_eq_left hy]⟩
  | succ n ih =>
    constructor <;> intro y hy
    · rw [stair]; dsimp only; rw [ih.1 _ (by linarith),ih.1 _ (by linarith)]; norm_num
    rw [stair]; dsimp only; rw [ih.2 _ (by linarith),ih.2 _ (by linarith)]; norm_num
theorem stairReg (n : ℕ) : Continuous (stair n) ∧ Monotone (stair n) := by
  induction n with
  | zero => exact ⟨continuous_const.max (continuous_const.min continuous_id),
      fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)⟩
  | succ n ih =>
    rw [stair]
    refine ⟨((ih.1.comp (continuous_const.mul continuous_id)).add
      (ih.1.comp ((continuous_const.mul continuous_id).sub continuous_const))).div_const _,?_⟩
    intro y z hy
    exact div_le_div_of_nonneg_right (add_le_add (ih.2 (by linarith)) (ih.2 (by linarith))) (by norm_num)

theorem exercise_6_2_12_a : (∀ x ∈ Icc (0:ℝ) 1, stair 0 x = x) ∧ Continuous (stair 1) ∧ Monotone (stair 1) ∧
    ∀ x ∈ Icc (1/3:ℝ) (2/3), stair 1 x = 1/2 := by
  refine ⟨fun y hy => by simp [stair,min_eq_right hy.2,max_eq_right hy.1],
    (stairReg 1).1,(stairReg 1).2,fun y hy => ?_⟩
  rw [stair]; dsimp only; rw [(stairEnds 0).2 _ (by linarith [hy.1]),(stairEnds 0).1 _ (by linarith [hy.2]),add_zero]
abbrev FirstStair := @exercise_6_2_12_a

theorem stairDistance (n m : ℕ) (y : ℝ) : |stair (n+m) y-stair n y| ≤ (1/2:ℝ)^n := by
  induction n generalizing y with
  | zero =>
    have bound (j : ℕ) : 0 ≤ stair j y ∧ stair j y ≤ 1 := by
      constructor
      · rw [← (stairEnds j).1 (min y 0) (min_le_right _ _)]
        exact (stairReg j).2 (min_le_left _ _)
      rw [← (stairEnds j).2 (max y 1) (le_max_right _ _)]
      exact (stairReg j).2 (le_max_left _ _)
    rw [zero_add,pow_zero,abs_le]; constructor <;> linarith [(bound m).1,(bound m).2,(bound 0).1,(bound 0).2]
  | succ n ih =>
    rw [Nat.succ_add,stair,stair,pow_succ,← sub_div,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    by_cases p : 3*y ≤ 2
    · rw [(stairEnds _).1 (3*y-2) (by linarith),(stairEnds _).1 (3*y-2) (by linarith),add_zero,add_zero]
      linarith [ih (3*y)]
    rw [(stairEnds _).2 (3*y) (by linarith),(stairEnds _).2 (3*y) (by linarith),add_sub_add_left_eq_sub]
    linarith [ih (3*y-2)]

theorem exercise_6_2_12_b : ∃ F, TendstoUniformlyOn stair F atTop univ := by
  rw [exercise_6_2_5]
  intro ε he
  obtain ⟨N,hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually (gt_mem_nhds (half_pos he))).exists
  refine ⟨N,fun m hm n hn y _ => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [← Real.dist_eq]
  apply (dist_triangle_right _ _ (stair N y)).trans_lt
  rw [Real.dist_eq,Real.dist_eq]; linarith [stairDistance N k y,stairDistance N j y]
abbrev UniformStaircase := @exercise_6_2_12_b

theorem stairFlat (h : TendstoUniformlyOn stair F atTop univ) (n : ℕ)
    (p : x ∉ preCantorSet n) : ∀ᶠ y in 𝓝 x, F y = F x := by
  have recu (z : ℝ) : F z = (F (3*z)+F (3*z-2))/2 :=
    tendsto_nhds_unique ((h.tendsto_at (mem_univ z)).comp (tendsto_add_atTop_nat 1))
      (((h.tendsto_at (mem_univ (3*z))).add (h.tendsto_at (mem_univ (3*z-2)))).div_const 2)
  induction n generalizing x with
  | zero =>
    simp only [preCantorSet_zero,mem_Icc,not_and] at p
    rcases lt_or_ge x 0 with q|q
    · have l (z : ℝ) (hz : z < 0) : F z = 0 := tendsto_nhds_unique (h.tendsto_at (mem_univ z))
        (tendsto_const_nhds.congr fun i => ((stairEnds i).1 z hz.le).symm)
      filter_upwards [gt_mem_nhds q] with y hy using (l y hy).trans (l x q).symm
    have r (z : ℝ) (hz : 1 < z) : F z = 1 := tendsto_nhds_unique (h.tendsto_at (mem_univ z))
      (tendsto_const_nhds.congr fun i => ((stairEnds i).2 z hz.le).symm)
    have u := lt_of_not_ge (p q)
    filter_upwards [lt_mem_nhds u] with y hy using (r y hy).trans (r x u).symm
  | succ n ih =>
    have l := ih (x := 3*x) (fun hx => p (Or.inl ⟨_,hx,by dsimp; ring⟩))
    have r := ih (x := 3*x-2) (fun hx => p (Or.inr ⟨_,hx,by dsimp; ring⟩))
    have t : Tendsto (fun z => 3*z) (𝓝 x) (𝓝 (3*x)) := tendsto_const_nhds.mul tendsto_id
    filter_upwards [t.eventually l,(t.sub_const 2).eventually r] with y hy ky
    rw [recu y,recu x,hy,ky]

theorem exercise_6_2_12_c (h : TendstoUniformlyOn stair F atTop univ) :
    Continuous F ∧ Monotone F ∧ F 0 = 0 ∧ F 1 = 1 ∧ ∀ x ∉ cantorSet, HasDerivAt F 0 x := by
  refine ⟨continuousOn_univ.mp (h.continuousOn (Eventually.of_forall fun n =>
    (stairReg n).1.continuousOn).frequently),fun y z p => le_of_tendsto_of_tendsto
    (h.tendsto_at (mem_univ y)) (h.tendsto_at (mem_univ z))
    (Eventually.of_forall fun n => (stairReg n).2 p),?_,?_,?_⟩
  · exact tendsto_nhds_unique (h.tendsto_at (mem_univ _))
      (tendsto_const_nhds.congr fun n => ((stairEnds n).1 0 le_rfl).symm)
  · exact tendsto_nhds_unique (h.tendsto_at (mem_univ _))
      (tendsto_const_nhds.congr fun n => ((stairEnds n).2 1 le_rfl).symm)
  intro y hy
  simp only [cantorSet,mem_iInter,not_forall] at hy
  obtain ⟨n,p⟩ := hy
  exact (hasDerivAt_const y (F y)).congr_of_eventuallyEq (stairFlat h n p)
abbrev CantorStaircase := @exercise_6_2_12_c

end Abbott.UnderstandingAnalysis.Chapter06
