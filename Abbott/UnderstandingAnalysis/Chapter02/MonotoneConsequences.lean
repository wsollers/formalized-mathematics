import Abbott.UnderstandingAnalysis.Chapter02.MonotoneAndSeries

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

def MonotoneConvergencePrinciple : Prop := ∀ a : ℕ+ → ℝ,
  MonotoneSequence a → BoundedSequence a → ∃ L, Tendsto a atTop (𝓝 L)

theorem exercise_2_4_4_a (hMCT : MonotoneConvergencePrinciple) (x : ℝ) :
    ∃ n : ℕ+, x < (n:ℝ) := by
  by_contra h
  push Not at h
  have hb : BoundedSequence (fun n : ℕ+ => (n:ℝ)) := by
    apply (definition_2_3_1 _).2
    exact ⟨|x|+1,by positivity,fun n => by rw [abs_of_pos (by positivity)]; linarith [h n,le_abs_self x]⟩
  have hm : Monotone (fun n : ℕ+ => (n:ℝ)) := fun i j hij => by
    change (i:ℝ)≤(j:ℝ)
    exact_mod_cast hij
  obtain ⟨L,hL⟩ := hMCT _ (Or.inl hm) hb
  obtain ⟨N,hN⟩ := (definition_2_2_3 _ _).1 hL (1/3) (by norm_num)
  have h1 := abs_lt.mp (hN N le_rfl)
  have h2 := abs_lt.mp (hN (N+1) (by change (N:ℕ)≤(N:ℕ)+1; omega))
  norm_num only [PNat.add_coe,PNat.val_ofNat,Nat.cast_add,Nat.cast_one] at h2
  linarith
abbrev MonotoneConvergenceImpliesArchimedeanProperty := exercise_2_4_4_a

theorem exercise_2_4_4_b (hMCT : MonotoneConvergencePrinciple) (a b : ℕ+ → ℝ)
    (hab : ∀ n, a n ≤ b n) (ha : Monotone a) (hb : Antitone b) :
    (⋂ n, Set.Icc (a n) (b n)).Nonempty := by
  have hbounds : BoundedSequence a := by
    apply (definition_2_3_1 _).2
    refine ⟨|a 1|+|b 1|+1,by positivity,fun n => ?_⟩
    have hn : (1:ℕ+)≤n := by exact n.pos
    have hlo := ha hn
    have hhi := (hab n).trans (hb hn)
    rw [abs_le]
    constructor <;> linarith [le_abs_self (a 1),neg_abs_le (a 1),le_abs_self (b 1),abs_nonneg (a 1),abs_nonneg (b 1)]
  obtain ⟨L,hL⟩ := hMCT a (Or.inl ha) hbounds
  refine ⟨L,Set.mem_iInter.2 (fun n => ⟨?_,?_⟩)⟩
  · exact ge_of_tendsto hL (eventually_atTop.2 ⟨n,fun m hm => ha hm⟩)
  · exact le_of_tendsto hL (eventually_atTop.2 ⟨n,fun m hm => (hab m).trans (hb hm)⟩)
abbrev MonotoneConvergenceImpliesNestedIntervalProperty := exercise_2_4_4_b

end Abbott.UnderstandingAnalysis.Chapter02
