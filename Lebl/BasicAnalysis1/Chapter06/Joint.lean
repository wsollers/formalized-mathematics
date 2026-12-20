import Lebl.BasicAnalysis1.Chapter06.Interchange

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Chapter02 Chapter05
open scoped Topology
variable {u : ℕ → ℕ → ℝ} {s t : Sequence} {L : ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

def p244_l39 (u : ℕ → ℕ → ℝ) (L : ℝ) := ∀ ε : ℝ, 0 < ε →
  ∃ M, ∀ n ≥ M, ∀ m ≥ M, |u n m-L| < ε
abbrev JointLimit := p244_l39

theorem exercise_6_2_13 (h : JointLimit u L) (a : ∀ n, Lim (u n) (s n))
    (b : ∀ m, Lim (fun n => u n m) (t m)) : Lim s L ∧ Lim t L := by
  constructor <;> apply definition_2_1_2.mpr <;> intro ε p <;>
    obtain ⟨M,k⟩ := h _ (half_pos p) <;> refine ⟨M,fun i hi => lt_of_le_of_lt ?_ (half_lt_self p)⟩
  · exact le_of_tendsto ((a i).sub_const L).abs
      ((eventually_ge_atTop M).mono fun j hj => (k i hi j hj).le)
  · exact le_of_tendsto ((b i).sub_const L).abs
      ((eventually_ge_atTop M).mono fun j hj => (k j hj i hi).le)
abbrev JointControlsIterations := @exercise_6_2_13

def checkers (n m : ℕ) := (-1:ℝ)^((n+1)+(m+1)) / min (idx n) (idx m)
theorem exercise_6_2_14_a (n : ℕ) :
    ¬conv (checkers n) ∧ ¬conv (fun m => checkers m n) := by
  have q : ¬conv (checkers n) := by
    rintro ⟨a,h⟩
    apply example_2_1_5
    refine ⟨_,(h.mul_const (idx n/swing n)).congr' ?_⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    have i : swing n ≠ 0 := by simp [swing]
    rw [checkers,min_eq_left (idxMono hm),pow_add]
    change swing n*swing m/idx n*(idx n/swing n) = swing m
    field_simp [(idxPos n).ne']
  refine ⟨q,?_⟩
  rw [show (fun m => checkers m n) = checkers n by funext m; simp [checkers,add_comm,min_comm]]
  exact q
abbrev DivergentRowsAndColumns := exercise_6_2_14_a
theorem exercise_6_2_14_b : JointLimit checkers 0 := by
  intro ε p
  obtain ⟨M,t⟩ := eventually_atTop.mp (example_2_1_4.eventually (gt_mem_nhds p))
  refine ⟨M,fun n hn m hm => ?_⟩
  rw [sub_zero,checkers,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_pos (lt_min (idxPos n) (idxPos m))]
  exact (one_div_le_one_div_of_le (idxPos M) (le_min (idxMono hn) (idxMono hm))).trans_lt (t M le_rfl)
abbrev JointCheckerLimit := exercise_6_2_14_b

def p244_l73 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) := ∀ k, UC F f (Icc (-idx k) (idx k))
abbrev CompactConvergence := p244_l73

theorem exercise_6_2_15_a (h : ∀ n, Continuous (F n)) (t : CompactConvergence F f) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨k,hk⟩ := (idxTop.eventually (eventually_gt_atTop |x|)).exists
  obtain ⟨l,r⟩ := abs_lt.mp hk
  exact (theorem_6_2_2 (fun n => (h n).continuousOn) (t k) x ⟨l.le,r.le⟩).continuousAt
    (Icc_mem_nhds l r)
abbrev CompactLimitContinuous := @exercise_6_2_15_a
theorem exercise_6_2_15_b (h : ∀ n a b, a ≤ b → RI (F n) a b) (t : CompactConvergence F f)
    (a b : ℝ) (e : a ≤ b) : RI f a b ∧ Lim (fun n => area (F n) a b) (area f a b) := by
  obtain ⟨k,hk⟩ := (idxTop.eventually (eventually_gt_atTop (max (-a) b))).exists
  obtain ⟨l,r⟩ := max_lt_iff.mp hk
  exact theorem_6_2_4 (fun n => h n a b e) ((t k).mono
    (Icc_subset_Icc (by linarith) r.le))
abbrev CompactLimitRiemann := @exercise_6_2_15_b

end Lebl.BasicAnalysis1.Chapter06
