import Bartle.RealAnalysis.Chapter05.DenseBranches
import Mathlib.Topology.MetricSpace.Lipschitz

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Chapter03 Chapter04
variable {f g : ℝ → ℝ} {a b c : ℝ} {A B : Set ℝ}

theorem exercise_5_1_1 (hc : c ∈ A) : ContinuousWithinAt f A c ↔
    ∀ u : SeqR, (∀ n ≥ 1, u n ∈ A) → Lim u c → Lim (f ∘ u) (f c) := theorem_5_1_3 hc
theorem exercise_5_1_2 (hc : c ∈ A) : ¬ ContinuousWithinAt f A c ↔
    ∃ u : SeqR, (∀ n ≥ 1, u n ∈ A) ∧ Lim u c ∧ ¬ Lim (f ∘ u) (f c) := theorem_5_1_4 hc

theorem exercise_5_1_3 (l : a < b) (r : b < c) (p : ContinuousOn f (Icc a b))
    (q : ContinuousOn g (Icc b c)) (e : f b = g b) :
    ContinuousOn (fun x => if x ≤ b then f x else g x) (Icc a c) := by
  have E : Icc a c = Icc a b ∪ Icc b c := by ext; simp; grind
  rw [E]
  refine (p.congr fun x hx => if_pos hx.2).union_of_isClosed (q.congr ?_) isClosed_Icc isClosed_Icc
  intro x hx
  dsimp only
  split
  · have : x = b := le_antisymm ‹x ≤ b› hx.1
    rwa [this]
  · rfl

theorem exercise_5_1_5 : ∃ F : ℝ → ℝ, F 2 = 5 ∧
    (∀ x ≠ 2, F x = (x^2+x-6)/(x-2)) ∧ ContinuousAt F 2 := by
  refine ⟨fun x => x+3,by norm_num,fun x hx => ?_,continuousAt_id.add continuousAt_const⟩
  rw [eq_div_iff (sub_ne_zero.mpr hx)]; ring

theorem exercise_5_1_6 (hc : c ∈ A) (h : ContinuousWithinAt f A c) {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ x ∈ A ∩ Metric.ball c d, ∀ y ∈ A ∩ Metric.ball c d, |f x-f y| < ε := by
  obtain ⟨d,hd,H⟩ := Metric.continuousWithinAt_iff.mp h (ε/2) (by positivity)
  refine ⟨d,hd,fun x hx y hy => ?_⟩
  rw [← Real.dist_eq]
  linarith [dist_triangle_right (f x) (f y) (f c),H hx.1 hx.2,H hy.1 hy.2]

theorem hint_5_1_7 (h : ContinuousAt f c) (p : 0 < f c) :
    ∃ d > 0, ∀ x ∈ Metric.ball c d, f c/2 < f x := by
  obtain ⟨d,hd,H⟩ := Metric.continuousAt_iff.mp h (f c/2) (by positivity)
  refine ⟨d,hd,fun x hx => ?_⟩
  have t := H (Metric.mem_ball.mp hx)
  rw [Real.dist_eq,abs_lt] at t
  linarith [t.1]

theorem exercise_5_1_7 (h : ContinuousAt f c) (p : 0 < f c) :
    ∃ d > 0, ∀ x ∈ Metric.ball c d, 0 < f x := by
  obtain ⟨d,hd,H⟩ := hint_5_1_7 h p
  exact ⟨d,hd,fun x hx => (half_pos p).trans (H x hx)⟩

theorem exercise_5_1_8 (h : Continuous f) {u : SeqR} (hu : ∀ n ≥ 1, f (u n) = 0)
    (t : Lim u c) : f c = 0 :=
  tendsto_nhds_unique (h.continuousAt.tendsto.comp t) (constImage hu)

theorem exercise_5_1_9_a (s : A ⊆ B) (hc : c ∈ A) (e : EqOn g f A)
    (h : ContinuousWithinAt f B c) : ContinuousWithinAt g A c :=
  (h.mono s).congr_of_mem (fun _ hx => e hx) hc
theorem exercise_5_1_9_b : ∃ (A B : Set ℝ) (f g : ℝ → ℝ) (c : ℝ), A ⊆ B ∧ c ∈ A ∧
    EqOn g f A ∧ ContinuousWithinAt g A c ∧ ¬ ContinuousWithinAt f B c :=
  ⟨{0},univ,Real.sign,fun _ => 0,0,subset_univ _,rfl,by simp [EqOn,Real.sign_zero],
    continuousWithinAt_const,by simpa only [continuousWithinAt_univ] using example_5_1_6_f.2⟩

theorem hint_5_1_10 (x y : ℝ) : abs (|x| - |y|) ≤ |x-y| := abs_abs_sub_abs_le x y
theorem exercise_5_1_10 (c : ℝ) : ContinuousAt (fun x => |x|) c := by
  simp only [Metric.continuousAt_iff,Real.dist_eq]
  exact fun ε he => ⟨ε,he,fun x hx => (hint_5_1_10 x c).trans_lt hx⟩

theorem exercise_5_1_11 {K : ℝ} (hk : 0 < K) (h : ∀ x y, |f x-f y| ≤ K*|x-y|) :
    Continuous f := by
  have l : LipschitzWith ⟨K,hk.le⟩ f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    change dist (f x) (f y) ≤ K * dist x y
    simpa only [Real.dist_eq] using h x y
  exact l.continuous

theorem exercise_5_1_12 (h : Continuous f) (z : ∀ q : ℚ, f q = 0) (c : ℝ) : f c = 0 := by
  obtain ⟨u,_,hu,_,e,_⟩ := hint_4_1_14_b c
  refine exercise_5_1_8 h (u := u) (fun n hn => ?_) hu.1
  obtain ⟨q,hq⟩ := not_not.mp (show ¬ ¬ ∃ q : ℚ, (q:ℝ) = u n from (e n hn).1)
  rw [← hq,z]

abbrev mixed := splitRat (fun x => 2*x) (fun x => x+3)
theorem hint_5_1_13 (x : ℝ) : |mixed x-6| ≤ max |2*x-6| |x-3| ∧
    max |2*x-6| |x-3| = 2*|x-3| := by
  have e : |2*x-6| = 2*|x-3| := by rw [show 2*x-6 = 2*(x-3) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor
  · unfold mixed splitRat
    split
    · rw [show x+3-6 = x-3 by ring]; exact le_max_right _ _
    · exact le_max_left _ _
  · rw [e,max_eq_left (by linarith [abs_nonneg (x-3)])]

theorem exercise_5_1_13 (c : ℝ) : ContinuousAt mixed c ↔ c = 3 := by
  unfold mixed
  rw [branchTest (by fun_prop) (by fun_prop)]
  constructor <;> intro <;> linarith

theorem exercise_5_1_15 (h : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ioo 0 1, |f x| ≤ M)
    (k : NoLimit (Ioo 0 1) 0 f) :
    ∃ u v L K, PathTo (Ioo 0 1) 0 u ∧ PathTo (Ioo 0 1) 0 v ∧
      Lim (f ∘ u) L ∧ Lim (f ∘ v) K ∧ L ≠ K := by
  obtain ⟨M,hm,H⟩ := h
  have sub (u : SeqR) (p : PathTo (Ioo 0 1) 0 u) :=
    theorem_3_4_8 (u := f ∘ u) ⟨M,hm,fun n hn => H _ (p.2 n hn).1⟩
  have path {u : SeqR} (p : PathTo (Ioo 0 1) 0 u) {s : ℕ → ℕ} (m : StrictMono s) :
      PathTo (Ioo 0 1) 0 (u ∘ s) :=
    ⟨p.1.comp m.tendsto_atTop,fun n hn => p.2 _ (hn.trans (m.id_le n))⟩
  obtain ⟨u,p⟩ := theorem_4_1_2.mp (openIntervalAccum zero_lt_one (left_mem_Icc.mpr zero_le_one))
  obtain ⟨s,m,L,t⟩ := sub u p
  obtain ⟨ε,he,v,q,D⟩ := p114_l03 (show ¬ Has (Ioo 0 1) 0 f L from fun z => k ⟨_,z⟩)
  obtain ⟨r,j,K,w⟩ := sub v q
  refine ⟨_,_,L,K,path p m,path q j,t,w,fun e => ?_⟩
  have E : ε ≤ |K-L| := ge_of_tendsto (w.sub_const L).abs
    ((eventually_ge_atTop 1).mono fun n hn => (D _ (hn.trans (j.id_le n))).2)
  simpa [e,he.not_ge] using E

abbrev SequenceTestProof := @exercise_5_1_1
abbrev BadSequenceProof := @exercise_5_1_2
abbrev GlueAtEndpoint := @exercise_5_1_3
abbrev FillQuadratic := @exercise_5_1_5
abbrev PairControl := @exercise_5_1_6
abbrev HalfValue := @hint_5_1_7
abbrev PositiveNearby := @exercise_5_1_7
abbrev ClosedZeroSet := @exercise_5_1_8
abbrev RestrictDomain := @exercise_5_1_9_a
abbrev RestrictionConverse := @exercise_5_1_9_b
abbrev ModulusEstimate := @hint_5_1_10
abbrev ModulusContinuous := @exercise_5_1_10
abbrev GlobalSlope := @exercise_5_1_11
abbrev RationalZeros := @exercise_5_1_12
abbrev MixedEstimate := @hint_5_1_13
abbrev MixedContinuity := @exercise_5_1_13
abbrev TwoClusterValues := @exercise_5_1_15

end
end Bartle.RealAnalysis.Chapter05
