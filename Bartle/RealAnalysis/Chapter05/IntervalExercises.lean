import Bartle.RealAnalysis.Chapter05.Images
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.Monotone

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Chapter04 Real
variable {a b c : ℝ} {f : ℝ → ℝ}

theorem exercise_5_3_11 (l : a ≤ b) (p : ContinuousOn f (Icc a b))
    (ha : f a < 0) (hb : 0 < f b) : f (sSup {x ∈ Icc a b | f x < 0}) = 0 := by
  let W := {x ∈ Icc a b | f x < 0}
  let w := sSup W
  have ne : W.Nonempty := ⟨a,left_mem_Icc.mpr l,ha⟩
  have bd : BddAbove W := ⟨b,fun _ hx => hx.1.2⟩
  have s : W ⊆ Icc a b := fun _ hx => hx.1
  have hw := csSup_mem_closure ne bd
  have m : w ∈ Icc a b := closure_minimal s isClosed_Icc hw
  have d : f w ≤ 0 := by
    have q := ((p w m).mono s).mem_closure_image hw
    exact closure_minimal (image_subset_iff.mpr fun x hx => hx.2.le) isClosed_Iic q
  refine le_antisymm d (le_of_not_gt fun h => ?_)
  change f w < 0 at h
  have r : w < b := m.2.lt_of_ne fun e => by rw [e] at h; linarith
  obtain ⟨δ,hd,H⟩ := (definition_5_1_1 m).mp (p w m) (-f w) (by linarith)
  obtain ⟨y,hy,hz⟩ := exists_between (lt_min r (show w < w+δ by linarith))
  have i : y ∈ Icc a b := ⟨m.1.trans hy.le,(lt_min_iff.mp hz).1.le⟩
  have g := abs_lt.mp (H y i (by rw [abs_of_pos (sub_pos.mpr hy)]; linarith [(lt_min_iff.mp hz).2]))
  exact hy.not_ge (le_csSup bd (show y ∈ W from ⟨i,by linarith [g.2]⟩))

theorem exercise_5_3_12 :
    let F (x : ℝ) := max (x^2) (cos x)
    HasMin F (Icc 0 (π/2)) ∧ ∀ x ∈ Icc 0 (π/2), IsMinOn F (Icc 0 (π/2)) x → cos x = x^2 := by
  let F (x : ℝ) := max (x^2) (cos x)
  have h := pi_div_two_pos
  obtain ⟨c,hc,e⟩ := theorem_5_3_5 h.le (f := fun x => x^2-cos x)
    (by fun_prop) (Or.inl ⟨by norm_num,by rw [cos_pi_div_two,sub_zero]; positivity⟩)
  have E := sub_eq_zero.mp e
  have m : c ∈ Icc 0 (π/2) := Ioo_subset_Icc_self hc
  refine ⟨isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.le)
    (example_5_1_6_c.max continuous_cos).continuousOn,fun x hx H => ?_⟩
  have t : max (x^2) (cos x) ≤ max (c^2) (cos c) := H m
  rw [E,max_self,max_le_iff] at t
  rcases lt_trichotomy x c with l|rfl|r
  · exact False.elim ((strictAntiOn_cos ⟨hx.1,by linarith [hx.2]⟩
      ⟨hc.1.le,by linarith [hc.2]⟩ l).not_ge t.2)
  · exact E.symm
  · nlinarith [hc.1,t.1]

theorem exercise_5_3_13 (p : Continuous f) (u : Tendsto f atBot (𝓝 0)) (v : Tendsto f atTop (𝓝 0)) :
    Bounded f univ ∧ (HasMax f univ ∨ HasMin f univ) := by
  suffices H : ∃ x, ∀ y, |f y| ≤ |f x| by
    obtain ⟨x,h⟩ := H
    refine ⟨⟨|f x|+1,by positivity,fun y _ => (h y).trans (le_add_of_nonneg_right zero_le_one)⟩,?_⟩
    rcases le_total 0 (f x) with e|e
    · exact Or.inl ⟨x,mem_univ _,fun y _ => (le_abs_self _).trans ((h y).trans_eq (abs_of_nonneg e))⟩
    · exact Or.inr ⟨x,mem_univ _,isMinOn_iff.mpr fun y _ => by linarith [neg_le_abs (f y),h y,abs_of_nonpos e]⟩
  by_cases z : ∀ x, f x = 0
  · exact ⟨0,fun y => by simp [z]⟩
  push Not at z
  obtain ⟨x,hx⟩ := z
  have t : ∀ᶠ y in 𝓝 (0:ℝ), |y| < |f x| :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using abs_pos.mpr hx))
  obtain ⟨a,A⟩ := eventually_atBot.mp (u.eventually t)
  obtain ⟨b,B⟩ := eventually_atTop.mp (v.eventually t)
  have i : x ∈ Icc (min a x) (max b x) := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨c,_,M⟩ := isCompact_Icc.exists_isMaxOn ⟨x,i⟩ p.abs.continuousOn
  refine ⟨c,fun y => ?_⟩
  by_cases j : y ∈ Icc (min a x) (max b x)
  · exact M j
  · have q : y ≤ a ∨ b ≤ y := by simp only [mem_Icc,le_max_iff,min_le_iff] at j; grind
    exact (q.elim (A y) (B y)).le.trans (M i)

theorem exercise_5_3_13_example : Continuous bell ∧ Tendsto bell atBot (𝓝 0) ∧
    Tendsto bell atTop (𝓝 0) ∧ HasMax bell univ ∧ ¬ HasMin bell univ := by
  have t {l : Filter ℝ} (h : Tendsto square l atTop) : Tendsto bell l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right l 1 h)
  have v := t (example_4_3_16_a (by decide : 1 ≤ 2))
  refine ⟨figure_5_3_4.1,t ((example_4_3_16_b (by decide : 1 ≤ 2)).1 (by decide)),v,
    ⟨0,mem_univ _,isMaxOn_iff.mpr fun x _ => ?_⟩,?_⟩
  · rw [figure_5_3_4.2.2.2.1]; unfold bell
    exact (div_le_iff₀ (by positivity : 0 < x^2+1)).mpr (by nlinarith [sq_nonneg x])
  · rintro ⟨x,_,H⟩
    exact (figure_5_3_4.2.1 x).2.not_ge (ge_of_tendsto v (Eventually.of_forall fun y => isMinOn_iff.mp H y (mem_univ _)))

theorem exercise_5_3_14 (p : Continuous f) (h : f c < b) :
    ∃ d > 0, ∀ x ∈ Metric.ball c d, f x < b := by
  obtain ⟨d,hd,D⟩ := exercise_5_1_7 (continuousAt_const.sub p.continuousAt) (sub_pos.mpr h)
  exact ⟨d,hd,fun x hx => sub_pos.mp (D x hx)⟩

theorem exercise_5_3_17 (p : ContinuousOn f (Icc 0 1))
    (t : (∀ x ∈ Icc (0:ℝ) 1, ¬ Irrational (f x)) ∨ (∀ x ∈ Icc (0:ℝ) 1, Irrational (f x))) :
    ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 := by
  have H (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (l : f x < f y) : False := by
    have m := (theorem_5_3_10 ordConnected_Icc p).out (mem_image_of_mem f hx) (mem_image_of_mem f hy)
    rcases t with u|u
    · obtain ⟨z,hz,r,s⟩ := Chapter02.corollary_2_4_9 _ _ l
      obtain ⟨w,hw,rfl⟩ := m ⟨r.le,s.le⟩
      exact u _ hw hz
    · obtain ⟨q,r,s⟩ := Chapter02.theorem_2_4_8 _ _ l
      obtain ⟨w,hw,e⟩ := m ⟨r.le,s.le⟩
      exact u _ hw ⟨q,e.symm⟩
  exact fun x hx => le_antisymm (le_of_not_gt (H 0 x (by norm_num) hx))
    (le_of_not_gt (H x 0 hx (by norm_num)))

theorem exercise_5_3_18 (h : ∀ x ∈ Icc a b, definition_4_2_1 (Icc a b) x f) :
    Bounded f (Icc a b) := by
  by_contra t
  choose u hu H using fun n : ℕ => p141_l83.mp t (n+1) (by positivity)
  obtain ⟨x,hx,s,m,p⟩ := isCompact_Icc.tendsto_subseq hu
  obtain ⟨d,hd,M,_,D⟩ := h x hx
  obtain ⟨n,hn,g⟩ := ((Metric.tendsto_nhds.mp p d hd).and
    ((tendsto_natCast_atTop_atTop.comp m.tendsto_atTop).eventually (eventually_gt_atTop M))).exists
  have q := D _ (hu (s n)) (by simpa [Real.dist_eq] using hn)
  change M < (s n:ℝ) at g
  linarith [H (s n)]

theorem exercise_5_3_19 : ContinuousOn recip (Ioo 0 1) ∧
    (∀ x ∈ Ioo (0:ℝ) 1, definition_4_2_1 (Ioo 0 1) x recip) ∧ ¬ Bounded recip (Ioo 0 1) := by
  have p := example_5_1_6_d.mono (Ioo_subset_Ioi_self : Ioo (0:ℝ) 1 ⊆ Ioi 0)
  refine ⟨p,fun x hx => theorem_4_2_2 (openIntervalAccum zero_lt_one (Ioo_subset_Icc_self hx))
    (puncture.mp (p x hx)),p141_l83.mpr fun M h => ?_⟩
  obtain ⟨i,e⟩ := p142_l07.2.2 M h
  exact ⟨_,i,by rw [e]; linarith [le_abs_self (M+1)]⟩

abbrev NegativeCutRoot := @exercise_5_3_11
abbrev CrossingMinimum := @exercise_5_3_12
abbrev VanishingTails := @exercise_5_3_13
abbrev UnattainedLowerBound := @exercise_5_3_13_example
abbrev StrictSublevel := @exercise_5_3_14
abbrev SingleArithmeticType := @exercise_5_3_17
abbrev LocalBoundsCompact := @exercise_5_3_18
abbrev LocalBoundsOpen := @exercise_5_3_19

end
end Bartle.RealAnalysis.Chapter05
