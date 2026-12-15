import Bartle.RealAnalysis.Chapter06.AnalyticExamples
import Bartle.RealAnalysis.Chapter06.RatioExercises

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Filter Topology Real Chapter04
variable {D E : Jet} {I : Set ℝ} {n : ℕ} {a x : ℝ}

theorem segmentSubset (i : OrdConnected I) (u : a ∈ I) (v : x ∈ I) : uIcc a x ⊆ I := by
  rcases le_total a x with h|h
  · rw [uIcc_of_le h]; exact i.out u v
  rw [uIcc_of_ge h]; exact i.out v u

theorem leadingTerm (i : OrdConnected I) (u : a ∈ I) (v : x ∈ I) (H : p196_l03 D (n+1) I)
    (z : ∀ k, 0 < k → k ≤ n → D k a = 0) (h : a ≠ x) :
    ∃ c ∈ uIoo a x, D 0 x - D 0 a = D (n+1) c / (n+1).factorial * (x-a)^(n+1) := by
  have S := segmentSubset i u v
  have U : SmoothSegment D n (min a x) (max a x) := by
    refine ⟨fun k p t ht => ((H k (by omega) t (S ht)).mono S).continuousWithinAt,?_⟩
    intro k p t ht
    exact (H k (by omega) t (S (Ioo_subset_Icc_self ht))).hasDerivAt
      (mem_of_superset (Icc_mem_nhds ht.1 ht.2) S)
  have P : p196_l21 D n a x = D 0 a := by
    rw [p196_l21,Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp
    intro k hk ne
    rw [z k (Nat.pos_of_ne_zero ne) (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),zero_div,zero_mul]
  simpa only [p196_l30,P] using lagrange h U

theorem normalizedLimit (i : OrdConnected I) (u : a ∈ I) (H : p196_l03 D n I)
    (z : ∀ k < n, D k a = 0) (C : ContinuousWithinAt (D n) I a) :
    Has I a (fun t => D 0 t/(t-a)^n) (D n a/n.factorial) := by
  cases n with
  | zero => simpa using Chapter05.puncture.mp C
  | succ n =>
    have T := C.div_const ((n+1).factorial:ℝ)
    apply Metric.tendsto_nhds.mpr
    intro ε p
    obtain ⟨δ,d,A⟩ := Metric.continuousWithinAt_iff.mp T ε p
    filter_upwards [inputs I a, (inputLim I a).eventually (Metric.ball_mem_nhds a d)] with x hx l
    obtain ⟨c,m,e⟩ := leadingTerm i u hx.1 H (fun k _ q => z k (by omega)) hx.2.symm
    rw [z 0 (by omega),sub_zero] at e
    rw [e,mul_div_cancel_right₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hx.2))]
    apply A (segmentSubset i u hx.1 (uIoo_subset_uIcc_self m))
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at l
    rw [Real.dist_eq,abs_lt]
    rcases hx.2.lt_or_gt with h|h
    · rw [uIoo_of_gt h] at m; constructor <;> linarith [l.1,m.1,m.2]
    rw [uIoo_of_lt h] at m; constructor <;> linarith [l.2,m.1,m.2]

theorem exercise_6_4_18 (i : OrdConnected I) (u : a ∈ I) (H : p196_l03 D n I)
    (K : p196_l03 E n I) (p : ∀ k < n, D k a = 0) (q : ∀ k < n, E k a = 0)
    (C : ContinuousOn (D n) I) (B : ContinuousOn (E n) I) (h : E n a ≠ 0) :
    Has I a (fun x => D 0 x/E 0 x) (D n a/E n a) := by
  have z : (n.factorial:ℝ) ≠ 0 := by positivity
  have t := (normalizedLimit i u H p (C a u)).div (normalizedLimit i u K q (B a u)) (div_ne_zero h z)
  rw [div_div_div_cancel_right₀ z] at t
  exact t.congr' ((inputs I a).mono fun x hx =>
    div_div_div_cancel_right₀ (pow_ne_zero n (sub_ne_zero.mpr hx.2)) _ _)

abbrev Stationary (D : Jet) (n : ℕ) (I : Set ℝ) (a : ℝ) :=
  I ∈ 𝓝 a ∧ OrdConnected I ∧ p196_l03 D n I ∧ ContinuousWithinAt (D n) I a ∧
    ∀ k, 0 < k → k < n → D k a = 0

theorem signNeighborhood (H : Stationary D (n+1) I a) (z : D (n+1) a ≠ 0) :
    ∀ᶠ x in 𝓝 a, ∃ b : ℝ, 0 < b ∧
      (D 0 x-D 0 a)*D (n+1) a = b*(x-a)^(n+1) := by
  obtain ⟨u,i,h,C,q⟩ := H
  have W := ((C.continuousAt u).mul_const (D (n+1) a)).eventually
    (lt_mem_nhds (mul_self_pos.mpr z))
  obtain ⟨l,r,m,p⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem u W)
  filter_upwards [Ioo_mem_nhds m.1 m.2] with x hx
  by_cases e : a = x
  · subst x; exact ⟨1,zero_lt_one,by simp⟩
  obtain ⟨c,v,s⟩ := leadingTerm i (p m).1 (p hx).1 h (fun k j k' => q k j (by omega)) e
  have B : 0 < D (n+1) c*D (n+1) a :=
    (p (uIoo_subset_Ioo (Ioo_subset_Icc_self m) (Ioo_subset_Icc_self hx) v)).2
  exact ⟨_,div_pos B (show (0:ℝ) < (n+1).factorial by positivity),by rw [s]; ring⟩

theorem theorem_6_4_4_i (_ : 2 ≤ n+1) (H : Stationary D (n+1) I a)
    (e : Even (n+1)) (p : 0 < D (n+1) a) : IsLocalMin (D 0) a := by
  filter_upwards [signNeighborhood H p.ne'] with x hx
  obtain ⟨b,u,w⟩ := hx
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (w.symm ▸ mul_nonneg u.le (e.pow_nonneg _)) p)

theorem theorem_6_4_4_ii (_ : 2 ≤ n+1) (H : Stationary D (n+1) I a)
    (e : Even (n+1)) (p : D (n+1) a < 0) : IsLocalMax (D 0) a := by
  filter_upwards [signNeighborhood H p.ne] with x hx
  obtain ⟨b,u,w⟩ := hx
  by_contra! l
  exact (mul_neg_of_pos_of_neg (sub_pos.mpr l) p).not_ge (w.symm ▸ mul_nonneg u.le (e.pow_nonneg _))

theorem theorem_6_4_4_iii (_ : 2 ≤ n+1) (H : Stationary D (n+1) I a)
    (e : Odd (n+1)) (z : D (n+1) a ≠ 0) : ¬ IsLocalExtr (D 0) a := by
  have h := signNeighborhood H z
  have R : ∀ᶠ x in 𝓝[>] a, 0 < (D 0 x-D 0 a)*D (n+1) a := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with x hx p
    obtain ⟨b,u,w⟩ := hx
    rw [w]; exact mul_pos u (pow_pos (sub_pos.mpr p) _)
  have L : ∀ᶠ x in 𝓝[<] a, (D 0 x-D 0 a)*D (n+1) a < 0 := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with x hx p
    obtain ⟨b,u,w⟩ := hx
    rw [w]; exact mul_neg_of_pos_of_neg u (e.pow_neg (sub_neg.mpr p))
  rintro (m|m)
  · obtain ⟨_,l,u⟩ := (L.and (m.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨_,r,v⟩ := (R.and (m.filter_mono nhdsWithin_le_nhds)).exists
    rcases z.lt_or_gt with p|p <;> nlinarith
  obtain ⟨_,l,u⟩ := (L.and (m.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨_,r,v⟩ := (R.and (m.filter_mono nhdsWithin_le_nhds)).exists
  rcases z.lt_or_gt with p|p <;> nlinarith

theorem crossingZero {f : ℝ → ℝ} (z : f 0 = 0) (o : ∀ x, f (-x) = -f x)
    (h : ∀ x > 0, f x ≠ 0) : ¬ IsLocalExtr f 0 := by
  have bad {P : ℝ → Prop} (q : ∀ᶠ x in 𝓝 (0:ℝ), P x) :
      ∃ x > 0, P x ∧ P (-x) := by
    have T : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
    exact (eventually_mem_nhdsWithin.and ((q.and (T.eventually q)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  rintro (u|u) <;> obtain ⟨x,p,l,r⟩ := bad u <;> exact h x p (by linarith [o x])

theorem exercise_6_4_14_a : ¬ IsLocalExtr (fun t : ℝ => t^3+2) 0 := by
  have h := crossingZero (f := fun t => t^3) (by simp) (by intro; ring) (fun _ p => by positivity)
  rintro (u|u)
  · exact h (.inl (u.mono fun x hx => le_of_add_le_add_right hx))
  exact h (.inr (u.mono fun x hx => le_of_add_le_add_right hx))

theorem exercise_6_4_14_b : ¬ IsLocalExtr (fun t => sin t-t) 0 :=
  crossingZero (by simp) (by intro; rw [sin_neg]; ring) (fun _ p => sub_ne_zero.mpr (sin_lt p).ne)

theorem exercise_6_4_14_c : ¬ IsLocalExtr (fun t => sin t+t^3/6) 0 := by
  apply crossingZero (by simp) (by intro; rw [sin_neg]; ring)
  intro t p
  rcases lt_or_ge t π with q|q
  · have := sin_pos_of_pos_of_lt_pi p q; positivity
  have r := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (pi_gt_three.le.trans q) 3
  linarith [(abs_le.mp (abs_sin_le_one t)).1]

theorem exercise_6_4_14_d : IsLocalMin (fun t => cos t-1+t^2/2) 0 :=
  Eventually.of_forall fun t => by simp; linarith [example_6_4_3_a t]

abbrev HigherOrderQuotient := @exercise_6_4_18
abbrev PositiveEvenTest := @theorem_6_4_4_i
abbrev NegativeEvenTest := @theorem_6_4_4_ii
abbrev OddLeadingTest := @theorem_6_4_4_iii
abbrev TranslatedCubic := @exercise_6_4_14_a
abbrev SineLinearCrossing := @exercise_6_4_14_b
abbrev SineCubicCrossing := @exercise_6_4_14_c
abbrev CosineQuarticMinimum := @exercise_6_4_14_d

end
end Bartle.RealAnalysis.Chapter06
