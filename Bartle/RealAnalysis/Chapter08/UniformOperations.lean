import Bartle.RealAnalysis.Chapter08.Profiles

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Filter Set Topology Real Chapter03
variable {F G : Family} {f g : ℝ → ℝ} {A : Set ℝ} {n : ℕ} {a x y : ℝ}

lemma envelope (x : ℝ) : x * exp (-x) ≤ 1/exp 1 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (exp_pos _),one_mul,
    ← le_div_iff₀ (exp_pos _),← exp_sub]
  linarith [add_one_le_exp (x-1)]

theorem hint_8_1_18 (hn : 1 ≤ n) :
    IsMaxOn (fun x => x*zoom damping n x) (Ici 0) (1/n) ∧
    SupNorm (Ici 0) (fun x => x*zoom damping n x) = 1/(n*exp 1) := by
  have v : (1/(n:ℝ))*zoom damping n (1/n) = 1/(n*exp 1) := by
    rw [zoom,damping,mul_one_div,div_self (by positivity),exp_neg]; ring
  have t (x : ℝ) : x*zoom damping n x ≤ (1/(n:ℝ))*zoom damping n (1/n) := by
    rw [v,mul_comm (n:ℝ) (exp 1),← div_div,le_div_iff₀ (by positivity)]
    unfold zoom damping
    convert envelope (n*x) using 1 <;> first | rfl | ring
  exact ⟨fun _ _ => t _,(peak (show 1/(n:ℝ) ∈ Ici (0:ℝ) from
    show 0 ≤ 1/(n:ℝ) by positivity) fun x hx => by
      rw [abs_of_nonneg (mul_nonneg hx (exp_pos _).le)]; exact t x).trans v⟩
abbrev DampedIdentityMaximum := @hint_8_1_18

theorem exercise_8_1_18 : UniformLimit (fun n x => x*zoom damping n x) (fun _ => 0) (Ici 0) := by
  apply majorize (exercise_3_1_4 (1/exp 1))
  filter_upwards [eventually_ge_atTop 1] with n p x hx
  rw [sub_zero,abs_of_nonneg (mul_nonneg hx (exp_pos _).le)]
  have t := isMaxOn_iff.mp (hint_8_1_18 p).1 x hx
  simp only [zoom,damping,mul_one_div,div_self (show (n:ℝ) ≠ 0 by positivity),exp_neg] at t ⊢
  convert t using 1 <;> first | rfl | ring
abbrev UniformDampedIdentity := @exercise_8_1_18

lemma pulseBound (x : ℝ) (hx : 0 ≤ x) : pulse x ≤ 4/exp 2 := by
  have t := envelope (x/2)
  have h := pow_le_pow_left₀ (mul_nonneg (div_nonneg hx (by norm_num)) (exp_pos _).le) t 2
  rw [mul_pow,div_pow 1 (exp 1),← exp_nat_mul,← exp_nat_mul,
    show ((2:ℕ):ℝ)*(-(x/2)) = -x by push_cast; ring,
    show ((2:ℕ):ℝ)*1 = 2 by norm_num] at h
  unfold pulse
  convert mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4) using 1 <;> first | rfl | ring

theorem exercise_8_1_19 : UniformLimit (fun n x => x^2*zoom damping n x) (fun _ => 0) (Ici 0) := by
  apply majorize (exercise_3_1_4 (4/exp 2))
  filter_upwards [eventually_ge_atTop 1] with n p x hx
  have h : (1:ℝ) ≤ n := by exact_mod_cast p
  rw [sub_zero,abs_of_nonneg (hint_8_1_9 n x).1,le_div_iff₀ (by positivity)]
  have q := pulseBound (n*x) (mul_nonneg (by positivity) hx)
  rw [pulse,mul_pow] at q
  unfold zoom damping
  apply le_trans _ q
  nlinarith [mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith)
    (show 0 ≤ x^2*exp (-(n*x)) by positivity)]
abbrev UniformDampedSquare := @exercise_8_1_19

lemma pulseFalls : AntitoneOn pulse (Ici 2) := by
  have d (x : ℝ) : HasDerivAt pulse (x*(2-x)*exp (-x)) x := by
    convert (hasDerivAt_pow 2 x).mul (hasDerivAt_id' x).neg.exp using 1
    all_goals first | rfl | (norm_num; ring)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (by unfold pulse; fun_prop)
    (fun x _ => (d x).hasDerivWithinAt)
  rw [interior_Ici]
  intro x hx
  have h : 2 < x := hx
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (exp_pos _).le

theorem hint_8_1_20 (p : 0 < a) :
    (∀ᶠ n : ℕ in atTop, SupNorm (Ici a) (zoom pulse n) = (n:ℝ)^2*a^2/exp (n*a)) ∧
    ∀ n ≥ 1, SupNorm (Ici 0) (zoom pulse n) = 4/exp 2 := by
  constructor
  · filter_upwards [(dilate p).eventually (eventually_ge_atTop 2)] with n hn
    have z : zoom pulse n a = (n:ℝ)^2*a^2/exp (n*a) := by
      rw [zoom,pulse,mul_pow,exp_neg,div_eq_mul_inv]
    rw [← z]
    apply peak (mem_Ici.mpr le_rfl)
    intro x hx
    have t := mul_le_mul_of_nonneg_left (show a ≤ x from hx) (Nat.cast_nonneg n)
    rw [abs_of_nonneg (show 0 ≤ zoom pulse n x by unfold zoom pulse; positivity)]
    exact pulseFalls hn (hn.trans t) t
  intro n hn
  have z : zoom pulse n (2/n) = 4/exp 2 := by
    rw [zoom,pulse,mul_div_cancel₀ _ (by positivity),exp_neg]; ring
  rw [← z]
  apply peak (mem_Ici.mpr (by positivity))
  intro x hx
  rw [z,abs_of_nonneg (show 0 ≤ zoom pulse n x by unfold zoom pulse; positivity)]
  exact pulseBound _ (mul_nonneg (by positivity) hx)
abbrev ExactPulseNorms := @hint_8_1_20

theorem exercise_8_1_20 (p : 0 < a) :
    UniformLimit (zoom pulse) (fun _ => 0) (Ici a) ∧ ¬ UniformLimit (zoom pulse) (fun _ => 0) (Ici 0) :=
  ⟨zoomAway (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2) p (fun _ _ => rfl),
    zoomFails one_pos Ioi_subset_Ici_self (L := 0) (fun _ _ => rfl)
      (by unfold pulse; positivity)⟩
abbrev PulseUniformAway := @exercise_8_1_20

theorem exercise_8_1_21 (h : UniformLimit F f A) (k : UniformLimit G g A) :
    UniformLimit (fun n => F n + G n) (f+g) A := h.add k
abbrev UniformAdditionOfLimits := @exercise_8_1_21

theorem exercise_8_1_22 : UniformLimit (fun n x => x+1/(n:ℝ)) id univ ∧
    ¬ UniformLimit (fun n x => (x+1/(n:ℝ))^2) (fun x => x^2) univ := by
  refine ⟨majorize example_3_1_6_a (Eventually.of_forall fun n x _ => by
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]),moving one_pos (fun n => n) fun n p => ⟨mem_univ _,?_⟩⟩
  apply le_trans _ (le_abs_self _)
  have h : (n:ℝ)*(1/n) = 1 := by field_simp
  nlinarith [sq_nonneg (1/(n:ℝ))]
abbrev ShiftSquareCounterexample := @exercise_8_1_22

theorem hint_8_2_7 (h : UniformLimit F f A) (b : ∀ n ≥ 1, B (F n) A) :
    ∃ M > 0, (∀ x ∈ A, |f x| ≤ M) ∧ ∀ n ≥ 1, ∀ x ∈ A, |F n x| ≤ M := by
  obtain ⟨k,p,r⟩ := p241_l60.mp h (1/2) (by norm_num)
  obtain ⟨L,l,w⟩ := b k p
  have t : ∀ j : ℕ, ∃ M ≥ L+1, ∀ n ≥ 1, n ≤ j → ∀ x ∈ A, |F n x| ≤ M := by
    intro j
    induction j with
    | zero => exact ⟨_,le_rfl,fun n p q => by omega⟩
    | succ j ih =>
      obtain ⟨M,m,g⟩ := ih
      obtain ⟨N,_,s⟩ := b (j+1) (by omega)
      refine ⟨max M N,m.trans (le_max_left _ _),fun n hn hn' x hx => ?_⟩
      rcases hn'.eq_or_lt with e|e
      · subst n; exact (s x hx).trans (le_max_right _ _)
      exact (g n hn (by omega) x hx).trans (le_max_left _ _)
  obtain ⟨M,m,g⟩ := t (k-1)
  have v (x) (hx : x ∈ A) : |f x| ≤ L+1/2 := by
    have u := abs_le.mp (w x hx)
    have d := abs_lt.mp (r k le_rfl x hx)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨M,by linarith,fun x hx => (v x hx).trans (by linarith),fun n hn x hx => ?_⟩
  rcases lt_or_ge n k with a|a
  · exact g n hn (by omega) x hx
  have u := abs_le.mp (v x hx)
  have d := abs_lt.mp (r n a x hx)
  exact abs_le.mpr ⟨by linarith,by linarith⟩
abbrev CommonBoundByFinitePrefix := @hint_8_2_7

theorem hint_8_1_23 {M a b x y : ℝ} (p : |x| ≤ M) (q : |b| ≤ M) :
    |a*b-x*y| ≤ M*(|a-x|+|b-y|) := by
  rw [show a*b-x*y = b*(a-x)+x*(b-y) by ring,mul_add M]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  gcongr
abbrev ProductErrorSplit := @hint_8_1_23

theorem exercise_8_1_23 (h : UniformLimit F f A) (k : UniformLimit G g A)
    (b : ∀ n ≥ 1, B (F n) A) (c : ∀ n ≥ 1, B (G n) A) :
    UniformLimit (fun n => F n * G n) (f*g) A := by
  obtain ⟨M,p,l,_⟩ := hint_8_2_7 h b
  obtain ⟨N,q,_,r⟩ := hint_8_2_7 k c
  apply p241_l60.mpr
  intro ε e
  let δ := ε/(2*max M N)
  have d : 0 < δ := by unfold δ; positivity
  obtain ⟨i,t,u⟩ := p241_l60.mp h δ d
  obtain ⟨j,_,v⟩ := p241_l60.mp k δ d
  refine ⟨max i j,t.trans (le_max_left _ _),fun n hn x hx => ?_⟩
  obtain ⟨a,z⟩ := max_le_iff.mp hn
  apply (hint_8_1_23 ((l x hx).trans (le_max_left M N))
    ((r n (t.trans a) x hx).trans (le_max_right M N))).trans_lt
  have s := add_lt_add (u n a x hx) (v n z x hx)
  have y : 0 < max M N := by positivity
  convert mul_lt_mul_of_pos_left s y using 1
  unfold δ; field_simp; ring
abbrev BoundedUniformProduct := @exercise_8_1_23

theorem exercise_8_1_24 (h : UniformLimit F f A) (b : ∀ n ≥ 1, ∀ x ∈ A, |F n x| ≤ a)
    (c : ContinuousOn g (Icc (-a) a)) :
    UniformLimit (fun n => g ∘ F n) (g ∘ f) A := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε p
  obtain ⟨δ,q,r⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous c) ε p
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ q,eventually_ge_atTop 1] with n l hn x hx
  exact r _ (abs_le.mp (le_of_tendsto (h.tendsto_at hx).abs
    ((eventually_ge_atTop 1).mono fun i hi => b i hi x hx))) _ (abs_le.mp (b n hn x hx)) (l x hx)
abbrev UniformCompositionOnRange := @exercise_8_1_24

end
end Bartle.RealAnalysis.Chapter08
