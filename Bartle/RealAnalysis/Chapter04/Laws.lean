import Bartle.RealAnalysis.Chapter04.Squeeze

/-! §4.2 exercises 5–14. -/
namespace Bartle.RealAnalysis.Chapter04
noncomputable section
open Set Filter Topology Real
variable {A : Set ℝ} {c x L M : ℝ} {f g : ℝ → ℝ}

theorem exercise_4_2_5 (_hc : Accum A c) (h : definition_4_2_1 A c f)
    (t : Has A c g 0) : Has A c (f*g) 0 := by
  obtain ⟨r,hr,K,hK,B⟩ := h
  apply radius.mpr
  intro ε he
  obtain ⟨δ,hd,H⟩ := radius.mp t _ (div_pos he hK)
  refine ⟨min r δ,lt_min hr hd,fun x hx hn e => ?_⟩
  obtain ⟨l,u⟩ := lt_min_iff.mp e
  have q := H x hx hn u
  rw [sub_zero] at q
  rw [Pi.mul_apply,sub_zero,abs_mul]
  exact (mul_le_mul_of_nonneg_right (B x hx l) (abs_nonneg _)).trans_lt
    (by rw [mul_comm]; exact (lt_div_iff₀ hK).mp q)

theorem exercise_4_2_6 (hc : Accum A c) (p : Has A c f L) (q : Has A c g M) :
    Has A c (f+g) (L+M) := by
  apply (definition_4_1_4 hc).mpr
  intro ε he
  obtain ⟨r,hr,F⟩ := (definition_4_1_4 hc).mp p _ (half_pos he)
  obtain ⟨s,hs,G⟩ := (definition_4_1_4 hc).mp q _ (half_pos he)
  refine ⟨min r s,lt_min hr hs,fun x hx hn e => ?_⟩
  obtain ⟨l,u⟩ := lt_min_iff.mp e
  rw [Pi.add_apply,show f x+g x-(L+M) = (f x-L)+(g x-M) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith [F x hx hn l,G x hx hn u])

theorem exercise_4_2_7 (hc : Accum A c) (p : Has A c f L) (_e : ∀ x ∈ A, g x ≠ 0)
    (q : Has A c g M) (hm : M ≠ 0) : Has A c (f/g) (L/M) := by
  apply (theorem_4_1_8 hc).mpr
  intro u hu
  exact ((theorem_4_1_8 hc).mp p u hu).div ((theorem_4_1_8 hc).mp q u hu) hm

theorem hint_4_2_8 (k : ℕ) (hx : |x| ≤ 1) :
    |x^k| = |x|^k ∧ |x|^k ≤ 1 ∧ -x^2 ≤ x^(k+2) ∧ x^(k+2) ≤ x^2 := by
  have e := pow_le_one₀ (abs_nonneg x) hx (n := k)
  refine ⟨abs_pow _ _,e,abs_le.mp ?_⟩
  rw [pow_add,abs_mul,abs_pow,abs_of_nonneg (sq_nonneg x)]
  exact mul_le_of_le_one_left (sq_nonneg _) e

theorem exercise_4_2_8 (n : ℕ) (hn : 3 ≤ n) :
    (∀ x ∈ Ioo (-1:ℝ) 1, -x^2 ≤ x^n ∧ x^n ≤ x^2) ∧ Has univ 0 (fun x => x^n) 0 := by
  have e (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) : -x^2 ≤ x^n ∧ x^n ≤ x^2 := by
    simpa only [show n-2+2 = n by omega] using (hint_4_2_8 (n-2) (abs_lt.mpr hx).le).2.2
  have t : Has univ 0 (fun x => x^2) 0 := by simpa using example_4_1_7_c 0
  refine ⟨e,absSqueeze t ?_⟩
  filter_upwards [(inputLim univ 0).eventually (Ioo_mem_nhds
    (by norm_num : (-1:ℝ) < 0) zero_lt_one)] with x hx
  exact abs_le.mpr (e x hx)

theorem exercise_4_2_9_a (_hc : Accum A c) (p : Has A c f L) (q : Has A c (f+g) M) :
    Has A c g (M-L) := by
  apply (q.sub p).congr'
  exact Eventually.of_forall fun x => by simp

theorem exercise_4_2_9_b : ∃ f g : ℝ → ℝ,
    Has univ 0 f 0 ∧ Has univ 0 (f*g) 0 ∧ NoLimit univ 0 g :=
  ⟨0,Real.sign,tendsto_const_nhds,by rw [zero_mul]; exact tendsto_const_nhds,example_4_1_10_b⟩

theorem exercise_4_2_10 : ∃ f g : ℝ → ℝ,
    NoLimit univ 0 f ∧ NoLimit univ 0 g ∧ Has univ 0 (f+g) 0 ∧ Has univ 0 (f*g) (-1) := by
  refine ⟨Real.sign,-Real.sign,example_4_1_10_b,?_,?_,?_⟩
  · rintro ⟨b,t⟩
    exact example_4_1_10_b ⟨-b,by simpa using t.neg⟩
  · rw [add_neg_cancel]
    exact tendsto_const_nhds
  · apply hint_4_1_13_b.neg.congr'
    exact Eventually.of_forall fun x => by simp [sq]

theorem exercise_4_2_11_a : NoLimit {0}ᶜ 0 (fun x => sin (1/x^2)) :=
  exercise_4_1_11_d

theorem exercise_4_2_11_b : Has {0}ᶜ 0 (fun x => x*sin (1/x^2)) 0 := by
  apply absSqueeze (g := fun x => |x|) (by simpa using (inputLim {0}ᶜ 0).abs)
  exact Eventually.of_forall fun x => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

theorem exercise_4_2_11_c : NoLimit {0}ᶜ 0 (fun x => Real.sign (sin (1/x))) := by
  refine p115_l24 (L := 0) (M := 1) (pathMono p115_l40.1 fun _ h => ne_of_gt h)
    (pathMono p115_l42.1 fun _ h => ne_of_gt h) (constImage ?_) (constImage ?_) zero_ne_one
  · intro n _
    change Real.sign (waves (zeroPhase n)) = 0
    rw [p115_l40.2,Real.sign_zero]
  · intro n _
    change Real.sign (waves (peakPhase n)) = 1
    rw [p115_l42.2,Real.sign_of_pos zero_lt_one]

theorem exercise_4_2_11_d : Has (Ioi 0) 0 (fun x => √x*sin (1/x^2)) 0 := by
  apply absSqueeze (g := Real.sqrt) (by simpa using (inputLim (Ioi 0) 0).sqrt)
  exact Eventually.of_forall fun x => by
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)

theorem hint_4_2_12 (e : ∀ x y, f (x+y) = f x+f y) (x c : ℝ) :
    f (2*x) = 2*f x ∧ f x = f (x-c)+f c := by
  constructor
  · rw [two_mul,e,two_mul]
  · rw [← e,sub_add_cancel]

theorem exercise_4_2_12 (e : ∀ x y, f (x+y) = f x+f y) (t : Has univ 0 f L) :
    L = 0 ∧ ∀ c, Has univ c f (f c) := by
  have s : Has univ 0 (fun x => f (2*x)) (2*L) :=
    (t.const_mul 2).congr' (Eventually.of_forall fun x => (hint_4_2_12 e x 0).1.symm)
  have d := theorem_4_1_5 (fullAccum 0) (exercise_4_1_12 t (by norm_num : (0:ℝ) < 2)) s
  have z : L = 0 := by linarith
  refine ⟨z,fun c => exercise_4_1_4.mpr ?_⟩
  simpa only [e,z,zero_add] using t.add_const (f c)

theorem exercise_4_2_13 (_hc : Accum A c) (p : Has A c f L) :
    Has A c (fun x => |f x|) |L| := p.abs

theorem exercise_4_2_14 (hc : Accum A c) (e : ∀ x ∈ A, 0 ≤ f x) (p : Has A c f L) :
    0 ≤ L ∧ Has A c (fun x => √(f x)) (√L) := by
  haveI : (approach A c).NeBot := accPt_principal_iff_nhdsWithin.mp hc
  exact ⟨ge_of_tendsto p ((inputs A c).mono fun x hx => e x hx.1),p.sqrt⟩

abbrev BoundedTimesVanishing := @exercise_4_2_5
abbrev AdditionByRadii := @exercise_4_2_6
abbrev QuotientByPaths := @exercise_4_2_7
abbrev UnitPowerEstimate := @hint_4_2_8
abbrev HigherPowersBySqueeze := @exercise_4_2_8
abbrev RecoverAddend := @exercise_4_2_9_a
abbrev CannotRecoverFactor := @exercise_4_2_9_b
abbrev OppositeSignFunctions := @exercise_4_2_10
abbrev UndampedSquarePhase := @exercise_4_2_11_a
abbrev LinearDamping := @exercise_4_2_11_b
abbrev SignOfReciprocalSine := @exercise_4_2_11_c
abbrev RootDamping := @exercise_4_2_11_d
abbrev AdditiveDoublingAndShift := @hint_4_2_12
abbrev AdditiveLimitPropagation := @exercise_4_2_12
abbrev AbsoluteValueLaw := @exercise_4_2_13
abbrev SquareRootLaw := @exercise_4_2_14

end
end Bartle.RealAnalysis.Chapter04
