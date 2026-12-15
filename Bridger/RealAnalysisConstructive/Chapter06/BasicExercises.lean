import Bridger.RealAnalysisConstructive.Chapter06.Examples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Filter Topology Chapter04 Chapter05 Real
variable {S T : Set ℝ} {f g s c : ℝ → ℝ} {a b x y d e : ℝ}

theorem exercise_6_1_2_hint_counterexample :
    ¬ ∃ x ∈ Ioc (0:ℝ) 1, x-2/2 ∈ Ioc (0:ℝ) 1 := by
  rintro ⟨x,i,j⟩; linarith [i.2,j.1]

theorem exercise_6_1_2_hint_corrected (p : 0 < a) (q : 0 < d) (r : 0 < e) :
    ∃ x ∈ Ioc 0 a, ∃ y ∈ Ioc 0 a, y < x ∧ |y-x| < d ∧
      e < |dq sqrt x y-1/(2*√x)| := by
  obtain ⟨t,h,u⟩ := exists_between (lt_min (sqrt_pos.mpr p)
    (lt_min (sqrt_pos.mpr q) (show 0 < 1/(12*e) by positivity)))
  obtain ⟨A,D,E⟩ := (show t < √a ∧ t < √d ∧ t < 1/(12*e) by simpa using u)
  rw [lt_div_iff₀ (by positivity)] at E
  have H := (lt_sqrt h.le).mp A
  have K := (lt_sqrt h.le).mp D
  refine ⟨t^2,⟨by positivity,H.le⟩,(t/2)^2,⟨by positivity,by nlinarith⟩,
    by nlinarith,abs_lt.mpr ⟨by nlinarith,by nlinarith⟩,?_⟩
  rw [p204_l45 (by positivity) (by positivity) (by nlinarith),sqrt_sq h.le,
    sqrt_sq (by positivity),abs_of_pos (div_pos (by nlinarith) (by positivity)),
    show (t^2-(t/2)^2)/((t/2+t)^2*(2*t)) = 1/(6*t) by field_simp; ring]
  rw [lt_div_iff₀ (by positivity)]; nlinarith

theorem exercise_6_1_2 (p : 0 < a) : ¬ ∃ g, UD sqrt g (Ioc 0 a) := by
  rintro ⟨g,u⟩
  obtain ⟨B,b,h⟩ := p193_l33 (proposition_6_1_11 u) Ioc_subset_Icc_self
  apply p158_l19 p b
  intro x i y j
  by_cases n : y = x
  · simp [n]
  have w := meshSlope (a := -B) (b := B) ordConnected_Ioc u i j n
    (fun t l => abs_le.mp (h t (ordConnected_Ioc.uIcc_subset i j l)))
  have k := abs_le.mpr w
  unfold dq definition_6_1_1 at k
  rw [abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr n))] at k
  rwa [abs_sub_comm,abs_sub_comm x]

theorem exercise_6_1_5 (u : UD f g (Ioo a b)) (i : x ∈ Ioo a b) (z : g x = 0)
    (p : 0 < e) : ¬ ∀ y ∈ Ioo a b, ∀ t ∈ Ioo a b, y < t → e*(t-y) ≤ f t-f y := by
  intro h
  obtain ⟨d,q,r⟩ := u _ (half_pos p)
  obtain ⟨t,l,w⟩ := exists_between (lt_min q (sub_pos.mpr i.2))
  have j : x+t ∈ Ioo a b := ⟨by linarith [i.1],by linarith [(lt_min_iff.mp w).2]⟩
  have k := r x i _ j (by linarith) (by simpa [abs_of_pos l] using (lt_min_iff.mp w).1)
  rw [p202_l25,z,sub_zero] at k
  linarith [(abs_le.mp k).2,(le_div_iff₀ l).mpr
    (show e*t ≤ f (x+t)-f x by simpa using h x i _ j (by linarith))]

theorem exercise_6_1_6_ac (h : ∀ x, s x^2+c x^2 = 1) (z : c 0 = 1) :
    s 0 = 0 ∧ ∀ x, |s x| ≤ 1 ∧ |c x| ≤ 1 := by
  have k := h 0
  rw [z] at k
  exact ⟨by nlinarith,fun x => ⟨abs_le.mpr ⟨by nlinarith [h x,sq_nonneg (c x)],
    by nlinarith [h x,sq_nonneg (c x)]⟩,abs_le.mpr ⟨by nlinarith [h x,sq_nonneg (s x)],
    by nlinarith [h x,sq_nonneg (s x)]⟩⟩⟩

theorem exercise_6_1_6_hint_corrected (v : UC c univ) (w : UC s univ)
    (h : ∀ x, s x^2+c x^2 = 1) (z : c 0 = 1)
    (l : Tendsto (fun t => s t/t) (𝓝[≠] 0) (𝓝 1)) :
    Tendsto (fun t => (c t-1)/t) (𝓝[≠] 0) (𝓝 0) := by
  have C : Tendsto c (𝓝[≠] 0) (𝓝 1) := by
    simpa [z] using (((uniformContinuousOn_univ.mp (p156_l04.mp v)).continuous.continuousAt
      (x := 0)).continuousWithinAt (s := {0}ᶜ)).tendsto
  have A : Tendsto s (𝓝[≠] 0) (𝓝 0) := by
    simpa [(exercise_6_1_6_ac h z).1] using
      (((uniformContinuousOn_univ.mp (p156_l04.mp w)).continuous.continuousAt
        (x := 0)).continuousWithinAt (s := {0}ᶜ)).tendsto
  have B := C.add_const 1
  have m := ((l.mul A).neg.div B (by norm_num))
  norm_num at m
  apply m.congr'
  filter_upwards [B.eventually_ne (by norm_num : (1:ℝ)+1 ≠ 0),self_mem_nhdsWithin] with t r n
  change t ≠ 0 at n
  change c t+1 ≠ 0 at r
  dsimp; field_simp; nlinarith [h t]

theorem exercise_6_1_6 (v : UC c univ) (w : UC s univ) (h : ∀ x, s x^2+c x^2 = 1)
    (add : ∀ x y, s (x+y) = s x*c y+c x*s y) (z : c 0 = 1)
    (l : Tendsto (fun t => s t/t) (𝓝[≠] 0) (𝓝 1)) : UD s c univ := by
  apply proposition_6_1_3.1.mp
  intro e p
  obtain ⟨d,q,D⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (exercise_6_1_6_hint_corrected v w h z l) _ (half_pos p)
  obtain ⟨b,r,B⟩ := Metric.tendsto_nhdsWithin_nhds.mp l _ (half_pos p)
  refine ⟨min d b,lt_min q r,fun x _ t _ n k => ?_⟩
  have A := D (x := t) n (by simpa [Real.dist_eq] using (lt_min_iff.mp k).1)
  have L := B (x := t) n (by simpa [Real.dist_eq] using (lt_min_iff.mp k).2)
  simp only [Real.dist_eq,sub_zero] at A L
  rw [add,show (s x*c t+c x*s t-s x)/t-c x = s x*((c t-1)/t)+c x*(s t/t-1) by ring]
  obtain ⟨X,Y⟩ := (exercise_6_1_6_ac h z).2 x
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul X A.le (abs_nonneg _) one_pos.le,mul_le_mul Y L.le (abs_nonneg _) one_pos.le]

theorem exercise_6_1_6_hint_counterexample :
    UC cos univ ∧ UC sin univ ∧ (∀ x, sin x^2+cos x^2 = 1) ∧
    (∀ x y, sin (x+y) = sin x*cos y+cos x*sin y) ∧ cos 0 = 1 ∧
    Tendsto (fun t => sin t/t) (𝓝[≠] 0) (𝓝 1) ∧
    ¬ Tendsto (fun t => (cos t-1)/t) (𝓝[≠] 0) (𝓝 1) := by
  have U : UC cos univ := p156_l04.mpr lipschitzWith_cos.uniformContinuous.uniformContinuousOn
  have V : UC sin univ := p156_l04.mpr lipschitzWith_sin.uniformContinuous.uniformContinuousOn
  have L : Tendsto (fun t => sin t/t) (𝓝[≠] 0) (𝓝 1) := by
    simpa using p202_l04.mp (hasDerivAt_sin 0)
  exact ⟨U,V,sin_sq_add_cos_sq,sin_add,cos_zero,L,fun l => zero_ne_one
    (tendsto_nhds_unique (exercise_6_1_6_hint_corrected U V sin_sq_add_cos_sq cos_zero L) l)⟩

theorem exercise_6_1_7 (p : a < 0) (q : 0 < b) : ¬ ∃ g, UD abs g (Icc a b) := by
  rintro ⟨g,u⟩
  obtain ⟨d,h,r⟩ := u (1/2) (by norm_num)
  obtain ⟨t,l,k⟩ := exists_between (lt_min h (lt_min (neg_pos.mpr p) q))
  simp only [lt_min_iff] at k
  have X := r 0 ⟨p.le,q.le⟩ t ⟨by linarith,k.2.2.le⟩ l.ne' (by simpa [abs_of_pos l] using k.1)
  have Y := r 0 ⟨p.le,q.le⟩ (-t) ⟨by linarith [k.2.1],by linarith⟩ (by linarith)
    (by simpa [abs_of_pos l] using k.1)
  simp [dq,definition_6_1_1,abs_of_pos l,div_self l.ne',div_neg_eq_neg_div] at X Y
  linarith [(abs_le.mp X).2,(abs_le.mp Y).1]

theorem exercise_6_1_8 (u : UD f g (Icc a b)) (h : (∀ x ∈ Icc a b, 0 ≤ f x) ∨
    (∀ x ∈ Icc a b, f x ≤ 0)) : ∃ G, UD (fun x => |f x|) G (Icc a b) := by
  rcases h with h|h
  · exact ⟨g,replaceD u (fun x i => (abs_of_nonneg (h x i)).symm) (fun _ _ => rfl)⟩
  refine ⟨fun x => -g x,fun e p => ?_⟩
  obtain ⟨d,q,r⟩ := u e p
  refine ⟨d,q,fun x i y j n t => ?_⟩
  rw [show dq (fun x => |f x|) x y- -g x = -(dq f x y-g x) by
    unfold dq definition_6_1_1; dsimp only; rw [abs_of_nonpos (h y j),abs_of_nonpos (h x i)]; ring,abs_neg]
  exact r x i y j n t

theorem exercise_6_1_9_hint (h : DenseIn S T) (u : UC f T) (v : UC g T)
    (r : DR f g S e d) : DR f g T e d ∧ ∀ x ∈ T, ∀ y ∈ T, y ≠ x → |y-x| < d →
      ∀ z > 0, |dq f x y-g x| < e+z := by
  have R : DR f g T e d := by
    apply ofRem r.1
    intro x i y j t
    obtain ⟨X,A,l⟩ := proposition_4_2_8_12 h x i
    obtain ⟨Y,B,k⟩ := proposition_4_2_8_12 h y j
    change Tendsto X atTop (𝓝 x) at l
    change Tendsto Y atTop (𝓝 y) at k
    have L : Tendsto X atTop (𝓝[T] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨l,Eventually.of_forall fun n => h.1 (A n)⟩
    have K : Tendsto Y atTop (𝓝[T] y) :=
      tendsto_nhdsWithin_iff.mpr ⟨k,Eventually.of_forall fun n => h.1 (B n)⟩
    have F := (p156_l04.mp u).continuousOn
    have G := (p156_l04.mp v).continuousOn
    apply le_of_tendsto_of_tendsto
      ((((F y j).tendsto.comp K).sub ((F x i).tendsto.comp L)).sub
        (((G x i).tendsto.comp L).mul (k.sub l))).abs
      ((k.sub l).abs.const_mul e)
    filter_upwards [(k.sub l).abs.eventually (gt_mem_nhds t)] with n w
    exact remBound r (A n) (B n) w
  exact ⟨R,fun _ i _ j n t _ p => (R.2 _ i _ j n t).trans_lt (by linarith)⟩

theorem exercise_6_1_9 (h : DenseIn S T) (u : UC f S) (v : UD f g S) :
    ∃ F G, UC F T ∧ EqOn F f S ∧ EqOn G g S ∧ UD F G T ∧
      ∀ e d, DR f g S e d → DR F G T e d := by
  obtain ⟨F,U,A,_⟩ := theorem_4_2_11 u h
  obtain ⟨G,V,B,_⟩ := theorem_4_2_11 (proposition_6_1_11 v) h
  have r (e d) (k : DR f g S e d) : DR F G T e d := by
    refine (exercise_6_1_9_hint h U V ?_).1
    exact ⟨k.1,fun x i y j n t => by
      simpa only [dq,definition_6_1_1,A i,A j,B i] using k.2 x i y j n t⟩
  exact ⟨F,G,U,A,B,fun e p => (v e p).imp (fun d => r e d),r⟩

abbrev ImpossibleRootStep := @exercise_6_1_2_hint_counterexample
abbrev ShrinkingRootStep := @exercise_6_1_2_hint_corrected
abbrev NoRootDerivative := @exercise_6_1_2
abbrev StationarySlopeObstruction := @exercise_6_1_5
abbrev CircleDataBounds := @exercise_6_1_6_ac
abbrev CosineZeroLimit := @exercise_6_1_6_hint_corrected
abbrev SineFromData := @exercise_6_1_6
abbrev CosineUnitLimitFailure := @exercise_6_1_6_hint_counterexample
abbrev AbsoluteCorner := @exercise_6_1_7
abbrev AbsoluteSignCriterion := @exercise_6_1_8
abbrev DenseSlopeLimit := @exercise_6_1_9_hint
abbrev ExtendDerivative := @exercise_6_1_9

end
end Bridger.RealAnalysisConstructive.Chapter06
