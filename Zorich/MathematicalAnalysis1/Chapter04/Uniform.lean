import Zorich.MathematicalAnalysis1.Chapter04.Global
import Mathlib.Topology.UniformSpace.HeineCantor

namespace Zorich.MathematicalAnalysis1.Chapter04
noncomputable section
open Filter Topology Set Real Chapter03
variable {a b : ℝ} {E : Set ℝ} {f : ℝ → ℝ}

-- 181:38-51 definition UniformTest | Choose the radius before either point.
theorem definition_4_2_1 : UniformContinuousOn f E ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ E, ∀ y ∈ E, |x-y| < δ → |f x-f y| < ε := by
  simp only [Metric.uniformContinuousOn_iff,Real.dist_eq]

-- 181:53-182:5 claim UniformImpliesContinuous | Fixing the second argument yields relative continuity everywhere.
theorem p181_l53 (h : UniformContinuousOn f E) : ContinuousOn f E := h.continuousOn

-- 182:13-24 claim FailedUniformTest | A fixed positive tolerance fails at arbitrarily close pairs.
theorem p182_l13 : ¬ UniformContinuousOn f E ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ x ∈ E, ∃ y ∈ E, |x-y| < δ ∧ ε ≤ |f x-f y| := by
  rw [definition_4_2_1]; push Not; rfl

-- 182:25-46 claim PointDependentRadius | In ordinary continuity the center precedes the radius.
theorem p182_l25 : ContinuousOn f E ↔ ∀ a ∈ E, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E, |x-a| < δ → |f x-f a| < ε := by
  simp only [Metric.continuousOn_iff,Real.dist_eq]

-- 182:8-12 claim WaveAtBoundary | Both extremal values occur in every right neighborhood within the unit interval.
theorem p182_l08 (δ : ℝ) (p : 0 < δ) :
    ∀ c : ℝ, -π ≤ c → ∃ x ∈ Ioo (0:ℝ) 1, x < δ ∧ wave x = sin c := by
  intro c hc
  obtain ⟨n,k⟩ := ((probeLimit c).mono_right nhdsWithin_le_nhds |>.eventually
    (gt_mem_nhds (lt_min zero_lt_one p))).exists
  have r : 1 ≤ rank n := by simp [rank]
  have q : 0 < probe c n := one_div_pos.mpr (by nlinarith [pi_pos])
  exact ⟨_,⟨q,(lt_min_iff.mp k).1⟩,(lt_min_iff.mp k).2,waveValue hc n⟩

-- 182:6-12 example NonuniformWave | Reciprocal sine is continuous on the open interval but even tolerance two fails.
theorem example_4_2_4 : ContinuousOn wave (Ioo 0 1) ∧ ¬ UniformContinuousOn wave (Ioo 0 1) := by
  refine ⟨continuous_sin.comp_continuousOn
    (continuousOn_const.div continuousOn_id fun x hx => hx.1.ne'),p182_l13.mpr ⟨2,by norm_num,?_⟩⟩
  intro δ p
  obtain ⟨x,i,u,h⟩ := p182_l08 δ p (π/2) (by linarith [pi_pos])
  obtain ⟨y,j,v,k⟩ := p182_l08 δ p (-(π/2)) (by linarith [pi_pos])
  exact ⟨x,i,y,j,abs_lt.mpr ⟨by linarith [i.1],by linarith [j.1]⟩,
    by norm_num [h,k,sin_neg,sin_pi_div_two]⟩

-- 182:41-46 claim ExponentialNeedsCenter | Except at base one no common radius controls all exponential differences.
theorem p182_l41 (p : 0 < a) (k : a ≠ 1) :
    ¬ UniformContinuousOn (fun x : ℝ => a^x) univ := by
  refine p182_l13.mpr ⟨1,one_pos,fun δ h => ?_⟩
  have d : a^(δ/2) ≠ (1:ℝ) := by
    intro e
    have t := congrArg (logb a) e
    rw [logb_rpow p k,logb_one] at t
    linarith
  let y := 1/|a^(δ/2)-1|
  have q := abs_pos.mpr (sub_ne_zero.mpr d)
  have hy : 0 < y := one_div_pos.mpr q
  let x := logb a y
  refine ⟨x+δ/2,mem_univ _,x,mem_univ _,by rw [add_sub_cancel_left,abs_of_pos (half_pos h)]; linarith,?_⟩
  rw [rpow_add p,← mul_sub_one,abs_mul,show a^x = y from rpow_logb p k hy,
    abs_of_pos hy,show y * |a^(δ/2)-1| = 1 from one_div_mul_cancel q.ne']

abbrev unboundedNear (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) :=
  ∀ r : ℝ, 0 < r → ∀ M : ℝ, ∃ x ∈ E, |x-a| < r ∧ M < |f x|

-- 182:49-52 claim ExplodingPairs | The two points may be taken in the same half-radius ball, even at an omitted boundary.
theorem p182_l49 (h : unboundedNear f E a) (δ : ℝ) (p : 0 < δ) :
    ∃ x ∈ E, ∃ y ∈ E, |x-a| < δ/2 ∧ |y-a| < δ/2 ∧ |x-y| < δ ∧ 1 < |f x-f y| := by
  obtain ⟨y,j,v,_⟩ := h _ (half_pos p) 0
  obtain ⟨x,i,u,t⟩ := h _ (half_pos p) (|f y|+1)
  rw [abs_lt] at u v
  exact ⟨x,i,y,j,abs_lt.mpr u,abs_lt.mpr v,abs_lt.mpr ⟨by linarith,by linarith⟩,
    by linarith [abs_sub_abs_le_abs_sub (f x) (f y)]⟩

lemma notUniformNear (h : unboundedNear f E a) : ¬ UniformContinuousOn f E := by
  refine p182_l13.mpr ⟨1,one_pos,fun δ p => ?_⟩
  obtain ⟨x,i,y,j,_,_,k,l⟩ := p182_l49 h δ p
  exact ⟨x,i,y,j,k,l.le⟩

-- 182:47-52 example UnboundedNearMember | No uniform continuity if every relative neighborhood of a domain point is unbounded in image.
theorem example_4_2_5 (ha : a ∈ E) (h : unboundedNear f E a) : ¬ UniformContinuousOn f E :=
  notUniformNear h

lemma escapes {g : ℝ → ℝ} (h : Tendsto g (𝓝[>] 0) atTop ∨ Tendsto g (𝓝[>] 0) atBot) :
    unboundedNear g (Ioi 0) 0 := by
  intro r p M
  have e : ∀ᶠ x in 𝓝[>] (0:ℝ), M < |g x| := by
    rcases h with u|v
    · exact (u.eventually (eventually_gt_atTop M)).mono fun _ t => t.trans_le (le_abs_self _)
    exact (v.eventually (eventually_lt_atBot (-M))).mono fun x t => by
      linarith [neg_le_abs (g x)]
  obtain ⟨x,⟨u,v⟩,w⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 r from Ioo_mem_nhdsGT p).and e).exists
  exact ⟨x,u,by simpa [abs_of_pos u] using v,w⟩

-- 182:53-56 counterexample OmittedBoundary | Zero is in neither of the proposed domains for Example 5.
theorem p182_l53_obstruction : (0:ℝ) ∉ ({0}ᶜ : Set ℝ) ∧ (0:ℝ) ∉ Ioi 0 := by simp

-- 182:53-56 correction BoundaryBlowup | The argument works without membership, covering reciprocal and both logarithm regimes.
theorem p182_l53_corrected (p : 0 < a) (k : a ≠ 1) :
    (unboundedNear (fun x => 1/x) {0}ᶜ 0 ∧ ¬ UniformContinuousOn (fun x : ℝ => 1/x) {0}ᶜ) ∧
    (unboundedNear (logb a) (Ioi 0) 0 ∧ ¬ UniformContinuousOn (logb a) (Ioi 0)) := by
  have r : unboundedNear (fun x => 1/x) {0}ᶜ 0 := by
    intro δ q M
    obtain ⟨x,i,j⟩ := escapes (g := fun x => 1/x)
      (.inl (by simpa [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))) δ q M
    exact ⟨x,ne_of_gt i,j⟩
  have l : unboundedNear (logb a) (Ioi 0) 0 := escapes (k.lt_or_gt.imp
    (tendsto_logb_nhdsGT_zero_of_base_lt_one p) tendsto_logb_nhdsGT_zero)
  exact ⟨⟨r,notUniformNear r⟩,l,notUniformNear l⟩

lemma rootGap {x : ℕ → ℝ} (t : Tendsto x atTop atTop) (h : ∀ n, 0 ≤ x n)
    {d : ℝ} (p : 0 < d) :
    Tendsto (fun n => √(x n+d)-√(x n)) atTop (𝓝 0) ∧
    ∀ n, √(x n+d)-√(x n) = d/(√(x n+d)+√(x n)) := by
  have e (n) : √(x n+d)-√(x n) = d/(√(x n+d)+√(x n)) := by
    have s := h n
    apply (eq_div_iff (by positivity : √(x n+d)+√(x n) ≠ 0)).mpr
    nlinarith [sq_sqrt (add_nonneg s p.le),sq_sqrt s]
  have u : Tendsto (fun n => √(x n+d)+√(x n)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (sqrt_nonneg _)) (tendsto_sqrt_atTop.comp t)
  exact ⟨(tendsto_const_nhds.div_atTop u).congr (fun n => (e n).symm),e⟩

lemma unitSeparation {u v : ℕ → ℝ} (t : Tendsto (fun n => u n-v n) atTop (𝓝 0))
    (k : ∀ n, |f (u n)-f (v n)| = 1) : ¬ UniformContinuousOn f univ := by
  refine p182_l13.mpr ⟨1,one_pos,fun δ p => ?_⟩
  obtain ⟨n,i⟩ := (Metric.tendsto_nhds.mp t δ p).exists
  exact ⟨u n,mem_univ _,v n,mem_univ _,by simpa [Real.dist_eq] using i,(k n).ge⟩

-- 182:57-183:30 example SquareNotUniform | Consecutive positive ranks have roots closing up by rationalization but squares one apart.
theorem example_4_2_6 : Continuous (fun x : ℝ => x^2) ∧
    ¬ UniformContinuousOn (fun x : ℝ => x^2) univ ∧
    Tendsto (fun n => √(rank n+1)-√(rank n)) atTop (𝓝 0) ∧
    ∀ n, √(rank n+1)-√(rank n) = 1/(√(rank n+1)+√(rank n)) ∧
      (√(rank n+1))^2 - (√(rank n))^2 = 1 := by
  have r (n) : 0 ≤ rank n := by unfold rank; positivity
  obtain ⟨t,k⟩ := rootGap rankTop r one_pos
  have e (n) : (√(rank n+1))^2 - (√(rank n))^2 = 1 := by
    rw [sq_sqrt (add_nonneg (r n) zero_le_one),sq_sqrt (r n),add_sub_cancel_left]
  exact ⟨continuous_id.pow _,unitSeparation (u := fun n => √(rank n+1))
    (v := fun n => √(rank n)) t (fun n => by simp [e]),t,fun n => ⟨k n,e n⟩⟩

-- 183:31-44 example BoundedChirp | Consecutive half-pi phases give unit separation despite boundedness and continuity.
theorem example_4_2_7 :
    let g := fun x : ℝ => sin (x^2)
    let x := fun n => √(π/2 * (rank n+1))
    let y := fun n => √(π/2 * rank n)
    Continuous g ∧ (∀ z, |g z| ≤ 1) ∧ ¬ UniformContinuousOn g univ ∧
    (∀ n, |g (x n)-g (y n)| = 1) ∧ Tendsto (fun n => |x n-y n|) atTop (𝓝 0) := by
  intro g x y
  have r (n) : 0 < rank n := by unfold rank; positivity
  have p : 0 < π/2 := by positivity
  have t : Tendsto (fun n => x n-y n) atTop (𝓝 0) := by
    simpa [x,y,mul_add] using (rootGap (rankTop.const_mul_atTop p)
      (fun n => (mul_pos p (r n)).le) p).1
  have k (n) : |g (x n)-g (y n)| = 1 := by
    dsimp [g,x,y]
    rw [sq_sqrt (mul_pos p (add_pos (r n) one_pos)).le,sq_sqrt (mul_pos p (r n)).le]
    generalize e : rank n = m
    have z : sin (π/2*m) = 0 ∨ cos (π/2*m) = 0 := by
      have q : sin (2*(π/2*m)) = 0 := by
        have eq : 2*(π/2*rank n) = ((n+1:ℕ):ℝ)*π := by simp [rank] <;> ring
        rw [← e,eq,sin_nat_mul_pi]
      rw [sin_two_mul] at q
      rcases mul_eq_zero.mp q with u|u
      · exact .inl ((mul_eq_zero.mp u).resolve_left (by norm_num))
      exact .inr u
    rw [mul_add,mul_one,sin_add_pi_div_two]
    rcases z with u|u
    · rcases sin_eq_zero_iff_cos_eq.mp u with v|v <;> norm_num [u,v]
    rcases cos_eq_zero_iff_sin_eq.mp u with v|v <;> norm_num [u,v]
  exact ⟨continuous_sin.comp (continuous_id.pow _),fun _ => abs_sin_le_one _,
    unitSeparation (u := x) (v := y) t k,k,by simpa using t.abs⟩

-- 183:48-49 theorem CantorHeine | Continuity on a closed bounded interval implies uniform continuity.
theorem theorem_4_2_4 (t : ContinuousOn f (Icc a b)) : UniformContinuousOn f (Icc a b) :=
  isCompact_Icc.uniformContinuousOn_of_continuous t

-- 183:53-64 claim HalfRadiusCover | Choose small-oscillation balls and extract a finite cover by their halves.
theorem p183_l53 (h : IsCompact E) (t : ContinuousOn f E) {ε : ℝ} (p : 0 < ε) :
    ∃ (r : E → ℝ) (s : Finset E), (∀ x : E, 0 < r x ∧ width f E x (r x) < ENNReal.ofReal ε) ∧
      E ⊆ ⋃ x ∈ s, Metric.ball (x:ℝ) (r x/2) := by
  have k (x : E) := width_small ((t x x.2).oscillationWithin_eq_zero.trans_lt
    (ENNReal.ofReal_pos.mpr p))
  choose r q using k
  obtain ⟨s,u⟩ := h.elim_finite_subcover (fun x : E => Metric.ball (x:ℝ) (r x/2))
    (fun _ => Metric.isOpen_ball) (fun y i => mem_iUnion.mpr
      ⟨⟨y,i⟩,Metric.mem_ball_self (half_pos (q ⟨y,i⟩).1)⟩)
  exact ⟨r,s,q,u⟩

-- 183:65-184:10 claim MinimumRadius | A minimum half-radius puts both arguments inside a single original ball.
theorem p183_l65 (r : E → ℝ) {s : Finset E} (ne : s.Nonempty)
    (cover : E ⊆ ⋃ x ∈ s, Metric.ball (x:ℝ) (r x/2))
    {ε : ℝ} (h : ∀ x : E, 0 < r x ∧ width f E x (r x) < ENNReal.ofReal ε) :
    ∃ i ∈ s, 0 < r i/2 ∧ (∀ j ∈ s, r i/2 ≤ r j/2) ∧
      ∀ x ∈ E, ∀ y ∈ E, dist x y < r i/2 → dist (f x) (f y) < ε := by
  obtain ⟨i,u,k⟩ := s.exists_min_image (fun x => r x/2) ne
  refine ⟨i,u,half_pos (h i).1,k,fun x hx y hy d => ?_⟩
  obtain ⟨j,v,w⟩ := mem_iUnion₂.mp (cover hx)
  have q := (h j).1
  change dist x (j:ℝ) < r j/2 at w
  have t : dist y (j:ℝ) < r j := by
    linarith [dist_triangle y x (j:ℝ),dist_comm y x,k j v]
  have l := (Metric.edist_le_ediam_of_mem
    (mem_image_of_mem f (show x ∈ Metric.ball (j:ℝ) (r j) ∩ E from ⟨by
      rw [Metric.mem_ball]; linarith,hx⟩))
    (mem_image_of_mem f (show y ∈ Metric.ball (j:ℝ) (r j) ∩ E from ⟨t,hy⟩))).trans_lt (h j).2
  rw [edist_dist] at l
  exact lt_of_not_ge fun z => l.not_ge (ENNReal.ofReal_le_ofReal z)

-- 184:11-14 remark CompactUniformity | Only compactness of the domain was needed.
theorem p184_l11 (h : IsCompact E) (t : ContinuousOn f E) : UniformContinuousOn f E :=
  h.uniformContinuousOn_of_continuous t

-- 184:15-21 exercise IntervalDependentRadius | All bounded closed intervals work separately, but no radius works for them simultaneously.
theorem p184_l15 :
    (∀ a b : ℝ, UniformContinuousOn (fun x : ℝ => sin (x^2)) (Icc a b)) ∧
    ¬ UniformContinuousOn (fun x : ℝ => sin (x^2)) univ :=
  ⟨fun _ _ => theorem_4_2_4 example_4_2_7.1.continuousOn,example_4_2_7.2.2.1⟩

abbrev UniformTest := @definition_4_2_1
abbrev UniformImpliesContinuous := @p181_l53
abbrev FailedUniformTest := @p182_l13
abbrev PointDependentRadius := @p182_l25
abbrev WaveAtBoundary := @p182_l08
abbrev NonuniformWave := @example_4_2_4
abbrev ExponentialNeedsCenter := @p182_l41
abbrev ExplodingPairs := @p182_l49
abbrev UnboundedNearMember := @example_4_2_5
abbrev OmittedBoundary := @p182_l53_obstruction
abbrev BoundaryBlowup := @p182_l53_corrected
abbrev SquareNotUniform := @example_4_2_6
abbrev BoundedChirp := @example_4_2_7
abbrev CantorHeine := @theorem_4_2_4
abbrev HalfRadiusCover := @p183_l53
abbrev MinimumRadius := @p183_l65
abbrev CompactUniformity := @p184_l11
abbrev IntervalDependentRadius := @p184_l15

end
end Zorich.MathematicalAnalysis1.Chapter04
