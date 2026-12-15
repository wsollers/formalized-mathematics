import Bartle.RealAnalysis.Chapter10.Lobes

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Filter Topology Real MeasureTheory
open scoped Classical
variable {x : ℝ} {n : ℕ}

def stripes (z : ℕ → ℝ) (x : ℝ) := if h : ∃ n, x ∈ lobe n then z h.choose else 0
abbrev alternating (n : ℕ) : ℝ := (-1)^(n+1)
abbrev mask := stripes alternating

theorem stripeAt (z : ℕ → ℝ) (i : x ∈ lobe n) : stripes z x = z n := by
  have h : ∃ k, x ∈ lobe k := ⟨n,i⟩
  have e : h.choose = n := by
    rcases lt_trichotomy h.choose n with l|l|l
    · exact ((orderedLobes l).not_ge (h.choose_spec.1.trans i.2)).elim
    · exact l
    exact ((orderedLobes l).not_ge (i.1.trans h.choose_spec.2)).elim
  rw [stripes,dif_pos h,e]

theorem stripeSum (z : ℕ → ℝ) (N : ℕ) (h : x ∉ ⋃ n ≥ N, lobe n) :
    stripes z x = ∑ n ∈ Finset.range N, z n*elementary (lobe n) x := by
  by_cases i : ∃ n, x ∈ lobe n
  · obtain ⟨n,i⟩ := i
    rw [stripeAt z i,Finset.sum_eq_single n]
    · simp [elementary,i]
    · intro k _ j; have t : x ∉ lobe k := by
        intro t; rcases j.lt_or_gt with l|l
        · exact (orderedLobes l).not_ge (t.1.trans i.2)
        exact (orderedLobes l).not_ge (i.1.trans t.2)
      simp [elementary,t]
    intro t; exact (h (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨le_of_not_gt (mt Finset.mem_range.mpr t),i⟩⟩)).elim
  rw [stripes,dif_neg i]; exact (Finset.sum_eq_zero fun k _ => by
    simp [elementary,show x ∉ lobe k from fun t => i ⟨k,t⟩]).symm

theorem stripeSteps (z : ℕ → ℝ) {c : ℝ} (p : 0 < c) : Steps (stripes z) (Icc c 1) := by
  let D := Icc c 1
  have L (n : ℕ) : Steps (elementary (lobe n)) D := by
    refine ⟨ordConnected_Icc,{D ∩ Iio (left n),D ∩ lobe n,D ∩ Ioi (right n)},by simp,?_,?_⟩
    · ext x; simp only [sUnion_insert,sUnion_singleton,mem_union,mem_inter_iff,lobe,mem_Iio,mem_Ioi,mem_Icc]; grind
    intro I i; simp only [mem_insert_iff,mem_singleton_iff] at i
    rcases i with rfl|rfl|rfl
    · exact ⟨ordConnected_Icc.inter ordConnected_Iio,0,fun _ h => if_neg (fun t => h.2.not_ge t.1)⟩
    · exact ⟨ordConnected_Icc.inter ordConnected_Icc,1,fun _ h => if_pos h.2⟩
    exact ⟨ordConnected_Icc.inter ordConnected_Ioi,0,fun _ h => if_neg (fun t => h.2.not_ge t.2)⟩
  have A (N : ℕ) : Steps (fun x => ∑ n ∈ Finset.range N, z n*elementary (lobe n) x) D := by
    induction N with
    | zero =>
      refine ⟨ordConnected_Icc,{D},finite_singleton _,by simp,?_⟩
      rintro I (rfl : I = D); exact ⟨ordConnected_Icc,0,by simp⟩
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact refineSteps (fun x y => x+z N*y) ih (L N)
  have T : Tendsto right atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N,H⟩ := eventually_atTop.mp (T.eventually (gt_mem_nhds p))
  obtain ⟨o,J,j,m,V⟩ := A N
  refine ⟨o,J,j,m,fun I i => ?_⟩
  obtain ⟨r,u,U⟩ := V I i; refine ⟨r,u,fun x k => ?_⟩
  have d : x ∈ D := m ▸ (show x ∈ ⋃₀ J from ⟨I,i,k⟩)
  rw [stripeSum z N (by
    intro h; obtain ⟨n,h⟩ := mem_iUnion.mp h; obtain ⟨q,w⟩ := mem_iUnion.mp h
    exact (H n q).not_ge (d.1.trans w.2))]; exact U x k

theorem p388_l31 {c : ℝ} (p : 0 < c) : Steps mask (Icc c 1) ∧ Steps (fun x => |mask x|) (Icc c 1) := by
  have H := stripeSteps alternating p
  exact ⟨H,refineSteps (fun x _ => |x|) H H⟩

theorem stripesR (z : ℕ → ℝ) (h : ∀ n, |z n| ≤ 1) : R (stripes z) 0 1 ∧
    Tendsto (fun N => ∑ n ∈ Finset.range N, z n/((n+1:ℝ)*(2*n+3))) atTop (𝓝 (J (stripes z) 0 1)) := by
  have B : Bnd (stripes z) 0 1 := ⟨1,one_pos,fun t _ => by unfold stripes; split; exact h _; simp⟩
  let T (N : ℕ) (x : ℝ) := ∑ n ∈ Finset.range N, z n*elementary (lobe n) x
  have A (c : ℝ) (N : ℕ) (p : c ≤ left N) (q : 0 ≤ c) :
      HasR (T (N+1)) c 1 (∑ n ∈ Finset.range (N+1), z n/((n+1:ℝ)*(2*n+3))) := by
    induction N with
    | zero =>
      obtain ⟨_,_,l,r⟩ := bounds 0
      have H := theorem_7_1_4_a (lemma_7_2_4 p l.le r Ioo_subset_Icc_self Subset.rfl) (z 0)
      convert! H using 1 <;> norm_num [T,lobe,left,right,div_eq_mul_inv] <;> ring
    | succ N ih =>
      obtain ⟨_,_,l,r⟩ := bounds (N+1)
      have H := theorem_7_1_4_b (ih (p.trans (l.trans (bounds N).2.1).le))
        (theorem_7_1_4_a (lemma_7_2_4 p l.le r Ioo_subset_Icc_self Subset.rfl) (z (N+1)))
      have E (n : ℕ) : z n*(right n-left n) = z n/((n+1:ℝ)*(2*n+3)) := by unfold right left; field_simp; ring
      simpa only [T,Finset.sum_range_succ,lobe,E] using H
  have L : Tendsto right atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have E (N) : EqOn (stripes z) (T (N+1)) (Icc (left N) 1) := by
    intro x i; apply stripeSum; intro w; obtain ⟨k,w⟩ := mem_iUnion.mp w; obtain ⟨r,h⟩ := mem_iUnion.mp w
    exact (orderedLobes (show N < k from r)).not_ge (i.1.trans h.2)
  have W N := (A (left N) N le_rfl ((bounds N).1.trans (bounds N).2.1).le).congr (E N).symm
  have R := exercise_7_2_11 zero_lt_one B (by
    intro c i; obtain ⟨N,w⟩ := (L.eventually (gt_mem_nhds i.1)).exists
    exact corollary_7_2_9 ⟨_,W N⟩ ((bounds N).2.2.1.trans w).le i.2 le_rfl)
  have V : Tendsto left atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds L
      (fun n => ((bounds n).1.trans (bounds n).2.1).le) (fun n => (bounds n).2.2.1.le),
      Eventually.of_forall fun n => (bounds n).1.trans (bounds n).2.1⟩
  refine ⟨R.1,(tendsto_add_atTop_iff_nat 1).mp ?_⟩
  exact (R.2.comp V).congr' (Eventually.of_forall fun n => (W n).val ((bounds n).2.2.1.trans_le (bounds n).2.2.2))

theorem lobeSigns (i : x ∈ lobe n) : 0 < alternating n * speed x ∧
    0 ≤ cos (π/x)*sin (π/x) := by
  obtain ⟨a,b,c,d⟩ := bounds n
  have p := (a.trans b).trans_le i.1
  let θ := π/x-((n+1:ℕ):ℝ)*π
  have A : 0 ≤ θ := by
    have H := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp i.2
    unfold θ; push_cast; rw [sub_nonneg,le_div_iff₀ p]; nlinarith [mul_le_mul_of_nonneg_left H pi_pos.le]
  have B : θ ≤ π/2 := by
    have H := (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ)+3)).mp i.1
    unfold θ; push_cast; rw [sub_le_iff_le_add,div_le_iff₀ p]; nlinarith [mul_le_mul_of_nonneg_left H pi_pos.le]
  have W := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) B
  have V := sin_nonneg_of_nonneg_of_le_pi A (by linarith [pi_pos])
  have E : π/x = θ+((n+1:ℕ):ℝ)*π := by unfold θ; ring
  have L : 0 < cos θ + (π/x)*sin θ := by
    rcases W.eq_or_lt with w|w
    · have u : 0 < sin θ := by nlinarith [sin_sq_add_cos_sq θ]
      exact add_pos_of_nonneg_of_pos W (mul_pos (div_pos pi_pos p) u)
    exact add_pos_of_pos_of_nonneg w (mul_nonneg (div_pos pi_pos p).le V)
  have N : 0 < (alternating n)^2 := sq_pos_of_ne_zero (by simp [alternating])
  rw [speed,if_neg p.ne',show cos (π/x) = alternating n*cos θ by rw [E,cos_add_nat_mul_pi],
    show sin (π/x) = alternating n*sin θ by rw [E,sin_add_nat_mul_pi]]
  constructor
  · convert! mul_pos N L using 1; ring
  convert! mul_nonneg N.le (mul_nonneg W V) using 1; ring

theorem hint_10_1_20 (i : x ∈ lobe n) : sign (speed x) = alternating n ∧ alternating n = mask x ∧
    0 < alternating n * speed x := by
  have H := (lobeSigns i).1
  refine ⟨?_,(stripeAt alternating i).symm,H⟩
  have E : (alternating n)^2 = 1 := by unfold alternating; rw [← pow_mul,mul_comm,pow_mul]; norm_num
  rcases sq_eq_one_iff.mp E with e|e
  · rw [e,one_mul] at H; rw [e,sign_of_pos H]
  rw [e,neg_one_mul,neg_pos] at H; rw [e,sign_of_neg H]

theorem exercise_10_1_20 : R mask 0 1 ∧ R (fun x => |mask x|) 0 1 ∧
    (∀ x, mask x*speed x = |mask x*speed x|) ∧ ¬ G (fun x => mask x*speed x) 0 1 := by
  have R := (stripesR alternating (by simp [alternating])).1
  have p (x) : 0 ≤ mask x*speed x := by
    by_cases h : ∃ n, x ∈ lobe n
    · obtain ⟨n,h⟩ := h; rw [mask,stripeAt _ h]; exact (hint_10_1_20 h).2.2.le
    simp [mask,stripes,h]
  refine ⟨R,(theorem_7_3_15 zero_lt_one R).1,fun x => (abs_of_nonneg (p x)).symm,fun h => ?_⟩
  apply harmonicBarrier h (fun x _ => p x) bounds
  intro n; obtain ⟨u,v,r,s⟩ := bounds n
  have H := (interiorFTC r waveC.continuousOn (f := speed) fun t i => waveD ((u.trans v).trans i.1).ne').scale (alternating n)
  rw [((H.congr (g := fun x => mask x*speed x) (fun x i => by dsimp only; rw [mask,stripeAt alternating (show x ∈ lobe n from i)])).val r.le),
    (hint_10_1_19_b n).1,(hint_10_1_19_b n).2,sub_zero,alternating,← mul_assoc,← sq,← pow_mul,mul_comm _ 2,pow_mul]
  simp

theorem p388_l32 : Tendsto (fun N => ∑ n ∈ Finset.range N, alternating n/((n+1:ℝ)*(2*n+3)))
    atTop (𝓝 (J mask 0 1)) ∧ Tendsto (fun N => ∑ n ∈ Finset.range N, 1/((n+1:ℝ)*(2*n+3)))
    atTop (𝓝 (J (fun x => |mask x|) 0 1)) := by
  have E : (fun x => |mask x|) = stripes (fun _ => 1) := by
    ext x; unfold mask stripes; split <;> simp [alternating]
  rw [E]; exact ⟨(stripesR _ (by simp [alternating])).2,(stripesR _ (by simp)).2⟩

theorem hint_10_1_19_a_counterexample : ¬ HasDerivWithinAt wave 0 (Icc 0 1) 0 := by
  intro H
  have T : Tendsto right atTop (𝓝[Icc 0 1 \ {0}] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun n => by
      obtain ⟨p,q,r,s⟩ := bounds n; exact ⟨⟨((p.trans q).trans r).le,s⟩,((p.trans q).trans r).ne'⟩⟩
  obtain ⟨n,k⟩ := (((hasDerivWithinAt_iff_tendsto_slope.mp H).comp T).eventually
    (Metric.ball_mem_nhds 0 one_pos)).exists
  obtain ⟨p,q,r,_⟩ := bounds n; have w := (p.trans q).trans r
  rw [Function.comp_apply,Real.dist_eq,slope_def_field,(hint_10_1_19_b n).2,
    show wave 0 = 0 by simp [wave],sub_zero,sub_zero,sub_zero,mul_div_cancel_right₀ _ w.ne'] at k
  simp at k

theorem hint_10_1_21_counterexample : left 0 ∈ lobe 0 ∧
    cusp (left 0) ≠ |cos (π/left 0)|+(π/left 0)*|sin (π/left 0)| := by
  refine ⟨left_mem_Icc.mpr (bounds 0).2.2.1.le,?_⟩
  rw [(cuspAt 0).1,show π/left 0 = π/2+1*π by unfold left; norm_num; ring]
  simp [sin_add,cos_add]; linarith [pi_pos]

theorem sign_mul_pos_left {x : ℝ} (p : 0 < x) (y : ℝ) : Real.sign (x*y) = Real.sign y := by
  rcases lt_trichotomy y 0 with h|h|h
  · rw [sign_of_neg h,sign_of_neg (mul_neg_of_pos_of_neg p h)]
  · simp [h]
  rw [sign_of_pos h,sign_of_pos (mul_pos p h)]

theorem hint_10_1_21_corrected (i : x ∈ lobe n) (h : x ≠ left n) :
    cusp x = |cos (π/x)|+(π/x)*sin (π/x)*sign (cos (π/x)) ∧
    cusp x = |cos (π/x)|+(π/x)*|sin (π/x)| := by
  have p := ((bounds n).1.trans (bounds n).2.1).trans_le i.1
  have z : cos (π/x) ≠ 0 := by
    intro Z; obtain ⟨k,rfl⟩ := zeroNode p (i.2.trans (bounds n).2.2.2) Z
    have j : left k ∈ lobe k := left_mem_Icc.mpr (bounds k).2.2.1.le
    rcases lt_trichotomy n k with e|e|e
    · exact (orderedLobes e).not_ge (i.1.trans j.2)
    · exact h (congrArg left e.symm)
    exact (orderedLobes e).not_ge (j.1.trans i.2)
  have u := (lobeSigns i).2
  unfold cusp wave speed; rw [if_neg p.ne',sign_mul_pos_left p]
  rcases lt_or_gt_of_ne z with k|k
  · have t : sin (π/x) ≤ 0 := le_of_not_gt fun q => (mul_neg_of_neg_of_pos k q).not_ge u
    rw [abs_of_neg k,sign_of_neg k,abs_of_nonpos t]; constructor <;> ring
  have t : 0 ≤ sin (π/x) := le_of_not_gt fun q => (mul_neg_of_pos_of_neg k q).not_ge u
  rw [abs_of_pos k,sign_of_pos k,abs_of_nonneg t]; constructor <;> ring

abbrev BoundedMultiplierFailure := @exercise_10_1_20
abbrev OscillatingSecants := @hint_10_1_19_a_counterexample
abbrev MaskedSpeedSign := @hint_10_1_20
abbrev MaskStepsAwayFromZero := @p388_l31
abbrev MaskIntegralSeries := @p388_l32
abbrev LeftCuspSignError := @hint_10_1_21_counterexample
abbrev SignedCuspSpeed := @hint_10_1_21_corrected

end
end Bartle.RealAnalysis.Chapter10
