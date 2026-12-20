import Trench.IntroductionToRealAnalysis.Chapter03.PowerChange

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open scoped Topology

private def pulse (x : ℝ) := sin x^2*sin (2*x)
private def height (x : ℝ) := sin x^4/2
private theorem height_derivative (x : ℝ) : HasDerivAt height (pulse x) x := by
  convert! ((hasDerivAt_sin x).pow 4).div_const 2 using 1
  unfold pulse; rw [sin_two_mul]; push_cast; ring
private theorem pulse_cont : Continuous pulse := by unfold pulse; fun_prop

private theorem quarter_blocks :
    ∃ x : ℕ → ℝ, StrictMono x ∧ (∀ i, 1 ≤ x i) ∧ Tendsto x atTop atTop ∧
      (∀ i, x (i+1)-x i ≤ π/2) ∧
      ∀ i, 1/2 ≤ |area pulse (x i) (x (i+1))| := by
  let x := fun i : ℕ => π/2+i*(π/2)
  have S (i : ℕ) : x (i+1) = x i + π/2 := by unfold x; push_cast; ring
  have e := half_pos pi_pos
  have l : StrictMono x := strictMono_nat_of_lt_succ fun i => by rw [S]; linarith
  have T : Tendsto x atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b/(π/2)))]
      with n hn
    unfold x; linarith [(div_le_iff₀ e).mp hn]
  have Z (i : ℕ) : (sin (x i)^2 = 0 ∧ cos (x i)^2 = 1) ∨
      (sin (x i)^2 = 1 ∧ cos (x i)^2 = 0) := by
    induction i with
    | zero => simp [x]
    | succ i ih =>
      rw [S,sin_add_pi_div_two,cos_add_pi_div_two,neg_sq]
      exact ih.elim (fun h => .inr h.symm) (fun h => .inl h.symm)
  refine ⟨x,l,fun i => le_trans (by change (1:ℝ) ≤ x 0; simp [x]; linarith [pi_gt_three])
    (l.monotone (Nat.zero_le i)),T,fun i => by rw [S]; linarith,fun i => ?_⟩
  rw [primitive (l.monotone (Nat.le_succ i)) pulse_cont.continuousOn (fun t _ => height_derivative t)]
  unfold height
  rw [S,sin_add_pi_div_two,show 4 = 2*2 from rfl,pow_mul,pow_mul]
  rcases Z i with h|h <;> norm_num [h.1,h.2]

private theorem pulse_fails : ¬ Conv pulse 1 atTop := by
  intro h
  obtain ⟨x,_,i,t,_,w⟩ := quarter_blocks
  obtain ⟨b,_,_,k⟩ := (exercise_3_4_7 (infEnd 1)
    (local_cont ordConnected_Ici pulse_cont.continuousOn)).mp h (1/2) (by norm_num)
  obtain ⟨n,l,r⟩ := ((t.eventually (eventually_ge_atTop b)).and
    ((t.comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop b))).exists
  exact (w n).not_gt (k _ (i n) l _ (i (n+1)) r)

private theorem pulse_zero (p : ℝ) :
    Tendsto (fun x => pulse x*kernel p x/kernel (p-3) x) (𝓝[>] 0) (𝓝 2) := by
  have U : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have T : Tendsto (fun x : ℝ => 2*x) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using U.const_mul 2,
      eventually_mem_nhdsWithin.mono fun _ h => mem_Ioi.mpr (mul_pos zero_lt_two (mem_Ioi.mp h))⟩
  have L := ((sin_quotient.pow 2).mul (sin_quotient.comp T)).const_mul 2
  norm_num at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have k := rpow_pos_of_pos hx p
  unfold pulse kernel
  rw [rpow_sub hx,show x^(3:ℝ) = x^3 by norm_cast]; field_simp <;> ring

theorem exercise_3_4_18_e (p : ℝ) :
    let f := fun x : ℝ => sin x^2*sin (2*x)*kernel p x
    (PositiveRay (fun x => |f x|) ↔ 1 < p ∧ p < 4) ∧
    (PositiveRay f ∧ ¬ PositiveRay (fun x => |f x|) ↔ 0 < p ∧ p ≤ 1) := by
  intro f
  have H : LocalOn f (Ioi 0) := fun _ X _ Y e => (lemma_5_2_7 e pulse_cont.continuousOn).mul
    (power_local p _ X _ Y e)
  have I : LocalOn f (Ici 1) := fun _ X _ Y e =>
    H _ (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp X))) _ (mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp Y))) e
  have K : Conv f 1 atTop ↔ 0 < p := by
    refine ⟨fun h => lt_of_not_ge fun z => nondecay pulse_cont pulse_fails p z h,
      bounded_periodic_power pulse_cont height_derivative ?_ p⟩
    intro x
    have W := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one x) 4
    unfold height; rw [abs_div,abs_pow]; norm_num at *; linarith
  have A : Conv (fun x => |f x|) 1 atTop ↔ 1 < p := by
    constructor
    · rintro ⟨L,t⟩
      by_contra! z
      obtain ⟨x,l,i,w,d,m⟩ := quarter_blocks
      have B : MonotoneOn (kernel p) (Ici 1) ∨ AntitoneOn (kernel p) (Ici 1) := by
        rcases lt_or_ge 0 p with h|h
        · exact .inr (rp_dec p h)
        left; intro a ha b hb e
        exact one_div_le_one_div_of_le (rpow_pos_of_pos (zero_lt_one.trans_le hb) _)
          (by rw [rpow_def_of_pos (zero_lt_one.trans_le ha),rpow_def_of_pos (zero_lt_one.trans_le hb)]
              exact exp_le_exp.mpr (mul_le_mul_of_nonpos_right
                (log_le_log (zero_lt_one.trans_le ha) e) h))
      exact not_tendsto_nhds_of_tendsto_atTop (theorem_3_4_12 (infEnd 1)
        (local_cont ordConnected_Ici pulse_cont.continuousOn) B ((example_3_4_3 p).2.2.2 z)
        (by norm_num : (0:ℝ) < 1/2) x l i w d (fun n => (m n).trans
          (exercise_5_2_15 (lemma_5_2_7 (l.monotone (Nat.le_succ n)) pulse_cont.continuousOn)).2)) L t
    intro h
    apply compare_late (infEnd 1) (local_abs I) (example_3_4_3 p).1 _ ((conv_power _).mpr h)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    unfold f
    rw [abs_abs,abs_mul,abs_of_pos (positive_kernel p hx),abs_mul,abs_pow]
    exact mul_le_of_le_one_left (positive_kernel p hx).le
      ((mul_le_of_le_one_right (sq_nonneg _) (abs_sin_le_one _)).trans
        (by simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one x) 2))
  have Y : Tendsto (fun x => |f x|/kernel (p-3) x) (𝓝[>] 0) (𝓝 2) := by
    have W := (pulse_zero p).abs
    rw [abs_of_pos zero_lt_two] at W
    apply W.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [abs_div,abs_of_pos (positive_kernel _ hx)]; rfl
  unfold PositiveRay
  rw [both H,both (local_abs H),near_zero zero_lt_one (fun _ X _ Y e => H _ X.1 _ Y.1 e)
    zero_lt_two (pulse_zero p),near_zero zero_lt_one (fun _ X _ Y e => local_abs H _ X.1 _ Y.1 e)
    zero_lt_two Y,A,K]
  constructor
  · exact ⟨fun h => ⟨h.2,by linarith [h.1]⟩,fun h => ⟨by linarith [h.2],h.1⟩⟩
  exact ⟨fun h => ⟨h.1.2,le_of_not_gt fun w => h.2 ⟨h.1.1,w⟩⟩,
    fun h => ⟨⟨by linarith [h.2],h.1⟩,fun z => h.2.not_gt z.2⟩⟩
abbrev CubicOriginAndAlternatingQuarterWaves := exercise_3_4_18_e -- 178:46-51

end Trench.IntroductionToRealAnalysis.Chapter03
