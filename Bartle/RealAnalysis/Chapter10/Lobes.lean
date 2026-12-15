import Bartle.RealAnalysis.Chapter10.Comparisons
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter06 Chapter07 Set Filter Topology Real MeasureTheory
open scoped Classical
variable {a b c x : ℝ} {f F : ℝ → ℝ}

/-- Index n represents the positive label k=n+1. -/
def left (n : ℕ) : ℝ := 2/(2*(n:ℝ)+3)
def right (n : ℕ) : ℝ := 1/(n+1:ℝ)
def lobe (n : ℕ) := Icc (left n) (right n)
def wave (x : ℝ) := x*cos (π/x)
def speed (x : ℝ) := if x = 0 then 0 else cos (π/x)+(π/x)*sin (π/x)
def nodes := insert (0:ℝ) (range left)

theorem bounds (n : ℕ) : 0 < right (n+1) ∧ right (n+1) < left n ∧ left n < right n ∧ right n ≤ 1 := by
  unfold left right; push_cast; refine ⟨by positivity,?_,?_,?_⟩ <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) n]

theorem orderedLobes {m n : ℕ} (h : m < n) : right n < left m := by
  apply lt_of_le_of_lt _ (bounds m).2.1; unfold right
  apply one_div_le_one_div_of_le (by positivity); gcongr <;> omega

theorem waveD (h : x ≠ 0) : HasDerivAt wave (speed x) x := by
  rw [speed,if_neg h]; convert! (hasDerivAt_id' x).mul (((hasDerivAt_const x π).div (hasDerivAt_id' x) h).cos) using 1
  simp only [Pi.div_apply]; field_simp; ring

theorem waveC : Continuous wave := oscCont continuous_id' rfl π

theorem exercise_10_1_19_a : (∀ c ∈ Ioo (0:ℝ) 1, ContinuousOn speed (Icc c 1) ∧
    ContinuousOn (fun x => |speed x|) (Icc c 1)) ∧ HasG speed 0 1 (-1) := by
  constructor
  · intro c i; have C : ContinuousOn speed (Icc c 1) := by
      have D : ContinuousOn (fun x => π/x) (Icc c 1) := continuousOn_const.div continuousOn_id (fun _ j => (i.1.trans_le j.1).ne')
      exact ((continuous_cos.comp_continuousOn D).add (D.mul (continuous_sin.comp_continuousOn D))).congr fun _ j => if_neg (i.1.trans_le j.1).ne'
    exact ⟨C,C.abs⟩
  simpa [wave] using interiorFTC (F := wave) (f := speed) zero_lt_one waveC.continuousOn (fun _ i => waveD i.1.ne')

theorem hint_10_1_19_b (n : ℕ) : wave (left n) = 0 ∧ wave (right n) = (-1:ℝ)^(n+1)*right n := by
  have E : π/left n = π/2+((n+1:ℕ):ℝ)*π := by unfold left; push_cast; field_simp; ring
  have H : π/right n = ((n+1:ℕ):ℝ)*π := by unfold right; push_cast; field_simp
  unfold wave; rw [E,H,cos_add_nat_mul_pi,cos_nat_mul_pi,cos_pi_div_two]; simp [mul_comm]

theorem exercise_10_1_19_b (n : ℕ) : (∀ m, n < m → Disjoint (lobe n) (lobe m)) ∧
    G (fun t => |speed t|) (left n) (right n) ∧ right n ≤ GI (fun t => |speed t|) (left n) (right n) := by
  obtain ⟨p,q,r,s⟩ := bounds n
  have R := theorem_7_2_6 r ((exercise_10_1_19_a.1 _ ⟨p.trans q,r.trans_le s⟩).2.mono
    (Icc_subset_Icc_right s))
  have h := interiorFTC (f := speed) r waveC.continuousOn fun _ i => waveD ((p.trans q).trans i.1).ne'
  refine ⟨fun m k => disjoint_left.mpr fun _ i j => (orderedLobes k).not_ge (i.1.trans j.2),⟨_,ofR r R⟩,?_⟩
  have T := absBound r.le ⟨_,h⟩ ⟨_,ofR r R⟩ fun _ _ => le_rfl
  rwa [h.val r.le,(hint_10_1_19_b n).1,(hint_10_1_19_b n).2,sub_zero,abs_mul,abs_pow,abs_neg,
    abs_one,one_pow,one_mul,abs_of_pos ((p.trans q).trans r)] at T

theorem harmonicBarrier {u v : ℕ → ℝ} (h : G f 0 1) (p : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (o : ∀ n, 0 < v (n+1) ∧ v (n+1) < u n ∧ u n < v n ∧ v n ≤ 1)
    (w : ∀ n, right n ≤ GI f (u n) (v n)) : False := by
  have M := h.inc p
  have T (n : ℕ) : (∑ i ∈ Finset.range n, right i) + GI f 0 (v n) ≤ GI f 0 1 := by
    induction n with
    | zero =>
      obtain ⟨a,b,c,d⟩ := o 0
      simpa using M ⟨((a.trans b).trans c).le,d⟩ (right_mem_Icc.mpr zero_le_one) d
    | succ n ih =>
      obtain ⟨a,b,c,d⟩ := o n
      have A := M ⟨a.le,(b.trans c).le.trans d⟩ ⟨(a.trans b).le,c.le.trans d⟩ b.le
      rw [Finset.sum_range_succ]; linarith [w n,(h.increment (a.trans b).le c.le d).val c.le]
  obtain ⟨n,N⟩ := (tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_gt_atTop (GI f 0 1))).exists
  obtain ⟨a,b,c,d⟩ := o n
  have A := M (left_mem_Icc.mpr zero_le_one) ⟨((a.trans b).trans c).le,d⟩ ((a.trans b).trans c).le
  rw [giSelf] at A; unfold right at T; linarith [T n]

theorem exercise_10_1_19_c : ¬ G (fun t => |speed t|) 0 1 := fun h =>
  harmonicBarrier h (fun _ _ => abs_nonneg _) bounds (fun n => (exercise_10_1_19_b n).2.2)

theorem zeroNode (p : 0 < x) (i : x ≤ 1) (z : cos (π/x) = 0) : x ∈ range left := by
  obtain ⟨k,K⟩ := Real.cos_eq_zero_iff.mp z
  have A : π ≤ π/x := (le_div_iff₀ p).mpr (mul_le_of_le_one_right pi_pos.le i)
  have B : (1:ℝ) ≤ k := by
    have : (1:ℝ) ≤ 2*(k:ℝ) := by nlinarith [pi_pos]
    have : (1:ℤ) ≤ 2*k := by exact_mod_cast this
    exact_mod_cast (show 1 ≤ k by omega)
  have w : 1 ≤ k := by exact_mod_cast B
  refine ⟨(k-1).toNat,?_⟩; unfold left; rw [show ((k-1).toNat : ℝ) = (k:ℝ)-1 by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k-1)]
  have Y := (div_eq_iff p.ne').mp K
  apply (div_eq_iff (by positivity)).mpr; apply mul_left_cancel₀ pi_ne_zero; nlinarith

def cusp (x : ℝ) := sign (wave x)*speed x
def soft (x : ℝ) := |wave x|+x*cusp x

theorem cuspD (i : x ∈ Icc (0:ℝ) 1) (k : x ∉ nodes) : HasDerivAt (fun t => |wave t|) (cusp x) x := by
  have p : 0 < x := lt_of_le_of_ne i.1 fun h => k (.inl h.symm)
  have z : wave x ≠ 0 := mul_ne_zero p.ne' fun h => k (.inr (zeroNode p i.2 h))
  have H := (hasDerivAt_abs z).comp x (waveD p.ne'); rcases z.lt_or_gt with h|h <;> simpa [cusp,Real.sign_of_neg,Real.sign_of_pos,h,Function.comp_def] using H

theorem cuspAt (n : ℕ) : cusp (left n) = 0 ∧ soft (left n) = 0 := by
  simp [cusp,soft,(hint_10_1_19_b n).1]

theorem nodeCount : nodes.Countable := (countable_range left).insert _

theorem exercise_10_1_21 : (∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
    GO cusp a b ∧ GI cusp a b = |wave b|-|wave a|) ∧ ¬ Bnd cusp 0 1 ∧ ¬ G (fun t => |cusp t|) 0 1 := by
  have T {x y : ℝ} := ftcPair (x := x) (y := y) nodeCount waveC.abs.continuousOn (fun t i n => (cuspD i n).hasDerivWithinAt)
  have U : ¬ G (fun t => |cusp t|) 0 1 := by
    intro h; apply exercise_10_1_19_c
    have A : HasG (fun t => |speed t|-|cusp t|) 0 1 0 := by
      apply countableG nodeCount zero_lt_one; intro t i n
      have p : 0 < t := lt_of_le_of_ne i.1 fun h => n (.inl h.symm)
      have z : wave t ≠ 0 := mul_ne_zero p.ne' fun h => n (.inr (zeroNode p i.2 h))
      rcases z.lt_or_gt with z|z <;> simp [cusp,sign_of_pos,sign_of_neg,z]
    simpa using G.add (show G _ _ _ from ⟨_,A⟩) h
  refine ⟨fun _ i _ j => T i j,?_,U⟩
  rintro ⟨M,p,B⟩
  obtain ⟨n,N⟩ := exists_nat_gt M
  obtain ⟨u,v,r,s⟩ := bounds n
  have h := (T (show left n ∈ Icc (0:ℝ) 1 from ⟨(u.trans v).le,r.le.trans s⟩) ⟨((u.trans v).trans r).le,s⟩)
  have H : G cusp (left n) (right n) := by simpa [GO,min_eq_left r.le,max_eq_right r.le] using h.1
  have W := theorem_10_1_5_c r.le (H.val r.le) (constG M _ _) (fun t ht =>
    (le_abs_self _).trans (B t (Icc_subset_Icc (u.trans v).le s ht)))
  rw [h.2,(hint_10_1_19_b n).1,(hint_10_1_19_b n).2,abs_zero,sub_zero,abs_mul,abs_pow,abs_neg,
    abs_one,one_pow,one_mul,abs_of_pos ((u.trans v).trans r)] at W
  unfold left right at W; field_simp at W; linarith

theorem softD (i : x ∈ Icc (0:ℝ) 1) (n : x ∉ range left) :
    HasDerivWithinAt (fun t => t*|wave t|) (soft x) (Icc 0 1) x := by
  rcases i.1.eq_or_lt with h|p
  · subst x; apply HasDerivWithinAt.of_isLittleO; apply Asymptotics.IsLittleO.of_bound
    intro e he; filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he),self_mem_nhdsWithin] with y h j
    simp [soft,wave,smul_eq_mul,abs_mul,abs_of_nonneg j.1]
    nlinarith [mul_le_mul_of_nonneg_left (abs_cos_le_one (π/y)) (sq_nonneg y),j.1]
  simpa [soft,Pi.mul_def] using ((hasDerivAt_id' x).mul (cuspD i (by simp [nodes,p.ne',n]))).hasDerivWithinAt (s := Icc 0 1)

theorem exercise_10_1_22 : R soft 0 1 ∧ R (fun x => |soft x|) 0 1 ∧
    ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, GI soft a b = b*|wave b|-a*|wave a| := by
  have B : Bnd soft 0 1 := by
    refine ⟨2+π,by positivity,fun x i => ?_⟩
    rcases i.1.eq_or_lt with h|p
    · subst x; simp [soft,wave]; positivity
    have W : |wave x| ≤ 1 := by rw [wave,abs_mul,abs_of_pos p]; exact mul_le_one₀ i.2 (abs_nonneg _) (abs_cos_le_one _)
    have Z : |sign (wave x)| ≤ 1 := by rcases lt_trichotomy (wave x) 0 with h|h|h <;>
      simp [h,sign_of_neg,sign_of_pos]
    have K : |x*cusp x| ≤ 1+π := by
      rw [cusp,speed,if_neg p.ne',← mul_left_comm,abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) Z).trans
      rw [mul_add,← mul_assoc,mul_div_cancel₀ _ p.ne']
      exact (abs_add_le ..).trans (add_le_add W (by
        rw [abs_mul,abs_of_pos pi_pos]
        exact mul_le_of_le_one_right pi_pos.le (abs_sin_le_one _)))
    exact (abs_add_le ..).trans (by rw [abs_abs]; linarith)
  have H : R soft 0 1 := by
    apply (exercise_7_2_11 zero_lt_one B ?_).1
    intro c i; refine ⟨_,regularHasR i.2 ⟨⟨_,B.choose_spec.1,fun _ j => B.choose_spec.2 _
      (Icc_subset_Icc_left i.1.le j)⟩,?_⟩⟩
    filter_upwards [show ∀ᵐ t : ℝ, t ∉ nodes from ae_iff.mpr (by simpa using nodeCount.measure_zero volume)] with t n j
    have p := i.1.trans j.1
    have z : wave t ≠ 0 := mul_ne_zero p.ne' fun h => n (.inr (zeroNode p j.2.le h))
    have C : ContinuousAt (fun x => sign (wave x)) t := by
      rcases z.lt_or_gt with h|h
      · exact (continuousAt_const (y := (-1:ℝ))).congr ((waveC.continuousAt.eventually (gt_mem_nhds h)).mono
          fun _ w => (sign_of_neg w).symm)
      exact (continuousAt_const (y := (1:ℝ))).congr ((waveC.continuousAt.eventually (lt_mem_nhds h)).mono
        fun _ w => (sign_of_pos w).symm)
    exact waveC.abs.continuousAt.add (continuousAt_id.mul (C.mul
      ((exercise_10_1_19_a.1 c i).1 t (Ioo_subset_Icc_self j) |>.continuousAt (Icc_mem_nhds j.1 j.2))))
  exact ⟨H,(theorem_7_3_15 zero_lt_one H).1,fun _ i _ j => (ftcPair (countable_range left)
    (continuous_id'.mul waveC.abs).continuousOn (fun _ h => softD h) i j).2⟩

abbrev OscillatingSpeed := @exercise_10_1_19_a
abbrev HalfWaveSeparation := @exercise_10_1_19_b
abbrev InfiniteAbsoluteSpeed := @exercise_10_1_19_c
abbrev AbsoluteWaveDerivative := @exercise_10_1_21
abbrev SoftenedAbsoluteWave := @exercise_10_1_22
abbrev HalfWaveEndpoints := @hint_10_1_19_b

end
end Bartle.RealAnalysis.Chapter10
