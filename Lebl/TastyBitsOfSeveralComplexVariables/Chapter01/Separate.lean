import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Taylor
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Lines
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Separate holomorphy implies local boundedness

The footnote to Definition 1.1.2 cites Hartogs without a proof.
This supplied proof uses the Poisson solution and positive powers
of holomorphic moduli from §2.4. Those results use the original
definition, which includes local boundedness.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Function Complex Filter Metric MeasureTheory Chapter02
open scoped Topology
namespace Separate

-- A positive power of the modulus is subharmonic. Compare with
-- the Poisson extension of the larger of its boundary values
-- and one. On the inner half-disc the Poisson kernel is bounded by four.
private lemma interiorBound {g : ℂ → ℂ} (hol : DifferentiableOn ℂ g (ball 0 2))
    {r : ℝ} (pos : 0 < r) {z : ℂ} (small : ‖z‖ < 1/2) :
    ‖g z‖ ^ r ≤ 4 * Real.circleAverage (fun w => (max 1 ‖g w‖) ^ r) 0 1 := by
  let b (w : ℂ) := (max 1 ‖g w‖) ^ r
  have onCircle : sphere (0:ℂ) 1 ⊆ ball 0 2 :=
    sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  have reg : ContinuousOn b (sphere 0 1) :=
    (ContinuousOn.sup continuousOn_const (hol.continuousOn.norm.mono onCircle)).rpow_const
      fun _ _ => Or.inr pos.le
  have sub : p078_l30 (ball (0:ℂ) 2) (fun w => ↑(‖g w‖ ^ r)) := by
    have identity : Chapter02.line (0 : ℂ) 1 = id := by funext w; simp [Chapter02.line]
    simpa [identity] using (exercise_2_4_23_b isOpen_ball hol pos).2.2 0 1
  obtain ⟨harm,cont,trace⟩ := theorem_2_4_2 reg
  rw [closure_ball _ one_ne_zero] at cont
  rw [frontier_ball _ one_ne_zero] at trace
  have mem : z ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have cmp : ‖g z‖ ^ r ≤ p079_l43 b z := by
    apply EReal.coe_le_coe_iff.mp
    refine sub.2.2 0 1 one_pos (closedBall_subset_ball (by norm_num)) _ cont harm ?_ z mem
    intro w hw
    rw [trace hw]
    exact EReal.coe_le_coe_iff.mpr (Real.rpow_le_rpow (norm_nonneg _) (le_max_right _ _) pos.le)
  rw [p079_l43,if_pos (mem_ball_zero_iff.mp mem)] at cmp
  have away (w : ℂ) (hw : w ∈ sphere (0:ℂ) 1) : 1/2 < ‖w-z‖ := by
    have unit : ‖w‖ = 1 := by simpa using hw
    linarith [norm_sub_norm_le w z]
  have kernel : ContinuousOn (poissonKernel 0 z) (sphere (0:ℂ) 1) := by
    unfold poissonKernel
    simp only [sub_zero]
    exact (continuousOn_id.norm.pow 2 |>.sub continuousOn_const).div
      ((continuousOn_id.sub continuousOn_const).norm.pow 2)
      (fun w hw => pow_ne_zero _ (by linarith [away w hw]))
  refine cmp.trans ?_
  change _ ≤ (4 : ℝ) • Real.circleAverage b 0 1
  rw [← Real.circleAverage_smul]
  apply Real.circleAverage_mono ((kernel.smul reg).circleIntegrable one_pos.le)
    ((continuousOn_const.smul reg).circleIntegrable one_pos.le)
  intro w hw
  rw [abs_one] at hw
  simp only [smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ b w from by unfold b; positivity)
  have unit : ‖w‖ = 1 := by simpa using hw
  simp only [poissonKernel,sub_zero,unit]
  rw [div_le_iff₀ (by have := away w hw; positivity)]
  nlinarith [away w hw, sq_nonneg ‖z‖]

-- Take (n+1)st roots of the coefficients truncated below by one.
-- The rough exponential bound dominates these roots on the circle.
-- Pointwise boundedness forces convergence to one there, uniformly
-- in the auxiliary parameter v for each fixed boundary point.
private lemma coefficientBound {V : Type} (A : ℕ → V → ℂ → ℂ)
    (hol : ∀ n v, DifferentiableOn ℂ (A n v) (ball 0 2))
    {B : ℝ} (base : 1 ≤ B)
    (growth : ∀ n v, ∀ z ∈ ball (0:ℂ) 2, ‖A n v z‖ ≤ B^(n+1))
    (pointwise : ∀ w ∈ sphere (0:ℂ) 1, ∃ C : ℝ, ∀ n v, ‖A n v w‖ ≤ C) :
    ∃ D : ℝ, ∀ n v z, ‖z‖ < 1/2 → ‖A n v z‖ ≤ D * 8^n := by
  -- The second filter imposes no restriction on v.
  let indices := (atTop : Filter ℕ) ×ˢ (⊤ : Filter V)
  let root (i : ℕ × V) (w : ℂ) := (max 1 ‖A i.1 i.2 w‖) ^ ((↑(i.1+1) : ℝ)⁻¹)
  have exponent : Tendsto (fun i : ℕ × V => (↑(i.1+1) : ℝ)⁻¹) indices (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      ((tendsto_add_atTop_nat 1).comp tendsto_fst))
  have onCircle : sphere (0:ℂ) 1 ⊆ ball 0 2 :=
    sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  have limit (w : ℂ) (hw : w ∈ sphere (0:ℂ) 1) :
      Tendsto (fun i => root i w) indices (𝓝 1) := by
    obtain ⟨C,bound⟩ := pointwise w hw
    have top : Tendsto (fun i : ℕ × V => max 1 C ^ ((↑(i.1+1) : ℝ)⁻¹)) indices (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := max 1 C)).rpow exponent
        (Or.inl (show max 1 C ≠ 0 by positivity))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top
      (fun i => Real.one_le_rpow (le_max_left _ _) (by positivity))
      (fun i => Real.rpow_le_rpow (by positivity)
        (max_le_max le_rfl (bound i.1 i.2)) (by positivity))
  have mean : Tendsto (fun i => Real.circleAverage (root i) 0 1) indices (𝓝 1) := by
    suffices Tendsto (fun i => Real.circleAverage (root i) 0 1) indices
        (𝓝 (Real.circleAverage (fun _ => (1:ℝ)) 0 1)) by
      simpa only [Real.circleAverage_const] using this
    simp only [Real.circleAverage_def]
    refine tendsto_const_nhds.smul ?_
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · refine Eventually.of_forall fun i => Continuous.aestronglyMeasurable ?_
      have c : ContinuousOn (root i) (sphere 0 1) :=
        (ContinuousOn.sup continuousOn_const ((hol i.1 i.2).continuousOn.norm.mono onCircle)).rpow_const
          fun _ _ => Or.inr (by positivity)
      exact c.comp_continuous (continuous_circleMap _ _) fun t => circleMap_mem_sphere _ one_pos.le _
    · refine Eventually.of_forall fun i => Eventually.of_forall fun t _ => ?_
      rw [Real.norm_of_nonneg (by unfold root; positivity)]
      apply le_trans (b := (B^(i.1+1)) ^ ((↑(i.1+1) : ℝ)⁻¹))
      · exact Real.rpow_le_rpow (by positivity) (max_le (one_le_pow₀ base)
          (growth _ _ _ (onCircle (circleMap_mem_sphere _ one_pos.le _)))) (by positivity)
      exact (Real.pow_rpow_inv_natCast (zero_le_one.trans base) (Nat.succ_ne_zero _)).le
    · exact intervalIntegrable_const
    exact Eventually.of_forall fun t _ => limit _ (circleMap_mem_sphere _ one_pos.le t)
  obtain ⟨s,hs,t,ht,near⟩ :=
    eventually_prod_iff.mp (mean.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)))
  obtain ⟨N,later⟩ := mem_atTop_sets.mp hs
  refine ⟨max 8 (B^(N+1)),?_⟩
  intro n v z hz
  by_cases late : N ≤ n
  · have top : Real.circleAverage (root (n,v)) 0 1 < 2 :=
      near (later _ late) (show t v from (eventually_top.mp ht) v)
    have b := interiorBound (hol n v) (show 0 < (↑(n+1) : ℝ)⁻¹ by positivity) hz
    have rootBound : ‖A n v z‖ ^ ((↑(n+1) : ℝ)⁻¹) ≤ 8 := b.trans (by
      change 4 * Real.circleAverage (root (n,v)) 0 1 ≤ 8; linarith)
    have p := pow_le_pow_left₀ (by positivity) rootBound (n+1)
    rw [Real.rpow_inv_natCast_pow (norm_nonneg _) (Nat.succ_ne_zero _),pow_succ'] at p
    exact p.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h := growth n v z (mem_ball_zero_iff.mpr (by linarith))
  exact (h.trans (pow_le_pow_right₀ base (by omega : n+1 ≤ N+1))).trans
    ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num))))

-- On a small bidisc the Baire bound supplies the boundedness in
-- Definition 1.1.2. Repeated partial derivatives give holomorphic
-- Taylor coefficients in the parameter z.
private lemma coefficientsHolomorphic {g : ℂ → ℂ → ℂ} {r M : ℝ} (pos : 0 < r)
    (vertical : ∀ z ∈ ball (0:ℂ) 2, DifferentiableOn ℂ (g z) (ball 0 r))
    (horizontal : ∀ t ∈ ball (0:ℂ) r, DifferentiableOn ℂ (fun z => g z t) (ball 0 2))
    (bound : ∀ z ∈ ball (0:ℂ) 2, ∀ t ∈ ball (0:ℂ) r, ‖g z t‖ ≤ M) (n : ℕ) :
    DifferentiableOn ℂ (fun z => iteratedDeriv n (g z) 0) (ball 0 2) := by
  let R : Radius 2 := ⟨![2,r], by intro i; fin_cases i <;> simp [pos]⟩
  let F (x : Space 2) := g (x 0) (x 1)
  have vert (x : Space 2) : slice F x 1 = g (x 0) := by funext t; simp [slice,F]
  have horiz (x : Space 2) : slice F x 0 = fun z => g z (x 1) := by funext t; simp [slice,F]
  have initial : definition_1_1_2 (definition_1_1_1 0 R) F := by
    constructor
    · intro x hx
      refine ⟨M,?_⟩
      filter_upwards [(box_open 0 R).mem_nhds hx] with y hy
      exact bound _ (hy 0) _ (hy 1)
    intro x hx i
    fin_cases i
    · change DifferentiableAt ℂ (slice F x 0) (x 0)
      rw [horiz]
      exact (horizontal _ (hx 1)).differentiableAt (isOpen_ball.mem_nhds (hx 0))
    · change DifferentiableAt ℂ (slice F x 1) (x 1)
      rw [vert]
      exact (vertical _ (hx 0)).differentiableAt (isOpen_ball.mem_nhds (hx 1))
  have derivatives (j : ℕ) :
      definition_1_1_2 (definition_1_1_1 0 R) ((p015_l05 1)^[j] F) := by
    induction j with
    | zero => exact initial
    | succ j ih => rw [iterate_succ_apply']; exact partial_holo (box_open 0 R) ih 1
  have origin : (0 : Space 2) ∈ definition_1_1_1 0 R := fun i => mem_ball_self (R.property i)
  refine (box_slice (derivatives n) origin 0).congr ?_
  intro z hz
  have eq := one_axis initial (box_change origin (i := 0) hz) 1 n
  rw [vert] at eq
  simpa [slice] using eq.symm

-- Expand in t about zero and scale the nth coefficient by 16^n.
-- The small disc supplies an exponential bound. On the circle |t|=16
-- Cauchy's estimate supplies a pointwise bound for the scaled terms.
-- The improved growth 8^n leaves a geometric majorant at t=1.
private lemma propagate {V : Type} (g : V → ℂ → ℂ → ℂ) {r M : ℝ}
    (pos : 0 < r) (small : r < 32)
    (vertical : ∀ v z, z ∈ ball (0:ℂ) 2 → DifferentiableOn ℂ (g v z) (ball 0 32))
    (horizontal : ∀ v t, t ∈ ball (0:ℂ) r → DifferentiableOn ℂ (fun z => g v z t) (ball 0 2))
    (bound : ∀ v z, z ∈ ball (0:ℂ) 2 → ∀ t ∈ ball (0:ℂ) r, ‖g v z t‖ ≤ M)
    (pointwise : ∀ z ∈ sphere (0:ℂ) 1, ∃ C : ℝ, ∀ v t, t ∈ sphere (0:ℂ) 16 → ‖g v z t‖ ≤ C) :
    ∃ D : ℝ, ∀ v z, ‖z‖ < 1/2 → ‖g v z 1‖ ≤ D := by
  let A (n : ℕ) (v : V) (z : ℂ) := (16:ℂ)^n * ((n.factorial:ℂ)⁻¹ * iteratedDeriv n (g v z) 0)
  have hol (n : ℕ) (v : V) : DifferentiableOn ℂ (A n v) (ball (0:ℂ) 2) :=
    (differentiableOn_const _).mul ((differentiableOn_const _).mul
      (coefficientsHolomorphic pos (fun z hz => (vertical v z hz).mono (ball_subset_ball small.le))
        (horizontal v) (bound v) n))
  have cauchy (n : ℕ) (v : V) (z : ℂ) (hz : z ∈ ball (0:ℂ) 2) {s C : ℝ} (spos : 0 < s)
      (ss : s < 32) (le : ∀ t ∈ sphere (0:ℂ) s, ‖g v z t‖ ≤ C) :
      ‖A n v z‖ ≤ C * (16/s)^n := by
    have derivative := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n spos
      (DiffContOnCl.mk_ball ((vertical v z hz).mono (ball_subset_ball ss.le))
        ((vertical v z hz).continuousOn.mono (closedBall_subset_ball ss))) le
    simp only [A,norm_mul,norm_inv,norm_pow,Complex.norm_natCast]
    norm_num
    have fac : (0:ℝ) < n.factorial := by positivity
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left derivative (by positivity)) (by positivity)).trans_eq ?_
    rw [div_pow]
    field_simp
  let B := max (max 1 M) (16/(r/2))
  have growth (n : ℕ) (v : V) (z : ℂ) (hz : z ∈ ball (0:ℂ) 2) : ‖A n v z‖ ≤ B^(n+1) := by
    rw [pow_succ']
    refine (cauchy n v z hz (half_pos pos) ((half_lt_self pos).trans small)
      (fun t ht => bound v z hz t (sphere_subset_closedBall ht |>
        closedBall_subset_ball (half_lt_self pos)))).trans ?_
    exact mul_le_mul ((le_max_right 1 M).trans (le_max_left _ _))
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n)
      (by positivity) ((zero_le_one.trans (le_max_left _ _)).trans (le_max_left _ _))
  have bounded (w : ℂ) (hw : w ∈ sphere (0:ℂ) 1) : ∃ C : ℝ, ∀ n v, ‖A n v w‖ ≤ C := by
    obtain ⟨C,le⟩ := pointwise w hw
    have inside : w ∈ ball (0:ℂ) 2 := closedBall_subset_ball (by norm_num : (1:ℝ) < 2)
      (sphere_subset_closedBall hw)
    refine ⟨C,fun n v => ?_⟩
    simpa using cauchy n v w inside (by norm_num : (0:ℝ) < 16) (by norm_num) (le v)
  obtain ⟨D,uniform⟩ := coefficientBound A hol
    (show 1 ≤ B from (le_max_left _ _).trans (le_max_left _ _)) growth bounded
  have sum := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left D
  refine ⟨D * (1 - 1/2)⁻¹,fun v z hz => ?_⟩
  have inside : z ∈ ball (0:ℂ) 2 := mem_ball_zero_iff.mpr (by linarith)
  apply (hasSum_taylorSeries_on_ball (vertical v z inside)
    (show (1:ℂ) ∈ ball 0 32 by norm_num)).norm_le_of_bounded sum
  intro n
  have h := uniform n v z hz
  simp only [A,norm_mul,norm_pow] at h
  norm_num at h
  simp only [sub_zero,one_pow,smul_eq_mul,norm_mul,norm_inv,Complex.norm_natCast,one_mul]
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  rw [show (16:ℝ) = 2*8 by norm_num,mul_pow] at h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (8:ℝ)^n)
  linarith

-- Baire gives a uniform bound in a neighborhood of some center c
-- close to a. Expand on the lines c + t(v-c) to reach every v
-- near a at t=1. All these lines stay inside the original ball
-- even for |t| up to 32.
private lemma boxBound {n : ℕ} {a : Space n} {R : ℝ} (pos : 0 < R)
    (F : ℂ → Space n → ℂ)
    (vertical : ∀ z ∈ ball (0:ℂ) 3, DifferentiableOn ℂ (F z) (ball a R))
    (horizontal : ∀ w ∈ ball a R, DifferentiableOn ℂ (fun z => F z w) (ball 0 3)) :
    ∃ D : ℝ, ∀ z : ℂ, ‖z‖ < 1/2 → ∀ w ∈ ball a (R/128), ‖F z w‖ ≤ D := by
  let V := ball a (R/128)
  have small : V ⊆ ball a R := ball_subset_ball (by linarith)
  haveI : Nonempty V := ⟨⟨a,mem_ball_self (by positivity : (0:ℝ) < R/128)⟩⟩
  have openV : IsOpen V := isOpen_ball
  haveI : BaireSpace V := openV.baireSpace
  let E (m : ℕ) := {w : V | ∀ z ∈ closedBall (0:ℂ) 2, ‖F z w‖ ≤ (m:ℝ)}
  have sub : closedBall (0:ℂ) 2 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  have closed (m : ℕ) : IsClosed (E m) := by
    simp only [E,setOf_forall]
    refine isClosed_iInter fun z => isClosed_iInter fun hz => isClosed_le ?_ continuous_const
    exact (continuousOn_iff_continuous_restrict.mp
      ((vertical z (sub hz)).continuousOn.mono small)).norm
  have cover : ⋃ m, E m = univ := by
    apply eq_univ_of_forall
    intro w
    obtain ⟨C,le⟩ := (isCompact_closedBall (0:ℂ) 2).exists_bound_of_continuousOn
      ((horizontal w (small w.property)).continuousOn.mono sub)
    obtain ⟨m,hm⟩ := exists_nat_gt C
    exact mem_iUnion.mpr ⟨m,fun z hz => (le z hz).trans hm.le⟩
  obtain ⟨m,c,hc⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  obtain ⟨W,nh,inside⟩ := (mem_nhds_subtype _ _ _).mp (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨δ,positive,around⟩ := Metric.mem_nhds_iff.mp (inter_mem nh (openV.mem_nhds c.property))
  let r := min 1 (δ / R)
  have rp : 0 < r := by unfold r; positivity
  have rs : r < 32 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let L (v : V) (t : ℂ) := (c : Space n) + t • ((v : Space n) - c)
  have disp (v : V) (t : ℂ) : dist (L v t) c ≤ ‖t‖ * (R/64) := by
    unfold L
    rw [dist_eq_norm_sub,add_sub_cancel_left,norm_smul,← dist_eq_norm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    linarith [dist_triangle (v:Space n) a c,dist_comm (c:Space n) a,
      mem_ball.mp v.property,mem_ball.mp c.property]
  have safe (v : V) (t : ℂ) (ht : t ∈ ball (0:ℂ) 32) : L v t ∈ closedBall a (R*3/4) := by
    have h := mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp ht).le
      (by positivity : (0:ℝ) ≤ R/64)
    exact mem_closedBall.mpr (by linarith [dist_triangle (L v t) c a,disp v t,mem_ball.mp c.property])
  have inner : closedBall a (R*3/4) ⊆ ball a R := closedBall_subset_ball (by linarith)
  let g (v : V) (z t : ℂ) := F z (L v t)
  have dv (v : V) (z : ℂ) (hz : z ∈ ball (0:ℂ) 2) :
      DifferentiableOn ℂ (g v z) (ball 0 32) :=
    (vertical z (sub (ball_subset_closedBall hz))).comp
      (show Differentiable ℂ (L v) by unfold L; fun_prop).differentiableOn
      (fun t ht => inner (safe v t ht))
  have dh (v : V) (t : ℂ) (ht : t ∈ ball (0:ℂ) r) :
      DifferentiableOn ℂ (fun z => g v z t) (ball 0 2) :=
    (horizontal _ (inner (safe v t (ball_subset_ball rs.le ht)))).mono
      (ball_subset_ball (by norm_num))
  have bound (v : V) (z : ℂ) (hz : z ∈ ball (0:ℂ) 2) (t : ℂ) (ht : t ∈ ball (0:ℂ) r) :
      ‖g v z t‖ ≤ (m : ℝ) := by
    have radius := (lt_div_iff₀ pos).mp ((mem_ball_zero_iff.mp ht).trans_le (min_le_right _ _))
    have mem : L v t ∈ ball (c:Space n) δ := mem_ball.mpr
      (by linarith [disp v t,show 0 ≤ ‖t‖ * R by positivity])
    exact inside (a := (⟨L v t,(around mem).2⟩ : V)) (around mem).1 z (ball_subset_closedBall hz)
  have control (z : ℂ) (hz : z ∈ sphere (0:ℂ) 1) :
      ∃ C : ℝ, ∀ v t, t ∈ sphere (0:ℂ) 16 → ‖g v z t‖ ≤ C := by
    have h : z ∈ ball (0:ℂ) 3 :=
      (closedBall_subset_ball (by norm_num : (1:ℝ) < 3)) (sphere_subset_closedBall hz)
    obtain ⟨C,le⟩ := (isCompact_closedBall a (R*3/4)).exists_bound_of_continuousOn
      ((vertical z h).continuousOn.mono inner)
    exact ⟨C,fun v t ht => le _ (safe v t (closedBall_subset_ball (by norm_num : (16:ℝ) < 32)
      (sphere_subset_closedBall ht)))⟩
  obtain ⟨D,uniform⟩ := propagate g rp rs dv dh bound control
  refine ⟨D,fun z hz v hv => ?_⟩
  simpa [g,L] using uniform ⟨v,hv⟩ z hz

end Separate

open Separate in
theorem p014_l45 {n : ℕ} {U : Set (Space n)} {f : Space n → ℂ} (openU : IsOpen U)
    (separate : ∀ x ∈ U, ∀ i, DifferentiableAt ℂ (slice f x i) (x i)) :
    p014_l43 U f := by
  induction n with
  | zero =>
    intro x _
    exact ⟨‖f x‖,Eventually.of_forall fun y => (congrArg (fun v => ‖f v‖)
      (Subsingleton.elim y x)).le⟩
  | succ n ih =>
    intro x member
    obtain ⟨R,pos,inside⟩ := Metric.isOpen_iff.mp openU x member
    let a : Space n := Fin.tail x
    let scale : ℂ := ↑(R/4)
    have normScale : ‖scale‖ = R/4 := by simp [scale,pos.le]
    have nonzero : scale ≠ 0 := norm_pos_iff.mp (normScale.symm ▸ (by positivity : 0 < R/4))
    let head (z : ℂ) := x 0 + scale * z
    let pair (z : ℂ) (w : Space n) : Space (n+1) := Fin.cons (head z) w
    let F (z : ℂ) (w : Space n) := f (pair z w)
    have maps (z : ℂ) (hz : z ∈ ball (0:ℂ) 3) (w : Space n) (hw : w ∈ ball a R) :
        pair z w ∈ U := by
      apply inside
      apply (dist_pi_lt_iff pos).mpr
      intro i
      cases i using Fin.cases with
      | zero =>
        simp only [pair,Fin.cons_zero,head,dist_eq_norm_sub,add_sub_cancel_left,norm_mul,normScale]
        nlinarith [mem_ball_zero_iff.mp hz]
      | succ j => exact (dist_pi_lt_iff pos).mp hw j
    -- Holding the first coordinate fixed leaves n variables,
    -- where the induction hypothesis supplies local bounds.
    have vertical (z : ℂ) (hz : z ∈ ball (0:ℂ) 3) : DifferentiableOn ℂ (F z) (ball a R) := by
      have tail (w : Space n) (hw : w ∈ ball a R) (i : Fin n) :
          DifferentiableAt ℂ (slice (F z) w i) (w i) := by
        have eq : slice (F z) w i = slice f (pair z w) i.succ := by
          funext t
          simp only [slice,F,pair,Fin.cons_update]
        rw [eq]
        exact separate _ (maps z hz w hw) i.succ
      exact joint isOpen_ball ⟨ih isOpen_ball tail,tail⟩
    have horizontal (w : Space n) (hw : w ∈ ball a R) :
        DifferentiableOn ℂ (fun z => F z w) (ball 0 3) := by
      intro z hz
      have dz : DifferentiableAt ℂ (slice f (pair z w) 0) (head z) :=
        separate _ (maps z hz w hw) 0
      have eq : (fun z => F z w) = slice f (pair z w) 0 ∘ head := by
        funext t
        simp only [slice,F,pair,comp_apply,Fin.update_cons_zero]
      rw [eq]
      exact (dz.comp z (show DifferentiableAt ℂ head z by unfold head; fun_prop)).differentiableWithinAt
    obtain ⟨D,bound⟩ := boxBound pos F vertical horizontal
    let parameter (y : Space (n+1)) := (y 0 - x 0) / scale
    have nearHead : Tendsto parameter (𝓝 x) (𝓝 0) := by
      have c : Continuous parameter := by unfold parameter; fun_prop
      simpa [parameter] using c.tendsto x
    have nearTail : Tendsto (fun y : Space (n+1) => (Fin.tail y : Space n)) (𝓝 x) (𝓝 a) :=
      (continuous_pi fun i => continuous_apply i.succ).tendsto x
    refine ⟨D,?_⟩
    filter_upwards [nearHead.eventually (ball_mem_nhds 0 (by norm_num : (0:ℝ) < 1/2)),
      nearTail.eventually (ball_mem_nhds a (by positivity : 0 < R/128))] with y hy hw
    have eq : head (parameter y) = y 0 := by
      unfold head parameter
      rw [mul_div_cancel₀ _ nonzero,add_sub_cancel]
    have same : pair (parameter y) (Fin.tail y) = y := by
      unfold pair
      rw [eq]
      exact Fin.cons_self_tail y
    have le := bound (parameter y) (mem_ball_zero_iff.mp hy) (Fin.tail y) hw
    unfold F at le
    rwa [same] at le
abbrev HartogsSeparateHolomorphy := @p014_l45

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
