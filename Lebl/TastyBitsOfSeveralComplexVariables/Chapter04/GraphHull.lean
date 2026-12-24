import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.HullMaximum

/-!
# Saturation of a compact analytic graph

Let g be the holomorphic defect in a neighborhood of the part of
the graph being studied. Normalize it so that its norm exceeds one
over the boundary of the compact base. On the entire hull consider
the score

  r exp(C ∑ |zᵢ|² − r),   r = min(‖g‖², 1),

with r = 1 off the base. This is continuous across the boundary
and zero precisely on the graph. Were the hull larger than the graph,
the positive maximum of the score would occur off the graph. At that
point choose a component of g attaining the norm, or use the constant
one on the region where the score is capped. For sufficiently large C
the component times a holomorphic exponential peaks strictly there.
This contradicts the local maximum principle for the hull.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cartan
open Chapter01 Chapter02 Set Filter Function Metric Complex
open scoped Topology ContDiff
variable {n k : ℕ} {U V K W T : Set (Space n)} {f : Space n → ℂ} {x : Space n}

open scoped ComplexConjugate NNReal

def energy (z : Space n) := ∑ i, ‖z i‖^2
def weight (C : ℝ) (z : Space n) (r : ℝ) := r * Real.exp (C * energy z - r)

-- The function r ↦ r exp(u − r) increases up to r = 1 and then
-- stays below its value at one. Both bounds follow from 1 + s ≤ exp s.
lemma cap_le {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ 1)
    (u : ℝ) : a * Real.exp (u-a) ≤ b * Real.exp (u-b) := by
  rw [show u-a = b-a+(u-b) by ring,Real.exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [← neg_sub,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (ha.trans ab)
  nlinarith [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr hb)]

lemma weight_le {C : ℝ} {z : Space n} {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) :
    weight C z a ≤ weight C z (min b 1) := by
  rcases le_total b 1 with small|large
  · rw [min_eq_left small]
    exact cap_le ha ab small _
  rw [min_eq_right large]
  unfold weight
  rw [one_mul,show C * energy z - 1 = (a-1) + (C * energy z - a) by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (a-1)]) (Real.exp_pos _).le

lemma expand_sq (x y : ℂ) :
    2 * (conj x * (y-x)).re = ‖y‖^2 - ‖x‖^2 - ‖y-x‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.sub_re,Complex.sub_im]
  ring

def pairing (x y : Space n) := ∑ i, conj (x i) * (y i - x i)

lemma energy_eq (x y : Space n) :
    2 * (pairing x y).re = energy y - energy x - energy (y-x) := by
  simp only [pairing,energy,Complex.re_sum,Finset.mul_sum,expand_sq,Finset.sum_sub_distrib,Pi.sub_apply]

lemma norm_le_energy (x : Space n) : ‖x‖^2 ≤ energy x := by
  have nn : 0 ≤ energy x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  suffices ‖x‖ ≤ Real.sqrt (energy x) by exact (Real.le_sqrt (norm_nonneg _) nn).mp this
  exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    (Real.le_sqrt (norm_nonneg _) nn).mpr (Finset.single_le_sum
      (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i))

lemma peakFromWeight (ck : IsCompact K) (hit : x ∈ definition_2_6_1 univ K)
    (outside : x ∉ K) (op : IsOpen V) (center : x ∈ V) (df : DifferentiableOn ℂ f V)
    (nz : f x ≠ 0) {C : ℝ}
    (lip : ∀ y ∈ definition_2_6_1 univ K, y ∈ V → y ≠ x → ‖f y-f x‖^2 < C * energy (y-x))
    (maxim : ∀ y ∈ definition_2_6_1 univ K, y ∈ V →
      weight C y (‖f y‖^2) ≤ weight C x (‖f x‖^2)) : False := by
  -- The real part of L is the linear term in the difference of
  -- squared norms. The Lipschitz bound leaves a strictly positive
  -- quadratic remainder when we compare the score at y and x.
  let L (y) := (C:ℂ)*pairing x y - conj (f x) * (f y - f x)
  let g (y) := (f y / f x) * exp (L y)
  have dl : DifferentiableOn ℂ L V := by unfold L pairing; fun_prop
  have dg : DifferentiableOn ℂ g V := by unfold g; simp only [div_eq_mul_inv]; fun_prop
  refine noLocalPeak ck hit outside op center (f := fun y => 1 - g y) (by fun_prop)
    (by simp [g,L,pairing,nz]) ?_
  intro y hy mem ne
  have small : ‖g y‖ < 1 := by
    by_cases vanish : f y = 0
    · simp [g,vanish]
    have strict : 2 * (L y).re < C * energy y - ‖f y‖^2 - (C * energy x - ‖f x‖^2) := by
      unfold L
      rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      linarith [congrArg (fun t => C*t) (energy_eq x y),expand_sq (f x) (f y),lip _ hy mem ne]
    have bound : ‖f y‖^2 * Real.exp (2 * (L y).re) < ‖f x‖^2 := by
      apply lt_of_lt_of_le (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr strict)
        (pow_pos (norm_pos_iff.mpr vanish) 2))
      rw [Real.exp_sub,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
      exact maxim _ hy mem
    rw [two_mul,Real.exp_add] at bound
    unfold g
    rw [norm_mul,norm_div,Complex.norm_exp,div_mul_eq_mul_div,div_lt_iff₀ (norm_pos_iff.mpr nz),one_mul]
    nlinarith [norm_nonneg (f x)]
  change 0 < ((1:ℂ) - g y).re
  rw [Complex.sub_re,Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt small)

lemma saturated_of_defect (ck : IsCompact K) (closed : IsClosed V)
    (op : IsOpen W) (sub : V ⊆ W) (g : Space n → Space n)
    (dg : DifferentiableOn ℂ g W) (van : ∀ z ∈ K, z ∈ V ∧ g z = 0)
    (sol : ∀ z ∈ definition_2_6_1 univ K, z ∈ V → g z = 0 → z ∈ K)
    (edge : ∀ z ∈ definition_2_6_1 univ K, z ∈ V → ‖g z‖ ≤ 1 → z ∈ interior V) :
    Full univ K := by
  classical
  let H := definition_2_6_1 univ K
  have compact : IsCompact H := (fullHull (p100_l03 n).2 ck (subset_univ _)).compact
  have smooth : ContDiffOn ℝ 1 g W := by
    apply contDiffOn_pi.mpr
    intro i
    exact (proposition_1_1_3 op (of_joint op (differentiableOn_pi.mp dg i))).1.of_le (by simp)
  have loc : LocallyLipschitzOn (H ∩ V) g := by
    intro z hz
    obtain ⟨L,J,hit,lip⟩ := (smooth.contDiffAt (op.mem_nhds (sub hz.2))).exists_lipschitzOnWith
    exact ⟨L,J,mem_nhdsWithin_of_mem_nhds hit,lip⟩
  obtain ⟨L,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (compact.inter_right closed) loc
  -- One constant works for every component attaining the maximum.
  let C := (L:ℝ)^2 + 1
  have strict (z y : Space n) (ne : y ≠ z) : ((L:ℝ) * ‖y-z‖)^2 < C * energy (y-z) := by
    have pos := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) 2
    rw [mul_pow]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_add_one _) pos)
      (mul_le_mul_of_nonneg_left (norm_le_energy _) (by positivity))
  let d := V.piecewise (fun z => min (‖g z‖^2) 1) (fun _ => (1:ℝ))
  have cont : ContinuousOn d H := by
    refine ContinuousOn.piecewise ?_ ?_ continuousOn_const
    · intro z hz
      have mem := closed.frontier_subset hz.2
      have large : 1 < ‖g z‖ := lt_of_not_ge (fun lt => hz.2.2 (edge z hz.1 mem lt))
      exact min_eq_right (by nlinarith)
    rw [closed.closure_eq]
    exact ((dg.continuousOn.mono (inter_subset_right.trans sub)).norm.pow 2).inf continuousOn_const
  have good (z) (hz : z ∉ K) (hit : z ∈ H) : 0 < d z := by
    by_cases mem : z ∈ V
    · simp only [d,Set.piecewise,if_pos mem]
      exact lt_min (pow_pos (norm_pos_iff.mpr (fun eq => hz (sol z hit mem eq))) 2) one_pos
    simp [d,mem]
  let score (z) := weight C z (d z)
  have cscore : ContinuousOn score H := by unfold score weight energy; fun_prop
  refine ⟨ck,subset_univ _,fun z hz => ?_⟩
  by_contra missing
  obtain ⟨x,hx,maxim⟩ := compact.exists_isMaxOn ⟨z,hz⟩ cscore
  have outside : x ∉ K := by
    intro member
    have positive : 0 < score z := mul_pos (good z missing hz) (Real.exp_pos _)
    have h := positive.trans_le (maxim hz)
    simp [score,weight,d,(van x member).1,(van x member).2] at h
  -- Inside the cap use a component attaining the supremum norm.
  -- In the open complement use the constant one.
  let small := V ∩ {y | ‖g y‖ ≤ 1}
  by_cases active : x ∈ small
  · have pos := norm_pos_iff.mpr (show g x ≠ 0 from fun vanish => outside (sol _ hx active.1 vanish))
    have impossible := not_lt_of_ge (le_refl ‖g x‖)
    rw [pi_norm_lt_iff pos] at impossible
    obtain ⟨i,hi⟩ := not_forall.mp impossible
    have same := le_antisymm (norm_le_pi_norm (g x) i) (le_of_not_gt hi)
    have dx : d x = ‖g x i‖^2 := by
      rw [same]
      have one : ‖g x‖ ≤ 1 := active.2
      simp [d,active.1,min_eq_left (show ‖g x‖^2 ≤ 1 by nlinarith)]
    refine peakFromWeight ck hx outside isOpen_interior (edge _ hx active.1 active.2)
      ((differentiableOn_pi.mp dg i).mono (interior_subset.trans sub))
      (norm_pos_iff.mp (same.trans_gt pos)) (C := C) ?_ ?_
    · intro y hy mem ne
      have bound := (norm_le_pi_norm (g y - g x) i).trans (lip.norm_sub_le
        ⟨hy,interior_subset mem⟩ ⟨hx,active.1⟩)
      exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans_lt (strict x y ne)
    intro y hy mem
    rw [← dx]
    apply le_trans _ (maxim hy)
    simp only [score,d,Set.piecewise,if_pos (show y ∈ V from interior_subset mem)]
    exact weight_le (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ _) 2)
  have cs : IsClosed small := (dg.continuousOn.mono sub).norm.preimage_isClosed_of_isClosed closed isClosed_Iic
  have flat (y) (hy : y ∉ small) : d y = 1 := by
    by_cases mem : y ∈ V
    · have long : 1 < ‖g y‖ := lt_of_not_ge (fun h => hy ⟨mem,h⟩)
      simp [d,mem,min_eq_right (show 1 ≤ ‖g y‖^2 by nlinarith)]
    simp [d,mem]
  refine peakFromWeight ck hx outside cs.isOpen_compl active (f := fun _ => 1)
    (by fun_prop) one_ne_zero (C := C) ?_ ?_
  · intro y _ _ ne
    simpa using (lt_of_le_of_lt (sq_nonneg _) (strict x y ne))
  intro y hy mem
  simpa [score,flat x active,flat y mem] using (show score y ≤ score x from maxim hy)

-- The only functions required on the entire box are its coordinates.
-- The defect z − F(L z) need only be holomorphic over the base U.
lemma fullGraph {m : ℕ} {A : Set (Space n)} (op : IsOpen U) (ca : IsCompact A) (sub : A ⊆ U)
    (r : Radius m) (F : Space n → Space m) (dF : DifferentiableOn ℂ F U)
    (L : Space m → Space n) (dL : Differentiable ℂ L) (left : LeftInverse L F)
    (edge : ∀ z ∈ A, F z ∈ closure (definition_1_1_1 0 r) → z ∈ interior A) :
    Full univ (F '' (A ∩ F ⁻¹' closure (definition_1_1_1 0 r))) := by
  let D := closure (definition_1_1_1 0 r)
  let T := F '' (A ∩ F ⁻¹' D)
  have cf := dF.continuousOn.mono sub
  have compact : IsCompact T := (ca.of_isClosed_subset
    (cf.preimage_isClosed_of_isClosed ca.isClosed isClosed_closure) inter_subset_left).image_of_continuousOn
    (cf.mono inter_subset_left)
  have bounded : definition_2_6_1 univ T ⊆ D := by
    intro y hy
    rw [show D = _ from closed_box]
    intro i
    apply mem_closedBall_zero_iff.mpr
    apply hy.2 (fun z => z i) (by fun_prop)
    rintro _ ⟨x,hx,rfl⟩
    have hit : F x ∈ closure (definition_1_1_1 0 r) := hx.2
    rw [closed_box] at hit
    exact mem_closedBall_zero_iff.mp (hit i)
  let B := D ∩ L ⁻¹' (A \ interior A)
  have cb : IsCompact B := (compact_box _ _).inter_right
    ((ca.diff isOpen_interior).isClosed.preimage dL.continuous)
  let defect (x : Space m) := x - F (L x)
  have smooth : DifferentiableOn ℂ defect (L ⁻¹' U) :=
    (differentiable_id.differentiableOn).sub (dF.comp dL.differentiableOn (mapsTo_preimage _ _))
  have gap : 0 ∉ defect '' B := by
    rintro ⟨z,hz,eq⟩
    exact hz.2.2 (edge _ hz.2.1 ((sub_eq_zero.mp eq : z = F (L z)) ▸ hz.1))
  obtain ⟨ε,pos,outside⟩ := Metric.isOpen_iff.mp
    (cb.image_of_continuousOn (smooth.continuousOn.mono (fun _ hz =>
      sub hz.2.1))).isClosed.isOpen_compl _ gap
  let g (x : Space m) := ((ε/2:ℝ):ℂ)⁻¹ • defect x
  have nz : ((ε/2:ℝ):ℂ) ≠ 0 := by exact_mod_cast (half_pos pos).ne'
  refine saturated_of_defect compact (ca.isClosed.preimage dL.continuous)
    (op.preimage dL.continuous) (preimage_mono sub) g (by unfold g; fun_prop) ?_ ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨by change L (F x) ∈ A; rw [left x]; exact hx.1,by simp [g,defect,left x]⟩
  · intro y hy mem vanish
    have eq : y = F (L y) := sub_eq_zero.mp ((smul_eq_zero.mp vanish).resolve_left (inv_ne_zero nz))
    exact ⟨L y,⟨mem,by change F (L y) ∈ D; rw [← eq]; exact bounded hy⟩,eq.symm⟩
  intro y hy mem small
  have good : L y ∈ interior A := by
    by_contra bad
    apply outside _ ⟨y,⟨bounded hy,mem,bad⟩,rfl⟩
    rw [mem_ball_zero_iff]
    unfold g at small
    rw [norm_smul,norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos (half_pos pos),
      inv_mul_le_iff₀ (half_pos pos),mul_one] at small
    exact small.trans_lt (half_lt_self pos)
  exact interior_maximal (preimage_mono interior_subset)
    (isOpen_interior.preimage dL.continuous) good

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cartan
