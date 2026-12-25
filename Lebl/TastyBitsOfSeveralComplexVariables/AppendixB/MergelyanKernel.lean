import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Separation

/-!
# Kernel estimate for Mergelyan's theorem

Lebl states Theorem B.31 on p. 213 without a proof. This supplied step
uses the connected complement to remove the singularity of the Cauchy
kernel near the boundary. The point w may even belong to K. We need
no regularity of the boundary. We use only the elementary exterior
connectedness lemma from the proof of separation on p. 205.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Filter Metric Function Complex
open scoped Topology
namespace Mergelyan
variable {K S : Set ℂ} {a b : ℂ} {r : ℝ}

/-- Move the second branch point in the complement of a fixed closed set. -/
def Branch (S : Set ℂ) (a b : ℂ) :=
  ∃ (V : Set ℂ) (H : ℂ → ℂ), IsOpen V ∧ S ⊆ V ∧ DifferentiableOn ℂ H V ∧
    ∀ z ∈ V, (H z)^2 = (z-a)*(z-b)

lemma Branch.move {c : ℂ} (h : Branch S a b)
    (near : ∀ z ∈ S, ‖c-b‖ < ‖z-b‖) : Branch S a c := by
  obtain ⟨V,H,openSet,contains,branchHolomorphic,square⟩ := h
  let U := V ∩ {z | ‖c-b‖ < ‖z-b‖}
  -- The quotient (z−c)/(z−b) lies in the disc of radius one about one.
  let f (z : ℂ) := 1 + (b-c)/(z-b)
  have nonzero (z) (member : z ∈ U) : z-b ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt member.2)
  have slit (z) (member : z ∈ U) : f z ∈ slitPlane := by
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_div,norm_sub_rev b c,div_lt_one (norm_pos_iff.mpr (nonzero z member))]
    exact member.2
  have holomorphic : DifferentiableOn ℂ f U := by
    exact (differentiableOn_const _).add ((differentiableOn_const _).div
      (differentiableOn_id.sub (differentiableOn_const _)) nonzero)
  refine ⟨U,fun z => H z * exp (log (f z)/2),openSet.inter (isOpen_lt continuous_const
    (continuous_id.sub continuous_const).norm),fun z member => ⟨contains member,near z member⟩,
    (branchHolomorphic.mono inter_subset_left).mul (((holomorphic.clog slit).div_const 2).cexp),?_⟩
  intro z member
  rw [mul_pow,square z member.1,pow_two,← exp_add,add_halves,exp_log (slitPlane_ne_zero (slit z member))]
  unfold f
  have ne := nonzero z member
  field_simp
  ring

lemma localBranch (closed : IsClosed S) (u : b ∉ S) :
    ∀ᶠ c in 𝓝 b, Branch S a c = Branch S a b := by
  obtain ⟨t,pos,fit⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds u)
  filter_upwards [ball_mem_nhds b (half_pos pos)] with c i
  rw [mem_ball,dist_eq_norm] at i
  have gap (z) (h : z ∈ S) : t ≤ ‖z-b‖ :=
    le_of_not_gt fun lt => fit (mem_ball.mpr (by rwa [dist_eq_norm])) h
  exact propext ⟨fun h => h.move (fun z member => by
    rw [norm_sub_rev b c]
    linarith [gap z member,norm_sub_le_norm_sub_add_norm_sub z c b]),
    fun h => h.move (fun z member => by linarith [gap z member])⟩

/-- Start with the double branch point at a. Continuation must reach
the circle of radius r, since the complement extends beyond that circle. -/
lemma moveToCircle (compact : IsCompact K) (connected : IsConnected Kᶜ)
    (outside : a ∉ K) (pos : 0 < r) :
    ∃ b ∉ K, ‖b-a‖ = r ∧ Branch (K ∪ (ball a (2*r))ᶜ) a b := by
  let S := K ∪ (ball a (2*r))ᶜ
  have closed : IsClosed S := compact.isClosed.union isOpen_ball.isClosed_compl
  by_contra! absent
  -- If continuation fails on the entire circle, having a branch
  -- strictly inside the circle defines a clopen condition on Kᶜ.
  let P (b : ↥(Kᶜ)) := ‖b.val-a‖ < r ∧ Branch S a b.val
  have cont : Continuous (fun b : ↥(Kᶜ) => ‖b.val-a‖) :=
    (continuous_subtype_val.sub continuous_const).norm
  have constant : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro b
    by_cases beyond : r < ‖b.val-a‖
    · filter_upwards [(isOpen_lt continuous_const cont).mem_nhds beyond] with c far
      exact propext ⟨fun h => False.elim (not_lt_of_ge (le_of_lt far) h.1),
        fun h => False.elim (not_lt_of_ge beyond.le h.1)⟩
    have disk : b.val ∈ ball a (2*r) := by rw [mem_ball,dist_eq_norm]; linarith
    have step := (continuous_subtype_val.tendsto b).eventually
      (localBranch (a := a) closed (b := b.val) (by
        rintro (i|i)
        · exact b.property i
        · exact i disk))
    rcases (not_lt.mp beyond).eq_or_lt with eq|lt
    · have no := absent b.val b.property eq
      filter_upwards [step] with c e
      exact propext ⟨fun h => False.elim (no (e.mp h.2)),fun h => False.elim (no h.2)⟩
    filter_upwards [step,(isOpen_lt cont continuous_const).mem_nhds lt] with c e hc
    exact propext ⟨fun h => ⟨lt,e.mp h.2⟩,fun h => ⟨hc,e.mpr h.2⟩⟩
  have start : P ⟨a,outside⟩ := by
    refine ⟨by simpa using pos,univ,fun z => z-a,isOpen_univ,subset_univ _,
      differentiableOn_id.sub (differentiableOn_const _),fun _ _ => sq _⟩
  obtain ⟨R,encloses⟩ := compact.isBounded.subset_closedBall a
  let z := a + ((max r R + 1 : ℝ) : ℂ)
  have far : ‖z-a‖ = max r R + 1 := by
    have positive : 0 < max r R := lt_max_of_lt_left pos
    unfold z
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have out : z ∉ K := by
    intro h
    have le := mem_closedBall.mp (encloses h)
    rw [dist_eq_norm,far] at le
    linarith [le_max_right r R]
  letI := isPreconnected_iff_preconnectedSpace.mp connected.isPreconnected
  have notFar : ‖z-a‖ < r :=
    ((constant.apply_eq_of_preconnectedSpace ⟨a,outside⟩ ⟨z,out⟩).mp start).1
  linarith [le_max_left r R]

lemma exterior (a : ℂ) (pos : 0 < r) : IsPreconnected (ball a r)ᶜ := by
  have trans : (fun z => z+a) '' (ball (0:ℂ) r)ᶜ = (ball a r)ᶜ := by
    ext z
    constructor
    · rintro ⟨w,i,rfl⟩
      simpa [mem_ball,dist_eq_norm] using i
    intro i
    exact ⟨z-a,by simpa [mem_ball,dist_eq_norm] using i,sub_add_cancel _ _⟩
  rw [← trans]
  exact (Separation.outsideConnected pos).isPreconnected.image _
    (continuous_id.add continuous_const).continuousOn

lemma shortRoot {u d h : ℂ} (sq : h^2 = u*(u-d)) (far : ‖d‖ < ‖u‖)
    (le : ‖u-h‖ ≤ ‖u+h‖) : ‖u-h‖ ≤ ‖d‖ ∧ ‖u-h‖ < ‖u+h‖ := by
  have triangle := norm_add_le (u-h) (u+h)
  rw [show u-h+(u+h) = 2*u by ring,norm_mul,Complex.norm_ofNat] at triangle
  have wide : ‖u‖ ≤ ‖u+h‖ := by linarith
  have product : ‖u-h‖ * ‖u+h‖ = ‖d‖ * ‖u‖ := by
    rw [← norm_mul,mul_comm,← sq_sub_sq,sq,show u^2-u*(u-d) = d*u by ring,norm_mul]
  have small : ‖u-h‖ ≤ ‖d‖ := by
    apply le_of_mul_le_mul_right _ ((norm_nonneg d).trans_lt far)
    exact (mul_le_mul_of_nonneg_left wide (norm_nonneg _)).trans product.le
  exact ⟨small,small.trans_lt (far.trans_le wide)⟩

/-- Use the branch with H(z) close to z−a at infinity. -/
lemma normalized (compact : IsCompact K) (connected : IsConnected Kᶜ)
    (outside : a ∉ K) (pos : 0 < r) :
    ∃ (d : ℂ) (V : Set ℂ) (H : ℂ → ℂ), ‖d‖ = r ∧ IsOpen V ∧ K ⊆ V ∧
      DifferentiableOn ℂ H V ∧ ∀ z ∈ K, (H z)^2 = (z-a)*(z-a-d) ∧
        (2*r ≤ ‖z-a‖ → ‖z-a-H z‖ ≤ r) := by
  obtain ⟨b,_,radius,V,H,openSet,contains,holomorphic,sq⟩ := moveToCircle compact connected outside pos
  let D := (ball a (2*r))ᶜ
  have covers : D ⊆ V := subset_union_right.trans contains
  have rel (z) (member : z ∈ V) : (H z)^2 = (z-a)*(z-a-(b-a)) := by
    rw [sq z member]
    ring
  have far (z) (member : z ∈ D) : ‖b-a‖ < ‖z-a‖ := by
    simp only [D,mem_compl_iff,mem_ball,dist_eq_norm,not_lt] at member
    linarith
  -- The two distances cannot tie in D. Their order is constant there.
  by_cases le : ∀ z ∈ D, ‖z-a-H z‖ ≤ ‖z-a+H z‖
  · refine ⟨b-a,V,H,radius,openSet,subset_union_left.trans contains,holomorphic,fun z member =>
      ⟨rel z (contains (.inl member)),fun i => ?_⟩⟩
    have m : z ∈ D := by simpa [D,mem_ball,dist_eq_norm] using i
    exact (shortRoot (rel z (covers m)) (far z m) (le z m)).1.trans radius.le
  push Not at le
  obtain ⟨x,hx,lt⟩ := le
  have cont := holomorphic.continuousOn.mono covers
  have u : ContinuousOn (fun z => z-a) D := continuousOn_id.sub continuousOn_const
  refine ⟨b-a,V,fun z => -H z,radius,openSet,subset_union_left.trans contains,holomorphic.neg,fun z member => ?_⟩
  have rel' : (-H z)^2 = (z-a)*(z-a-(b-a)) := by
    rw [neg_sq,rel z (contains (.inl member))]
  refine ⟨rel',fun i => ?_⟩
  have m : z ∈ D := by simpa [D,mem_ball,dist_eq_norm] using i
  suffices le : ‖z-a- -H z‖ ≤ ‖z-a+ -H z‖ from
    (shortRoot rel' (far z m) le).1.trans radius.le
  rw [sub_neg_eq_add,← sub_eq_add_neg]
  by_contra! fail
  obtain ⟨w,member,e⟩ := (exterior a (by positivity : 0 < 2*r)).intermediate_value₂ hx m
    (u.add cont).norm (u.sub cont).norm lt.le fail.le
  exact (shortRoot (rel w (covers member)) (far w member) e.ge).2.ne e.symm

lemma rootBound {u d h : ℂ} (sq : h^2 = u*(u-d)) (pos : 0 < ‖d‖)
    (far : 2*‖d‖ ≤ ‖u‖ → ‖u-h‖ ≤ ‖d‖) : ‖u-h‖ ≤ 5*‖d‖ := by
  by_cases le : 2*‖d‖ ≤ ‖u‖
  · linarith [far le]
  have bound : ‖h‖^2 ≤ (2*‖d‖)*(3*‖d‖) := by
    rw [← norm_pow,sq,norm_mul]
    exact mul_le_mul (by linarith) (by linarith [norm_sub_le u d]) (norm_nonneg _) (by positivity)
  have small : ‖h‖ ≤ 3*‖d‖ := by nlinarith [sq_nonneg ‖d‖]
  linarith [norm_sub_le u h]

/-- A holomorphic model of the kernel at the midpoint, matching the first
two terms in its Laurent expansion. We keep the exact quadratic identity. -/
lemma model (compact : IsCompact K) (connected : IsConnected Kᶜ)
    (outside : a ∉ K) (pos : 0 < r) :
    ∃ (d : ℂ) (V : Set ℂ) (F : ℂ → ℂ), ‖d‖ = r ∧ IsOpen V ∧ K ⊆ V ∧
      DifferentiableOn ℂ F V ∧ ∀ z ∈ K,
        (z-a)*F z = (1+d*F z/4)^2 ∧ ‖F z‖*r ≤ 44 ∧
        (2*r ≤ ‖z-a‖ → ‖z-a‖*‖F z‖ ≤ 4) := by
  obtain ⟨d,V,H,radius,openSet,covers,holomorphic,prop⟩ := normalized compact connected outside pos
  have nonzero : d ≠ 0 := norm_pos_iff.mp (radius.symm ▸ pos)
  -- Rationalizing u−H gives u·(2q−1) = d·q² for u = z−a.
  let q (z : ℂ) := (z-a-H z)/d
  let F (z : ℂ) := 4*(2*q z-1)/d
  have qhol : DifferentiableOn ℂ q V :=
    (((differentiableOn_id.sub (differentiableOn_const _)).sub holomorphic).div_const d)
  refine ⟨d,V,F,radius,openSet,covers,
    (((qhol.const_mul 2).sub (differentiableOn_const _)).const_mul 4).div_const d,?_⟩
  intro z member
  obtain ⟨rel,far⟩ := prop z member
  have eq : (z-a)*F z = 4*q z^2 := by
    unfold F q
    field_simp
    linear_combination -rel
  refine ⟨eq.trans ?_,?_,?_⟩
  · unfold F
    field_simp
    ring
  · have small : ‖q z‖ ≤ 5 := by
      unfold q
      rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr nonzero)]
      exact rootBound rel (norm_pos_iff.mpr nonzero) (by rw [radius]; exact far)
    unfold F
    rw [norm_div,radius,div_mul_cancel₀ _ pos.ne',norm_mul,Complex.norm_ofNat]
    have triangle := norm_sub_le (2*q z) 1
    rw [norm_mul,Complex.norm_ofNat,norm_one] at triangle
    linarith
  · intro i
    have small : ‖q z‖ ≤ 1 := by
      unfold q
      rw [norm_div,radius,div_le_iff₀ pos,one_mul]
      exact far i
    rw [← norm_mul,eq,norm_mul,Complex.norm_ofNat,norm_pow]
    nlinarith [norm_nonneg (q z)]

lemma correctionBound {f c : ℂ} (pos : 0 < r) (size : ‖f‖*r ≤ 44) (near : ‖c‖ ≤ 2*r) :
    ‖f - c*f^2‖*r ≤ 4000 := by
  have second : ‖c*f^2‖*r ≤ 2*44^2 := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ 2*r*‖f‖^2*r := by gcongr
      _ = 2*(‖f‖*r)^2 := by ring
      _ ≤ _ := by gcongr
  linarith [mul_le_mul_of_nonneg_right (norm_sub_le f (c*f^2)) pos.le]

lemma errorBound {f c v β : ℂ} (pos : 0 < r) (size : ‖f‖*r ≤ 44)
    (near : ‖c‖ ≤ 2*r) (quadratic : ‖β‖ ≤ r^2)
    (far : 4*r < ‖v‖) (decay : ‖v‖*‖f‖ ≤ 8) (identity : v*f = 1+c*f+β*f^2) :
    ‖v⁻¹ - (f - c*f^2)‖ * ‖v‖^3 ≤ 6000*r^2 := by
  have nz : v ≠ 0 := norm_pos_iff.mp (by linarith)
  -- Subtracting c·f² cancels the linear error in v·f.
  have exactError : v * (v⁻¹ - (f - c*f^2)) = (c^2 - β + c*β*f)*f^2 := by
    rw [mul_sub,mul_inv_cancel₀ nz]
    linear_combination (c*f-1)*identity
  have small : ‖c^2 - β‖ ≤ 5*r^2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow]
    calc
      _ ≤ (2*r)^2+r^2 := by gcongr
      _ = _ := by ring
  have cubic : ‖c*β*f‖ ≤ 88*r^2 := by
    rw [norm_mul,norm_mul]
    calc
      _ ≤ 2*r*r^2*‖f‖ := by gcongr
      _ = 2*(‖f‖*r)*r^2 := by ring
      _ ≤ 2*44*r^2 := by gcongr
      _ = _ := by ring
  have coeff : ‖c^2 - β + c*β*f‖ ≤ 93*r^2 := by
    linarith [norm_add_le (c^2 - β) (c*β*f)]
  calc
    _ = ‖v * (v⁻¹ - (f - c*f^2))‖ * ‖v‖^2 := by rw [norm_mul]; ring
    _ = ‖c^2 - β + c*β*f‖ * (‖v‖*‖f‖)^2 := by rw [exactError,norm_mul,norm_pow]; ring
    _ ≤ (93*r^2)*8^2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg r]

end Mergelyan

/-- Supplied lemma for Theorem B.31, p. 213. Every disc centered off K
admits a family of Cauchy kernel replacements holomorphic on a common
neighborhood of K. The family is affine in the pole w, so integrating
against a density on the disc requires only its first two moments. -/
theorem theorem_B_31_kernel {K : Set ℂ} {a : ℂ} {r : ℝ}
    (compact : IsCompact K) (connected : IsConnected Kᶜ) (outside : a ∉ K) (pos : 0 < r) :
    ∃ (m : ℂ) (V : Set ℂ) (F : ℂ → ℂ), ‖m-a‖ ≤ r ∧ IsOpen V ∧ K ⊆ V ∧
      DifferentiableOn ℂ F V ∧ ∀ w ∈ closedBall a r, ∀ z ∈ K,
        ‖F z + (w-m)*(F z)^2‖*r ≤ 4000 ∧
        (4*r < ‖z-w‖ → ‖(z-w)⁻¹ - (F z + (w-m)*(F z)^2)‖*‖z-w‖^3 ≤ 6000*r^2) := by
  obtain ⟨d,V,F,radius,openSet,covers,holomorphic,model⟩ := Mergelyan.model compact connected outside pos
  let m := a + d/2
  have midpoint : ‖m-a‖ ≤ r := by
    unfold m
    rw [add_sub_cancel_left,norm_div,Complex.norm_ofNat,radius]
    linarith
  refine ⟨m,V,F,midpoint,openSet,covers,holomorphic,?_⟩
  intro w inDisc z member
  rw [mem_closedBall,dist_eq_norm] at inDisc
  obtain ⟨eq,size,far⟩ := model z member
  have near : ‖m-w‖ ≤ 2*r := by
    rw [norm_sub_rev]
    linarith [norm_sub_le_norm_sub_add_norm_sub w a m,norm_sub_rev a m]
  rw [show F z + (w-m)*(F z)^2 = F z - (m-w)*(F z)^2 by ring]
  refine ⟨Mergelyan.correctionBound pos size near,fun distant =>
    Mergelyan.errorBound (β := d^2/16) pos size near ?_ distant ?_ ?_⟩
  · rw [norm_div,norm_pow,radius]
    norm_num
    nlinarith [sq_nonneg r]
  · have triangle := norm_sub_le_norm_sub_add_norm_sub z a w
    rw [norm_sub_rev a w] at triangle
    have decay := far (by linarith)
    linarith [mul_le_mul_of_nonneg_right
      (show ‖z-w‖ ≤ 2*‖z-a‖ by linarith) (norm_nonneg (F z))]
  · unfold m
    linear_combination eq

abbrev MergelyanKernelEstimate := @theorem_B_31_kernel

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
