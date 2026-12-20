import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Paths
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Filter Complex Metric MeasureTheory
open scoped Topology Real Interval

-- Keep the trace even for a zero linear combination. Cancellation of
-- integrals does not authorize evaluating singular data along a path.
structure Contour where
  K : Set ℂ
  compact : IsCompact K
  J : (ℂ → ℂ) → ℂ
  sub : ∀ {f g}, ContinuousOn f K → ContinuousOn g K →
    J (fun w => f w - g w) = J f - J g
  scale : ∀ (c : ℂ) (f), J (fun w => c * f w) = c * J f
  estimate : ∃ L > (0 : ℝ), ∀ (f : ℂ → ℂ) (M : ℝ), 0 ≤ M →
    (∀ w ∈ K, ‖f w‖ ≤ M) → ‖J f‖ ≤ L * M
  exactForm : ∀ (F f : ℂ → ℂ), ContinuousOn f K →
    (∀ w ∈ K, HasDerivAt F (f w) w) → J f = 0

private lemma fundamental {γ : ℝ → ℂ} {a b} (h : Pieces γ a b)
    (c : ContinuousOn γ (Icc a b)) (F f : ℂ → ℂ)
    (cf : ContinuousOn (fun t => f (γ t)) (Icc a b))
    (d : ∀ t ∈ Icc a b, HasDerivAt F (f (γ t)) (γ t)) :
    (∫ t in a..b, f (γ t) * deriv γ t) = F (γ b) - F (γ a) := by
  induction h with
  | @arc a b ab v cv nz dv =>
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F ∘ γ) ab.le
      (fun t ht => (d t ht).continuousAt.comp_continuousWithinAt (c t ht)) ?_
      ((Pieces.arc ab v cv nz dv).velocity.continuousOn_mul (by rwa [uIcc_of_le ab.le]))
    intro t ht
    simpa only [(dv t ht).deriv, smul_eq_mul, mul_comm] using
      (d t (Ioo_subset_Icc_self ht)).scomp t (dv t ht)
  | @cut a t b at' tb l r il ir =>
    have L : Icc a t ⊆ Icc a b := Icc_subset_Icc_right tb.le
    have R : Icc t b ⊆ Icc a b := Icc_subset_Icc_left at'.le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (l.velocity.continuousOn_mul (g := fun u => f (γ u))
        (by rw [uIcc_of_le at'.le]; exact cf.mono L))
      (r.velocity.continuousOn_mul (by rw [uIcc_of_le tb.le]; exact cf.mono R)),
      il (c.mono L) (cf.mono L) (fun x hx => d x (L hx)),
      ir (c.mono R) (cf.mono R) (fun x hx => d x (R hx))]
    ring

def loop (P : RegularPath) (e : ClosedPath P) : Contour where
  K := Trace P
  compact := isCompact_Icc.image_of_continuousOn P.cont
  J := LineIntegral P
  sub := by
    intro f g hf hg
    simp only [LineIntegral,p204_l26,sub_mul]
    exact intervalIntegral.integral_sub (p204_l37 P hf) (p204_l37 P hg)
  scale := by
    intro c f
    simp only [LineIntegral,p204_l26,mul_assoc,intervalIntegral.integral_const_mul]
  estimate := by
    let l := ∫ t in P.a..P.b, ‖deriv P.γ t‖
    refine ⟨|l| + 1, by positivity, fun f M hM b => ?_⟩
    have h := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun t => f (P.γ t) * deriv P.γ t) P.ab.le
      (Eventually.of_forall fun t ht => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (b _ ⟨t,Ioc_subset_Icc_self ht,rfl⟩) (norm_nonneg _))
      (P.pieces.velocity.norm.const_mul M)
    rw [intervalIntegral.integral_const_mul, mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((le_abs_self l).trans (by linarith)) hM)
  exactForm := by
    intro F f cf d
    rw [LineIntegral,p204_l26, fundamental P.pieces P.cont F f
      (cf.comp P.cont (mapsTo_image _ _)) (fun t ht => d _ ⟨t,ht,rfl⟩), show P.γ P.a = P.γ P.b from e,
      sub_self]

namespace Contour
variable (A B : Contour)

def index (z : ℂ) := period⁻¹ * A.J (fun w => (w-z)⁻¹)

lemma zero : A.J (fun _ => 0) = 0 := by simpa using! A.scale 0 (fun _ => 0)

lemma congr {f g} (c : ContinuousOn f A.K) (e : EqOn f g A.K) : A.J f = A.J g := by
  obtain ⟨L,_,b⟩ := A.estimate
  have h := b (fun w => f w - g w) 0 le_rfl (by intro w hw; simp [e hw])
  rwa [A.sub c (c.congr e.symm),mul_zero,norm_le_zero_iff,sub_eq_zero] at h

lemma add {f g} (c : ContinuousOn f A.K) (d : ContinuousOn g A.K) :
    A.J (fun w => f w + g w) = A.J f + A.J g := by
  simpa [sub_neg_eq_add] using (A.sub c d.neg).trans
    (congrArg (A.J f - ·) (show A.J (-g) = -A.J g by simpa using! A.scale (-1) g))

lemma sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) (c : ∀ i ∈ S, ContinuousOn (f i) A.K) :
    A.J (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, A.J (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using A.zero
  | @insert i S hi ih =>
    have d : ∀ j ∈ S, ContinuousOn (f j) A.K := fun j hj => c j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [A.add (c _ (Finset.mem_insert_self i S)) (continuousOn_finsetSum S d),ih d]

def difference (c : ℂ) : Contour where
  K := A.K ∪ B.K
  compact := A.compact.union B.compact
  J := fun f => A.J f - c * B.J f
  sub := by
    intro f g d e
    rw [A.sub (d.mono subset_union_left) (e.mono subset_union_left),
      B.sub (d.mono subset_union_right) (e.mono subset_union_right)]
    ring
  scale := by intro t f; rw [A.scale,B.scale]; ring
  estimate := by
    obtain ⟨L,l,p⟩ := A.estimate
    obtain ⟨M,m,q⟩ := B.estimate
    refine ⟨L+‖c‖*M,by positivity,fun f R h b => (norm_sub_le _ _).trans ?_⟩
    rw [norm_mul,add_mul,mul_assoc]
    exact add_le_add (p f R h fun w hw => b w (.inl hw))
      (mul_le_mul_of_nonneg_left (q f R h fun w hw => b w (.inr hw)) (norm_nonneg _))
  exactForm := by
    intro F f d h
    rw [A.exactForm F f (d.mono subset_union_left) (fun w hw => h w (.inl hw)),
      B.exactForm F f (d.mono subset_union_right) (fun w hw => h w (.inr hw)),mul_zero,sub_self]

lemma index_difference (c z : ℂ) :
    (A.difference B c).index z = A.index z - c * B.index z := by
  simp only [difference,index]; ring

def ofCycle (Γ : Cycle) : Contour where
  K := ⋃ j, Trace (Γ.path j)
  compact := isCompact_iUnion (fun j => (loop _ (Γ.closed j)).compact)
  J := fun f => ∑ j, LineIntegral (Γ.path j) f
  sub := by
    intro f g d e
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (loop _ (Γ.closed j)).sub
      (d.mono (fun _ h => mem_iUnion.mpr ⟨j,h⟩)) (e.mono (fun _ h => mem_iUnion.mpr ⟨j,h⟩))
  scale := by
    intro c f
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (loop _ (Γ.closed j)).scale c f
  estimate := by
    choose L pos b using fun j => (loop _ (Γ.closed j)).estimate
    have nn : 0 ≤ ∑ j, L j := Finset.sum_nonneg fun j _ => (pos j).le
    refine ⟨(∑ j, L j) + 1,by positivity,fun f M h e => (norm_sum_le _ _).trans ?_⟩
    rw [add_mul,Finset.sum_mul]
    exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ =>
      b j f M h (fun w hw => e w (mem_iUnion.mpr ⟨j,hw⟩))) (by positivity)
  exactForm := by
    intro F f d e
    exact Finset.sum_eq_zero fun j _ => (loop _ (Γ.closed j)).exactForm F f
      (d.mono (fun _ h => mem_iUnion.mpr ⟨j,h⟩)) (fun w hw => e w (mem_iUnion.mpr ⟨j,hw⟩))

lemma index_cycle (Γ : Cycle) (z : ℂ) : (ofCycle Γ).index z = CycleIndex Γ z := by
  simp only [index, ofCycle, CycleIndex, p205_l39, Winding, p205_l28, Finset.mul_sum]

end Contour

def circle (a : ℂ) {r : ℝ} (hr : 0 < r) : RegularPath :=
  ⟨0, 2*π, Real.two_pi_pos, circleMap a r, (continuous_circleMap _ _).continuousOn,
    .arc Real.two_pi_pos (deriv (circleMap a r))
      (by simp only [funext (deriv_circleMap a r)]; fun_prop)
      (fun _ _ => deriv_circleMap_ne_zero hr.ne') (fun t _ => (differentiable_circleMap a r t).hasDerivAt)⟩

def ringPath (a : ℂ) {r : ℝ} (hr : 0 < r) : Contour :=
  loop (circle a hr) (by simpa [ClosedPath,p205_l02,circle] using (periodic_circleMap a r).eq.symm)

variable (a : ℂ) {r : ℝ} (hr : 0 < r)

lemma ring_trace : (ringPath a hr).K = sphere a r := by
  change circleMap a r '' Icc 0 (2*π) = sphere a r
  apply Subset.antisymm
  · rintro _ ⟨t,_,rfl⟩; exact circleMap_mem_sphere _ hr.le _
  rw [← show circleMap a r '' Ioc 0 (2*π) = sphere a r by rw [image_circleMap_Ioc,abs_of_pos hr] ]
  exact image_mono Ioc_subset_Icc_self

lemma ring_integral (f : ℂ → ℂ) : (ringPath a hr).J f = ∮ w in C(a,r), f w := by
  unfold circleIntegral
  apply intervalIntegral.integral_congr
  intro t _
  exact mul_comm _ _

lemma ring_index_in {z} (h : z ∈ ball a r) : (ringPath a hr).index z = 1 := by
  rw [Contour.index,ring_integral,circleIntegral.integral_sub_inv_of_mem_ball h]
  exact inv_mul_cancel₀ period_ne

lemma ring_index_out {z} (h : z ∉ closedBall a r) : (ringPath a hr).index z = 0 := by
  have d (t) (ht : t ∈ closedBall a r) : DifferentiableAt ℂ (fun w => (w-z)⁻¹) t :=
    (differentiableAt_id.sub_const _).inv (sub_ne_zero.mpr (ne_of_mem_of_not_mem ht h))
  rw [Contour.index,ring_integral,Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
    hr.le countable_empty (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => d t (ball_subset_closedBall ht.1)),mul_zero]

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
