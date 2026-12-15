import Zorich.MathematicalAnalysis1.Chapter08.Legendre

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff
variable {m n : ℕ}

-- 517:12-32 Sampling each row at a distinct nearby point preserves nonsingularity, by continuity on a finite product.
theorem exercise_8_5_4_a {E : Type} [MetricSpace E] (A : E → Matrix (Fin n) (Fin n) ℝ) (x : E) (c : ContinuousAt A x)
    (d : (A x).det ≠ 0) : ∃ δ : ℝ, 0<δ ∧ ∀ u : Fin n → E, (∀ i, dist (u i) x < δ) →
      (Matrix.of fun i j => A (u i) i j).det ≠ 0 := by
  let B := fun u : Fin n → E => Matrix.of fun i j => A (u i) i j
  have h : ContinuousAt B (fun _ => x) := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    by
      change ContinuousAt (fun u : Fin n → E => A (u i) i j) (fun _ => x)
      exact ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp c)).comp_of_eq (continuous_apply i).continuousAt rfl
  obtain ⟨δ,hδ,e⟩ := Metric.eventually_nhds_iff.mp ((continuous_id.matrix_det.continuousAt.comp h).eventually_ne d)
  exact ⟨δ,hδ,fun u hu => e ((dist_pi_lt_iff hδ).mpr hu)⟩

-- 517:33-44 Apply the scalar mean-value theorem separately along the fibre. Injectivity of every mixed-row map kills the common displacement.
theorem exercise_8_5_4_b (F : Fin n → Point n → ℝ) (x h : Point n)
    (d : ∀ i, ∀ t ∈ Icc 0 1, DifferentiableAt ℝ (F i) (chord x h t))
    (u : ∀ t : Fin n → ℝ, (∀ i, t i ∈ Ioo 0 1) → Function.Injective
      (fun v : Point n => fun i => fderiv ℝ (F i) (chord x h (t i)) v))
    (z : ∀ i, F i (x+h)=F i x) : (∃ t : Fin n → ℝ, ∀ i, t i ∈ Ioo 0 1 ∧ fderiv ℝ (F i) (chord x h (t i)) h = 0) ∧ h=0 := by
  have e (i) : ∃ t ∈ Ioo 0 1, fderiv ℝ (F i) (chord x h t) h=0 := by
    obtain ⟨t,ht,_,k⟩ := theorem_8_4_1 (G := univ) (x := x) (h := h) (f := F i) (fun _ _ => trivial)
      (by rintro _ ⟨v,hv,rfl⟩; exact (d i v hv).continuousAt.continuousWithinAt) (fun v hv => d i v (Ioo_subset_Icc_self hv))
    exact ⟨t,ht,by rw [← k,z,sub_self]⟩
  choose t ht k using e
  exact ⟨⟨t,fun i => ⟨ht i,k i⟩⟩,u t ht (by funext i; simp [k])⟩

-- 517:45-47 The endpoint needs only continuity. Every row mean point belongs to the open ball.
theorem exercise_8_5_4_c (F : Fin n → Point n → ℝ) (x : Point n) (r : ℝ) (hr : 0<r)
    (z : ∀ i, F i x=0) (c : ∀ i, ContinuousOn (F i) (closedBall x r))
    (d : ∀ i, ∀ y ∈ ball x r, DifferentiableAt ℝ (F i) y)
    (u : ∀ a : Fin n → Point n, (∀ i, a i ∈ ball x r) → Function.Injective
      (fun v : Point n => fun i => fderiv ℝ (F i) (a i) v)) : ∀ y ∈ sphere x r, ¬∀ i, F i y=0 := by
  intro y hy e
  have h : ‖y-x‖ = r := by rw [← dist_eq_norm];exact mem_sphere.mp hy
  have m (t : ℝ) (ht : 0 ≤ t) : dist (chord x (y-x) t) x=t*r := by
    simp [chord,dist_eq_norm,norm_smul,h,abs_of_nonneg ht]
  have l (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : chord x (y-x) t ∈ ball x r := by
    rw [mem_ball,m t ht.1.le];exact mul_lt_of_lt_one_left hr ht.2
  have k (i) : ∃ w ∈ ball x r, fderiv ℝ (F i) w (y-x)=0 := by
    obtain ⟨t,ht,_,v⟩ := theorem_8_4_1 (x := x) (h := y-x) (G := univ) (f := F i) (fun _ _ => trivial)
      ((c i).mono (by rintro _ ⟨s,hs,rfl⟩; rw [mem_closedBall,m s hs.1];exact mul_le_of_le_one_left hr.le hs.2))
      (fun t ht => d i _ (l t ht))
    exact ⟨_,l t ht,by rw [← v,show x+(y-x)=y by abel,z,e,sub_zero]⟩
  choose w hw b using k
  have v : y-x=0 := u w hw (by funext i;simp [b])
  rw [v,norm_zero] at h; exact hr.ne h

-- 517:48-50 A nonempty compact sphere disjoint from the zero set has strictly positive minimum squared residual.
theorem exercise_8_5_4_d (F : Point n → Point n) (x : Point n) (r : ℝ) (h : (sphere x r).Nonempty)
    (c : ContinuousOn F (sphere x r)) (u : ∀ y ∈ sphere x r, F y≠0) :
    ∃ μ : ℝ, 0<μ ∧ IsLeast ((fun y => ‖F y‖^2) '' sphere x r) μ := by
  obtain ⟨y,hy,k⟩ := (isCompact_sphere x r).exists_isMinOn h (c.norm.pow 2)
  exact ⟨_,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (u y hy)),⟨⟨y,hy,rfl⟩,by rintro _ ⟨z,hz,rfl⟩; exact k hz⟩⟩

-- 517:51-61 Continuity on a closed product neighborhood preserves half the residual gap simultaneously on the sphere and at the center.
theorem exercise_8_5_4_e (g : Point m × Point n → ℝ) (x : Point m) (y : Point n) (r R μ : ℝ) (a : 0<R) (b : 0<r) (k : 0<μ)
    (c : ContinuousOn g (closedBall x R ×ˢ closedBall y r)) (h : g (x,y)=0) (l : ∀ v ∈ sphere y r, μ ≤ g (x,v)) :
    ∀ᶠ u in 𝓝 x, g (u,y)<μ/2 ∧ ∀ v ∈ sphere y r, μ/2 ≤ g (u,v) := by
  obtain ⟨δ,d,s⟩ := Metric.uniformContinuousOn_iff.mp (((isCompact_closedBall x R).prod (isCompact_closedBall y r)).uniformContinuousOn_of_continuous c) (μ/2) (by positivity)
  filter_upwards [ball_mem_nhds x d,closedBall_mem_nhds x a] with u hu hx
  have e (v) (hv : v ∈ closedBall y r) : |g (u,v)-g (x,v)| < μ/2 := by
    rw [← Real.dist_eq]; exact s (x := (u,v)) (y := (x,v)) ⟨hx,hv⟩ ⟨mem_closedBall_self a.le,hv⟩ (by simpa [Prod.dist_eq] using mem_ball.mp hu)
  constructor
  · linarith [(abs_lt.mp (e _ (mem_closedBall_self b.le))).2]
  · intro v hv; linarith [(abs_lt.mp (e v (sphere_subset_closedBall hv))).1,l v hv]

-- 517:62-67 A boundary gap forces an interior minimizer. Test stationarity along a preimage of the residual to prove that the minimum is zero.
theorem exercise_8_5_4_f (F : Point n → Point n) (y : Point n) (r : ℝ) (a : 0<r) (c : ContinuousOn F (closedBall y r))
    (d : ∀ u ∈ ball y r, DifferentiableAt ℝ F u ∧ (fderiv ℝ F u).IsInvertible)
    (h : ∀ v ∈ sphere y r, ‖F y‖^2 < ‖F v‖^2) : ∃ u ∈ ball y r, F u=0 := by
  obtain ⟨u,hu,s⟩ := (isCompact_closedBall y r).exists_isMinOn ⟨y,mem_closedBall_self a.le⟩ (c.norm.pow 2)
  have l : u ∈ ball y r := (mem_closedBall.mp hu).lt_of_ne fun e => not_lt_of_ge (s (mem_closedBall_self a.le)) (h _ (mem_sphere.mpr e))
  obtain ⟨v,t⟩ := (d u l).2.surjective (F u)
  have z : HasFDerivAt F (fderiv ℝ F u) (chord u v 0) := by simpa [chord] using (d u l).1.hasFDerivAt
  have k := z.comp_hasDerivAt 0 (chord_deriv u v 0)
  have j : IsLocalMin (fun z => ‖F (chord u v z)‖^2) 0 := by
    filter_upwards [(chord_deriv u v 0).continuousAt.eventually (isOpen_ball.eventually_mem (by simpa [chord] using l : chord u v 0 ∈ ball y r))] with z hz
    simpa [chord] using s (ball_subset_closedBall hz)
  have e := j.hasDerivAt_eq_zero k.norm_sq
  rw [t] at e; exact ⟨u,l,by simpa [chord,real_inner_self_eq_norm_sq] using e⟩

section Mixed
variable {K : Set (Point m × Point n)} {F : Point m × Point n → Point n} {g : Point m → Point n} {x : Point m}
  {A : (Fin n → Point m × Point n) → Point m →L[ℝ] Point n}
  {B : (Fin n → Point m × Point n) → Point n →L[ℝ] Point n}

def samples (K : Set (Point m × Point n)) := {q : Fin n → Point m × Point n | ∀ i, q i∈K}

private lemma blockInverse (T : Point n →L[ℝ] Point n) (h : T.IsInvertible) : Ring.inverse T=T.inverse := by
  have e : Ring.inverse T ∘L T = .id ℝ (Point n) := Ring.inverse_mul_cancel _ ((unitEnd T).mpr h)
  apply ContinuousLinearMap.ext; intro u;simpa [h.self_apply_inverse] using DFunLike.congr_fun e (T.inverse u)

private lemma mixedContinuous (a : ContinuousOn A (samples K)) (b : ContinuousOn B (samples K))
    (i : ∀ q ∈ samples K, (B q).IsInvertible) : ContinuousOn (fun q => -(B q).inverse ∘L A q) (samples K) := by
  have h : ContinuousOn (fun q => Ring.inverse (B q)) (samples K) := by
    intro q hq
    have j : ContinuousAt Ring.inverse (B q) := by
      obtain ⟨u,e⟩ := (unitEnd _).mpr (i q hq)
      rw [← e]; exact NormedRing.inverse_continuousAt u
    exact j.comp_continuousWithinAt (b q hq)
  exact (h.neg.clm_comp a).congr (fun q hq => by simp [blockInverse _ (i q hq)])

-- 517:68-518:10 Sample each row on the joint segment; the two block fields encode exactly those rows.
theorem p517_l68 (v : Convex ℝ K) (d : ∀ z ∈ K, DifferentiableAt ℝ F z)
    (r : ∀ q ∈ samples K, ∀ h k i, (A q h+B q k) i=fderiv ℝ F (q i) (h,k) i)
    (j : ∀ q ∈ samples K, (B q).IsInvertible) (w : ∀ᶠ y in 𝓝 x, (y,g y)∈K ∧ F (y,g y)=0) :
    ∀ᶠ y in 𝓝 x, ∃ q ∈ samples K, g y-g x= (-(B q).inverse ∘L A q) (y-x) ∧
      ∀ i, dist (q i) (x,g x) ≤ dist (y,g y) (x,g x) := by
  obtain ⟨hx,zx⟩ := w.self_of_nhds
  filter_upwards [w] with y hy
  let h := (y,g y)-(x,g x)
  let z := fun t : ℝ => (x,g x)+t • h
  have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : z t ∈ K := by
    have e : z t=(1-t) • (x,g x)+t • (y,g y) := by unfold z h;module
    rw [e];exact v hx hy.1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have row (i : Fin n) : ∃ t ∈ Ioo (0:ℝ) 1, fderiv ℝ F (z t) h i=0 := by
    have a (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (fun s => F (z s) i) (fderiv ℝ F (z t) h i) t := by
      have b : HasDerivAt z h t := by simpa [z] using ((hasDerivAt_id' t).smul_const h).const_add (x,g x)
      exact ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (F (z t)) i).comp _ (d _ (mem t ht)).hasFDerivAt).comp_hasDerivAt t b
    obtain ⟨t,ht,e⟩ := unitMean a
    exact ⟨t,ht,by simpa [z,h,hy.2,zx] using e.symm⟩
  choose t ht e using row
  let q := fun i => z (t i)
  have hq : q∈samples K := fun i => mem _ (Ioo_subset_Icc_self (ht i))
  refine ⟨q,hq,?_,?_⟩
  · have u : A q (y-x)+B q (g y-g x)=0 := by ext i;rw [r q hq];exact e i
    change g y-g x = -((B q).inverse (A q (y-x)))
    rw [← map_neg,eq_comm,(j q hq).inverse_apply_eq]
    exact (eq_neg_of_add_eq_zero_right u).symm
  · intro i; simp only [q,z,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (ht i).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (ht i).2.le

-- 517:68-518:10 The compact subbox bounds the inverse products before we know that the branch is continuous.
theorem exercise_8_5_4_g (k : IsCompact K) (a : ContinuousOn A (samples K)) (b : ContinuousOn B (samples K))
    (j : ∀ q ∈ samples K, (B q).IsInvertible) (r : ∀ᶠ y in 𝓝 x, ∃ q ∈ samples K,
      g y-g x= (-(B q).inverse ∘L A q) (y-x) ∧ ∀ i, dist (q i) (x,g x) ≤ dist (y,g y) (x,g x)) :
    ContinuousAt g x := by
  let M := fun q => -(B q).inverse ∘L A q
  have h : IsCompact (samples K) := isCompact_pi_infinite (s := fun _ => K) (fun _ => k)
  obtain ⟨q,hq,_⟩ := r.self_of_nhds
  obtain ⟨p,_,e⟩ := h.exists_isMaxOn ⟨q,hq⟩ (mixedContinuous a b j).norm
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have l : Tendsto (fun y => ‖M p‖*‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (fun y => ‖M p‖*‖y-x‖) by fun_prop).tendsto x
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [r] with y hy
  obtain ⟨q,hq,u,_⟩ := hy
  rw [u]; exact ((M q).le_opNorm _).trans (mul_le_mul_of_nonneg_right (e hq) (norm_nonneg _))

-- 518:11-23 The row points now coalesce and the operator-norm error times the displacement is little-oh.
theorem exercise_8_5_4_h (k : IsCompact K) (a : ContinuousOn A (samples K)) (b : ContinuousOn B (samples K))
    (j : ∀ q ∈ samples K, (B q).IsInvertible) (z : (x,g x) ∈ K)
    (r : ∀ᶠ y in 𝓝 x, ∃ q ∈ samples K, g y-g x= (-(B q).inverse ∘L A q) (y-x) ∧
      ∀ i, dist (q i) (x,g x) ≤ dist (y,g y) (x,g x)) :
    let p := fun _ : Fin n => (x,g x)
    HasFDerivAt g (-(B p).inverse ∘L A p) x := by
  intro p
  let M := fun q => -(B q).inverse ∘L A q
  have c := exercise_8_5_4_g k a b j r
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hd,v⟩ := Metric.continuousWithinAt_iff.mp (mixedContinuous a b j p (fun _ => z)) ε he
  filter_upwards [r,(tendsto_id.prodMk_nhds c.tendsto).eventually (ball_mem_nhds _ hd)] with y hy ey
  obtain ⟨q,hq,e,s⟩ := hy
  have h : dist q p<δ := (dist_pi_lt_iff hd).mpr (fun i => lt_of_le_of_lt (s i) (mem_ball.mp ey))
  have l : ‖M q-M p‖<ε := by rw [← dist_eq_norm];exact v hq h
  rw [e,← ContinuousLinearMap.sub_apply]
  exact ((M q-M p).le_opNorm _).trans (mul_le_mul_of_nonneg_right l.le (norm_nonneg _))

end Mixed

-- 518:12-23 On a differentiable graph the chain rule identifies the common-row limit with the two actual blocks.
theorem p518_l12 (F : Point m × Point n → Point n) (g : Point m → Point n) (x : Point m)
    (h : DifferentiableAt ℝ F (x,g x)) (d : DifferentiableAt ℝ g x) (r : ∀ᶠ u in 𝓝 x, F (u,g u)=0)
    (i : (dy F (x,g x)).IsInvertible) : fderiv ℝ g x = -(dy F (x,g x)).inverse ∘L dx F (x,g x) := by
  apply ContinuousLinearMap.ext; intro v; have e := DFunLike.congr_fun (p513_l53 F g x h d r) v
  simp only [add_apply,comp_apply,zero_apply] at e
  change _ = -((dy F (x,g x)).inverse (dx F (x,g x) v))
  rw [← map_neg,eq_comm,i.inverse_apply_eq]; exact (eq_neg_of_add_eq_zero_right e).symm

-- 518:24-28 Hold the omitted coordinate fixed in each factor; the successive derivative ratios require three nonzero partials.
theorem exercise_8_5_5_a (A B C : ℝ) (a : A≠0) (b : B≠0) (c : C≠0) : (-B/C)*(-A/B)*(-C/A) = -1 := by field_simp

-- 518:29-33 For PV=cT use Tᵥ, Vₚ, Pₜ respectively, evaluated at the same positive state.
theorem exercise_8_5_5_b (P V T : ℝ) (p : 0<P) (v : 0<V) (t : 0<T) : (T/V)*(-V/P)*(P/T) = -1 := by field_simp

-- 518:34-35 The derivative product for a cyclic permutation of m coordinates is (−1)^m, all other variables held fixed.
theorem exercise_8_5_5_c (A : Fin m → ℝ) (h : ∀ i, A i≠0) (σ : Equiv.Perm (Fin m)) :
    (∏ i, -A (σ i)/A i)=(-1:ℝ)^m := by
  simp_rw [show ∀ i, -A (σ i) = (-1:ℝ)*A (σ i) from fun i => (neg_one_mul _).symm]; rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Equiv.prod_comp σ A]
  simp [Finset.prod_ne_zero_iff.mpr (fun i _ => h i)]

-- 518:36-38 The scalar implicit theorem applies at any simple real root.
theorem exercise_8_5_6 (c : Fin n → ℝ) (r : ℝ) : let P := fun z : (Fin n → ℝ) × ℝ => z.2^n + ∑ i, z.1 i * z.2^(n-1-i.val)
    P (c,r) = 0 → dy P (c,r) 1 ≠ 0 → ∃ g : (Fin n → ℝ) → ℝ, g c=r ∧ ContDiffAt ℝ ∞ g c ∧
    ∀ᶠ u in 𝓝 c, P (u,g u)=0 := by
  intro P z d
  have k : ContDiffAt ℝ ∞ P (c,r) := by unfold P; fun_prop
  have i := scalarUnit _ d
  exact ⟨k.implicitFunction (by simp) i,k.implicitFunction_apply_self (by simp) i,
    k.contDiffAt_implicitFunction (by simp) i,(k.eventually_apply_implicitFunction (by simp) i).mono fun _ h => h.trans z⟩

-- 518:36-38 Distinct full root lists over ℝ or ℂ give one local smooth coefficient branch at every listed root.
theorem exercise_8_5_6_distinct {𝕜 : Type} [RCLike 𝕜] (c r : Fin n → 𝕜) (inj : Function.Injective r) :
    let P := fun z : (Fin n → 𝕜) × 𝕜 => z.2^n + ∑ i, z.1 i*z.2^(n-1-i.val)
    (∀ y, P (c,y)=∏ i, (y-r i)) → ∀ i, ∃ g : (Fin n → 𝕜) → 𝕜,
      g c=r i ∧ ContDiffAt 𝕜 ∞ g c ∧ ∀ᶠ u in 𝓝 c, P (u,g u)=0 := by
  intro P fac i
  let S := Finset.univ.erase i
  let D := fderiv 𝕜 P (c,r i) ∘L .inr 𝕜 (Fin n → 𝕜) 𝕜
  have f : (fun y => P (c,y)) = fun y => (y-r i)*∏ j ∈ S, (y-r j) := by
    funext y;rw [fac];exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have z : P (c,r i)=0 := by simpa using congrFun f (r i)
  have h : ContDiffAt 𝕜 ∞ P (c,r i) := by unfold P; fun_prop
  have q : HasDerivAt (fun y => P (c,y)) (D 1) (r i) := by
    simpa [D,Function.comp_def] using (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (r i)
      ((hasDerivAt_const (r i) c).prodMk (hasDerivAt_id' (r i)))
  have d : HasDerivAt (fun y => P (c,y)) (∏ j ∈ S, (r i-r j)) (r i) := by
    rw [f]
    have a := HasDerivAt.fun_finsetProd (u := S) (f := fun j y => y-r j) (f' := fun _ => 1)
      (fun j _ => (hasDerivAt_id' (r i)).sub_const (r j))
    simpa [Pi.mul_def] using ((hasDerivAt_id' (r i)).sub_const (r i)).mul a
  have nz : D 1 ≠ 0 := by
    rw [q.unique d];apply Finset.prod_ne_zero_iff.mpr
    exact fun j hj => sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hj).1 (inj e).symm)
  have unit : D.IsInvertible := by
    have e (x : 𝕜) : D x=x*D 1 := by simpa using D.map_smul x 1
    apply IsInvertible.of_inverse (g := (D 1)⁻¹ • ContinuousLinearMap.id 𝕜 𝕜) <;>
      ext x <;> simp only [comp_apply,smul_apply,id_apply,smul_eq_mul] <;> rw [e] <;> field_simp
  exact ⟨_,h.implicitFunction_apply_self (by simp) unit,h.contDiffAt_implicitFunction (by simp) unit,
    (h.eventually_apply_implicitFunction (by simp) unit).mono fun _ a => a.trans z⟩

abbrev SimpleCoefficientBranches := @exercise_8_5_6_distinct
abbrev MixedRows := @exercise_8_5_4_a
abbrev RowwiseUniqueness := @exercise_8_5_4_b
abbrev RootFreeSphere := @exercise_8_5_4_c
abbrev BoundaryMinimum := @exercise_8_5_4_d
abbrev BoundaryGap := @exercise_8_5_4_e
abbrev InteriorResidualZero := @exercise_8_5_4_f
abbrev JointRowDisplacement := @p517_l68
abbrev BoundedInverseProducts := @exercise_8_5_4_g
abbrev MixedBranchDerivative := @exercise_8_5_4_h
abbrev BranchDerivative := @p518_l12
abbrev ImplicitCycle := @exercise_8_5_5_a
abbrev ClapeyronCycle := @exercise_8_5_5_b
abbrev PermutedCycle := @exercise_8_5_5_c
abbrev SimpleRootDependence := @exercise_8_5_6

end
end Zorich.MathematicalAnalysis1.Chapter08
