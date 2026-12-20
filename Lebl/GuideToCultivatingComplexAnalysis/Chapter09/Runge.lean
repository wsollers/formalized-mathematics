import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.Components
import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.Quadrature
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Punctures
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Examples

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Set Metric Filter OnePoint Chapter01 Chapter03 Chapter04 Chapter06
open scoped Topology Polynomial
variable {K U : Set ℂ} {p q : ℂ} {r : ℝ} {S : Set RiemannSphere} {f : ℂ → ℂ}
  {A : (ℂ → ℂ) → Prop}

lemma kerCont (m : p ∉ K) : ContinuousOn (kernel p) K :=
  (continuousOn_id.sub continuousOn_const).inv₀ fun z h => sub_ne_zero.mpr (show z ≠ p from fun e => m (e ▸ h))

theorem p212_l08 (k : IsCompact K) (h : 0 < r) (m : step K r p q) :
    (∀ z ∈ K, ‖(p-q)*kernel q z‖ ≤ 1/2) ∧
    TendstoUniformlyOn (fun n z => ∑ i ∈ Finset.range n, kernel q z*((p-q)*kernel q z)^i)
      (kernel p) atTop K := by
  have t : q ∉ K := m.2.2 (mem_ball_self (by positivity))
  have u (z) (hz : z ∈ K) : ‖(p-q)*kernel q z‖ ≤ 1/2 := by
    have l : 2*r ≤ dist z q := le_of_not_gt fun b => m.2.2 (mem_ball.mpr b) hz
    rw [kernel,norm_mul,norm_inv,← div_eq_mul_inv,← dist_eq_norm,← dist_eq_norm]
    exact (div_le_iff₀ (by linarith : 0 < dist z q)).mpr (by linarith [m.1])
  refine ⟨u,(geometricUniform k (continuousOn_const.mul (kerCont t)) (kerCont t)
    (fun z hz => (u z hz).trans_lt (by norm_num))).congr_right ?_⟩
  intro z hz
  have v := sub_ne_zero.mpr (show z ≠ q from fun e => t (e ▸ hz))
  unfold kernel
  simp only [Pi.mul_apply]
  rw [show 1-(p-q)*(z-q)⁻¹ = (z-p)/(z-q) by field_simp; ring,inv_div,← mul_div_assoc,
    inv_mul_cancel₀ v,one_div]
abbrev PushOneStep := @p212_l08

theorem p212_l51 (k : IsCompact K) (h : ∀ z ∈ K, ‖z‖ < ‖p‖) :
    TendstoUniformlyOn (fun n z => ∑ i ∈ Finset.range n, -p⁻¹*(p⁻¹*z)^i)
      (kernel p) atTop K := by
  have d (z) (hz : z ∈ K) : 0 < ‖p‖ := (norm_nonneg _).trans_lt (h z hz)
  refine (geometricUniform (r := fun z => p⁻¹*z) (b := fun _ => -p⁻¹)
    k (by fun_prop) continuousOn_const (fun z hz => ?_)).congr_right ?_
  · rw [norm_mul,norm_inv,inv_mul_lt_iff₀ (d z hz),mul_one]; exact h z hz
  intro z hz
  have v := norm_pos_iff.mp (d z hz)
  dsimp only
  rw [show 1-p⁻¹*z = -p⁻¹*(z-p) by field_simp; ring,mul_inv_rev,kernel]
  rw [mul_left_comm,mul_inv_cancel₀ (neg_ne_zero.mpr (inv_ne_zero v)),mul_one]
abbrev DistantPoleGeometric := @p212_l51

structure ApproxAlgebra (K : Set ℂ) (A : (ℂ → ℂ) → Prop) : Prop where
  linear : LinearClass A
  bounded : boundedClass K A
  one : A (fun _ => 1)
  mul : ∀ a b, A a → A b → p210_l149 K A (fun z => a z*b z)

lemma ratAlg (k : IsCompact K) (s : S ⊆ outside K) : ApproxAlgebra K (Rat S) :=
  ⟨ratLinear _,ratBound k s,.const _,fun _ _ a b => nearSelf (.mul a b)⟩

lemma nearGeom (a : ApproxAlgebra K A) {g b : ℂ → ℂ} (m : p210_l149 K A g)
    (l : p210_l149 K A b)
    (t : TendstoUniformlyOn (fun n z => ∑ i ∈ Finset.range n, b z*g z^i) f atTop K) :
    p210_l149 K A f := by
  refine nearLimit (fun n => linearSum (nearLinear a.linear) (Finset.range n)
    (fun i z => b z*g z^i) fun i hi => nearMul a.bounded a.mul l ?_) t
  clear hi
  induction i with
  | zero => simp only [pow_zero]; exact nearSelf a.one
  | succ i ih => simp only [pow_succ]; exact nearMul a.bounded a.mul ih m

theorem p212_l03 (k : IsCompact K) (a : ApproxAlgebra K A) (h : 0 < r)
    (c : Relation.ReflTransGen (step K r) p q) (d : p210_l149 K A (kernel q)) :
    p210_l149 K A (kernel p) := by
  induction c with
  | refl => exact d
  | tail _ m ih =>
    exact ih (nearGeom a ((nearLinear a.linear).scale _ d) d (p212_l08 k h m).2)
abbrev TransportAlongChain := @p212_l03

lemma nearFromPlane (k : IsCompact K) (a : ApproxAlgebra K A) (hp : p ∉ K)
    (m : q ∈ connectedComponentIn Kᶜ p) (d : p210_l149 K A (kernel q)) :
    p210_l149 K A (kernel p) := by
  have b := k.isClosed.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr (show p ∈ Kᶜ from hp))
  obtain ⟨γ,t⟩ := b.joinedIn p (mem_connectedComponentIn hp) q m
  obtain ⟨r,h,c⟩ := p211_l36 k (show JoinedIn Kᶜ p q from
    ⟨γ,fun i => connectedComponentIn_subset _ _ (t i)⟩)
  exact p212_l03 k a h c d

lemma fromExterior (k : IsCompact K) (hp : p ∉ K)
    (b : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ p)) :
    p210_l149 K (Rat {∞}) (kernel p) := by
  obtain ⟨R,l⟩ := k.isBounded.exists_norm_le
  obtain ⟨q,h,w⟩ := largePoint b R
  have a := ratAlg k (singleton_subset_iff.mpr infinityOutside)
  exact nearFromPlane k a hp h (nearGeom a (nearSelf (.mul (.const _) (.coord rfl)))
    (nearSelf (.const _)) (p212_l51 k fun z hz => (l z hz).trans_lt w))

lemma supportedApprox (k : IsCompact K) (hp : p ∉ K) {x : RiemannSphere}
    (h : x ∈ connectedComponentIn (outside K) (finPt p)) :
    p210_l149 K (Rat {x}) (kernel p) := by
  cases x using OnePoint.rec with
  | infty => exact fromExterior k hp ((infinityComponent k hp).mp h)
  | coe q =>
    have a := ratAlg k (singleton_subset_iff.mpr (connectedComponentIn_subset _ _ h))
    exact nearFromPlane k a hp (p211_l34 k hp h).1 (nearSelf (.pole q rfl))

theorem p209_l22_origin :
    Rat {finPt 0} (fun z => 1/z) ∧ Chapter05.SimplePole (fun z => 1/z) 0 :=
  ⟨by have j := p209_l22.pole (S := {finPt 0}) 0 rfl; unfold kernel at j; simpa [one_div] using j,Chapter05.p125_l05⟩
abbrev ReciprocalRationalPole := p209_l22_origin

abbrev p209_l24 := Chapter05.infinityPolynomial
abbrev PolynomialPoleAtInfinity := p209_l24

def actualPole (x : RiemannSphere) (g : ℂ → ℂ) :=
  x.elim (Chapter05.Pole (Chapter05.InfinityGerm g) 0) (Chapter05.Pole g)

lemma nonconstantApprox {w : ℂ → ℂ} (k : IsCompact K) (c : ContinuousOn w K)
    (a : p210_l149 K (fun g => ∃ P : ℂ[X], g = fun z => P.eval (w z)) f)
    {ε : ℝ} (e : 0 < ε) :
    ∃ P : ℂ[X], 0 < P.natDegree ∧ ∀ z ∈ K, dist (f z) (P.eval (w z)) < ε := by
  obtain ⟨_,⟨P,rfl⟩,t⟩ := a _ (half_pos e)
  by_cases h : 0 < P.natDegree
  · exact ⟨P,h,fun _ j => (t _ j).trans (half_lt_self e)⟩
  obtain ⟨M,b⟩ := k.exists_bound_of_continuousOn c
  let δ := ε/2/(|M|+1)
  have u : 0 < δ := by unfold δ; positivity
  have v : (δ:ℂ) ≠ 0 := by exact_mod_cast u.ne'
  let Q := P + Polynomial.C (δ:ℂ)*Polynomial.X
  refine ⟨Q,?_,fun z hz => ?_⟩
  · by_contra j
    have l := congrArg (fun R : ℂ[X] => R.eval 1 - R.eval 0)
      (Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos j))
    have t := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h)
    unfold Q at l
    rw [t] at l
    simp [v] at l
  apply lt_of_le_of_lt (dist_triangle _ (P.eval (w z)) _)
  have y : δ*‖w z‖ ≤ ε/2 := by
    apply (mul_le_mul_of_nonneg_left ((b z hz).trans
      (by linarith [le_abs_self M] : M ≤ |M|+1)) u.le).trans
    unfold δ; rw [div_mul_cancel₀ _ (by positivity)]
  have r := t z hz
  rw [dist_eq_norm] at r
  simp only [Q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    dist_eq_norm,sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg u.le]
  linarith

theorem lemma_9_2_2 (k : IsCompact K) (hp : p ∉ K) {x : RiemannSphere}
    (h : x ∈ connectedComponentIn (outside K) (finPt p)) :
    p210_l149 K (fun g => Rat {x} g ∧ actualPole x g) (kernel p) := by
  have a := supportedApprox k hp h
  intro ε e
  cases x using OnePoint.rec with
  | infty =>
    obtain ⟨P,b,t⟩ := nonconstantApprox (w := id) (f := kernel p) k continuousOn_id
      (exercise_9_2_1_c a fun _ j => nearSelf (p209_l23.mp j)) e
    exact ⟨_,⟨p209_l23.mpr ⟨P,rfl⟩,(p209_l24 P b).1⟩,t⟩
  | coe q =>
    have j := finiteOutside.mp (connectedComponentIn_subset _ _ h)
    obtain ⟨P,b,t⟩ := nonconstantApprox (f := kernel p) k (kerCont j)
      (exercise_9_2_1_c a fun _ j => nearSelf ((p211_l49 q).mp j)) e
    have u : Tendsto (fun z => z-q) (𝓝[≠] q) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] q ≤ 𝓝 q)).sub_const q,
        (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ n => sub_ne_zero.mpr n⟩
    refine ⟨fun z => P.eval (kernel q z),⟨(p211_l49 q).mpr ⟨P,rfl⟩,?_,?_⟩,t⟩
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (P.differentiable _).comp z
        ((differentiableAt_id.sub_const q).inv (sub_ne_zero.mpr hz))
    simpa [Chapter05.InfinityGerm,Chapter05.p128_l22,kernel,Function.comp_def,one_div] using
      (p209_l24 P b).1.2.comp u
abbrev PrescribedSinglePole := @lemma_9_2_2

lemma byKernels (o : IsOpen U) (k : IsCompact K) (s : K ⊆ U) (d : DifferentiableOn ℂ f U)
    (l : LinearClass A) (m : ∀ p ∉ K, p210_l149 K A (kernel p)) : p210_l149 K A f := by
  obtain ⟨Γ,c,t,n,w⟩ := lemma_6_3_7 o k s (Subset.rfl : U \ K ⊆ U \ K)
  exact exercise_9_2_1_c (p209_l42 o k s d c.1 t n (fun _ h => (w h).2)
    (nearLinear l) fun _ h => m _ (t h).2) fun _ h => h

theorem theorem_9_2_3 (o : IsOpen U) (k : IsCompact K) (s : K ⊆ U) (d : DifferentiableOn ℂ f U)
    (a : S ⊆ outside K) (b : meets K S) : p210_l149 K (Rat S) f := by
  refine byKernels o k s d (ratLinear S) fun p h => ?_
  obtain ⟨x,hx,u⟩ := b _ (finiteOutside.mpr h)
  exact exercise_9_2_1_c (lemma_9_2_2 k h u) fun _ j =>
    nearSelf (ratMono (singleton_subset_iff.mpr hx) j.1)
abbrev CompactRunge := @theorem_9_2_3

lemma polyNear (o : IsOpen U) (k : IsCompact K) (s : K ⊆ U) (d : DifferentiableOn ℂ f U)
    (b : ∀ p ∉ K, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ p))
    {ε : ℝ} (e : 0 < ε) : ∃ P : ℂ[X], ∀ z ∈ K, dist (f z) (P.eval z) < ε := by
  obtain ⟨g,h,t⟩ := byKernels o k s d (ratLinear _) (fun p hp => fromExterior k hp (b p hp)) ε e
  obtain ⟨P,rfl⟩ := p209_l23.mp h
  exact ⟨P,t⟩

theorem p209_l21 (o : IsOpen U) (s : sphere (0:ℂ) 1 ⊆ U) (d : DifferentiableOn ℂ f U) :
    p210_l149 (sphere 0 1) (Rat {finPt 0,∞}) f := by
  have k := isCompact_sphere (0:ℂ) 1
  apply theorem_9_2_3 o k s d
  · simp [insert_subset_iff,finiteOutside]
  intro x hx
  cases x using OnePoint.rec with
  | infty => exact ⟨∞,by simp,mem_connectedComponentIn hx⟩
  | coe p =>
    have h := finiteOutside.mp hx
    rw [mem_sphere_zero_iff_norm] at h
    rcases lt_or_gt_of_ne h with h|h
    · refine ⟨finPt 0,by simp,?_⟩
      apply (isPreconnected_ball.image finPt OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ (mem_ball_zero_iff.mpr h))
        _ (mem_image_of_mem _ (mem_ball_self one_pos))
      rintro _ ⟨z,hz,rfl⟩
      exact finiteOutside.mpr fun j => (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp j)
    obtain ⟨D,e,_⟩ := p095_l68 k
    have y := containsOutside e zero_le_one sphere_subset_closedBall
      (show p ∈ (closedBall (0:ℂ) 1)ᶜ by simpa [mem_closedBall] using h)
    refine ⟨∞,by simp,(infinityComponent k (finiteOutside.mp hx)).mpr ?_⟩
    obtain ⟨⟨z,_,rfl⟩,n⟩ := e
    rwa [← connectedComponentIn_eq y]
abbrev LaurentApproximationOnCircle := @p209_l21

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09
