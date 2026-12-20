import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.Exhaustion
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Set Metric Filter OnePoint Chapter01 Chapter03 Chapter04 Chapter06
open scoped Topology
variable {S : Set RiemannSphere} {K U : Set ℂ} {p q : ℂ} {f g : ℂ → ℂ}

-- The linear span, not the algebra: repeated occurrences do not raise pole orders.
inductive Simple (S : Set RiemannSphere) : (ℂ → ℂ) → Prop
  | const (c : ℂ) : Simple S (fun _ => c)
  | coord : ∞ ∈ S → Simple S id
  | pole (p : ℂ) : finPt p ∈ S → Simple S (kernel p)
  | add {f g : ℂ → ℂ} : Simple S f → Simple S g → Simple S (fun z => f z + g z)
  | scale (c : ℂ) {f : ℂ → ℂ} : Simple S f → Simple S (fun z => c*f z)

lemma Simple.rational (h : Simple S f) : Rat S f := by
  induction h with
  | const => exact .const _
  | coord h => exact .coord h
  | pole p h => exact .pole p h
  | add _ _ a b => exact .add a b
  | scale c _ a => exact .mul (.const c) a

lemma simpleLinear (S) : LinearClass (Simple S) :=
  ⟨.const 0,.add,fun c _ h => .scale c h⟩

lemma simpleProduct (s : S ⊆ outside K) (a : finPt p ∈ S) (b : finPt q ∈ S) (h : p ≠ q) :
    p210_l149 K (Simple S) (fun z => kernel p z * kernel q z) := by
  apply nearEq (nearSelf (Simple.scale (p-q)⁻¹
    (.add (.pole p a) (.scale (-1) (.pole q b)))))
  intro z hz
  have u : z-p ≠ 0 := sub_ne_zero.mpr fun e => (finiteOutside.mp (s a)) (e ▸ hz)
  have v : z-q ≠ 0 := sub_ne_zero.mpr fun e => (finiteOutside.mp (s b)) (e ▸ hz)
  unfold kernel; field_simp [sub_ne_zero.mpr h]; ring

lemma kernelContinuity (k : IsCompact K) (hp : p ∉ K) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ q in 𝓝[≠] p, ∀ z ∈ K, dist (kernel p z * kernel p z) (kernel p z * kernel q z) < ε := by
  obtain ⟨r,u,s⟩ := Metric.isOpen_iff.mp k.isClosed.isOpen_compl p hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p (half_pos u)),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p
      (by positivity : 0 < ε*(r*r*(r/2))))] with q h t
  intro z hz
  have l : r ≤ ‖z-p‖ := le_of_not_gt fun j => s (mem_ball.mpr (by rwa [dist_eq_norm])) hz
  have v : r/2 ≤ ‖z-q‖ := by
    rw [← dist_eq_norm] at l ⊢
    linarith [dist_triangle z q p,mem_ball.mp h]
  have a := norm_pos_iff.mp (u.trans_le l)
  have b := norm_pos_iff.mp ((half_pos u).trans_le v)
  rw [dist_eq_norm,kernel,kernel,show (z-p)⁻¹*(z-p)⁻¹ - (z-p)⁻¹*(z-q)⁻¹ =
    (p-q)/((z-p)*(z-p)*(z-q)) by field_simp; ring,norm_div,norm_mul,norm_mul]
  apply (div_lt_iff₀ (by positivity)).mpr
  rw [← dist_eq_norm,dist_comm]
  exact (mem_ball.mp t).trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_self_le_mul_self u.le l) v (by positivity) (by positivity)) e.le)

lemma multiplyKernel (k : IsCompact K) (s : S ⊆ outside K) (o : IsOpen S)
    (a : finPt p ∈ S) (m : Simple S f) :
    p210_l149 K (Simple S) (fun z => kernel p z * f z) := by
  induction m with
  | const c =>
    simp only [mul_comm _ c]; exact nearSelf (.scale c (.pole p a))
  | coord h =>
    apply nearEq (nearSelf (Simple.add (.const 1) (.scale p (.pole p a))))
    intro z hz
    have t : z-p ≠ 0 := sub_ne_zero.mpr fun e => finiteOutside.mp (s a) (e ▸ hz)
    simp only [id,kernel]; field_simp; ring
  | add _ _ i j =>
    simp only [mul_add]; exact (nearLinear (simpleLinear S)).add i j
  | scale c _ i =>
    simp only [mul_left_comm _ c]; exact (nearLinear (simpleLinear S)).scale c i
  | pole q b =>
    by_cases h : p = q
    · subst q
      apply exercise_9_2_1_c (B := p210_l149 K (Simple S)) _ (fun _ t => t)
      intro ε e
      obtain ⟨q,j,t,v⟩ := ((kernelContinuity k (finiteOutside.mp (s a)) e).and
        (Eventually.and (mem_nhdsWithin_of_mem_nhds ((o.preimage OnePoint.continuous_coe).mem_nhds a) :
          ∀ᶠ q in 𝓝[≠] p, finPt q ∈ S) self_mem_nhdsWithin)).exists
      exact ⟨_,simpleProduct s a t (Ne.symm v),j⟩
    exact simpleProduct s a b h

lemma openKernels (k : IsCompact K) (s : S ⊆ outside K) (o : IsOpen S)
    (a : finPt p ∈ S) (h : q ∈ connectedComponentIn Kᶜ p) :
    p210_l149 K (Simple S) (kernel q) := by
  -- Omit infinity as a generator; products of distinct finite kernels split.
  let T := S \ {∞}
  have t : T ⊆ outside K := sdiff_subset.trans s
  have v : IsOpen T := o.sdiff isClosed_singleton
  have L := nearLinear (K := K) (simpleLinear T)
  have A : ApproxAlgebra K (Simple T) := by
    refine ⟨simpleLinear _,fun _ m => ratBound k t _ m.rational,.const 1,?_⟩
    intro f g m n
    induction m with
    | coord w => exact (w.2 rfl).elim
    | const c => exact nearSelf (.scale c n)
    | pole r b => exact multiplyKernel k t v b n
    | add _ _ i j => simp only [add_mul]; exact L.add i j
    | scale c _ i => simp only [mul_assoc]; exact L.scale c i
  have u := connectedComponentIn_subset _ _ h
  have b : p ∈ connectedComponentIn Kᶜ q := by
    rw [← connectedComponentIn_eq h]; exact mem_connectedComponentIn (finiteOutside.mp (s a))
  apply exercise_9_2_1_c (nearFromPlane k A u b
    (nearSelf (.pole p ⟨a,OnePoint.coe_ne_infty _⟩)))
  intro g j
  apply nearSelf
  induction j with
  | const => exact .const _
  | pole r b => exact .pole r b.1
  | coord b => exact .coord b.1
  | add _ _ i j => exact .add i j
  | scale c _ i => exact .scale c i

theorem exercise_9_2_4_a (o : IsOpen U) (k : IsCompact K) (s : K ⊆ U)
    (t : S ⊆ outside K) (m : meets K S) (v : IsOpen S) (d : DifferentiableOn ℂ f U) :
    p210_l149 K (Simple S) f := by
  apply byKernels o k s d (simpleLinear S)
  intro p hp
  let D := connectedComponentIn (outside K) (finPt p)
  obtain ⟨x,hx,j⟩ := m _ (finiteOutside.mpr hp)
  obtain ⟨q,a,b⟩ : ∃ q : ℂ, finPt q ∈ S ∧ finPt q ∈ D := by
    cases x using OnePoint.rec with
    | coe q => exact ⟨q,hx,j⟩
    | infty =>
      have w : ∞ ∈ closure (finPt '' (univ : Set ℂ)) := by
        rw [image_univ]
        exact OnePoint.denseRange_coe _
      obtain ⟨_,l,q,_,rfl⟩ := mem_closure_iff_nhds.mp w _
        ((v.inter (sphereComponentOpen (outsideOpen k) _)).mem_nhds ⟨hx,j⟩)
      exact ⟨q,l⟩
  apply openKernels k t v a
  rw [← connectedComponentIn_eq (p211_l34 k hp b).1]
  exact mem_connectedComponentIn hp
abbrev SimplePoleRunge := @exercise_9_2_4_a

lemma affineAtInfinity (h : Rat {∞} g)
    (j : actualPole ∞ g → Chapter05.SimplePole (Chapter05.InfinityGerm g) 0) :
    Simple {∞} g := by
  obtain ⟨P,rfl⟩ := p209_l23.mp h
  have d : P.natDegree ≤ 1 := by
    by_cases b : 0 < P.natDegree
    · have a := p209_l24 P b
      exact (a.2.unique (j a.1).2).le
    omega
  obtain ⟨x,y,e⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one d
  rw [e]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  exact .add (.scale x (.coord rfl)) (.const y)

theorem exercise_9_2_4_b :
    IsOpen (univ : Set ℂ) ∧ IsCompact (closedBall (0:ℂ) 1) ∧
    closedBall (0:ℂ) 1 ⊆ univ ∧ ({∞} : Set RiemannSphere) ⊆ outside (closedBall 0 1) ∧
    meets (closedBall 0 1) {∞} ∧ ¬IsOpen ({∞} : Set RiemannSphere) ∧
    DifferentiableOn ℂ (fun z : ℂ => z^2) univ ∧
    ¬p210_l149 (closedBall 0 1) (fun g => Rat {∞} g ∧
      (actualPole ∞ g → Chapter05.SimplePole (Chapter05.InfinityGerm g) 0)) (fun z => z^2) := by
  refine ⟨isOpen_univ,isCompact_closedBall ..,subset_univ _,singleton_subset_iff.mpr infinityOutside,
    ?_,?_,by fun_prop,?_⟩
  · intro x hx
    refine ⟨∞,rfl,?_⟩
    cases x using OnePoint.rec with
    | infty => exact mem_connectedComponentIn hx
    | coe z =>
      obtain ⟨D,e,_⟩ := p095_l68 (isCompact_closedBall (0:ℂ) 1)
      have l := containsOutside e zero_le_one Subset.rfl (finiteOutside.mp hx)
      apply (infinityComponent (isCompact_closedBall ..) (finiteOutside.mp hx)).mpr
      obtain ⟨⟨p,_,rfl⟩,b⟩ := e
      rwa [← connectedComponentIn_eq l]
  · intro o
    obtain ⟨_,h,z,rfl⟩ := mem_closure_iff_nhds.mp (OnePoint.denseRange_coe (∞ : RiemannSphere))
      _ (o.mem_nhds (mem_singleton _))
    exact OnePoint.coe_ne_infty z h
  intro n
  obtain ⟨g,⟨b,h⟩,t⟩ := n (1/3) (by norm_num)
  have j := affineAtInfinity b h
  have a : g 1 + g (-1) = 2*g 0 := by
    clear b h t
    induction j with
    | const => ring
    | coord => simp
    | pole _ h => simp [finPt] at h
    | add _ _ i l => linear_combination i + l
    | scale c _ i => linear_combination c*i
  have u := t 1 (by simp)
  have v := t (-1) (by simp)
  have w := t 0 (by simp)
  norm_num [dist_eq_norm] at u v w
  have B := norm_add_le (1-g 1) (1-g (-1))
  rw [show 1-g 1+(1-g (-1)) = 2-2*g 0 by linear_combination -a] at B
  have L := norm_sub_norm_le (2:ℂ) (2*g 0)
  norm_num [norm_mul] at L
  linarith
abbrev SimpleInfinityObstruction := exercise_9_2_4_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09
