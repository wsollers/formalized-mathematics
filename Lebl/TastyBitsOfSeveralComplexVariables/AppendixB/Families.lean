import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Mappings
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Monodromy
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Function Complex Filter Metric Topology
open scoped Topology Real
variable {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ} {F : ℕ → ℂ → ℂ}

theorem theorem_B_16 (o : IsOpen U) (s : IsSimplyConnected U)
    (d : DifferentiableOn ℂ f U) (n : ∀ z ∈ U, f z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L U ∧ EqOn (exp ∘ L) f U := by
  obtain ⟨L,c,e⟩ := exists_continuousOn_eqOn_exp_comp s o d.continuousOn
    (by rintro ⟨z,hz,r⟩; exact n z hz r)
  refine ⟨L,fun z hz => ?_,e⟩
  have t : ContinuousAt (fun w => (L w - L z).im) z :=
    continuous_im.continuousAt.comp ((c.continuousAt (o.mem_nhds hz)).sub continuousAt_const)
  have h : L =ᶠ[𝓝 z] fun w => log (f w / f z) + L z := by
    filter_upwards [o.eventually_mem hz,t.preimage_mem_nhds (Ioo_mem_nhds
      (show -π < (L z - L z).im by simp [Real.pi_pos])
      (show (L z - L z).im < π by simp [Real.pi_pos]))] with w hw b
    rw [← e hw,← e hz,comp_apply,comp_apply,← exp_sub,log_exp b.1 b.2.le,sub_add_cancel]
  exact (((((d.differentiableAt (o.mem_nhds hz)).div_const (f z)).clog
    (by simp [div_self (n z hz)])).add_const _).congr_of_eventuallyEq h).differentiableWithinAt
abbrev HolomorphicLogarithm := @theorem_B_16

theorem p209_l08 (o : IsOpen U) (s : IsSimplyConnected U)
    (d : DifferentiableOn ℂ f U) (n : ∀ z ∈ U, f z ≠ 0) {k : ℕ} (p : k ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z ∈ U, g z ^ k = f z := by
  obtain ⟨L,h,b⟩ := theorem_B_16 o s d n
  refine ⟨fun z => exp (L z / k),(h.div_const _).cexp,fun z hz => ?_⟩
  rw [← exp_nat_mul,mul_div_cancel₀ _ (by exact_mod_cast p : (k:ℂ) ≠ 0)]
  exact b hz
abbrev NonvanishingRoot := @p209_l08

theorem proposition_B_17 (u : Chapter00.Domain U) (d : DifferentiableOn ℂ f U)
    (n : ¬ EqOn f 0 U) (ha : a ∈ U) (e : f a = 0) :
    ∃ k : ℕ, 0 < k ∧ analyticOrderAt f a = k ∧ ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g U ∧ g a ≠ 0 ∧ ∀ z ∈ U, f z = (z-a)^k * g z := by
  have A := d.analyticOnNhd u.1
  obtain ⟨k,H,h,b,q⟩ := (A a ha).exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (fun t => n (A.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const u.2.isPreconnected ha t))
  have p : k ≠ 0 := by
    rintro rfl
    exact b (by simpa [e] using q.self_of_nhds.symm)
  let g (w : ℂ) := if w = a then H a else f w / (w-a)^k
  have l : g =ᶠ[𝓝 a] H := by
    filter_upwards [q] with z hz
    by_cases m : z = a
    · simp [g,m]
    simp [g,m,hz,smul_eq_mul,mul_div_cancel_left₀ _ (pow_ne_zero k (sub_ne_zero.mpr m))]
  refine ⟨k,Nat.pos_of_ne_zero p,(A a ha).analyticOrderAt_eq_natCast.mpr ⟨H,h,b,q⟩,
    g,fun z hz => ?_,by simpa [g] using b,fun z hz => ?_⟩
  · by_cases m : z = a
    · subst z; exact (h.differentiableAt.congr_of_eventuallyEq l).differentiableWithinAt
    apply DifferentiableAt.differentiableWithinAt
    refine ((d.differentiableAt (u.1.mem_nhds hz)).div
      ((differentiableAt_id.sub_const a).pow k) (pow_ne_zero k (sub_ne_zero.mpr m))
      ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds m] with w hw using if_neg hw
  by_cases m : z = a
  · simp [m,e,zero_pow p]
  exact (by rw [show g z = _ from if_neg m,mul_div_cancel₀ _ (pow_ne_zero k (sub_ne_zero.mpr m))])
abbrev DivideOutZero := @proposition_B_17

abbrev p209_l19 (f : ℂ → ℂ) (a : ℂ) := analyticOrderAt f a
abbrev ZeroOrder := p209_l19

def PowerChart (f : ℂ → ℂ) (U : Set ℂ) (a : ℂ) :=
  ∃ k : ℕ, 0 < k ∧ ∃ V ⊆ U, IsOpen V ∧ a ∈ V ∧ ∃ φ : ℂ → ℂ,
    DifferentiableOn ℂ φ V ∧ deriv φ a ≠ 0 ∧ ∀ z ∈ V, φ z ^ k = f z - f a

theorem proposition_B_18_corrected (u : Chapter00.Domain U) (d : DifferentiableOn ℂ f U)
    (n : ¬ EqOn f (fun _ => f a) U) (ha : a ∈ U) : PowerChart f U a := by
  obtain ⟨k,p,_,g,h,b,q⟩ := proposition_B_17 u (d.sub_const (f a))
    (fun t => n (fun _ hy => sub_eq_zero.mp (t hy))) ha (sub_self _)
  obtain ⟨r,l,s⟩ := Metric.mem_nhds_iff.mp ((u.1.eventually_mem ha).and
    ((h.continuousOn.continuousAt (u.1.mem_nhds ha)).eventually_ne b))
  have sub : ball a r ⊆ U := fun _ hz => (s hz).1
  obtain ⟨G,D,E⟩ := p209_l08 isOpen_ball (p207_l34 a l) (h.mono sub)
    (fun _ hz => (s hz).2) p.ne'
  have ne : G a ≠ 0 := fun t => b (by rw [← E a (mem_ball_self l),t,zero_pow p.ne'])
  refine ⟨k,p,_,sub,isOpen_ball,mem_ball_self l,fun z => (z-a) * G z,
    (differentiableOn_id.sub_const a).mul D,?_,fun z hz => ?_⟩
  · rw [(((hasDerivAt_id' a).sub_const a).fun_mul
      (D.differentiableAt (ball_mem_nhds _ l)).hasDerivAt).deriv]
    simpa using ne
  rw [mul_pow,E z hz,← q z (sub hz)]
abbrev NonconstantPowerChart := @proposition_B_18_corrected

theorem proposition_B_18_counterexample :
    Differentiable ℂ (fun _ : ℂ => (1:ℂ)) ∧ (1:ℂ) ≠ 0 ∧
    ¬ PowerChart (fun _ => 1) univ 0 := by
  refine ⟨differentiable_const _,one_ne_zero,?_⟩
  rintro ⟨k,_,V,_,o,p,φ,_,n,e⟩
  have q : φ =ᶠ[𝓝 0] fun _ => 0 := (o.eventually_mem p).mono
    fun z hz => by_contra fun t => pow_ne_zero k t ((e z hz).trans (sub_self _))
  exact n (by rw [q.deriv_eq]; simp)
abbrev ConstantOneHasNoPowerChart := proposition_B_18_counterexample

def p209_l28 (U : Set ℂ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) :=
  ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn F f atTop K
abbrev NormalConvergence := p209_l28

theorem proposition_B_19 (o : IsOpen U) (d : ∀ n, DifferentiableOn ℂ (F n) U)
    (t : NormalConvergence U F f) : DifferentiableOn ℂ f U ∧
    ∀ k, NormalConvergence U (fun n => iteratedDeriv k (F n)) (iteratedDeriv k f) := by
  have l := (tendstoLocallyUniformlyOn_iff_forall_isCompact o).mpr t
  refine ⟨l.differentiableOn (Eventually.of_forall d) o,fun k => ?_⟩
  have h : (∀ n, DifferentiableOn ℂ (iteratedDeriv k (F n)) U) ∧
      TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (F n)) (iteratedDeriv k f) atTop U := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using And.intro d l
    | succ k ih =>
      simp only [iteratedDeriv_succ]
      exact ⟨fun n => (ih.1 n).deriv o,ih.2.deriv (Eventually.of_forall ih.1) o⟩
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact o).mp h.2
abbrev NormalDerivativeLimits := @proposition_B_19

-- Use a different bound at each point. There need not be any single
-- bound on U, even for a constant sequence.
theorem theorem_B_20 (o : IsOpen U) (d : ∀ n, DifferentiableOn ℂ (F n) U)
    (b : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, ‖F n z‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ NormalConvergence U (F ∘ φ) g ∧
      DifferentiableOn ℂ g U := by
  classical
  letI := o.locallyCompactSpace
  let G (i : ℕ) : C(U, ℂ) := ⟨fun z => F i z,(d i).continuousOn.restrict⟩
  have equi : Equicontinuous (fun g : ↥(range G) => (g.val : U → ℂ)) := by
    intro x
    obtain ⟨r,p,s⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds x.property)
    obtain ⟨M,m⟩ := b _ s (isCompact_closedBall _ _)
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have t : Tendsto (fun y : U => (M+M)/r * dist y.val x.val) (𝓝 x) (𝓝 0) := by
      simpa using ((continuous_subtype_val.continuousAt (x := x)).tendsto.dist
        (tendsto_const_nhds (x := x.val))).const_mul ((M+M)/r)
    filter_upwards [t.eventually (gt_mem_nhds hε),
      continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds x.val p)] with y hy l
    rintro ⟨_,i,rfl⟩
    rw [dist_comm]
    refine (dist_le_div_mul_dist_of_mapsTo_ball
      ((d i).mono (ball_subset_closedBall.trans s)) ?_ l).trans_lt hy
    intro z hz
    exact mem_closedBall_iff_norm.mpr (norm_sub_le_of_le (m i _ (ball_subset_closedBall hz))
      (m i _ (mem_closedBall_self p.le)))
  have emb : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact (α := U) (β := ℂ)) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding,?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOf_continuous CompactlyCoherentSpace.isCoherentWith
  have c : IsCompact (closure (range G)) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖 := {K : Set U | IsCompact K}) (F := fun g : C(U, ℂ) => (g : U → ℂ))
      (fun _ h => h) emb (fun K _ => equi.equicontinuousOn K) ?_
    intro _ _ x _
    obtain ⟨M,m⟩ := b {x.val} (singleton_subset_iff.mpr x.property) isCompact_singleton
    refine ⟨closedBall 0 M,isCompact_closedBall _ _,?_⟩
    rintro _ ⟨i,rfl⟩
    exact mem_closedBall_zero_iff.mpr (m i _ rfl)
  obtain ⟨g,_,φ,p,t⟩ := c.tendsto_subseq (x := G) fun i => subset_closure (mem_range_self i)
  let H (z : ℂ) := if h : z ∈ U then g ⟨z,h⟩ else 0
  have l : TendstoLocallyUniformlyOn (F ∘ φ) H atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    simpa [G,H,comp_def] using ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp t
  exact ⟨φ,H,p,(tendstoLocallyUniformlyOn_iff_forall_isCompact o).mp l,
    l.differentiableOn (Eventually.of_forall fun i => d (φ i)) o⟩
abbrev LocallyBoundedMontel := @theorem_B_20

-- One complex coordinate, with the Euclidean norm and ordinary discs.
abbrev p214_l12 := @Chapter01.p027_l03 1
abbrev ContinuationOnDiscs := p214_l12
abbrev theorem_B_34 := @Chapter01.exercise_1_2_17 1
abbrev UniqueContinuationOnSimplyConnectedDomain := @theorem_B_34

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
