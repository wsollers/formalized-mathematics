import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Division
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01 Complex
open scoped Topology Real
variable {n : ℕ} {U : Set (Space n)} {D : Set ℂ} {F : Space n × ℂ → ℂ}

lemma uniform_avoid {K : Set ℂ} {a : Space n} (k : IsCompact K)
    (c : ContinuousOn F (U ×ˢ closure D)) (s : K ⊆ closure D) (m : a ∈ U)
    {b : ℝ} (h : ∀ z ∈ K, b < ‖F (a,z)‖) :
    ∀ᶠ x in 𝓝 a, x ∈ U → ∀ z ∈ K, b < ‖F (x,z)‖ := by
  have t : ∀ᶠ x in 𝓝 a, ∀ z ∈ K, (x,z) ∈ U ×ˢ closure D → b < ‖F (x,z)‖ :=
    k.eventually_forall_of_forall_eventually fun z hz => eventually_nhdsWithin_iff.mp
      ((c (a,z) ⟨m,s hz⟩).norm.eventually (lt_mem_nhds (h z hz)))
  exact t.mono fun _ e hu z hz => e z hz ⟨hu,s hz⟩

theorem exercise_6_2_8 (u : Chapter00.Domain U) (b : Bornology.IsBounded D)
    (c : ContinuousOn F (U ×ˢ closure D)) (d : DifferentiableOn ℂ F (U ×ˢ D))
    (q : ∀ x ∈ U, ∀ z ∈ frontier D, F (x,z) ≠ 0)
    (h : ∃ x ∈ U, ∃ z ∈ D, F (x,z) = 0) :
    ∀ x ∈ U, ∃ z ∈ D, F (x,z) = 0 := by
  let A := {x ∈ U | ∃ z ∈ D, F (x,z) = 0}
  have k := b.isCompact_closure
  have v : (frontier D).Nonempty := nonempty_frontier_iff.mpr
    ⟨by obtain ⟨_,_,z,hz,_⟩ := h; exact ⟨z,hz⟩,fun e => k.ne_univ (by simp [e])⟩
  have cf (a) (ha : a ∈ U) : ContinuousOn (fun z => F (a,z)) (closure D) :=
    c.comp (continuous_const.prodMk continuous_id).continuousOn fun _ m => ⟨ha,m⟩
  have o : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro a ⟨ha,w,hw,ew⟩
    obtain ⟨z,hz,low⟩ := (k.of_isClosed_subset isClosed_frontier frontier_subset_closure).exists_isMinOn
      v ((cf a ha).norm.mono frontier_subset_closure)
    let r := ‖F (a,z)‖/2
    have rp : 0 < r := half_pos (norm_pos_iff.mpr (q a ha z hz))
    have near := uniform_avoid (k.of_isClosed_subset isClosed_frontier frontier_subset_closure)
      c frontier_subset_closure ha (b := r) (fun t ht => lt_of_lt_of_le
        (half_lt_self (norm_pos_iff.mpr (q a ha z hz))) (low ht))
    have j : ContinuousAt (fun x => F (x,w)) a :=
      (c.comp (continuous_id.prodMk continuous_const).continuousOn
        (show MapsTo (fun x => (x,w)) U (U ×ˢ closure D) from
          fun _ m => ⟨m,subset_closure hw⟩)).continuousAt (u.1.mem_nhds ha)
    filter_upwards [u.1.mem_nhds ha,near,j.norm.eventually (gt_mem_nhds
      (show ‖F (a,w)‖ < r by simpa [ew] using rp))] with x hx t small
    refine ⟨hx,?_⟩
    by_contra! no
    have nz : ∀ y ∈ closure D, F (x,y) ≠ 0 := by
      rw [closure_eq_self_union_frontier]
      exact fun y hy => hy.elim (no y) (q x hx y)
    have diff : DifferentiableOn ℂ (fun y => F (x,y)) D :=
      d.comp (by fun_prop : DifferentiableOn ℂ (fun y : ℂ => (x,y)) D) fun _ m => ⟨hx,m⟩
    have hi : DiffContOnCl ℂ (fun y => (F (x,y))⁻¹) D :=
      ⟨diff.inv no,(cf x hx).inv₀ nz⟩
    have bad := Complex.norm_le_of_forall_mem_frontier_norm_le b hi (C := r⁻¹)
      (fun y hy => by rw [norm_inv]; exact (inv_strictAnti₀ rp (t hx y hy)).le)
      (subset_closure hw)
    rw [norm_inv] at bad
    exact (inv_strictAnti₀ (norm_pos_iff.mpr (no w hw)) small).not_ge bad
  obtain ⟨a,ha,hw⟩ := h
  have sub : U ⊆ A := by
    apply u.2.isPreconnected.subset_of_closure_inter_subset o ⟨a,ha,ha,hw⟩
    rintro x ⟨l,m⟩
    refine ⟨m,?_⟩
    by_contra! no
    have p : ∀ z ∈ closure D, 0 < ‖F (x,z)‖ := by
      rw [closure_eq_self_union_frontier]
      exact fun z hz => norm_pos_iff.mpr (hz.elim (no z) (q x m z))
    have t := uniform_avoid k c Subset.rfl m p
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp l _ t
    obtain ⟨w,mw,e⟩ := hy'.2
    exact (norm_pos_iff.mp (hy hy'.1 w (subset_closure mw))) e
  exact fun _ m => (sub m).2
abbrev VerticalZeroPersistence := @exercise_6_2_8

theorem exercise_6_3_1 (u : Chapter00.Domain U) (b : Bornology.IsBounded D)
    (c : ContinuousOn F (U ×ˢ closure D)) (d : DifferentiableOn ℂ F (U ×ˢ D))
    (q : ∀ x ∈ U, ∀ z ∈ frontier D, F (x,z) ≠ 0)
    (h : ∃ x ∈ U, ∃ z ∈ D, F (x,z) = 0)
    (s : ∀ x ∈ U, {z ∈ D | F (x,z) = 0}.Subsingleton) :
    ∀ x ∈ U, ∃! z, z ∈ D ∧ F (x,z) = 0 := by
  intro x hx
  obtain ⟨z,m,e⟩ := exercise_6_2_8 u b c d q h x hx
  exact ⟨z,⟨m,e⟩,fun _ hw => s x hx hw ⟨m,e⟩⟩
abbrev UniqueGeometricZeroPersists := @exercise_6_3_1

def p176_l46 (D : Set ℂ) (f : ℂ → ℂ) := {z ∈ D | f z = 0}
abbrev DistinctZeroSet := p176_l46

theorem p176_l48 :
    p176_l46 univ (fun z => (z-1)^2) = {1} ∧
    p176_l46 univ (fun z => (z-1)^2*(z+1)) = {1,-1} := by
  constructor <;> ext z <;> simp [p176_l46,sub_eq_zero,eq_neg_iff_add_eq_zero]
abbrev ForgetMultiplicity := p176_l48

theorem p177_l06 :
    ∃ g : ℝ → ℝ, (∀ x y, y ^ 3 = x ^ 2 ↔ y = g x) ∧ ¬ DifferentiableAt ℝ g 0 := by
  let g (x : ℝ) := (x^2) ^ ((3:ℝ)⁻¹)
  have e (x) : g x ^ 3 = x ^ 2 := by
    simpa [g] using Real.rpow_inv_natCast_pow (sq_nonneg x) (by decide : (3:ℕ) ≠ 0)
  have z : g 0 = 0 := eq_zero_of_pow_eq_zero (by
      simpa only [zero_pow (by decide : 2 ≠ 0)]     using e 0 : g 0 ^ 3 = 0)
  refine ⟨g,fun x y => (iff_of_eq (congrArg (y^3 = ·) (e x).symm)).trans
    (show Odd 3 by decide).pow_inj,?_⟩
  intro d
  have t := hasDerivAt_iff_tendsto_slope.mp d.hasDerivAt
  have l : Tendsto (fun x => (slope g 0 x)^3 * x) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (t.pow 3).mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  apply zero_ne_one (tendsto_nhds_unique_of_eventuallyEq l tendsto_const_nhds ?_)
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  have h : x ≠ 0 := hx
  rw [slope_def_field,z,sub_zero,sub_zero,div_pow,e]
  field_simp
abbrev RealCubicFailsDifferentiability := p177_l06

theorem p177_l36 : ¬ ∃ a : ℂ → ℂ, ContinuousOn a {0}ᶜ ∧ ∀ x ≠ 0, a x ^ 2 = x := by
  rintro ⟨a,c,h⟩
  let g (z : ℂ) := exp z
  let f (z : ℂ) := a ((g z)^2)
  have cf : Continuous f := c.comp_continuous (by unfold g; fun_prop)
    (fun z => pow_ne_zero 2 (exp_ne_zero _))
  have e : EqOn (f^2) (g^2) univ := fun z _ => h _ (pow_ne_zero 2 (exp_ne_zero _))
  have m : f (π * I) = f 0 := by simp [f,g,exp_pi_mul_I]
  rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq cf.continuousOn
    continuous_exp.continuousOn e (fun _ => exp_ne_zero _) with i|i <;>
    rw [i (mem_univ _),i (mem_univ _)] at m <;> norm_num [g,exp_pi_mul_I] at m
abbrev NoContinuousSquareRoot := p177_l36

theorem p177_l44 (o : IsOpen D) (s : IsSimplyConnected D) (z : 0 ∉ D) :
    ∃ a : ℂ → ℂ, DifferentiableOn ℂ a D ∧ ∀ x ∈ D, a x ^ 2 = x := by
  obtain ⟨f,c,e⟩ := exists_continuousOn_eqOn_exp_comp s o (continuousOn_id (s := D))
    (by simpa using z)
  have d : DifferentiableOn ℂ f D := by
    intro x hx
    have ne : x ≠ 0 := fun h => z (h ▸ hx)
    have v : ContinuousAt (fun y => (f y - f x).im) x :=
      continuous_im.continuousAt.comp ((c.continuousAt (o.mem_nhds hx)).sub continuousAt_const)
    have b : f =ᶠ[𝓝 x] fun y => log (y/x) + f x := by
      filter_upwards [o.mem_nhds hx,v.preimage_mem_nhds (Ioo_mem_nhds
        (show -π < (f x - f x).im by simp [Real.pi_pos])
        (show (f x - f x).im < π by simp [Real.pi_pos]))] with y hy t
      have r : exp (f y - f x) = y/x := by rw [exp_sub]; exact congrArg₂ (· / ·) (e hy) (e hx)
      rw [← r,log_exp t.1 t.2.le,sub_add_cancel]
    exact ((((differentiableAt_id.div_const x).clog
      (by simp [div_self ne])).add_const _).congr_of_eventuallyEq b).differentiableWithinAt
  refine ⟨fun x => exp (f x/2),(d.div_const _).cexp,fun x hx => ?_⟩
  rw [sq,← exp_add,add_halves]
  exact e hx
abbrev SimplyConnectedSquareRoot := @p177_l44

theorem p178_l08 (u : Chapter00.Domain U) {g : Space n → ℂ} (d : DifferentiableOn ℂ g U)
    (h : ¬ EqOn g 0 U) : Chapter00.Domain (regularSet U g) ∧ U ⊆ closure (regularSet U g) := by
  obtain ⟨o,t⟩ := p041_l37 u (of_joint u.1 d) h
  refine ⟨⟨o,⟨?_,exercise_1_6_5 u (of_joint u.1 d)⟩⟩,t⟩
  by_contra a
  exact h fun x hx => Classical.byContradiction fun e => a ⟨x,hx,e⟩
abbrev DenseConnectedNonzeroLocus := @p178_l08

def p178_l09 (U : Set (Space n)) (D : Set ℂ) (F : Space n × ℂ → ℂ)
    (m : ℕ) (Δ : Space n → ℂ) :=
  DifferentiableOn ℂ Δ U ∧ ¬ EqOn Δ 0 U ∧ ∀ x ∈ U,
    let Z := p176_l46 D (fun t => F (x,t))
    Z.Finite ∧ (Δ x ≠ 0 → Z.ncard = m) ∧ (Δ x = 0 → Z.ncard < m)
abbrev DiscriminantFunction := @p178_l09

def p179_l25 {k : ℕ} (a : Fin k → ℂ) :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, (a i - a j)
abbrev OrderedDifferenceProduct := @p179_l25

theorem p179_l32 {k : ℕ} (a : Fin k → ℂ) (σ : Equiv.Perm (Fin k)) :
    p179_l25 (a ∘ σ) = p179_l25 a := by
  unfold p179_l25
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  refine Finset.prod_bij (fun j _ => σ j) ?_ (fun _ _ _ _ h => σ.injective h) ?_
    (fun _ _ => rfl)
  · simp
  · intro j hj
    refine ⟨σ.symm j,?_,σ.apply_symm_apply j⟩
    simpa [Equiv.symm_apply_eq] using hj
abbrev DifferenceProductIndependentOfOrder := @p179_l32

theorem p179_l34 {k : ℕ} {a : Fin k → Space n → ℂ}
    (d : ∀ i, DifferentiableOn ℂ (a i) U) :
    DifferentiableOn ℂ (fun z => p179_l25 (fun i => a i z)) U := by
  unfold p179_l25
  classical
  have prod (s : Finset (Fin k)) (b : Fin k → Space n → ℂ)
      (h : ∀ i, DifferentiableOn ℂ (b i) U) :
      DifferentiableOn ℂ (fun z => ∏ i ∈ s, b i z) U := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiableOn_const _
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (h i).mul ih
  exact prod _ (fun i z => ∏ j ∈ Finset.univ.erase i, (a i z - a j z))
    (fun i => prod _ (fun j z => a i z - a j z) fun j => (d i).sub (d j))
abbrev HolomorphicSheetDiscriminant := @p179_l34

theorem p180_l09 {k : ℕ} {a : Fin k → ℂ} :
    p179_l25 a ≠ 0 ↔ Function.Injective a := by
  simp only [p179_l25,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_true_left,
    Finset.mem_erase,and_true,sub_ne_zero]
  exact ⟨fun h i j e => Classical.byContradiction fun q => h i j (Ne.symm q) e,
    fun h _ _ q => h.ne (Ne.symm q)⟩
abbrev RepeatedLabelsKillDiscriminant := @p180_l09

theorem p178_l13 (a u v : ℂ) :
    -a^2*((u-v)*(v-u)) = (-a*(u+v))^2 - 4*a*(a*u*v) := by ring
abbrev QuadraticDiscriminantSign := p178_l13

def fiberZeros (U : Set (Space n)) (D : Set ℂ) (F : Space n × ℂ → ℂ) :=
  {y ∈ U ×ˢ D | F y = 0}

theorem p178_l14 (b : Bornology.IsBounded D) (o : Chapter00.Domain D)
    (d : DifferentiableOn ℂ F (U ×ˢ D))
    (e : ∀ x ∈ U, ∀ t ∈ frontier D, (x,t) ∉ closure (fiberZeros U D F))
    {a} (m : a ∈ U) : (p176_l46 D (fun w => F (a,w))).Finite := by
  let Z := p176_l46 D (fun w => F (a,w))
  have s : Z ⊆ D := fun _ h => h.1
  have k : IsCompact (closure Z) :=
    b.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono s)
  have t : closure Z ⊆ D := by
    intro z hz
    by_contra l
    have f : z ∈ frontier D := ⟨closure_mono s hz,fun h => l (interior_subset h)⟩
    apply e _ m z f
    have c : Continuous (fun w : ℂ => (a,w)) := by fun_prop
    exact closure_mono (show (fun w => (a,w)) '' Z ⊆ fiberZeros U D F by
      rintro _ ⟨w,h,rfl⟩; exact ⟨⟨m,h.1⟩,h.2⟩) (mem_closure_image c.continuousAt hz)
  have f : AnalyticOnNhd ℂ (fun w => F (a,w)) D :=
    (d.comp (differentiableOn_const a |>.prodMk differentiableOn_id)
      (fun _ h => ⟨m,h⟩)).analyticOnNhd o.1
  rcases f.eqOn_zero_or_eventually_ne_zero_of_preconnected o.2.isPreconnected with h|h
  · have eq : D = Z := subset_antisymm (fun _ l => ⟨l,h l⟩) s
    obtain ⟨z,l⟩ := nonempty_frontier_iff.mpr (show D.Nonempty ∧ D ≠ univ from
      ⟨o.2.nonempty,fun y => b.isCompact_closure.ne_univ (by simp [y])⟩)
    exact False.elim (l.2 (by rw [o.1.interior_eq]; exact t (by rw [← eq]; exact l.1)))
  · have v : {w | F (a,w) ≠ 0} ∈ codiscreteWithin (closure Z) :=
      codiscreteWithin_mono t h
    exact (k.finite_sdiff_of_mem_codiscreteWithin v).subset
      (fun w l => ⟨subset_closure l,fun u => u l.2⟩)
abbrev FiniteVerticalZeroSet := @p178_l14

theorem p178_l16_confinement (b : Bornology.IsBounded D)
    (d : DifferentiableOn ℂ F (U ×ˢ D))
    (e : ∀ x ∈ U, ∀ t ∈ frontier D, (x,t) ∉ closure (fiberZeros U D F))
    {a} (m : a ∈ U) {W : Set ℂ} (o : IsOpen W)
    (s : p176_l46 D (fun w => F (a,w)) ⊆ W) :
    ∀ᶠ x in 𝓝 a, x ∈ U → p176_l46 D (fun w => F (x,w)) ⊆ W := by
  let K := closure D \ W
  have k : IsCompact K := b.isCompact_closure.inter_right o.isClosed_compl
  have avoid (t : ℂ) (l : t ∈ K) : (a,t) ∉ closure (fiberZeros U D F) := by
    by_cases h : t ∈ D
    · have v : F (a,t) ≠ 0 := fun q => l.2 (s ⟨h,q⟩)
      have n := eventually_nhdsWithin_iff.mp ((d.continuousOn (a,t) ⟨m,h⟩).eventually
        (isClosed_singleton.isOpen_compl.eventually_mem (show F (a,t) ∈ ({0} : Set ℂ)ᶜ from v)))
      intro c
      obtain ⟨y,hy,u⟩ := mem_closure_iff_nhds.mp c _ n
      exact hy u.1 u.2
    exact e _ m _ ⟨l.1,fun u => h (interior_subset u)⟩
  have v : ∀ᶠ x in 𝓝 a, ∀ t ∈ K, (x,t) ∉ closure (fiberZeros U D F) :=
    k.eventually_forall_of_forall_eventually fun t l =>
      isClosed_closure.isOpen_compl.eventually_mem (avoid t l)
  filter_upwards [v] with x z
  intro h t i
  by_contra q
  exact z _ ⟨subset_closure i.1,q⟩ (subset_closure ⟨⟨h,i.1⟩,i.2⟩)
abbrev NearbyZerosStayInPrescribedOpenSet := @p178_l16_confinement

theorem theorem_6_3_3_counterexample :
    (∀ z ∈ ball (0:ℂ) 1, (1:ℂ) ≠ 0) ∧
    ¬ ∃ (m : ℕ) (_ : 0 < m) (Δ : ℂ → ℂ), (∃ z ∈ ball (0:ℂ) 1, Δ z ≠ 0) ∧
      ∀ z ∈ ball (0:ℂ) 1, Δ z ≠ 0 → (p176_l46 (ball 0 1) (fun _ => 1)).ncard = m := by
  refine ⟨fun _ _ => one_ne_zero,?_⟩
  rintro ⟨m,h,Δ,⟨z,hz,e⟩,t⟩
  have q := t z hz e
  simp [p176_l46] at q
  omega
abbrev ZeroFreeFibersNeedZeroCount := theorem_6_3_3_counterexample

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
