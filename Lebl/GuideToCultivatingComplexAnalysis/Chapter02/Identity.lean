import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Termwise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.DerivedSet

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Filter Set Metric
open scoped Topology Real ENNReal
variable {U K : Set ℂ} {p : ℂ} {f g : ℂ → ℂ}

def definition_2_4_8 (f : ℂ → ℂ) (U : Set ℂ) := {z ∈ U | f z = 0}
abbrev Zeros := definition_2_4_8

theorem theorem_2_4_7 (o : IsOpen U) (c : IsPreconnected U) (h : Analytic f U)
    (hp : p ∈ U) (e : AccPt p (𝓟 (Zeros f U))) : EqOn f 0 U :=
  ((scalarAnalytic o).mp h).eqOn_zero_of_preconnected_of_frequently_eq_zero c hp
    ((accPt_iff_frequently_nhdsNE.mp e).mono (fun _ hz => hz.2))
abbrev IdentityAtAccumulation := @theorem_2_4_7

theorem p049_l46 (o : IsOpen U) (c : IsPreconnected U) (h : Analytic f U)
    (ne : ¬EqOn f 0 U) (hp : p ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball p r ⊆ U ∧ ∀ z ∈ ball p r, z ≠ p → f z ≠ 0 := by
  have k : ∀ᶠ z in 𝓝[≠] p, f z ≠ 0 := by
    by_contra! t
    exact ne (((scalarAnalytic o).mp h).eqOn_zero_of_preconnected_of_frequently_eq_zero c hp t)
  obtain ⟨r,hr,e⟩ := Metric.mem_nhds_iff.mp (inter_mem (o.mem_nhds hp)
    (eventually_nhdsWithin_iff.mp k))
  exact ⟨r,hr,fun _ hz => (e hz).1,fun _ hz => (e hz).2⟩
abbrev IsolatingDisc := @p049_l46

theorem p049_l48 (o : IsOpen U) (c : IsPreconnected U) (h : Analytic f U)
    (hp : p ∈ U) (e : f =ᶠ[𝓝 p] 0) : EqOn f 0 U :=
  ((scalarAnalytic o).mp h).eqOn_zero_of_preconnected_of_eventuallyEq_zero c hp e
abbrev VanishingGerm := @p049_l48

def oscillatory (z : ℂ) := sin (π / z)

theorem p050_l03 :
    Analytic oscillatory {0}ᶜ ∧
    (∀ z : ℂ, z ∈ Zeros oscillatory {0}ᶜ ↔ ∃ k : ℤ, k ≠ 0 ∧ z = 1/(k:ℂ)) ∧
    AccPt 0 (𝓟 (Zeros oscillatory {0}ᶜ)) ∧ oscillatory 2 = 1 := by
  have v : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have E (z : ℂ) : z ∈ Zeros oscillatory {0}ᶜ ↔ ∃ k : ℤ, k ≠ 0 ∧ z = 1/(k:ℂ) := by
    change z ≠ 0 ∧ sin (π / z) = 0 ↔ _
    rw [Complex.sin_eq_zero_iff]
    constructor
    · rintro ⟨nz,k,e⟩
      have a : k ≠ 0 := by
        rintro rfl; simp [v,nz] at e
      have b : (k:ℂ) ≠ 0 := by exact_mod_cast a
      refine ⟨k,a,?_⟩
      rw [eq_div_iff b]
      apply mul_left_cancel₀ v
      rw [div_eq_iff nz] at e
      linear_combination -e
    rintro ⟨k,hk,rfl⟩
    have b : (k:ℂ) ≠ 0 := by exact_mod_cast hk
    exact ⟨by simp [b],k,by field_simp⟩
  refine ⟨(scalarAnalytic isOpen_compl_singleton).mpr ?_,E,?_,Complex.sin_pi_div_two⟩
  · intro z hz
    exact Complex.analyticAt_sin.comp (analyticAt_const.div analyticAt_id (show z ≠ 0 from hz))
  apply accPt_iff_frequently.mpr
  have t : Tendsto (fun n : ℕ => 1/((n:ℂ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  intro e
  obtain ⟨n,hn⟩ := (t.eventually e).exists
  exact hn ⟨by rw [← Nat.cast_succ]; exact one_div_ne_zero (by exact_mod_cast n.succ_ne_zero),(E _).mpr ⟨(n:ℤ)+1,by omega,by push_cast; rfl⟩⟩
abbrev ExcludedAccumulationPoint := p050_l03

theorem p050_l07 (o : IsOpen U) (h : Analytic f U) :
    U ∩ closure (Zeros f U) = Zeros f U := by
  ext z
  constructor
  · rintro ⟨hz,e⟩
    refine ⟨hz,?_⟩
    by_contra n
    have a := ((scalarAnalytic o).mp h z hz).continuousAt
    exact (mem_closure_iff_frequently.mp e)
      ((a.eventually (isOpen_ne.mem_nhds n)).mono fun _ k w => k w.2)
  exact fun hz => ⟨hz.1,subset_closure hz⟩
abbrev RelativeClosedZeros := @p050_l07

theorem p050_l25 (o : IsOpen U) (h : Analytic f U) (hp : p ∈ U) :
    AccPt p (𝓟 (Zeros f U)) ↔ p ∈ interior (Zeros f U) := by
  rw [accPt_iff_frequently_nhdsNE,mem_interior_iff_mem_nhds]
  constructor
  · intro e
    exact inter_mem (o.mem_nhds hp) (((scalarAnalytic o).mp h p hp).frequently_zero_iff_eventually_zero.mp
      (e.mono fun _ k => k.2))
  exact fun e => (eventually_mem_set.mpr (nhdsWithin_le_nhds e)).frequently
abbrev NonisolatedIffInterior := @p050_l25

theorem p050_l27 (o : IsOpen U) (h : Analytic f U) :
    let A := U ∩ derivedSet (Zeros f U)
    IsOpen A ∧ closure A ∩ U = A := by
  intro A
  have t : A = interior (Zeros f U) := by
    ext z
    constructor
    · exact fun hz => (p050_l25 o h hz.1).mp hz.2
    intro hz
    have u : z ∈ U := (show z ∈ Zeros f U from interior_subset hz).1
    exact ⟨u,(p050_l25 o h u).mpr hz⟩
  have c : closure A ⊆ derivedSet (Zeros f U) :=
    closure_minimal inter_subset_right (isClosed_derivedSet _)
  exact ⟨t.symm ▸ isOpen_interior,Subset.antisymm
    (fun _ hx => ⟨hx.2,c hx.1⟩) (fun _ hx => ⟨subset_closure hx,hx.1⟩)⟩
abbrev RelativelyClopenAccumulationSet := @p050_l27

theorem p050_l15 {a : ℕ → ℂ} {R : ℝ≥0∞} (h : Expands f a p R) (r : 0 < R)
    (z : f p = 0) (e : ¬f =ᶠ[𝓝 p] 0) :
    ∃ k : ℕ, 0 < k ∧ a k ≠ 0 ∧ (∀ i < k, a i = 0) ∧
      ∃ g : ℂ → ℂ, Expands g (fun i => a (i+k)) p R ∧ g p = a k ∧
        ∀ w ∈ Disk p R, f w = (w-p)^k*g w := by
  have n : ∃ k, a k ≠ 0 := by
    by_contra! b
    apply e
    filter_upwards [(diskOpen p R).mem_nhds (center p r)] with w hw
    simpa [Term,p041_l06,b] using (sumOn h hw).tsum_eq.symm
  obtain ⟨k,u,v⟩ := p045_l26_first (a := a) (by
    obtain ⟨j,hj⟩ := n
    intro eq; simp [eq] at hj)
  exact ⟨k,Nat.pos_of_ne_zero (fun eq => u (eq.symm ▸ (constantTerm h r).symm.trans z)),
    u,v,shiftSeries h r v⟩
abbrev FirstNonzeroCoefficient := @p050_l15

theorem p050_l38 (h : AnalyticAt ℂ f p) (v : f p = 0) (e : ¬f =ᶠ[𝓝 p] 0) :
    ∃ (n : ℕ) (g : ℂ → ℂ), 0 < n ∧ AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
      ∀ᶠ z in 𝓝 p, g z ≠ 0 ∧ f z = (z-p)^n*g z := by
  obtain ⟨n,g,H,N,q⟩ := h.exists_eventuallyEq_pow_smul_nonzero_iff.mpr e
  have r : n ≠ 0 := by
    rintro rfl
    have t := q.self_of_nhds
    simp [v,N] at t
    exact N t.symm
  exact ⟨n,g,Nat.pos_of_ne_zero r,H,N,
    (H.continuousAt.eventually (isOpen_ne.mem_nhds N)).and q⟩
abbrev AnalyticZeroFactor := @p050_l38

theorem exercise_2_4_12 (o : IsOpen U) (c : IsPreconnected U)
    (h : Analytic f U) (k : Analytic g U) (hp : p ∈ U)
    (e : AccPt p (𝓟 {z ∈ U | f z = g z})) : EqOn f g U :=
  ((scalarAnalytic o).mp h).eqOn_of_preconnected_of_frequently_eq ((scalarAnalytic o).mp k)
    c hp ((accPt_iff_frequently_nhdsNE.mp e).mono (fun _ hz => hz.2))
abbrev CoincidencePrinciple := @exercise_2_4_12

theorem exercise_2_4_13_a (o : IsOpen U) (c : IsPreconnected U)
    (h : Analytic f U) (k : Analytic g U) (e : ∀ z ∈ U, f z*g z = 0) :
    EqOn f 0 U ∨ EqOn g 0 U := by
  rcases ((scalarAnalytic o).mp h).eq_zero_or_eq_zero_of_mul_eq_zero
    ((scalarAnalytic o).mp k) e c with a|a
  · exact Or.inl fun z hz => a z hz
  · exact Or.inr fun z hz => a z hz
abbrev NoAnalyticZeroDivisors := @exercise_2_4_13_a

theorem exercise_2_4_13_b :
    ∃ (U : Set ℂ) (f g : ℂ → ℂ), IsOpen U ∧ ¬IsPreconnected U ∧
      Holomorphic f U ∧ Holomorphic g U ∧ (∀ z ∈ U, f z * g z = 0) ∧
      ¬EqOn f 0 U ∧ ¬EqOn g 0 U := by
  let A : Set ℂ := {z | z.re < 0}
  let B : Set ℂ := {z | 0 < z.re}
  let f := fun z : ℂ => if z.re < 0 then (1:ℂ) else 0
  have a : IsOpen A := isOpen_lt continuous_re continuous_const
  have b : IsOpen B := isOpen_lt continuous_const continuous_re
  have l : (-1:ℂ) ∈ A := by simp [A]
  have r : (1:ℂ) ∈ B := by simp [B]
  have d : Holomorphic f (A ∪ B) := by
    intro z hz
    rcases hz with t|t
    · apply (differentiableAt_const (c := (1:ℂ))).congr_of_eventuallyEq
      filter_upwards [a.mem_nhds t] with w hw
      exact if_pos hw
    · apply (differentiableAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [b.mem_nhds t] with w hw
      exact if_neg (not_lt_of_ge (show 0 < w.re from hw).le)
  refine ⟨A ∪ B,f,fun z => 1-f z,a.union b,?_,d,
    fun z hz => (differentiableAt_const _).sub (d z hz),?_,?_,?_⟩
  · intro c
    obtain ⟨z,_,u,v⟩ := c A B a b Subset.rfl ⟨-1,Or.inl l,l⟩ ⟨1,Or.inr r,r⟩
    exact lt_asymm (show z.re < 0 from u) v
  · intro z _; unfold f; by_cases hz : z.re < 0 <;> simp [hz]
  · intro e; have := e (show (-1:ℂ) ∈ A ∪ B from Or.inl l); simp [f] at this
  · intro e; have := e (show (1:ℂ) ∈ A ∪ B from Or.inr r); norm_num [f] at this
abbrev DisconnectedZeroDivisors := exercise_2_4_13_b

theorem exercise_2_4_14 (o : IsOpen U) (c : IsPreconnected U) (h : Analytic f U)
    (n : ¬∃ a, ∀ z ∈ U, f z = a) (k : IsCompact K) (s : K ⊆ U) :
    (Zeros f U ∩ K).Finite := by
  by_contra e
  obtain ⟨z,hz,t⟩ := Set.Infinite.exists_accPt_of_subset_isCompact e k inter_subset_right
  have q := theorem_2_4_7 o c h (s hz)
    (accPt_iff_frequently_nhdsNE.mpr ((accPt_iff_frequently_nhdsNE.mp t).mono fun _ w => w.1))
  exact n ⟨0,fun _ hx => q hx⟩
abbrev FinitelyManyCompactZeros := @exercise_2_4_14

theorem exercise_2_4_15 (o : IsOpen U) (c : IsPreconnected U) (h : Analytic f U)
    (k : Analytic g U) (hp : p ∈ U)
    (e : ∀ n, iteratedDeriv n f p = iteratedDeriv n g p) : EqOn f g U := by
  obtain ⟨r,a,hr,_,u⟩ := h p hp
  obtain ⟨s,b,hs,_,v⟩ := k p hp
  have q : a = b := by
    funext n; rw [(corollary_2_4_3 u hr n).2.2,(corollary_2_4_3 v hs n).2.2,e]
  subst b
  apply ((scalarAnalytic o).mp h).eqOn_of_preconnected_of_eventuallyEq
    ((scalarAnalytic o).mp k) c hp
  filter_upwards [(diskOpen p r).mem_nhds (center _ hr),
    (diskOpen p s).mem_nhds (center _ hs)] with z hz hw
  exact tendsto_nhds_unique (u z hz) (v z hw)
abbrev TaylorDataUniqueness := @exercise_2_4_15

theorem exercise_2_4_16 (o : IsOpen U) (c : IsPreconnected U) (h : Analytic f U)
    (hp : p ∈ U) (e : deriv f =ᶠ[𝓝 p] 0) : ∃ a, ∀ z ∈ U, f z = a := by
  have H := (scalarAnalytic o).mp h
  have q := p049_l48 o c ((scalarAnalytic o).mpr H.deriv) hp e
  exact proposition_2_2_1 o c (fun z hz => (H z hz).differentiableAt) (fun z hz => q hz)
abbrev FlatDerivativeGerm := @exercise_2_4_16

theorem p051_l11 (a b : ℂ) (d : deriv f =ᶠ[𝓝 p] fun z => a*f z+b) (n : ℕ) :
    iteratedDeriv (n+1) f p = a^n*(a*f p+b) := by
  induction n with
  | zero => simpa [iteratedDeriv_succ] using d.eq_of_nhds
  | succ n ih =>
    rw [iteratedDeriv_succ',d.iteratedDeriv_eq (n+1),iteratedDeriv_succ',
      deriv_add_const',← iteratedDeriv_succ',iteratedDeriv_const_mul_field,ih,pow_succ]
    ring
abbrev AffineEquationJet := @p051_l11

theorem exercise_2_4_17 (o : IsOpen U) (c : IsPreconnected U)
    (h : Analytic f U) (k : Analytic g U) (hp : p ∈ U) (a b v : ℂ)
    (hf : ∀ z ∈ U, deriv f z = a*f z+b) (hg : ∀ z ∈ U, deriv g z = a*g z+b)
    (u : f p = v) (w : g p = v) : EqOn f g U := by
  apply exercise_2_4_15 o c h k hp
  intro n
  cases n with
  | zero => simpa using u.trans w.symm
  | succ n =>
    have q := eventually_mem_set.mpr (o.mem_nhds hp)
    rw [p051_l11 (f := f) a b (q.mono hf) n,p051_l11 (f := g) a b (q.mono hg) n,u,w]
abbrev AffineEquationUnique := @exercise_2_4_17

def p051_l14 (f : ℂ → ℂ) (U : Set ℂ) := closure (U \ Zeros f U) ∩ U
abbrev RelativeSupport := p051_l14

theorem exercise_2_4_18 (o : IsOpen U) (c : IsPreconnected U) (h : Analytic f U)
    (ne : ¬EqOn f 0 U) :
    RelativeSupport f U = U ∧ ¬IsCompact (RelativeSupport f U) := by
  have r : RelativeSupport f U = U := by
    apply Subset.antisymm inter_subset_right
    intro p hp
    refine ⟨mem_closure_iff_frequently.mpr ?_,hp⟩
    intro e
    apply ne
    apply p049_l48 o c h hp
    filter_upwards [o.mem_nhds hp,e] with z hz t
    by_contra n
    exact t ⟨hz,fun k => n k.2⟩
  refine ⟨r,?_⟩
  rw [r]
  intro k
  have u : U.Nonempty := by
    by_contra e; apply ne; intro z hz; exact (e ⟨z,hz⟩).elim
  have q := IsClopen.eq_univ ⟨k.isClosed,o⟩ u
  rw [q] at k
  obtain ⟨x,_,hx⟩ := k.exists_isMaxOn univ_nonempty continuous_norm.continuousOn
  have t := hx (mem_univ ((‖x‖+1:ℝ):ℂ))
  change ‖((‖x‖+1:ℝ):ℂ)‖ ≤ ‖x‖ at t
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖x‖+1)] at t
  linarith
abbrev SupportIsWholeDomain := @exercise_2_4_18

theorem p051_l13 (h : Analytic f univ) (k : IsCompact (RelativeSupport f univ)) :
    f = 0 := by
  by_contra e
  exact (exercise_2_4_18 isOpen_univ isPreconnected_univ h
    (fun t => e (funext fun x => t (mem_univ x)))).2 k
abbrev NoEntireCompactSupport := @p051_l13

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02
