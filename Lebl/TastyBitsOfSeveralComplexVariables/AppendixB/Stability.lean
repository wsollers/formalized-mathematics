import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Counting

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Metric Filter Complex
open scoped Topology Classical
variable {A : Contour} {U : Set ℂ} {f g : ℂ → ℂ} {a : ℂ}

def CountIn (f : ℂ → ℂ) (V : Set ℂ) (N : ℕ) :=
  ∃ S : Finset ℂ, (∀ z, z ∈ S ↔ z ∈ V ∧ f z = 0) ∧
    (∀ z ∈ S, analyticOrderAt f z ≠ ⊤) ∧ ∑ z ∈ S, analyticOrderNatAt f z = N

private lemma count_formula (b : Admissible A U) (d : DifferentiableOn ℂ f U)
    (n : ∀ z ∈ A.K, f z ≠ 0) :
    ∃ N : ℕ, CountIn f (Inside A) N ∧ period⁻¹ * A.J (fun w => deriv f w / f w) = N := by
  rcases U.eq_empty_or_nonempty with e|t
  · have h : Inside A = ∅ := eq_empty_of_subset_empty (e ▸ inside_sub b)
    have u : A.K = ∅ := eq_empty_of_subset_empty (e ▸ b.trace)
    refine ⟨0,⟨∅,by simp [h],by simp,by simp⟩,?_⟩
    rw [p206_l49 A b.openSet b.trace b.outside
      (by rw [e]; exact differentiableOn_empty),mul_zero,Nat.cast_zero]
  have m : SphereMeromorphic U ∅ f := by
    simp only [SphereMeromorphic,p210_l37,sdiff_empty]
    exact ⟨b.openSet,empty_subset _,t,b.openSet,d,fun _ h => h.elim⟩
  obtain ⟨S,k,c,v⟩ := theorem_B_25 b m (fun z hz => ⟨⟨b.trace hz,by simp⟩,n z hz⟩)
  have q (z) (hz : z ∈ S) := (c.2 z hz).2.2 (by simp)
  refine ⟨∑ z ∈ S, k z,⟨S,by simpa using c.1,fun z hz => by simp [q z hz],
    Finset.sum_congr rfl fun z hz => by simp [analyticOrderNatAt,q z hz]⟩,?_⟩
  simpa using v

theorem p212_l46 {x y : ℂ} (h : ‖x-y‖ < ‖x‖ + ‖y‖) :
    x ≠ 0 ∧ y ≠ 0 ∧ x / y ∈ slitPlane := by
  have p : x ≠ 0 := by rintro rfl; simp at h
  have q : y ≠ 0 := by rintro rfl; simp at h
  refine ⟨p,q,?_⟩
  by_contra n
  rw [mem_slitPlane_iff,not_or,not_lt,not_not] at n
  let t := (x/y).re
  have e : x = (t:ℂ)*y := by
    have u : x/y = (t:ℂ) := Complex.ext rfl (by simp [n.2])
    exact (div_eq_iff q).mp u
  conv_lhs at h => rw [e,← sub_one_mul,← ofReal_one,← ofReal_sub,norm_mul,norm_real,
    Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (n.1.trans zero_le_one))]
  conv_rhs at h => rw [e,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonpos n.1]
  linarith
abbrev StrictTriangleAvoidsCut := @p212_l46

theorem theorem_B_26 (b : Admissible A U) (d : DifferentiableOn ℂ f U)
    (e : DifferentiableOn ℂ g U) (h : ∀ z ∈ A.K, ‖f z-g z‖ < ‖f z‖ + ‖g z‖) :
    ∃ N, CountIn f (Inside A) N ∧ CountIn g (Inside A) N := by
  have v (z) (hz : z ∈ A.K) := p212_l46 (h z hz)
  have n := fun z hz => (v z hz).1
  have m := fun z hz => (v z hz).2.1
  obtain ⟨N,s,l⟩ := count_formula b d n
  obtain ⟨M,t,r⟩ := count_formula b e m
  have c := ((d.deriv b.openSet).continuousOn.mono b.trace).div (d.continuousOn.mono b.trace) n
  have u := ((e.deriv b.openSet).continuousOn.mono b.trace).div (e.continuousOn.mono b.trace) m
  have q := A.exactForm (fun z => log (f z / g z)) _ (c.sub u) (fun w hw => by
    have y := b.openSet.mem_nhds (b.trace hw)
    have H := ((d.differentiableAt y).hasDerivAt.div (e.differentiableAt y).hasDerivAt
      (m w hw)).clog (v w hw).2.2
    convert! H using 1
    simp only [Pi.sub_apply,Pi.div_apply]
    field_simp [n w hw,m w hw] <;> ring)
  erw [A.sub c u] at q
  erw [sub_eq_zero.mp q,r] at l
  exact ⟨N,s,(Nat.cast_injective (R := ℂ) l) ▸ t⟩
abbrev SymmetricRouche := @theorem_B_26

theorem p212_l45 (b : Admissible A U) (d : DifferentiableOn ℂ f U)
    (e : DifferentiableOn ℂ g U) (h : ∀ z ∈ A.K, ‖f z-g z‖ < ‖f z‖) :
    ∃ N, CountIn f (Inside A) N ∧ CountIn g (Inside A) N :=
  theorem_B_26 b d e fun z hz => (h z hz).trans_le (le_add_of_nonneg_right (norm_nonneg _))
abbrev ClassicalRouche := @p212_l45

lemma disc_inside (a : ℂ) {r : ℝ} (p : 0 < r) :
    Inside (ringPath a p) = ball a r := by
  ext z
  constructor
  · intro h
    have l := h.1
    rw [ring_trace,mem_sphere] at l
    exact mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp
      (by_contra fun t => h.2 (ring_index_out a p t))) l)
  intro h
  exact ⟨by rw [ring_trace,mem_sphere]; exact (mem_ball.mp h).ne,by rw [ring_index_in a p h]; simp⟩

lemma disc_admissible {r : ℝ} (p : 0 < r) (o : IsOpen U) (s : closedBall a r ⊆ U) :
    Admissible (ringPath a p) U := by
  refine ⟨o,by rw [ring_trace]; exact sphere_subset_closedBall.trans s,
    fun w hw => ring_index_out a p (mt (@s w) hw),fun w hw => ?_⟩
  by_cases m : w ∈ ball a r
  · exact .inr (ring_index_in a p m)
  rw [ring_trace,mem_sphere] at hw
  exact .inl (ring_index_out a p (fun q => m (mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp q) hw))))

-- Unlike continuous boundary data alone, a neighborhood of the closed
-- disc supplies the derivative on the integration circle.
lemma circle_moment {r : ℝ} (p : 0 < r) (o : IsOpen U) (s : closedBall a r ⊆ U)
    (d : DifferentiableOn ℂ f U) (n : ∀ z ∈ sphere a r, f z ≠ 0)
    (e : DifferentiableOn ℂ g U) :
    ∃ S : Finset ℂ, (∀ z, z ∈ S ↔ z ∈ ball a r ∧ f z = 0) ∧
      (∀ z ∈ S, analyticOrderAt f z ≠ ⊤) ∧
      period⁻¹ * (∮ z in C(a,r), g z * (deriv f z / f z)) =
        ∑ z ∈ S, (analyticOrderNatAt f z : ℂ) * g z := by
  have b := disc_admissible p o s
  have m : SphereMeromorphic U ∅ f := by
    simp only [SphereMeromorphic,p210_l37,sdiff_empty]
    exact ⟨o,empty_subset _,⟨_,s (mem_closedBall_self p.le)⟩,o,d,fun _ h => h.elim⟩
  obtain ⟨S,k,c,v⟩ := theorem_B_25_weighted b m
    (fun z hz => ⟨⟨b.trace hz,by simp⟩,n z (by rwa [ring_trace] at hz)⟩) e
  have q (z) (hz : z ∈ S) := (c.2 z hz).2.2 (by simp)
  refine ⟨S,by simpa [disc_inside] using c.1,fun z hz => by simp [q z hz],?_⟩
  rw [ring_integral] at v
  change period⁻¹ * (∮ z in C(a,r), weighted f g z) = _
  rw [v,weightedCount]
  exact Finset.sum_congr rfl fun z hz => by simp [analyticOrderNatAt,q z hz]

lemma CountIn.unique {V : Set ℂ} {N M : ℕ} (h : CountIn f V N) (k : CountIn f V M) :
    N = M := by
  obtain ⟨S,s,_,i⟩ := h
  obtain ⟨T,t,_,j⟩ := k
  have e : S = T := by ext z; rw [s,t]
  subst T
  exact i.symm.trans j

-- The holomorphy neighborhood can vary from fiber to fiber. Only joint
-- continuity at the central circle is used for the uniform comparison.
lemma circle_count_near {X : Type*} [TopologicalSpace X] {x : X} {r : ℝ}
    {F : X → ℂ → ℂ} {V : X → Set ℂ} (p : 0 < r)
    (d : ∀ᶠ y in 𝓝 x, IsOpen (V y) ∧ closedBall a r ⊆ V y ∧ DifferentiableOn ℂ (F y) (V y))
    (c : ∀ z ∈ sphere a r, ContinuousAt (fun t : X × ℂ => F t.1 t.2) (x,z))
    (n : ∀ z ∈ sphere a r, F x z ≠ 0) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 x, CountIn (F y) (ball a r) N ∧
      period⁻¹ * (∮ z in C(a,r), deriv (F y) z / F y z) = N := by
  obtain ⟨o,s,h⟩ := d.self_of_nhds
  have b := disc_admissible p o s
  obtain ⟨N,k,_⟩ := count_formula b h (by rw [ring_trace]; exact n)
  have near : ∀ᶠ y in 𝓝 x, ∀ z ∈ sphere a r, ‖F x z - F y z‖ < ‖F x z‖ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro z hz
    have t : ContinuousAt (fun w : X × ℂ => F x w.2) (x,z) :=
      (h.continuousOn.continuousAt (o.mem_nhds (s (sphere_subset_closedBall hz)))).comp
        (x := (x,z)) continuousAt_snd
    exact (t.sub (c z hz)).norm.eventually_lt t.norm (by simpa using norm_pos_iff.mpr (n z hz))
  refine ⟨N,?_⟩
  filter_upwards [near,d] with y hy dy
  have j := disc_admissible p (o.inter dy.1) (subset_inter s dy.2.1)
  obtain ⟨M,u,v⟩ := p212_l45 j (h.mono inter_subset_left) (dy.2.2.mono inter_subset_right)
    (by rw [ring_trace]; exact hy)
  obtain ⟨L,w,e⟩ := count_formula (disc_admissible p dy.1 dy.2.1) dy.2.2 (by
    rw [ring_trace]
    exact fun z hz => (p212_l46 ((hy z hz).trans_le
      (le_add_of_nonneg_right (norm_nonneg (F y z))))).2.1)
  rw [ring_integral] at e
  rw [← k.unique u] at v
  rw [disc_inside] at v w
  exact ⟨v,by rw [e,v.unique w]⟩

theorem theorem_B_21 (u : Chapter00.Domain U) {F : ℕ → ℂ → ℂ}
    (d : ∀ n, DifferentiableOn ℂ (F n) U) (l : NormalConvergence U F f)
    (n : ¬ EqOn f 0 U) (p : a ∈ U) (e : f a = 0) :
    ∃ r > 0, closedBall a r ⊆ U ∧ ∃ N : ℕ, 0 < N ∧ CountIn f (ball a r) N ∧
      ∀ᶠ i in atTop, CountIn (F i) (ball a r) N := by
  have h := (proposition_B_19 u.1 d l).1
  obtain ⟨r,t,j⟩ := nhds_basis_closedBall.mem_iff.mp
    ((u.1.eventually_mem p).and (eventually_nhdsWithin_iff.mp (p211_l54 u h n p)))
  have s : closedBall a r ⊆ U := fun _ hx => (j hx).1
  have z (w) (hw : w ∈ sphere a r) : f w ≠ 0 :=
    (j (sphere_subset_closedBall hw)).2 (ne_of_mem_sphere hw t.ne')
  obtain ⟨ε,b,v⟩ := Chapter01.min_circle t
    (h.continuousOn.mono (sphere_subset_closedBall.trans s)) z
  have adm := disc_admissible t u.1 s
  obtain ⟨k,bk,ord,_⟩ := proposition_B_17 u h n p e
  have singleton (w) : w ∈ ball a r ∧ f w = 0 ↔ w = a := by
    constructor
    · rintro ⟨m,i⟩
      exact by_contra fun q => (j (ball_subset_closedBall m)).2 q i
    rintro rfl; exact ⟨mem_ball_self t,e⟩
  refine ⟨r,t,s,k,bk,⟨{a},fun w => by rw [singleton,Finset.mem_singleton],
    by simp [ord],by simp [analyticOrderNatAt,ord]⟩,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (l _ s (isCompact_closedBall _ _)) ε b] with i hi
  obtain ⟨N,c,q⟩ := p212_l45 adm h (d i) (by
    rw [ring_trace]
    intro w hw
    have m := hi w (sphere_subset_closedBall hw)
    rw [dist_eq_norm_sub] at m
    linarith [v w hw])
  rw [disc_inside] at c q
  obtain ⟨S,H,_,K⟩ := c
  have j : S = {a} := by ext w; rw [H,singleton,Finset.mem_singleton]
  have y : k = N := by simpa [j,analyticOrderNatAt,ord] using K
  rwa [y]
abbrev HurwitzMultiplicity := @theorem_B_21

theorem p210_l08 (u : Chapter00.Domain U) {F : ℕ → ℂ → ℂ}
    (d : ∀ n, DifferentiableOn ℂ (F n) U) (l : NormalConvergence U F f)
    (n : ∀ i, ∀ z ∈ U, F i z ≠ 0) : EqOn f 0 U ∨ ∀ z ∈ U, f z ≠ 0 := by
  refine or_iff_not_imp_left.mpr fun m a ha e => ?_
  obtain ⟨r,_,s,k,p,_,t⟩ := theorem_B_21 u d l m ha e
  obtain ⟨i,S,b,_,q⟩ := t.exists
  have v : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
    n i z (s (ball_subset_closedBall ((b z).mp hz).1)) ((b z).mp hz).2
  simp [v,p.ne] at q
abbrev ZeroFreeLimitAlternative := @p210_l08

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
