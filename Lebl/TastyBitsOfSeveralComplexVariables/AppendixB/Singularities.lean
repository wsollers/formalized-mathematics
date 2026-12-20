import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Families
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Sphere
import Mathlib.Topology.Bornology.BoundedOperation
import Mathlib.Topology.Piecewise

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Complex Metric Filter Function Bornology
open scoped Topology Classical OnePoint
variable {U P : Set ℂ} {f : ℂ → ℂ} {a : ℂ} {k : ℕ}

def p210_l10 (U : Set ℂ) (f : ℂ → ℂ) (a : ℂ) :=
  IsOpen U ∧ a ∈ U ∧ DifferentiableOn ℂ f (U \ {a})
abbrev Isolated := p210_l10

def p210_l11 (U : Set ℂ) (f : ℂ → ℂ) (a : ℂ) :=
  ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ EqOn g f (U \ {a})
abbrev Removable := p210_l11

def p210_l13 (f : ℂ → ℂ) (a : ℂ) := Tendsto f (𝓝[≠] a) (cobounded ℂ)
abbrev Pole := p210_l13
theorem p210_l16 : Pole f a ↔ Tendsto (fun z => ‖f z‖) (𝓝[≠] a) atTop :=
  tendsto_norm_atTop_iff_cobounded.symm
abbrev PoleNormCriterion := @p210_l16

def p210_l17 (U : Set ℂ) (f : ℂ → ℂ) (a : ℂ) :=
  Isolated U f a ∧ ¬ Removable U f a ∧ ¬ Pole f a
abbrev Essential := p210_l17

lemma punctured (h : Isolated U f a) : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h.1.mem_nhds h.2.1),self_mem_nhdsWithin]
    with z hz n using h.2.2.differentiableAt ((h.1.sdiff isClosed_singleton).mem_nhds ⟨hz,n⟩)

lemma extend_limit (h : Isolated U f a) {v : ℂ} (l : Tendsto f (𝓝[≠] a) (𝓝 v)) :
    Removable U f a := by
  have e : EqOn (update f a v) f (U \ {a}) := fun _ m => update_of_ne m.2 _ _
  exact ⟨_,(differentiableOn_compl_singleton_and_continuousAt_iff (h.1.mem_nhds h.2.1)).mp
    ⟨h.2.2.congr e,continuousAt_update_same.mpr l⟩,e⟩

theorem proposition_B_22_i (h : Isolated U f a)
    (b : ∃ M : ℝ, ∀ᶠ z in 𝓝[≠] a, ‖f z‖ ≤ M) : Removable U f a := by
  obtain ⟨M,m⟩ := b
  exact extend_limit h (tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    (punctured h) ⟨M + ‖f a‖,eventually_map.mpr
      (m.mono fun _ hz => norm_sub_le_of_le hz le_rfl)⟩)
abbrev RiemannExtension := @proposition_B_22_i

-- Require a nonzero leading coefficient: clearing further powers also
-- gives a bounded function, but does not give the order.
def p210_l26 (f : ℂ → ℂ) (a : ℂ) (k : ℕ) :=
  0 < k ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
    ∀ᶠ z in 𝓝[≠] a, (z-a)^k * f z = g z
abbrev PoleOrder := p210_l26

theorem p210_l29 (d : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z) (p : Pole f a) :
    ∃ k : ℕ, 0 < k ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = 0 ∧
      analyticOrderAt g a = k ∧ g =ᶠ[𝓝[≠] a] fun z => (f z)⁻¹ := by
  let g := update (fun z => (f z)⁻¹) a 0
  have e : g =ᶠ[𝓝[≠] a] fun z => (f z)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with z hz using update_of_ne hz _ _
  have nz := p.eventually (eventually_ne_cobounded 0)
  have c : ContinuousAt g a := continuousAt_update_same.mpr (tendsto_inv₀_cobounded.comp p)
  have h : AnalyticAt ℂ g a := by
    apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ c
    filter_upwards [d,nz,self_mem_nhdsWithin] with z hz t ne
    apply (hz.inv t).congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds ne] with w hw using update_of_ne hw _ _
  have n : ¬ ∀ᶠ z in 𝓝 a, g z = 0 := by
    intro H
    obtain ⟨z,⟨m,l⟩,q⟩ := ((nz.and e).and (H.filter_mono nhdsWithin_le_nhds)).exists
    exact inv_ne_zero m (l.symm.trans q)
  obtain ⟨k,G,b,m,t⟩ := h.exists_eventuallyEq_pow_smul_nonzero_iff.mpr n
  have z : g a = 0 := update_self _ _ _
  refine ⟨k,Nat.pos_of_ne_zero ?_,g,h,z,h.analyticOrderAt_eq_natCast.mpr ⟨G,b,m,t⟩,e⟩
  rintro rfl
  exact m (by simpa [z] using t.self_of_nhds.symm)
abbrev ReciprocalExtendsWithZero := @p210_l29

lemma PoleOrder.reciprocal (h : PoleOrder f a k) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = 0 ∧ analyticOrderAt g a = k ∧
      g =ᶠ[𝓝[≠] a] fun z => (f z)⁻¹ := by
  obtain ⟨p,u,d,n,e⟩ := h
  let g (z : ℂ) := (z-a)^k * (u z)⁻¹
  have b : AnalyticAt ℂ g a :=
    ((analyticAt_id.sub analyticAt_const).pow k).mul (d.inv n)
  refine ⟨g,b,by simp [g,zero_pow p.ne'],b.analyticOrderAt_eq_natCast.mpr
    ⟨_,d.inv n,inv_ne_zero n,Eventually.of_forall fun _ => rfl⟩,?_⟩
  filter_upwards [e,self_mem_nhdsWithin] with z hz ne
  unfold g
  rw [← hz,mul_inv,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero k (sub_ne_zero.mpr ne)),one_mul]

lemma PoleOrder.unique {l : ℕ} (h : PoleOrder f a k) (t : PoleOrder f a l) : k = l := by
  obtain ⟨g,_,z,m,e⟩ := h.reciprocal
  obtain ⟨u,_,y,r,q⟩ := t.reciprocal
  have b : g =ᶠ[𝓝 a] u := by
    filter_upwards [eventually_nhdsWithin_iff.mp (e.trans q.symm)] with w hw
    by_cases p : w = a
    · subst w; exact z.trans y.symm
    exact hw p
  exact_mod_cast m.symm.trans ((analyticOrderAt_congr b).trans r)

lemma order_of_pole (d : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z) (p : Pole f a) :
    ∃ k, PoleOrder f a k := by
  obtain ⟨k,h,g,t,_,m,e⟩ := p210_l29 d p
  obtain ⟨u,l,b,q⟩ := t.analyticOrderAt_eq_natCast.mp m
  refine ⟨k,h,fun z => (u z)⁻¹,l.inv b,inv_ne_zero b,?_⟩
  filter_upwards [e,q.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz he ne
  rw [← inv_inv (f z),← hz,he,smul_eq_mul,mul_inv,
    ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero k (sub_ne_zero.mpr ne)),one_mul]

theorem proposition_B_22_ii (h : Isolated U f a) (p : Pole f a) :
    ∃ k : ℕ, PoleOrder f a k ∧
      (∃ M : ℝ, ∀ᶠ z in 𝓝[≠] a, ‖(z-a)^k * f z‖ ≤ M) ∧
      Removable U (fun z => (z-a)^k * f z) a := by
  obtain ⟨k,q,g,b,m,e⟩ := order_of_pole (punctured h) p
  have t : ∃ M : ℝ, ∀ᶠ z in 𝓝[≠] a, ‖(z-a)^k * f z‖ ≤ M := by
    refine ⟨‖g a‖ + 1,?_⟩
    filter_upwards [e,(b.continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one ‖g a‖))).filter_mono nhdsWithin_le_nhds]
      with z hz l using by rw [hz]; exact l.le
  exact ⟨k,⟨q,g,b,m,e⟩,t,proposition_B_22_i
    ⟨h.1,h.2.1,((differentiableOn_id.sub_const a).pow k).mul h.2.2⟩ t⟩
abbrev ClearPole := @proposition_B_22_ii

theorem p210_l27 (h : AnalyticAt ℂ f a) (p : 0 < k) (q : analyticOrderAt f a = k) :
    Pole (fun z => (f z)⁻¹) a ∧ PoleOrder (fun z => (f z)⁻¹) a k := by
  obtain ⟨g,b,m,e⟩ := h.analyticOrderAt_eq_natCast.mp q
  have z : f a = 0 := by simpa [zero_pow p.ne'] using e.self_of_nhds
  have n : Tendsto f (𝓝[≠] a) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨z ▸ h.continuousAt.continuousWithinAt.tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin,e.filter_mono nhdsWithin_le_nhds,
      (b.continuousAt.eventually_ne m).filter_mono nhdsWithin_le_nhds] with w hw l u
    rw [l,smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero k (sub_ne_zero.mpr hw)) u
  refine ⟨tendsto_inv₀_nhdsNE_zero.comp n,p,fun z => (g z)⁻¹,b.inv m,inv_ne_zero m,?_⟩
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw t
  rw [hw,smul_eq_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero k (sub_ne_zero.mpr t)),one_mul]
abbrev ZeroGivesReciprocalPole := @p210_l27

theorem p210_l26_counterexample :
    Pole (fun z : ℂ => z⁻¹) 0 ∧ PoleOrder (fun z : ℂ => z⁻¹) 0 1 ∧
      ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z^1 * z⁻¹‖ ≤ 1 ∧ ‖z^2 * z⁻¹‖ ≤ 1 := by
  have h : analyticOrderAt (id : ℂ → ℂ) 0 = 1 :=
    analyticAt_id.analyticOrderAt_eq_one_of_zero_deriv_ne_zero rfl (by simp)
  have t := p210_l27 (f := id) (a := 0) analyticAt_id (k := 1) one_pos (by simpa using h)
  refine ⟨t.1,t.2,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0:ℂ) one_pos)] with z hz l
  simp only [pow_one,pow_two,mul_assoc,mul_inv_cancel₀ (show z ≠ 0 from hz),mul_one,norm_one]
  exact ⟨le_rfl,(mem_ball_zero_iff.mp l).le⟩
abbrev ClearingPowerNotUnique := p210_l26_counterexample

abbrev p210_l32 := OnePoint ℂ
abbrev RiemannSphere := p210_l32

theorem p210_l33 : ∃ T : RiemannSphere ≃ₜ RiemannSphere, T ∞ = (0:ℂ) ∧
    T (0:ℂ) = ∞ ∧ ∀ z : ℂ, z ≠ 0 → T z = (z⁻¹:ℂ) := by
  obtain ⟨j,_,_,_,s,_,e,m,_⟩ := Chapter01.p027_l30
  let T (x : OnePoint ℂ) := x.elim (OnePoint.some 0) j
  have t : Involutive T := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact e
    | coe z =>
      change T (j z) = _
      by_cases h : z = 0
      · subst z; rw [e]; rfl
      rw [m z h]
      exact (m _ (inv_ne_zero h)).trans (by simp)
  have c : Continuous T := by
    rw [OnePoint.continuous_iff,coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact]
    refine ⟨?_,s.continuous⟩
    refine (OnePoint.continuous_coe.continuousAt.tendsto.comp tendsto_inv₀_cobounded).congr' ?_
    filter_upwards [eventually_ne_cobounded (0:ℂ)] with z hz using (m z hz).symm
  exact ⟨⟨⟨T,T,t,t⟩,c,c⟩,rfl,e,m⟩
abbrev SphereReciprocal := p210_l33

def sphereValue (P : Set ℂ) (f : ℂ → ℂ) (z : ℂ) : RiemannSphere :=
  if z ∈ P then ∞ else OnePoint.some (f z)

def p210_l37 (U P : Set ℂ) (f : ℂ → ℂ) :=
  IsOpen U ∧ P ⊆ U ∧ (U \ P).Nonempty ∧ IsOpen (U \ P) ∧ DifferentiableOn ℂ f (U \ P) ∧
    ∀ z ∈ P, Pole f z ∧ ∀ᶠ w in 𝓝[≠] z, w ∈ U \ P
abbrev SphereMeromorphic := p210_l37

theorem p210_l39 (o : IsOpen U) (s : P ⊆ U) (b : (U \ P).Nonempty)
    (i : ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, w ∉ P)
    (d : DifferentiableOn ℂ f (U \ P)) (p : ∀ z ∈ P, Pole f z) :
    SphereMeromorphic U P f ∧ sphereValue P f ⁻¹' {∞} = P := by
  have v : IsOpen (U \ P) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨m,n⟩
    filter_upwards [o.mem_nhds m,eventually_nhdsWithin_iff.mp (i z m)] with w hw h
    refine ⟨hw,?_⟩
    by_cases t : w = z
    · exact t.symm ▸ n
    exact h t
  refine ⟨⟨o,s,b,v,d,fun z hz => ⟨p z hz,
    ((o.eventually_mem (s hz)).filter_mono nhdsWithin_le_nhds).and (i z (s hz))⟩⟩,?_⟩
  ext z; by_cases h : z ∈ P <;> simp [sphereValue,h]
abbrev AssignInfinityAtPoles := @p210_l39

theorem p210_l40 (h : SphereMeromorphic U P f) (ha : a ∈ U) :
    ∃ u v : ℂ → ℂ, AnalyticAt ℂ u a ∧ AnalyticAt ℂ v a ∧ (u a ≠ 0 ∨ v a ≠ 0) ∧
      ∀ᶠ z in 𝓝 a, (v z = 0 ↔ z ∈ P) ∧ (z ∉ P → f z = u z / v z) := by
  obtain ⟨_,_,_,o,d,l⟩ := h
  by_cases p : a ∈ P
  · obtain ⟨q,b⟩ := l a p
    obtain ⟨k,_,g,c,z,_,e⟩ := p210_l29 (b.mono fun _ hw => d.differentiableAt (o.mem_nhds hw)) q
    refine ⟨fun _ => 1,g,analyticAt_const,c,.inl one_ne_zero,?_⟩
    have t := eventually_nhdsWithin_iff.mp (e.and (b.and (q.eventually (eventually_ne_cobounded 0))))
    filter_upwards [t] with w hw
    by_cases n : w = a
    · simp [n,p,z]
    obtain ⟨i,j,m⟩ := hw n
    simp [i,j.2,m]
  refine ⟨f,fun _ => 1,d.analyticOnNhd o a ⟨ha,p⟩,analyticAt_const,.inr one_ne_zero,?_⟩
  filter_upwards [o.eventually_mem ⟨ha,p⟩] with w hw using by simp [hw.2]
abbrev LocalHolomorphicQuotient := @p210_l40

lemma meromorphic_of_quotients (o : IsOpen U) (s : P ⊆ U) (b : (U \ P).Nonempty)
    (q : ∀ a ∈ U, ∃ u v : ℂ → ℂ, AnalyticAt ℂ u a ∧ AnalyticAt ℂ v a ∧
      (u a ≠ 0 ∨ v a ≠ 0) ∧ (∀ᶠ z in 𝓝[≠] a, v z ≠ 0) ∧
      ∀ᶠ z in 𝓝 a, (v z = 0 ↔ z ∈ P) ∧ (z ∉ P → f z = u z / v z)) :
    SphereMeromorphic U P f := by
  have i (a) (ha : a ∈ U) : ∀ᶠ z in 𝓝[≠] a, z ∉ P := by
    obtain ⟨_,_,_,_,_,n,e⟩ := q a ha
    filter_upwards [n,e.filter_mono nhdsWithin_le_nhds] with z hz h using mt h.1.mpr hz
  refine (p210_l39 o s b i ?_ ?_).1
  · rintro a ⟨ha,n⟩
    obtain ⟨u,v,c,d,_,_,e⟩ := q a ha
    have ne : v a ≠ 0 := mt e.self_of_nhds.1.mp n
    refine ((c.div d ne).differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [e,d.continuousAt.eventually_ne ne] with z hz h using hz.2 (mt hz.1.mpr h)
  intro a ha
  obtain ⟨u,v,c,d,r,n,e⟩ := q a (s ha)
  have z : v a = 0 := e.self_of_nhds.1.mpr ha
  have m : u a ≠ 0 := r.resolve_right (not_not.mpr z)
  have t : Tendsto (fun w => v w / u w) (𝓝[≠] a) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [z,Pi.div_def] using! ((d.div c m).continuousAt.continuousWithinAt (s := {a}ᶜ)).tendsto
    filter_upwards [n,(c.continuousAt.eventually_ne m).filter_mono nhdsWithin_le_nhds]
      with w hw h using div_ne_zero hw h
  apply (tendsto_inv₀_nhdsNE_zero.comp t).congr'
  filter_upwards [i a (s ha),e.filter_mono nhdsWithin_le_nhds] with w hw h
  simp only [comp_apply,inv_div,h.2 hw]

theorem p211_l54 (h : Chapter00.Domain U) (d : DifferentiableOn ℂ f U)
    (n : ¬ EqOn f 0 U) (p : a ∈ U) : ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 :=
  ((d.analyticOnNhd h.1 a p).eventually_eq_zero_or_eventually_ne_zero).resolve_left
    (fun e => n ((d.analyticOnNhd h.1).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      h.2.isPreconnected p e))
abbrev IsolatedZeros := @p211_l54

theorem p211_l55 (h : SphereMeromorphic U P f) (p : a ∈ P) :
    (∀ᶠ z in 𝓝[≠] a, z ∉ P) ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = 0 ∧
      g =ᶠ[𝓝[≠] a] fun z => (f z)⁻¹ := by
  obtain ⟨_,_,_,o,d,l⟩ := h
  obtain ⟨q,b⟩ := l a p
  obtain ⟨_,_,g,c,z,_,e⟩ := p210_l29 (b.mono fun _ hw => d.differentiableAt (o.mem_nhds hw)) q
  exact ⟨b.mono (fun _ hw => hw.2),g,c,z,e⟩
abbrev IsolatedPoles := @p211_l55

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
