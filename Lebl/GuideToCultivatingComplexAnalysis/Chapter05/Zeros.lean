import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Roots
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Identity
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Order

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology
variable {p : ℂ} {U : Set ℂ} {f g : ℂ → ℂ} {k : ℕ}

def definition_5_1_2 (f : ℂ → ℂ) (p : ℂ) (k : ℕ) :=
  0 < k ∧ AnalyticAt ℂ f p ∧ analyticOrderAt f p = k
abbrev ZeroOfOrder := definition_5_1_2
abbrev p122_l14 (f : ℂ → ℂ) (p : ℂ) := ZeroOfOrder f p 1
abbrev SimpleZero := p122_l14

lemma analytic (o : IsOpen U) (d : Holomorphic f U) : AnalyticOnNhd ℂ f U :=
  fun _ h => ((p027_l15 o).mp d).analyticAt (o.mem_nhds h)

lemma zeroValue (h : ZeroOfOrder f p k) : f p = 0 :=
  h.2.1.analyticOrderAt_ne_zero.mp (h.2.2 ▸ by exact_mod_cast h.1.ne')

lemma zeroGerm (h : ZeroOfOrder f p k) : ∀ᶠ z in 𝓝[≠] p, f z ≠ 0 := by
  obtain ⟨g,a,b,c⟩ := h.2.1.analyticOrderAt_eq_natCast.mp h.2.2
  filter_upwards [self_mem_nhdsWithin, c.filter_mono nhdsWithin_le_nhds,
    (a.continuousAt.eventually (isOpen_ne.mem_nhds b)).filter_mono nhdsWithin_le_nhds]
    with z hz e n
  rw [e,smul_eq_mul]
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hz)) n

lemma isolatedOrder (a : AnalyticAt ℂ f p) (v : f p = 0)
    (n : ∀ᶠ z in 𝓝[≠] p, f z ≠ 0) : ∃ k, ZeroOfOrder f p k := by
  have b : analyticOrderAt f p ≠ ⊤ := by
    intro t
    obtain ⟨z,h,j⟩ := (n.and ((analyticOrderAt_eq_top.mp t).filter_mono nhdsWithin_le_nhds)).exists
    exact h j
  have e := ENat.coe_toNat b
  refine ⟨_,Nat.pos_of_ne_zero ?_,a,e.symm⟩
  intro h
  exact (a.analyticOrderAt_ne_zero.mpr v) (by rw [← e,h,Nat.cast_zero])

theorem p122_l05 (o : IsOpen U) (c : IsPreconnected U) (d : Holomorphic f U) :
    EqOn f 0 U ∨ ∀ p ∈ U, f p = 0 → ∃ k, ZeroOfOrder f p k := by
  refine or_iff_not_imp_left.mpr fun n p hp v => isolatedOrder (analytic o d p hp) v ?_
  by_contra! e
  exact n ((analytic o d).eqOn_zero_of_preconnected_of_frequently_eq_zero c hp e)
abbrev IsolatedZerosOrZero := @p122_l05

def Factor (f : ℂ → ℂ) (p : ℂ) (U : Set ℂ) (k : ℕ) (g : ℂ → ℂ) :=
  Holomorphic g U ∧ g p ≠ 0 ∧ ∀ z ∈ U, f z = (z-p)^k*g z

lemma factorIff (o : IsOpen U) (d : Holomorphic f U) (hp : p ∈ U) :
    analyticOrderAt f p = k ↔ ∃ g, Factor f p U k g := by
  rw [(analytic o d p hp).analyticOrderAt_eq_natCast]
  constructor
  · rintro ⟨g,a,b,c⟩
    let G := Function.update (fun z => f z / (z-p)^k) p (g p)
    have e : G =ᶠ[𝓝 p] g := by
      filter_upwards [c] with z hz
      by_cases h : z = p
      · simp [G,h]
      simp [G,h,hz,smul_eq_mul,mul_div_cancel_left₀ _ (pow_ne_zero k (sub_ne_zero.mpr h))]
    refine ⟨G,?_,by rwa [e.eq_of_nhds],?_⟩
    · intro z hz
      by_cases h : z = p
      · subst z; exact a.differentiableAt.congr_of_eventuallyEq e
      apply ((d z hz).div ((differentiableAt_fun_id.sub_const p).pow k)
        (pow_ne_zero k (sub_ne_zero.mpr h))).congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds h] with x hx
      simp [G,hx]
    · intro z _
      by_cases h : z = p
      · subst z; rw [e.eq_of_nhds]; exact c.self_of_nhds
      simp only [G,Function.update_of_ne h,mul_div_cancel₀ _ (pow_ne_zero k (sub_ne_zero.mpr h))]
  rintro ⟨g,u,b,c⟩
  exact ⟨g,analytic o u p hp,b,(o.eventually_mem hp).mono c⟩

theorem lemma_5_1_1 (o : IsOpen U) (d : Holomorphic f U) (hp : p ∈ U)
    (v : f p = 0) (n : ∀ᶠ z in 𝓝[≠] p, f z ≠ 0) :
    ∃! k : ℕ, (∃ g, Factor f p U k g) ∧ 0 < k ∧
      IsLeast {j : ℕ | iteratedDeriv j f p ≠ 0} k := by
  obtain ⟨k,h⟩ := isolatedOrder (analytic o d p hp) v n
  obtain ⟨b,e⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero h.2.1).mp h.2.2
  refine ⟨k,⟨(factorIff o d hp).mp h.2.2,h.1,e,fun i hi =>
    le_of_not_gt fun l => hi (b i l)⟩,fun j hj => ?_⟩
  exact_mod_cast ((factorIff o d hp).mpr hj.1).symm.trans h.2.2
abbrev UniqueZeroExponent := @lemma_5_1_1

theorem p122_l24 (d : Holomorphic f U) (hp : p ∈ U) (v : f p ≠ 0) :
    analyticOrderAt f p = 0 ∧ Factor f p U 0 f :=
  ⟨analyticOrderAt_eq_zero.mpr (.inr v),d,v,by simp⟩
abbrev NonzeroOrderZero := @p122_l24

theorem p123_l03 (o : IsOpen U) (c : IsPreconnected U) (d : Holomorphic f U)
    (hp : p ∈ U) (e : ∀ j, iteratedDeriv j f p = 0) : EqOn f 0 U := by
  rcases p122_l05 o c d with h|h
  · exact h
  have v : f p = 0 := by simpa using e 0
  obtain ⟨k,a⟩ := h p hp v
  exact False.elim (((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero a.2.1).mp a.2.2).2 (e k))
abbrev NoFlatNonzeroGerm := @p123_l03

lemma factorList (o : IsOpen U) (S : Finset ℂ) (m : ℂ → ℕ) (d : Holomorphic f U)
    (s : ↑S ⊆ U) (v : ∀ z ∈ S, ZeroOfOrder f z (m z)) :
    ∃ g, Holomorphic g U ∧ (∀ z ∈ S, g z ≠ 0) ∧
      ∀ z ∈ U, f z = (∏ x ∈ S, (z-x)^m x)*g z := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f,d,by simp,by simp⟩
  | @insert p S n ih =>
    have hp := s (Finset.mem_insert_self p S)
    have sub : ↑S ⊆ U := fun _ h => s (Finset.mem_insert_of_mem h)
    obtain ⟨g,a,b,e⟩ := (factorIff o d hp).mp (v _ (Finset.mem_insert_self p S)).2.2
    have w (z) (hz : z ∈ S) : ZeroOfOrder g z (m z) := by
      have t := v _ (Finset.mem_insert_of_mem hz)
      have l : z ≠ p := ne_of_mem_of_not_mem hz n
      have A : AnalyticAt ℂ (fun y => (y-p)^m p) z :=
        (analyticAt_id.sub analyticAt_const).pow _
      have B := analytic o a z (sub hz)
      have E : f =ᶠ[𝓝 z] (fun y => (y-p)^m p) * g := (o.eventually_mem (sub hz)).mono e
      refine ⟨t.1,B,?_⟩
      simpa only [analyticOrderAt_congr E,analyticOrderAt_mul A B,
        A.analyticOrderAt_eq_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr l)),zero_add] using t.2.2
    obtain ⟨G,u,r,q⟩ := ih a sub w
    refine ⟨G,u,?_,fun z hz => by rw [e _ hz,q _ hz,Finset.prod_insert n]; ring⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|h
    · exact fun l => b (by rw [q _ hp,l,mul_zero])
    exact r _ h

theorem exercise_5_1_2 (o : IsOpen U) (S : Finset ℂ) (m : ℂ → ℕ) (d : Holomorphic f U)
    (s : ↑S ⊆ U) (v : ∀ z ∈ S, ZeroOfOrder f z (m z)) (w : ∀ z ∈ U, f z = 0 → z ∈ S) :
    ∃ g, Holomorphic g U ∧ (∀ z ∈ U, g z ≠ 0) ∧
      ∀ z ∈ U, f z = (∏ x ∈ S, (z-x)^m x)*g z := by
  obtain ⟨g,a,b,e⟩ := factorList o S m d s v
  exact ⟨g,a,fun z h l => b _ (w _ h (by rw [e z h,l,mul_zero])) l,e⟩
abbrev RemoveFiniteZeros := @exercise_5_1_2

lemma rootUnit (s : Simply U) (hp : p ∈ U) (d : Holomorphic f U)
    (v : ∀ z ∈ U, f z ≠ 0) (h : 0 < k) :
    ∃ g, Holomorphic g U ∧ g p = 0 ∧ deriv g p ≠ 0 ∧
      ∀ z ∈ U, (z-p)^k*f z = g z ^ k := by
  obtain ⟨g,a,b⟩ := corollary_4_3_5 s d v k h
  refine ⟨fun z => (z-p)*g z,fun z hz =>
    (differentiableAt_fun_id.sub_const _).mul (a z hz),by simp,?_,
    fun z hz => by rw [mul_pow,b z hz]⟩
  rw [(((hasDerivAt_id' p).sub_const p).fun_mul (a _ hp).hasDerivAt).deriv]
  simpa using (show g p ≠ 0 from fun t => v _ hp (by rw [← b _ hp,t,zero_pow h.ne']))

theorem exercise_5_1_3_a (s : Simply U) (hp : p ∈ U) (d : Holomorphic f U)
    (v : ZeroOfOrder f p k) (w : ∀ z ∈ U, f z = 0 → z = p) :
    ∃ g, Holomorphic g U ∧ g p = 0 ∧ deriv g p ≠ 0 ∧ ∀ z ∈ U, f z = g z ^ k := by
  obtain ⟨G,a,b,e⟩ := (factorIff s.1.1 d hp).mp v.2.2
  obtain ⟨g,u,l,r,q⟩ := rootUnit s hp a (fun z hz t => by
    have := w _ hz (by rw [e z hz,t,mul_zero])
    exact b (this ▸ t)) v.1
  exact ⟨g,u,l,r,fun z hz => (e _ hz).trans (q _ hz)⟩
abbrev SingleZeroRoot := @exercise_5_1_3_a

theorem exercise_5_1_3_b (s : Simply U) (hp : p ∈ U) (S : Finset ℂ) (m : ℂ → ℕ)
    (n : p ∉ S) (d : Holomorphic f U) (sub : ↑S ⊆ U) (v : ZeroOfOrder f p k)
    (b : ∀ z ∈ S, ZeroOfOrder f z (m z)) (w : ∀ z ∈ U, f z = 0 → z = p ∨ z ∈ S) :
    ∃ g, Holomorphic g U ∧ g p = 0 ∧ deriv g p ≠ 0 ∧
      ∀ z ∈ U, f z = (∏ x ∈ S, (z-x)^m x)*g z ^ k := by
  classical
  obtain ⟨G,a,c,e⟩ := exercise_5_1_2 s.1.1 (insert p S) (Function.update m p k) d
    (by rw [Finset.coe_insert]; exact Set.insert_subset hp sub) (by
      intro z hz
      by_cases h : z = p
      · simpa [h] using v
      simpa [h] using b z ((Finset.mem_insert.mp hz).resolve_left h))
    (fun z hz l => Finset.mem_insert.mpr (w z hz l))
  obtain ⟨g,u,l,r,q⟩ := rootUnit s hp a c v.1
  refine ⟨g,u,l,r,fun z hz => ?_⟩
  rw [e z hz,Finset.prod_insert n,Function.update_self,← q z hz,
    Finset.prod_congr (s₁ := S) (s₂ := S) rfl
      (show ∀ x ∈ S, (z-x)^Function.update m p k x = (z-x)^m x from
        fun x hx => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hx n)])]
  ring
abbrev RootWithOtherZeros := @exercise_5_1_3_b

lemma simplyBall {r : ℝ} (h : 0 < r) : Simply (ball p r) :=
  exercise_4_3_1_a isOpen_ball ⟨p,mem_ball_self h,(convex_ball _ _).starConvex (mem_ball_self h)⟩

theorem theorem_5_1_3 (o : IsOpen U) (hp : p ∈ U) (d : Holomorphic f U)
    (v : ZeroOfOrder f p k) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ ∃ g, Holomorphic g V ∧ g p = 0 ∧
      deriv g p ≠ 0 ∧ ∀ z ∈ V, f z = g z ^ k := by
  obtain ⟨r,h,t⟩ := Metric.mem_nhds_iff.mp ((o.eventually_mem hp).and
    (eventually_nhdsWithin_iff.mp (zeroGerm v)))
  have sub : ball p r ⊆ U := fun _ hz => (t hz).1
  exact ⟨_,sub,isOpen_ball,mem_ball_self h,exercise_5_1_3_a (simplyBall h)
    (mem_ball_self h) (fun z hz => d z (sub hz)) v fun _ hz a =>
      by_contra fun n => (t hz).2 n a⟩
abbrev LocalPowerCoordinate := @theorem_5_1_3

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
