import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.Exhaustion
import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.Enlargements

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Set Metric Filter Bornology Complex Chapter01 Chapter03 Chapter04 Chapter06
open scoped Polynomial Topology
variable {K L U D : Set ℂ} {p : ℂ} {P : ℕ → ℂ[X]} {f : ℂ → ℂ}

def p214_l56 (A : Set (ℂ → ℝ)) (K : Set ℂ) :=
  {z | ∀ g ∈ A, ∀ M : ℝ, (∀ w ∈ K, g w ≤ M) → g z ≤ M}
abbrev TestHull := p214_l56

def definition_9_3_1 (K : Set ℂ) :=
  {z | ∀ P : ℂ[X], ∀ M : ℝ, (∀ w ∈ K, ‖P.eval w‖ ≤ M) → ‖P.eval z‖ ≤ M}
abbrev PolynomialHull := definition_9_3_1
abbrev hull := PolynomialHull

theorem p214_l45 (k : IsCompact K) : p ∈ hull K ↔ ∀ Q : ℂ[X], ‖Q.eval p‖ ≤ SupNorm Q.eval K := by
  rcases K.eq_empty_or_nonempty with rfl|h
  · constructor
    · intro a; have b := a 1 0 (by simp); norm_num at b
    intro a; have b := a 1; norm_num [SupNorm,p079_l09] at b
  constructor
  · intro a Q
    obtain ⟨w,_,e,v⟩ := maxValue k h Q.continuous.continuousOn
    rw [e]; exact a Q _ v
  intro a Q M t
  obtain ⟨w,hw,e,_⟩ := maxValue k h Q.continuous.continuousOn
  exact (a Q).trans (e.trans_le (t w hw))
abbrev PolynomialSupremumTest := @p214_l45

def p214_l55 (U : Set ℂ) := ∀ K ⊆ U, IsCompact K → hull K ⊆ U
abbrev PolyConvex := p214_l55

lemma insideHull : K ⊆ hull K := fun _ h _ _ a => a _ h

theorem proposition_9_3_2 (k : IsCompact K) : K ⊆ hull K ∧ IsCompact (hull K) := by
  obtain ⟨M,m⟩ := k.isBounded.exists_norm_le
  refine ⟨insideHull,(isCompact_closedBall (0:ℂ) M).of_isClosed_subset ?_ ?_⟩
  · simp only [hull,PolynomialHull,definition_9_3_1,setOf_forall]
    exact isClosed_iInter fun Q => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le Q.continuous.norm continuous_const
  intro z hz
  simpa [mem_closedBall] using hz Polynomial.X M (by simpa using m)
abbrev CompactPolynomialHull := @proposition_9_3_2

theorem exercise_9_3_4 (h : K ⊆ L) : hull K ⊆ hull L :=
  fun _ m P M b => m P M fun z hz => b z (h hz)
abbrev PolynomialHullMonotonicity := @exercise_9_3_4

lemma frontierHull (b : IsBounded U) : closure U ⊆ hull (frontier U) :=
  fun _ m Q _ h => Complex.norm_le_of_forall_mem_frontier_norm_le b
    ⟨Q.differentiableOn,Q.continuous.continuousOn⟩ h m

theorem example_9_3_3 : hull (sphere (0:ℂ) 1) = closedBall 0 1 := by
  refine Subset.antisymm (fun z hz => ?_) ?_
  · simpa [mem_closedBall] using hz Polynomial.X 1
      (fun w i => by simpa using (mem_sphere_zero_iff_norm.mp i).le)
  simpa [frontier_ball _ one_ne_zero,closure_ball _ one_ne_zero] using
    (frontierHull (U := ball (0:ℂ) 1) isBounded_ball)
abbrev HullOfUnitCircle := example_9_3_3

theorem p215_l35 (h : UniformCauchySeqOn (fun n z => (P n).eval z) atTop K) :
    UniformCauchySeqOn (fun n z => (P n).eval z) atTop (hull K) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε e
  obtain ⟨N,u⟩ := Metric.uniformCauchySeqOn_iff.mp h _ (half_pos e)
  refine ⟨N,fun n hn m hm z hz => lt_of_le_of_lt ?_ (half_lt_self e)⟩
  simpa [dist_eq_norm] using hz (P n-P m) (ε/2)
    (fun w hw => by simpa [dist_eq_norm] using (u n hn m hm w hw).le)
abbrev CauchyOnHull := @p215_l35

theorem exercise_9_3_1 (h : TendstoUniformlyOn (fun n z => (P n).eval z) f atTop K) :
    ∃ g, TendstoUniformlyOn (fun n z => (P n).eval z) g atTop (hull K) := by
  have a := p215_l35 h.uniformCauchySeqOn
  have b (z) : ∃ w, z ∈ hull K → Tendsto (fun n => (P n).eval z) atTop (𝓝 w) := by
    by_cases j : z ∈ hull K
    · obtain ⟨w,t⟩ := cauchySeq_tendsto_of_complete (a.cauchySeq j)
      exact ⟨w,fun _ => t⟩
    exact ⟨0,fun l => (j l).elim⟩
  choose g t using b
  exact ⟨g,a.tendstoUniformlyOn_of_tendsto t⟩
abbrev ExtendPolynomialLimit := @exercise_9_3_1

theorem proposition_9_3_4 (k : IsCompact K)
    (h : TendstoUniformlyOn (fun n z => (P n).eval z) f atTop K) :
    ∃ g, TendstoUniformlyOn (fun n z => (P n).eval z) g atTop (hull K) ∧ EqOn f g K := by
  obtain ⟨g,t⟩ := exercise_9_3_1 h
  exact ⟨g,t,fun _ j => tendsto_nhds_unique (h.tendsto_at j) (t.tendsto_at (insideHull j))⟩
abbrev UniformExtensionToHull := @proposition_9_3_4

lemma separatePole (k : IsCompact K) (hp : p ∉ K) (h : p210_l149 K (Rat {OnePoint.infty}) (kernel p)) :
    ∃ Q : ℂ[X], Q.eval p = 1 ∧ ∀ z ∈ K, ‖Q.eval z‖ < 1/2 := by
  obtain ⟨M,m⟩ := k.exists_bound_of_continuousOn (continuousOn_id.sub (continuousOn_const (c := p)))
  obtain ⟨g,j,t⟩ := h ((1/2)/(|M|+1)) (by positivity)
  obtain ⟨P,rfl⟩ := p209_l23.mp j
  refine ⟨1-(Polynomial.X-Polynomial.C p)*P,by simp,fun z hz => ?_⟩
  have n := sub_ne_zero.mpr (show z ≠ p from fun e => hp (e ▸ hz))
  have b := (lt_div_iff₀ (by positivity : 0 < |M|+1)).mp (t z hz)
  simp only [Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_C]
  rw [show 1-(z-p)*P.eval z = (kernel p z-P.eval z)*(z-p) by
    unfold kernel; field_simp,norm_mul,← dist_eq_norm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((m z hz).trans
    (by linarith [le_abs_self M] : M ≤ |M|+1)) dist_nonneg) b

lemma avoidHull (k : IsCompact K) (hp : p ∉ K)
    (h : p210_l149 K (Rat {OnePoint.infty}) (kernel p)) : p ∉ hull K := by
  obtain ⟨P,t,u⟩ := separatePole k hp h
  intro b
  have j := b P (1/2) (fun z hz => (u z hz).le)
  norm_num [t] at j

theorem p215_l61 (k : IsCompact K) (p : ℂ) :
    IsOpen (connectedComponentIn Kᶜ p) ∧ frontier (connectedComponentIn Kᶜ p) ⊆ K := by
  have o := k.isClosed.isOpen_compl
  exact ⟨o.connectedComponentIn,fun _ h => by_contra fun n =>
    h.2 (o.connectedComponentIn.interior_eq.symm ▸ componentClosure o ⟨h.1,n⟩)⟩
abbrev ComponentFrontierInObstacle := @p215_l61

theorem p215_l70 (k : IsCompact K) (h : p ∉ K) :
    p ∈ hull K ↔ IsBounded (connectedComponentIn Kᶜ p) := by
  constructor
  · exact fun j => by_contra fun n => avoidHull k h (fromExterior k h n) j
  exact fun b => exercise_9_3_4 (p215_l61 k p).2
    (frontierHull b (subset_closure (mem_connectedComponentIn h)))
abbrev FilledBoundedComponents := @p215_l70

theorem theorem_9_3_5 (k : IsCompact K) (e : Exterior K D) : hull K = Dᶜ := by
  ext p
  obtain ⟨⟨q,hq,rfl⟩,b⟩ := e
  by_cases h : p ∈ K
  · exact iff_of_true (insideHull h) fun m => connectedComponentIn_subset _ _ m h
  rw [p215_l70 k h]
  exact ⟨fun m j => b (by rwa [connectedComponentIn_eq j]),fun n => by_contra fun a => n
    (by rw [(p095_l68 k).unique ⟨⟨q,hq,rfl⟩,b⟩
          (show Exterior K (connectedComponentIn Kᶜ p) from ⟨⟨p,h,rfl⟩,a⟩)]
        exact mem_connectedComponentIn h)⟩
abbrev HullIsExteriorComplement := @theorem_9_3_5

theorem p215_l41 (k : IsCompact K) (e : Exterior K D) (m : p ∈ D) :
    IsCompact (insert p Dᶜ) ∧ IsConnected (insert p Dᶜ)ᶜ ∧
    IsConnected (outside (insert p Dᶜ)) ∧
    ∃ Q : ℂ[X], Q.eval p = 1 ∧ ∀ z ∈ Dᶜ, ‖Q.eval z‖ < 1/2 := by
  have a : IsCompact Dᶜ := (theorem_9_3_5 k e) ▸ (proposition_9_3_2 k).2
  have u : PlaneDomain D := by
    obtain ⟨⟨q,hq,rfl⟩,_⟩ := e
    exact ⟨(p215_l61 k q).1,isConnected_connectedComponentIn_iff.mpr hq⟩
  have c := (punctureDomain u m).2
  have z : (insert p Dᶜ)ᶜ = D \ {p} := by ext; simp [and_comm]
  have h : ¬ IsBounded (D \ {p}) := fun b => e.2
    ((b.union (isBounded_singleton (x := p))).subset (by
      intro w hw
      by_cases j : w = p
      · exact .inr j
      exact .inl ⟨hw,j⟩))
  refine ⟨a.insert _,by rwa [z],?_,separatePole a (not_not.mpr m)
    (fromExterior a (not_not.mpr m) ?_)⟩
  · refine ⟨⟨_,infinityOutside⟩,isPreconnected_of_forall OnePoint.infty ?_⟩
    intro x hx
    cases x using OnePoint.rec with
    | infty => exact ⟨{OnePoint.infty},singleton_subset_iff.mpr hx,rfl,rfl,isPreconnected_singleton⟩
    | coe q =>
      have b := finiteOutside.mp hx
      refine ⟨_,connectedComponentIn_subset _ (finPt q),
        (infinityComponent (a.insert p) b).mpr ?_,mem_connectedComponentIn hx,
        isPreconnected_connectedComponentIn⟩
      rw [z,c.isPreconnected.connectedComponentIn (by rwa [← z])]; exact h
  rw [compl_compl,u.2.isPreconnected.connectedComponentIn m]; exact e.2
abbrev ExteriorPointSeparation := @p215_l41

theorem p216_l20 (u : PlaneDomain U) (k : IsCompact K) (s : K ⊆ U)
    (h : CompactLimit (fun n z => (P n).eval z) f U) :
    PlaneDomain (U ∪ hull K) ∧ ∃ g, EqOn f g U ∧ DifferentiableOn ℂ g (U ∪ hull K) ∧
      CompactLimit (fun n z => (P n).eval z) g (U ∪ hull K) := by
  classical
  have t : U ∪ hull K = U ∪ interior (hull K) := by
    refine Subset.antisymm ?_ (union_subset_union_right _ interior_subset)
    rintro p (hp|hp)
    · exact .inl hp
    by_cases j : p ∈ K
    · exact .inl (s j)
    have b := (p215_l70 k j).mp hp
    exact .inr (mem_interior_iff_mem_nhds.mpr (mem_of_superset
      ((p215_l61 k p).1.mem_nhds (mem_connectedComponentIn j))
      (fun q hq => (p215_l70 k (connectedComponentIn_subset _ _ hq)).mpr
        (by rwa [← connectedComponentIn_eq hq]))))
  have c : IsConnected (U ∪ hull K) := by
    obtain ⟨x,hx⟩ := u.2.nonempty
    refine ⟨⟨x,.inl hx⟩,isPreconnected_of_forall x ?_⟩
    intro p hp
    by_cases j : p ∈ U
    · exact ⟨U,subset_union_left,hx,j,u.2.isPreconnected⟩
    have l : p ∉ K := fun a => j (s a)
    let B := connectedComponentIn Kᶜ p
    have b : IsBounded B := (p215_l70 k l).mp (hp.resolve_left j)
    have m : p ∈ B := mem_connectedComponentIn l
    have y : B ≠ univ := by
      intro e
      obtain ⟨R,w⟩ := b.exists_norm_le
      have a := w ((|R|+1:ℝ):ℂ) (by rw [e]; trivial)
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < |R|+1 by positivity)] at a
      linarith [le_abs_self R]
    obtain ⟨z,hz⟩ := nonempty_frontier_iff.mpr ⟨⟨p,m⟩,y⟩
    have v := (p215_l61 k p).2 hz
    refine ⟨U ∪ closure B,union_subset_union Subset.rfl
      ((frontierHull b).trans (exercise_9_3_4 (p215_l61 k p).2)),.inl hx,
      .inr (subset_closure m),u.2.isPreconnected.union z (s v) hz.1
        isPreconnected_connectedComponentIn.closure⟩
  obtain ⟨F,a,_⟩ := proposition_9_3_4 k (h K s k)
  let g := fun z => if z ∈ U then f z else F z
  have b : EqOn f g U := fun _ i => (if_pos i).symm
  have w : EqOn F g (hull K) := by
    intro z hz
    by_cases i : z ∈ U
    · exact (tendsto_nhds_unique (a.tendsto_at hz)
        ((h {z} (singleton_subset_iff.mpr i) isCompact_singleton).tendsto_at (mem_singleton z))).trans
          (b i)
    exact (if_neg i).symm
  have o : IsOpen (U ∪ hull K) := by rw [t]; exact u.1.union isOpen_interior
  have L : CompactLimit (fun n z => (P n).eval z) g (U ∪ hull K) := by
    rw [t]
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact (u.1.union isOpen_interior)).mp
    exact TendstoLocallyUniformlyOn.union u.1 isOpen_interior
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact u.1).mpr
        (fun A i j => (h A i j).congr_right (b.mono i)))
      (((a.congr_right w).mono interior_subset).tendstoLocallyUniformlyOn)
  exact ⟨⟨o,c⟩,g,b,(theorem_3_4_5 o L (fun n => (P n).differentiableOn)).1,L⟩
abbrev HolomorphicExtensionAcrossFilledHoles := @p216_l20

theorem p216_l25 {V : Set ℂ} (v : PlaneDomain V) (o : IsOpen U) (a : U.Nonempty)
    (s : U ⊆ V) (n : p ∉ U) (d : DifferentiableOn ℂ f V) (h : EqOn f (kernel p) U) :
    EqOn f (kernel p) (V \ {p}) ∧ p ∉ V := by
  obtain ⟨x,hx⟩ := a
  have j : (fun z => (z-p)*f z) =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [o.eventually_mem hx] with z hz
    rw [h hz,kernel,mul_inv_cancel₀ (sub_ne_zero.mpr (fun e : z = p => n (e ▸ hz)))]
  have t := (((differentiableOn_id.sub_const p).mul d).analyticOnNhd v.1).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (1:ℂ)))
      v.2.isPreconnected (s hx) j
  refine ⟨fun z hz => ?_,fun hp => by simpa using t hp⟩
  have b : z-p ≠ 0 := sub_ne_zero.mpr hz.2
  exact mul_left_cancel₀ b ((t hz.1).trans (mul_inv_cancel₀ b).symm)
abbrev ReciprocalCannotExtendThroughPole := @p216_l25

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09
