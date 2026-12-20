import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Hartogs
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.CompactHoles

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter02 Chapter03 Function Set Filter Metric
open scoped Topology ContDiff
variable {n : ℕ} {U K V : Set (Space n)} {f : Space n → ℂ}

theorem p136_l17 :
    DifferentiableOn ℂ (fun z : ℂ => z⁻¹) {0}ᶜ ∧
      IsConnected ({0}ᶜ : Set ℂ) ∧ ¬ ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        EqOn F (fun z => z⁻¹) {0}ᶜ := by
  have rank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]; norm_num
  refine ⟨differentiableOn_id.inv (fun _ h => h),
    isConnected_compl_singleton_of_one_lt_rank rank 0,?_⟩
  rintro ⟨F,d,e⟩
  have m : (fun z => z * F z) =ᶠ[𝓝[≠] 0] fun _ => (1:ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [e hz,mul_inv_cancel₀ hz]
  have a := (continuous_id.mul d.continuous).continuousAt.continuousWithinAt
    (x := (0:ℂ)) (s := {0}ᶜ)
  have bad := tendsto_nhds_unique a (tendsto_const_nhds.congr' m.symm)
  simp at bad
abbrev PlaneHolePole := p136_l17

theorem exercise_4_3_2_counterexample :
    ¬ ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z ≠ 0,
      ¬ Bornology.IsBounded (connectedComponentIn ({0}ᶜ : Set ℂ) z) → F z = z⁻¹ := by
  rintro ⟨F,d,e⟩
  refine p136_l17.2.2 ⟨F,d,fun z hz => e _ hz ?_⟩
  rw [p136_l17.2.1.isPreconnected.connectedComponentIn hz]
  intro b
  obtain ⟨R,p,t⟩ := b.exists_pos_norm_lt
  have h := t R (show (R:ℂ) ∈ ({0}ᶜ : Set ℂ) by simpa using p.ne')
  simpa [abs_of_pos p] using h
abbrev PoleOnUnboundedPlaneComponent := exercise_4_3_2_counterexample

theorem exercise_4_3_3 (u : Chapter00.p006_l08 U) (k : IsCompact K)
    (h : ¬ IsPreconnected (U \ K)) :
    ∃ f : Space n → ℂ, DifferentiableOn ℂ f (U \ K) ∧
      ¬ ∃ F, DifferentiableOn ℂ F U ∧ EqOn F f (U \ K) := by
  classical
  rw [isPreconnected_iff_subset_of_disjoint] at h
  push Not at h
  obtain ⟨A,D,a,b,v,w,r,t⟩ := h
  obtain ⟨x,hx,nx⟩ := not_subset.mp r
  obtain ⟨y,hy,ny⟩ := not_subset.mp t
  let f (z : Space n) : ℂ := if z ∈ A then 1 else 0
  have o := u.1.sdiff k.isClosed
  have one {z} (hz : z ∈ A) : f =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [a.mem_nhds hz] with p hp; simp [f,hp]
  have zero {z} (hz : z ∈ U \ K) (nz : z ∉ A) : f =ᶠ[𝓝 z] 0 := by
    filter_upwards [o.mem_nhds hz,b.mem_nhds ((v hz).resolve_left nz)] with p hp dp
    have ne : p ∉ A := fun m => Set.notMem_empty p
      (w ▸ (show p ∈ (U \ K) ∩ (A ∩ D) from ⟨hp,m,dp⟩))
    simp [f,ne]
  refine ⟨f,fun z hz => DifferentiableAt.differentiableWithinAt ?_,?_⟩
  · by_cases m : z ∈ A
    · exact (differentiableAt_const _).congr_of_eventuallyEq (one m)
    exact (differentiableAt_const _).congr_of_eventuallyEq (zero hz m)
  rintro ⟨F,d,e⟩
  have q := p025_l23 u (of_joint u.1 d) (of_joint u.1 (differentiableOn_const _)) hx.1
    ((e.eventuallyEq_of_mem (o.mem_nhds hx)).trans (zero hx nx)) hy.1
  simp [e hy,f,(v hy).resolve_right ny] at q
  exact one_ne_zero q
abbrev DisconnectedHoleObstruction := @exercise_4_3_3

theorem corollary_4_3_2 (hn : 2 ≤ n) (u : Chapter00.p006_l08 U)
    (d : DifferentiableOn ℂ f U) (m : {x ∈ U | f x = 0}.Nonempty) :
    ¬ IsCompact {x ∈ U | f x = 0} := by
  intro k
  let K := {x ∈ U | f x = 0}
  have s : K ⊆ U := fun _ h => h.1
  have ne : (U \ K).Nonempty := by
    by_contra e
    have q : U = K := Subset.antisymm (fun x hx =>
      Classical.byContradiction fun a => e ⟨x,hx,a⟩) s
    have a : IsClopen U := ⟨by rw [q]; exact k.isClosed,u.1⟩
    have b := a.eq_univ u.2.nonempty
    exact unbounded_space ⟨0,by omega⟩ ((show IsCompact K from k).isBounded.subset
      (by rw [← q,b]))
  have c : IsConnected (U \ K) :=
    ⟨ne,by simpa [regularSet,K,Set.ext_iff] using! exercise_1_6_5 u (of_joint u.1 d)⟩
  have t (x) (hx : x ∈ U \ K) : f x ≠ 0 := fun e => hx.2 ⟨hx.1,e⟩
  obtain ⟨F,h,e,_⟩ := theorem_4_3_1 hn u k s c ((d.mono sdiff_subset).inv t)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,ny⟩ := m
  have q : EqOn (fun z => f z * F z) (fun _ => 1) U := by
    apply p025_l23 u (of_joint u.1 (d.mul h)) (of_joint u.1 (differentiableOn_const _)) hx.1
    filter_upwards [(u.1.sdiff k.isClosed).mem_nhds hx] with z hz
    simpa [e hz,t z hz] using mul_inv_cancel₀ (t z hz)
  simpa [ny] using q hy
abbrev ZeroSetCannotBeCompact := @corollary_4_3_2

theorem p136_l45 (hn : 2 ≤ n) (u : Chapter00.p006_l08 U)
    (b : Bornology.IsBounded U) (c : IsConnected (frontier U))
    (o : IsOpen V) (s : frontier U ⊆ V) (d : DifferentiableOn ℂ f V) :
    ∃ W F, IsOpen W ∧ closure U ⊆ W ∧ DifferentiableOn ℂ F W ∧ EqOn F f (frontier U) := by
  obtain ⟨x,hx⟩ := c.nonempty
  let C := connectedComponentIn V x
  have a : IsOpen C := o.connectedComponentIn
  have r : frontier U ⊆ C := c.isPreconnected.subset_connectedComponentIn hx s
  have l : (U ∩ C).Nonempty := by
    obtain ⟨w,m,h⟩ := mem_closure_iff_nhds.mp hx.1 C (a.mem_nhds (r hx))
    exact ⟨w,h,m⟩
  have t := isConnected_connectedComponentIn_iff.mpr (s hx)
  let W := U ∪ C
  have dw : Chapter00.p006_l08 W := ⟨u.1.union a,u.2.nonempty.mono subset_union_left,
    IsPreconnected.union' l u.2.isPreconnected t.isPreconnected⟩
  have j : closure U ⊆ W := by
    rw [closure_eq_self_union_frontier]; exact union_subset_union Subset.rfl r
  let K := closure U \ C
  have k : IsCompact K := b.isCompact_closure.diff a
  have e : W \ K = C := by
    unfold K W
    exact Set.Subset.antisymm (fun y h => h.1.elim
      (fun m => Classical.byContradiction fun n => h.2 ⟨subset_closure m,n⟩) id)
      (fun y h => ⟨Or.inr h,fun q => q.2 h⟩)
  obtain ⟨F,h,q,_⟩ := theorem_4_3_1 hn dw k (sdiff_subset.trans j)
    (by rw [e]; exact t) (f := f) (by rw [e]; exact d.mono (connectedComponentIn_subset _ _))
  rw [e] at q
  exact ⟨W,F,dw.1,j,h,q.mono r⟩
abbrev FillConnectedBoundaryCollar := @p136_l45

theorem corollary_4_3_3 (hn : 2 ≤ n) (u : Chapter00.p006_l08 U) (b : Bornology.IsBounded U)
    (c : IsConnected (frontier U)) (a : AnalyticRegularLevel (frontier U))
    (cr : SmoothCR (frontier U) f) (r : RegularOnSubset ω (frontier U) f) :
    ∃ W F, IsOpen W ∧ closure U ⊆ W ∧ DifferentiableOn ℂ F W ∧ EqOn F f (frontier U) := by
  obtain ⟨V,g,o,s,d,e⟩ := exercise_3_2_13 a cr r
  obtain ⟨W,F,h,t,l,u⟩ := p136_l45 hn u b c o s d
  exact ⟨W,F,h,t,l,u.trans e⟩
abbrev SeveriFilling := @corollary_4_3_3

theorem exercise_4_3_5 (hn : 2 ≤ n) (b : Bornology.IsBounded U) (d : definition_2_1_1 U) :
    IsConnected Uᶜ := by
  obtain ⟨R,p,t⟩ := b.subset_ball_lt 0 0
  have rank : 1 < Module.rank ℝ (Space n) := by
    rw [← Module.finrank_eq_rank]
    have l : 1 < Module.finrank ℝ (Space n) := by
      simp [Space,p013_l04,Module.finrank_pi_fintype,Complex.finrank_real_complex]
      omega
    exact_mod_cast l
  let E := (closedBall (0 : Space n) R)ᶜ
  have far : E ⊆ Uᶜ := fun _ h v => h (ball_subset_closedBall (t v))
  have ec : IsPreconnected E := by
    let m (a : ℝ × Space n) := a.1 • a.2
    have e : E = m '' (Ioi R ×ˢ sphere (0 : Space n) 1) := by
      ext x
      simp only [E,mem_compl_iff,mem_closedBall,dist_zero_right,not_le]
      constructor
      · intro h
        have k := p.trans h
        refine ⟨(‖x‖,‖x‖⁻¹ • x),⟨h,?_⟩,smul_inv_smul₀ k.ne' x⟩
        simp [mem_sphere,norm_smul,abs_of_pos k,k.ne']
      rintro ⟨⟨r,y⟩,⟨a,l⟩,rfl⟩
      change R < ‖r • y‖
      rwa [norm_smul,Real.norm_of_nonneg (p.trans a).le,
        show ‖y‖ = 1 by simpa using mem_sphere.mp l,mul_one]
    rw [e]
    exact (isPreconnected_Ioi.prod (isPreconnected_sphere rank 0 1)).image m
      (by unfold m; fun_prop)
  refine ⟨nonempty_compl.mpr (fun h => unbounded_space ⟨0,by omega⟩ (h ▸ b)),
    (isPreconnected_iff_subset_of_fully_disjoint_closed d.1.1.isClosed_compl).mpr ?_⟩
  intro A B a r cov dis
  have keep (P Q : Set (Space n)) (l : IsClosed P) (q : IsClosed Q) (s : Uᶜ ⊆ P ∪ Q)
      (sep : Disjoint P Q) (v : E ⊆ P) : Uᶜ ⊆ P := by
    let K := Uᶜ ∩ Q
    let D := (Uᶜ ∩ P)ᶜ
    have o : IsOpen D := (d.1.1.isClosed_compl.inter l).isOpen_compl
    have k : IsCompact K := (isCompact_closedBall 0 R).of_isClosed_subset
      (d.1.1.isClosed_compl.inter q) (fun _ h => Classical.byContradiction
        fun m => disjoint_left.mp sep (v m) h.2)
    have sub : K ⊆ D := fun _ h e => disjoint_left.mp sep e.2 h.2
    have eq : D \ K = U := by
      ext x
      exact ⟨fun h => Classical.byContradiction fun y =>
        (s y).elim (fun z => h.1 ⟨y,z⟩) (fun z => h.2 ⟨y,z⟩),
        fun h => ⟨fun z => z.1 h,fun z => z.1 h⟩⟩
    have conn : IsPreconnected Kᶜ := connected_outside o
      (d.1.2.nonempty.mono (by rw [← eq]; exact sdiff_subset)) k sub (by rw [eq]; exact d.1.2.2)
    intro x hx
    by_contra nx
    have xD := sub (show x ∈ K from ⟨hx,(s hx).resolve_left nx⟩)
    let W := connectedComponentIn D x
    have w : IsOpen W := o.connectedComponentIn
    have z : W ⊆ D := connectedComponentIn_subset _ _
    have u : (U ∩ W).Nonempty := by
      by_contra miss
      have c : closure W ⊆ K := closure_minimal (fun y hy => Classical.byContradiction
        fun no => miss ⟨y,by rw [← eq]; exact ⟨z hy,no⟩,hy⟩) k.isClosed
      have closed : IsClosed W := isClosed_of_closure_subset
        (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
          (subset_closure (mem_connectedComponentIn xD)) (c.trans sub))
      have all := (show IsClopen W from ⟨closed,w⟩).eq_univ ⟨x,mem_connectedComponentIn xD⟩
      exact unbounded_space ⟨0,by omega⟩ (k.isBounded.subset (by rw [← all]; exact subset_closure.trans c))
    apply hx
    refine d.2 W (U ∩ W) ⟨d.1.1.inter w,u,Subset.rfl,
      ⟨w,isConnected_connectedComponentIn_iff.mpr xD⟩,fun f df => ?_⟩ (mem_connectedComponentIn xD)
    obtain ⟨F,H,g,h,hc,e⟩ := p136_l03 hn o k sub (f := f) (by rwa [eq])
    have zero := exterior_zero k.isClosed.isOpen_compl conn (unbounded_compl ⟨0,by omega⟩ k) h hc
    rw [eq] at e
    exact ⟨F,g.mono z,fun y hy => by simpa [zero (show y ∈ Kᶜ from fun l => l.1 hy.1)] using e hy.1⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp ec A B a r (far.trans cov)
      (by rw [dis.inter_eq,inter_empty]) with h|h
  · exact Or.inl (keep A B a r cov dis h)
  exact Or.inr (keep B A r a (by rwa [union_comm]) dis.symm h)
abbrev ConnectedComplementOfBoundedHolomorphyDomain := @exercise_4_3_5

theorem exercise_4_3_7_a (hn : 2 ≤ n) (k : IsCompact K) (b : Bornology.IsBounded V) :
    ¬ p032_l27 Kᶜ V := by
  rintro ⟨u,_,F,G,d,_,m,_,left,_⟩
  obtain ⟨R,p,r⟩ := b.exists_pos_norm_lt
  have const (i : Fin n) (x y) (hx : x ∈ Kᶜ) (hy : y ∈ Kᶜ) : F x i = F y i := by
    obtain ⟨f,h,e,_⟩ := theorem_4_3_1 hn ⟨isOpen_univ,isConnected_univ⟩ k (subset_univ _)
      (by simpa [sdiff_eq] using u.2) (f := fun z => F z i) (by simpa [sdiff_eq] using joint u.1 (d i))
    have a : EqOn f (fun z => F z i) Kᶜ := by simpa [sdiff_eq] using e
    have l := differentiableOn_univ.mp h
    obtain ⟨M,j⟩ := k.exists_bound_of_continuousOn l.continuous.continuousOn
    obtain ⟨c,t⟩ := exercise_1_2_13 (of_joint isOpen_univ h)
      (show Bornology.IsBounded (range f) from isBounded_iff_forall_norm_le.mpr
        ⟨max M R,by
          rintro _ ⟨z,rfl⟩
          by_cases hz : z ∈ K
          · exact (j z hz).trans (le_max_left _ _)
          rw [a hz]
          exact ((norm_le_pi_norm (F z) i).trans (r _ (m hz)).le).trans (le_max_right _ _)⟩)
    exact (a hx).symm.trans ((t x).trans ((t y).symm.trans (a hy)))
  obtain ⟨x,hx⟩ := u.2.nonempty
  apply unbounded_compl ⟨0,by omega⟩ k
  apply (isCompact_singleton (x := x)).isBounded.subset
  intro y hy
  exact (left hy).symm.trans ((congrArg G (funext fun i => const i y x hy hx)).trans (left hx))
abbrev CompactExteriorCannotBeBoundedModel := @exercise_4_3_7_a

theorem exercise_4_3_7_b {K : Set ℂ} (k : IsCompact K) (u : IsConnected Kᶜ)
    (ne : (interior K).Nonempty) :
    ∃ (V : Set ℂ) (F G : ℂ → ℂ), IsOpen V ∧ IsConnected V ∧ Bornology.IsBounded V ∧
      DifferentiableOn ℂ F Kᶜ ∧ DifferentiableOn ℂ G V ∧ MapsTo F Kᶜ V ∧
      MapsTo G V Kᶜ ∧ LeftInvOn G F Kᶜ ∧ LeftInvOn F G V := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨r,p,s⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  let F (z : ℂ) := (z-a)⁻¹
  let G (z : ℂ) := z⁻¹ + a
  have n (x) (hx : x ∈ Kᶜ) : x - a ≠ 0 := sub_ne_zero.mpr fun h => hx (h.symm ▸ interior_subset ha)
  have d : DifferentiableOn ℂ F Kᶜ := (differentiableOn_id.sub_const _).inv n
  have l : LeftInvOn G F Kᶜ := fun x _ => by simp [F,G]
  have e : F '' Kᶜ = {0}ᶜ ∩ G ⁻¹' Kᶜ := by
    ext y; constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨inv_ne_zero (n x hx),by simpa [l hx] using hx⟩
    · intro h
      exact ⟨G y,h.2,by simp [F,G]⟩
  have a' : DifferentiableOn ℂ G {0}ᶜ :=
    (differentiableOn_id.inv fun _ h => h).add_const a
  refine ⟨F '' Kᶜ,F,G,?_,u.image F d.continuousOn,?_,d,a'.mono (by rw [e]; exact inter_subset_left),
    mapsTo_image _ _,fun y hy => (e ▸ hy : y ∈ {0}ᶜ ∩ G ⁻¹' Kᶜ).2,l,fun y _ => by simp [F,G]⟩
  · rw [e]
    exact a'.continuousOn.isOpen_inter_preimage isClosed_singleton.isOpen_compl k.isClosed.isOpen_compl
  · apply isBounded_iff_forall_norm_le.mpr
    refine ⟨r⁻¹,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    change ‖(x-a)⁻¹‖ ≤ r⁻¹
    rw [norm_inv]
    exact inv_anti₀ p (le_of_not_gt fun t => hx (s (mem_ball.mpr (by rwa [dist_eq_norm_sub]))))
abbrev ReciprocalBoundedPlaneModel := @exercise_4_3_7_b

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
