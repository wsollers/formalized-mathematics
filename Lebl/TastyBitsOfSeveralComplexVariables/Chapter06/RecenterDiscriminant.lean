import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.BasisDiscriminants

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 ProjectionFrame JointDiscriminant SheetSelection Metric
open scoped Topology
namespace CoordinateTests
variable {n m k l : ℕ} {U : Set (Space n)} {D : Set ℂ} {R r : ℝ}

/-- A change of transverse coordinates in a fixed projection direction.
The new height is the old height plus h of the base point. -/
def recenter (F : Space m × ℂ → ℂ) (A : Space n → Space m) (h : Space n → ℂ)
    (z : Space n × ℂ) := F (A z.1,z.2 - h z.1)

/-- Each old root moves continuously on the regular base. A new
boundary free of roots keeps the same subset inside the new disc. -/
lemma stable {B : Set (Space m)} {F : Space m × ℂ → ℂ} {Δ : Space m → ℂ}
    {A : Space n → Space m} {h : Space n → ℂ}
    (o : IsOpen B) (hol : DifferentiableOn ℂ F (B ×ˢ D)) (disc : p178_l09 B D F k Δ)
    (ca : Continuous A) (ch : Continuous h) {x} (i : A x ∈ B) (nz : Δ (A x) ≠ 0)
    (small : ∀ᶠ y in 𝓝 x, ∀ t ∈ ball (0:ℂ) r, t - h y ∈ D)
    (boundary : ∀ t ∈ sphere (0:ℂ) r, recenter F A h (x,t) ≠ 0) (d : IsOpen D) :
    ∀ᶠ y in 𝓝 x, (zerosAt (recenter F A h) (ball 0 r) y).ncard =
      (zerosAt (recenter F A h) (ball 0 r) x).ncard := by
  classical
  let E := regularSet B Δ
  have op : IsOpen E := disc.1.continuousOn.isOpen_inter_preimage o
    (isClosed_singleton (x := (0:ℂ))).isOpen_compl
  have count (q) (j : q ∈ E) := And.intro (disc.2.2 _ j.1).1 ((disc.2.2 _ j.1).2.1 j.2)
  obtain ⟨W,T,α,_,_,w,a,_,apart,values,data⟩ := exercise_6_3_2 op d
    (hol.mono (Set.prod_mono inter_subset_left Subset.rfl)) ⟨i,nz⟩ count
  let β (y : Space n) (j : Fin k) := α j (A y) + h y
  let J := {j | β x j ∈ ball (0:ℂ) r}
  have stable (j) : ∀ᶠ y in 𝓝 x, β y j ∈ ball (0:ℂ) r ↔ j ∈ J := by
    have cont : ContinuousAt (fun y => dist (β y j) 0) x :=
      ((((data j).2.2.2.1.continuousOn.continuousAt (w.1.mem_nhds a)).comp
        ca.continuousAt).add ch.continuousAt).dist continuousAt_const
    have off : dist (β x j) 0 ≠ r := by
      intro eq
      apply boundary _ (mem_sphere.mpr eq)
      change F (A x,α j (A x) + h x - h x) = 0
      rw [add_sub_cancel_right]
      exact ((values _ a).symm.subset (mem_range_self j)).2
    rcases lt_or_gt_of_ne off with lt|gt
    · exact (cont.eventually (gt_mem_nhds lt)).mono fun _ m => iff_of_true m lt
    exact (cont.eventually (lt_mem_nhds gt)).mono fun _ m =>
      iff_of_false (not_lt_of_ge m.le) (not_lt_of_ge gt.le)
  have same : ∀ᶠ y in 𝓝 x,
      (zerosAt (recenter F A h) (ball 0 r) y).ncard = Nat.card J := by
    filter_upwards [small,eventually_all.mpr stable,ca.continuousAt.eventually
      (w.1.eventually_mem a)] with y inside eq j
    have labels : zerosAt (recenter F A h) (ball 0 r) y = range (fun i : J => β y i) := by
      ext t
      constructor
      · rintro ⟨m,zero⟩
        obtain ⟨b,label⟩ := (values _ j).subset ⟨inside t m,zero⟩
        have e : β y b = t := (eq_sub_iff_add_eq.mp label)
        exact ⟨⟨b,(eq b).mp (e.symm ▸ m)⟩,e⟩
      rintro ⟨b,rfl⟩
      refine ⟨(eq b).mpr b.property,?_⟩
      change F (A y,α b (A y) + h y - h y) = 0
      rw [add_sub_cancel_right]
      exact ((values _ j).symm.subset (mem_range_self b.val)).2
    rw [labels,Set.ncard_range_of_injective]
    intro u v e
    apply Subtype.ext
    by_contra ne
    have value : α u.val (A y) = α v.val (A y) := add_right_cancel e
    exact disjoint_left.mp (apart ne) ((data _).2.2.1 j) (value.symm ▸ (data _).2.2.1 j)
  exact same.mono fun _ e => e.trans same.self_of_nhds.symm

/-- A smaller projection cylinder around the center avoids all other
central roots. Its discriminant stays nonzero wherever the old one is
nonzero, by local constancy of the number of roots and density. -/
lemma prepare {B : Set (Space m)} {F : Space m × ℂ → ℂ} {Δ : Space m → ℂ}
    {A : Space n → Space m} {h : Space n → ℂ}
    {ε : ℝ} (εpos : 0 < ε) (o : IsOpen B) (big : 0 < R) (hol : DifferentiableOn ℂ F (B ×ˢ ball 0 R))
    (disc : p178_l09 B (ball 0 R) F k Δ)
    (ca : Differentiable ℂ A) (ch : Differentiable ℂ h) (i : A 0 ∈ B) (zero : h 0 = 0) :
    ∃ a r l δ, 0 < (a:ℝ) ∧ 0 < (r:ℝ) ∧ a < ε ∧ r < ε ∧
      (∀ x ∈ ball 0 a, A x ∈ B ∧ ∀ t ∈ closedBall (0:ℂ) r, t - h x ∈ ball 0 R) ∧
      DifferentiableOn ℂ (recenter F A h) (ball 0 a ×ˢ ball 0 r) ∧
      (∀ x ∈ ball 0 a, ∀ t ∈ sphere (0:ℂ) r, recenter F A h (x,t) ≠ 0) ∧
      p178_l09 (ball 0 a) (ball 0 r) (recenter F A h) l δ ∧
      (∀ x ∈ ball 0 a, Δ (A x) ≠ 0 → δ x ≠ 0) ∧
      (∀ t ∈ ball (0:ℂ) r, recenter F A h (0,t) = 0 → t = 0) := by
  let Z := p176_l46 (ball 0 R) (fun t => F (A 0,t))
  have closed : IsClosed (Z \ {0}) := ((disc.2.2 _ i).1.sdiff).isClosed
  have away : (0 : ℂ) ∈ (Z \ {0})ᶜ := fun j => j.2 rfl
  obtain ⟨r₀,rp₀,small₀⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds (0:ℂ) big) (closed.isOpen_compl.mem_nhds away))
  let r := min r₀ (ε/2)
  have rp : 0 < r := lt_min rp₀ (half_pos εpos)
  have small := (closedBall_subset_closedBall (min_le_left r₀ (ε/2))).trans small₀
  let G := recenter F A h
  have isolate (t) (j : t ∈ closedBall (0:ℂ) r) (hit : G (0,t) = 0) : t = 0 := by
    have root : F (A 0,t) = 0 := by simpa [G,recenter,zero] using hit
    exact Classical.byContradiction fun ne => (small j).2 ⟨⟨(small j).1,root⟩,ne⟩
  let transform (z : Space n × ℂ) := (A z.1,z.2 - h z.1)
  have d : Differentiable ℂ transform := by unfold transform;fun_prop
  have diff (z : Space n × ℂ) (j : A z.1 ∈ B) (t : z.2 - h z.1 ∈ ball 0 R) :
      DifferentiableAt ℂ G z := (hol.differentiableAt ((o.prod isOpen_ball).mem_nhds
        (show transform z ∈ B ×ˢ ball 0 R from ⟨j,t⟩))).comp z (d z)
  have inside : ∀ᶠ x in 𝓝 (0:Space n), ∀ t ∈ closedBall (0:ℂ) r, t - h x ∈ ball 0 R := by
    apply (isCompact_closedBall (0:ℂ) r).eventually_forall_of_forall_eventually
    intro t j
    exact d.continuous.snd.continuousAt.eventually (isOpen_ball.eventually_mem
      (show (transform (0,t)).2 ∈ ball 0 R by simpa [transform,zero] using (small j).1))
  have off : ∀ᶠ x in 𝓝 (0:Space n), ∀ t ∈ sphere (0:ℂ) r, G (x,t) ≠ 0 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro t j
    have b := sphere_subset_closedBall j
    apply (diff (0,t) i (inside.self_of_nhds _ b)).continuousAt.eventually_ne
    exact fun root => (ne_of_mem_sphere j rp.ne') (isolate t b root)
  obtain ⟨a₀,ap₀,near₀⟩ := Metric.mem_nhds_iff.mp
    ((ca.continuous.continuousAt.eventually (o.eventually_mem i)).and (inside.and off))
  let a := min a₀ (ε/2)
  have ap : 0 < a := lt_min ap₀ (half_pos εpos)
  have near := (ball_subset_ball (min_le_left a₀ (ε/2))).trans near₀
  let U := ball (0:Space n) a
  have domain : Chapter00.Domain U := ⟨isOpen_ball,isConnected_ball ap⟩
  have holG : DifferentiableOn ℂ G (U ×ˢ ball 0 r) := fun z j =>
    (diff z (near j.1).1 ((near j.1).2.1 _ (ball_subset_closedBall j.2))).differentiableWithinAt
  have boundary : ∀ x ∈ U, ∀ t ∈ frontier (ball (0:ℂ) r),
      (x,t) ∉ closure (fiberZeros U (ball 0 r) G) := by
    intro x j t ht mem
    have b := frontier_ball_subset_sphere ht
    have c := (diff (x,t) (near j).1 ((near j).2.1 _ (sphere_subset_closedBall b))).continuousAt
    exact (mem_closure_iff_frequently.mp mem)
      ((c.eventually_ne ((near j).2.2 _ b)).mono fun _ m z => m z.2)
  obtain ⟨l,_,new⟩ := theorem_6_3_3_corrected domain
    ⟨isOpen_ball,isConnected_ball rp⟩ isBounded_ball holG boundary
  refine ⟨a,r,l,_,ap,rp,(min_le_right _ _).trans_lt (half_lt_self εpos),
    (min_le_right _ _).trans_lt (half_lt_self εpos),fun x j => ⟨(near j).1,(near j).2.1⟩,holG,fun _ j => (near j).2.2,new,?_,fun t j => isolate t (ball_subset_closedBall j)⟩
  intro x j nz bad
  have same := stable o hol disc ca.continuous ch.continuous (near j).1 nz
    ((domain.1.eventually_mem j).mono fun y m t b => (near m).2.1 t (ball_subset_closedBall b))
    (near j).2.2 isOpen_ball
  obtain ⟨y,eq,m,good⟩ := mem_closure_iff_nhds.mp ((p178_l08 domain new.1 new.2.1).2 j) _ same
  exact ((new.2.2 x j).2.2 bad).ne (eq.symm.trans ((new.2.2 y m).2.1 good))

variable {X : Set (Space (n+1))} {p : Space (n+1)} {M : Coordinates n}

/-- Away from a coordinate discriminant, Exercise 6.3.2 describes one
sheet through the point. Transport the graph back to the ambient space. -/
lemma graph {F : Space n × ℂ → ℂ} {δ : Space n → ℂ}
    (o : IsOpen U) (d : IsOpen D) (hol : DifferentiableOn ℂ F (U ×ˢ D))
    (discr : p178_l09 U D F k δ)
    (model : ∀ x ∈ U, ∀ t ∈ D, affine p M (x,t) ∈ X ↔ F (x,t) = 0)
    {z} (mem : z ∈ X) (i : coords p M z ∈ U ×ˢ D) (nz : δ (coords p M z).1 ≠ 0) :
    GraphAt X z n := by
  let V := regularSet U δ
  have op : IsOpen V := discr.1.continuousOn.isOpen_inter_preimage o
    (isClosed_singleton (x := (0:ℂ))).isOpen_compl
  have cnt (y) (j : y ∈ V) := And.intro (discr.2.2 _ j.1).1 ((discr.2.2 _ j.1).2.1 j.2)
  obtain ⟨W,T,α,_,_,w,m,sub,_,images,data⟩ := exercise_6_3_2 op d
    (hol.mono (Set.prod_mono inter_subset_left Subset.rfl)) ⟨i.1,nz⟩ cnt
  have zero : F (coords p M z) = 0 :=
    (model _ i.1 _ i.2).mp (by rw [Prod.mk.eta,fromCoords]; exact mem)
  obtain ⟨j,hit⟩ := (images _ m).subset ⟨i.2,zero⟩
  let A : Space (n+1) ≃ Space (n+1) :=
    ⟨fun x => AdaptedCylinder.split.symm (coords p M x),
      fun x => affine p M (AdaptedCylinder.split x),by intro; simp,by intro;simp⟩
  have da : Differentiable ℂ A := AdaptedCylinder.join_diff.comp (diffCoords p M)
  have db : Differentiable ℂ A.symm :=
    (show Differentiable ℂ (affine p M) by unfold affine;fun_prop).comp AdaptedCylinder.split_diff
  have center : base (A z) = (coords p M z).1 :=
    congrArg Prod.fst (AdaptedCylinder.split.apply_symm_apply _)
  have heightEq : A z 0 = (coords p M z).2 := rfl
  have chart : GraphAt (A.symm ⁻¹' X) (A z) n := by
    refine ⟨by rw [mem_preimage,A.symm_apply_apply];exact mem,
      ⟨Fin.succ,Fin.succ_injective _⟩,SheetSelection.graph (α j),?_,?_⟩
    · filter_upwards [w.1.eventually_mem (show base (A z) ∈ W from center.symm ▸ m)] with x b
      refine ⟨(graph_diff (data j).2.2.2.1).differentiableAt (w.1.mem_nhds b),?_,project _ x⟩
      change affine p M (base (SheetSelection.graph (α j) x),SheetSelection.graph (α j) x 0) ∈ X
      rw [project,height]
      have t := (images _ b).symm.subset (mem_range_self j)
      exact (model _ (sub b).1 _ t.1).mpr t.2
    have v : A z ∈ tube W (T j) := ⟨by rwa [center],by rw [heightEq,← hit];exact (data j).2.2.1 m⟩
    filter_upwards [(openTube w.1 (data j).1).eventually_mem v] with y b
    intro member
    obtain ⟨_,ne,fac⟩ := (data j).2.2.2.2.2 _ b.1 _ b.2
    rw [(model _ (sub b.1).1 _ ((data j).2.1 b.2)).mp member] at fac
    exact reconstruct (sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp fac.symm).resolve_left ne)))
  have carried := AdaptedCylinder.transport A da db chart
  rw [A.symm_apply_apply] at carried
  simpa [← Set.preimage_comp,Function.comp_def] using carried

end CoordinateTests
end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
