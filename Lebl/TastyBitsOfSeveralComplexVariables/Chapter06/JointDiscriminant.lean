import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Pivot

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 SheetSelection Polynomial Metric
open scoped Topology

namespace JointDiscriminant

variable {n k : ℕ} {U B : Set (Space n)} {P : Space n → ℂ[X]} {r : ℝ}

def params (n : ℕ) : Space (n+n) ≃L[ℂ] Space n × Space n :=
  (LinearEquiv.ofFinrankEq _ _ (by simp [Space,p013_l04,Module.finrank_prod])).toContinuousLinearEquiv

def axis (e x : Space n) := (params n).symm (x,e)

def offset (e : Space n) (z : Space n × ℂ) := axis e (z.1 + z.2 • e)

def point (y : Space (n+n)) (t : ℂ) := (params n y).1 - t • (params n y).2

@[simp] lemma point_origin (t : ℂ) : point (0 : Space (n+n)) t = 0 := by simp [point]

@[simp] lemma point_axis (e x : Space n) (t : ℂ) : point (axis e x) t = x - t • e := by
  simp [point,axis]

def sample (P : Space n → ℂ[X]) (z : Space (n+n) × ℂ) :=
  (P (point z.1 z.2)).eval z.2

lemma diff (poly : WeierstrassPolynomial U k P)
    (z : Space (n+n) × ℂ) (h : point z.1 z.2 ∈ U) :
    DifferentiableAt ℂ (sample P) z := by
  let R := fun y : Space (n+n) × ℂ => (point y.1 y.2,y.2)
  have dr : Differentiable ℂ R := by unfold R point; fun_prop
  exact ((weier_diff poly univ).differentiableAt ((poly.1.prod isOpen_univ).mem_nhds
    (show R z ∈ U ×ˢ univ from ⟨h,trivial⟩))).comp z (dr z)

/-- Work with the intercept and tilt as joint parameters, so all
discriminant functions are defined on a common smaller neighborhood. -/
lemma family (poly : WeierstrassPolynomial U k P) (dense : U ⊆ closure B)
    (simple : ∀ x ∈ B, (P x).roots.Nodup)
    (rp : 0 < r) (inside : ∀ x ∈ U, ∀ t ∈ (P x).roots, t ∈ ball (0:ℂ) r) :
    ∃ s : ℝ, ∃ Δ : Space (n+n) → ℂ, 0 < s ∧
      (∀ y ∈ ball 0 s, ∀ t ∈ closedBall (0:ℂ) r, point y t ∈ U) ∧
      p178_l09 (ball 0 s) (ball 0 r) (sample P) k Δ := by
  classical
  let D := ball (0:ℂ) r
  have d : Chapter00.Domain D := ⟨isOpen_ball,isConnected_ball rp⟩
  have near : ∀ᶠ y in 𝓝 (0:Space (n+n)), ∀ t ∈ closedBall (0:ℂ) r, point y t ∈ U := by
    apply (isCompact_closedBall (0:ℂ) r).eventually_forall_of_forall_eventually
    intro w _
    have cont : Continuous (fun z : Space (n+n) × ℂ => point z.1 z.2) := by unfold point; fun_prop
    exact cont.continuousAt.eventually
      (poly.1.eventually_mem (show point (0:Space (n+n)) w ∈ U by simpa using poly.2.1))
  have off : ∀ᶠ y in 𝓝 (0:Space (n+n)), ∀ w ∈ frontier D, sample P (y,w) ≠ 0 := by
    apply (isBounded_ball.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure).eventually_forall_of_forall_eventually
    intro w hw
    apply (diff poly (0,w) (by simpa using poly.2.1)).continuousAt.eventually_ne
    simp only [sample,point_origin]
    intro root
    have m := inside 0 poly.2.1 w ((mem_roots (poly.2.2.1 _ poly.2.1).1.ne_zero).mpr root)
    exact hw.2 (d.1.interior_eq.symm ▸ m)
  obtain ⟨s,sp,small⟩ := Metric.mem_nhds_iff.mp (near.and off)
  let V := ball (0:Space (n+n)) s
  have v : Chapter00.Domain V := ⟨isOpen_ball,isConnected_ball sp⟩
  have hol : DifferentiableOn ℂ (sample P) (V ×ˢ D) :=
    fun z h => (diff poly z ((small h.1).1 _ (ball_subset_closedBall h.2))).differentiableWithinAt
  have face : ∀ x ∈ V, ∀ t ∈ frontier D, (x,t) ∉ closure (fiberZeros V D (sample P)) := by
    intro x hx t ht mem
    have cont := (diff poly (x,t) ((small hx).1 _ (sphere_subset_closedBall
      (frontier_ball_subset_sphere ht)))).continuousAt
    exact (mem_closure_iff_frequently.mp mem)
      ((cont.eventually_ne ((small hx).2 t ht)).mono fun _ ne h => ne h.2)
  have original (x : Space n) (hx : x ∈ U) :
      FiberPolynomial (sample P) D (axis 0 x) (P x) := by
    have mon := (poly.2.2.1 _ hx).1
    have eq (w) : sample P (axis 0 x,w) = (P x).eval w := by simp [sample]
    refine ⟨mon,fun w => ?_,fun w _ => ?_⟩
    · rw [eq]
      exact ⟨fun h => ⟨inside x hx w h,(mem_roots mon.ne_zero).mp h⟩,
        fun h => (mem_roots mon.ne_zero).mpr h.2⟩
    · rw [funext eq,p171_l30 _ mon.ne_zero]
  obtain ⟨Q,l,_,all⟩ := p178_l36 v d isBounded_ball hol face
  have origin : axis (0:Space n) 0 ∈ V := by
    change (params n).symm 0 ∈ V
    rw [map_zero]; exact mem_ball_self sp
  have card := (all _ origin).2
  rw [(all _ origin).1.unique (original _ poly.2.1),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,(poly.2.2.1 _ poly.2.1).2] at card
  obtain ⟨m,_,discr⟩ := theorem_6_3_3_corrected v d isBounded_ball hol face
  have lower : k ≤ m := by
    have cont : Continuous (axis (0:Space n)) := by unfold axis; fun_prop
    obtain ⟨x,hb,hx,mem⟩ := ((mem_closure_iff_frequently.mp (dense poly.2.1)).and_eventually
      ((poly.1.eventually_mem poly.2.1).and (cont.continuousAt.eventually
        (v.1.eventually_mem origin)))).exists
    let Z := zerosAt (sample P) D (axis 0 x)
    have eq : Z = ((P x).roots.toFinset : Set ℂ) := by
      ext t
      rw [Finset.mem_coe,Multiset.mem_toFinset,(original x hx).roots]
      rfl
    have le : Z.ncard ≤ m := by
      rcases (discr.2.2 _ mem).2 with ⟨yes,no⟩
      exact (eq_or_ne _ 0).elim (fun h => (no h).le) (fun h => (yes h).le)
    rw [eq,ncard_coe_finset,Multiset.toFinset_card_of_nodup (simple x hb),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,(poly.2.2.1 _ hx).2] at le
    exact le
  have upper : m ≤ k := by
    obtain ⟨x,hx,nz⟩ := Set.not_subset.mp (show ¬ V ⊆
      {y | geometricProduct m (zerosAt (sample P) D y) = 0} from discr.2.1)
    have eq : zerosAt (sample P) D x = ((Q x).roots.toFinset : Set ℂ) := by
      ext t
      rw [Finset.mem_coe,Multiset.mem_toFinset,(all x hx).1.roots]
      rfl
    rw [← (discr.2.2 _ hx).2.1 nz]
    change (zerosAt (sample P) D x).ncard ≤ k
    rw [eq,ncard_coe_finset,card,← (all x hx).2]
    exact Multiset.toFinset_card_le _
  exact ⟨s,_,sp,fun _ h => (small h).1,(le_antisymm lower upper).symm ▸ discr⟩


lemma regular {s : ℝ} {Δ : Space (n+n) → ℂ} (poly : WeierstrassPolynomial U k P)
    (valid : ∀ y ∈ ball 0 s, ∀ t ∈ closedBall (0:ℂ) r, point y t ∈ U)
    (discr : p178_l09 (ball 0 s) (ball 0 r) (sample P) k Δ)
    (e : Space n) (z : Space (n+1))
    (inside : axis e (base z) ∈ ball 0 s) (nz : Δ (axis e (base z)) ≠ 0)
    (heightIn : z 0 ∈ ball (0:ℂ) r) (zero : sample P (axis e (base z),z 0) = 0) :
    GraphAt {y | sample P (axis e (base y),y 0) = 0} z n := by
  let V := {y ∈ ball (0:Space (n+n)) s | Δ y ≠ 0}
  let D := ball (0:ℂ) r
  have op : IsOpen V := discr.1.continuousOn.isOpen_inter_preimage isOpen_ball
    (isClosed_singleton (x := (0:ℂ))).isOpen_compl
  have d : DifferentiableOn ℂ (sample P) (V ×ˢ D) :=
    fun y h => (diff poly y (valid y.1 h.1.1 _ (ball_subset_closedBall h.2))).differentiableWithinAt
  have cnt (y) (hy : y ∈ V) := And.intro (discr.2.2 y hy.1).1 ((discr.2.2 y hy.1).2.1 hy.2)
  obtain ⟨W,T,α,_,_,w,m,_,_,images,data⟩ := exercise_6_3_2 op isOpen_ball d
    (show axis e (base z) ∈ V from ⟨inside,nz⟩) cnt
  obtain ⟨i,hi⟩ := (images _ m).subset ⟨heightIn,zero⟩
  let g := α i ∘ axis e
  have dAxis : Differentiable ℂ (axis e) := by unfold axis; fun_prop
  have o : IsOpen (axis e ⁻¹' W) := w.1.preimage dAxis.continuous
  have dg : DifferentiableOn ℂ g (axis e ⁻¹' W) :=
    (data i).2.2.2.1.comp dAxis.differentiableOn fun _ hx => hx
  refine ⟨zero,⟨Fin.succ,Fin.succ_injective _⟩,graph g,?_,?_⟩
  · filter_upwards [o.eventually_mem (show base z ∈ axis e ⁻¹' W from m)] with x hx
    refine ⟨(graph_diff dg).differentiableAt (o.mem_nhds hx),?_,project g x⟩
    rw [project,height]
    exact ((images _ hx).symm.subset (mem_range_self i)).2
  · have v : z ∈ tube (axis e ⁻¹' W) (T i) := ⟨m,hi ▸ (data i).2.2.1 m⟩
    filter_upwards [(openTube o (data i).1).eventually_mem v] with y hy
    intro eq
    obtain ⟨_,ne,fac⟩ := (data i).2.2.2.2.2 _ hy.1 _ hy.2
    rw [show sample P (axis e (base y),y 0) = 0 from eq] at fac
    exact reconstruct (sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp fac.symm).resolve_left ne)))


/-- At a simple intersection the pivot construction separates the
other roots, so some arbitrarily small tilt avoids the discriminant. -/
lemma separate {s : ℝ} {Δ : Space (n+n) → ℂ} (poly : WeierstrassPolynomial U k P)
    (dense : U ⊆ closure B) (simple : ∀ x ∈ B, (P x).roots.Nodup)
    (rp : 0 < r) (inside : ∀ x ∈ U, ∀ t ∈ (P x).roots, t ∈ ball (0:ℂ) r)
    (discr : p178_l09 (ball 0 s) (ball 0 r) (sample P) k Δ)
    {x : Space n} {w : ℂ} (hx : x ∈ U) (root : (P x).eval w = 0)
    (one : (P x).rootMultiplicity w = 1)
    {W : Set (Space n)} (small : W ∈ 𝓝 (0:Space n))
    (valid : ∀ e ∈ W, offset e (x,w) ∈ ball 0 s) :
    ∃ e ∈ W, Δ (offset e (x,w)) ≠ 0 := by
  obtain ⟨a,G,ap,_,_,denseG,all⟩ := exercise_6_6_7_b poly hx dense simple root one
    ⟨isOpen_ball,isConnected_ball rp⟩ isBounded_ball (inside x hx)
  obtain ⟨e,good,m⟩ := ((mem_closure_iff_frequently.mp (denseG (mem_ball_self ap))).and_eventually
    (eventually_mem_set.mpr small)).exists
  refine ⟨e,m,?_⟩
  intro bad
  have count := (discr.2.2 _ (valid e m)).2.2 bad
  have eq (t : ℂ) : sample P (offset e (x,w),t) = (P (x + (w-t) • e)).eval t := by
    simp [sample,offset,sub_smul,add_sub_assoc]
  rw [funext eq] at count
  exact count.ne (all e good).2.2

end JointDiscriminant


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
