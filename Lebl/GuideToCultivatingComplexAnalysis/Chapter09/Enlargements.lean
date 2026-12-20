import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.Exhaustion
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Punctures

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Set Metric Filter Complex OnePoint Chapter01 Chapter03 Chapter04 Chapter05
open scoped Topology
variable {U W : Set ℂ} {p : ℂ}

def approximatedFrom (U W : Set ℂ) (f : ℂ → ℂ) :=
  ∃ F : ℕ → ℂ → ℂ, (∀ n, DifferentiableOn ℂ (F n) W) ∧ CompactLimit F f U

def localExterior (U : Set ℂ) :=
  ∀ p ∈ frontier U, ∃ r > 0, IsConnected (ball p r \ closure U)

noncomputable def pick (C : Set ℂ) : ℂ := by
  classical
  exact if h : C.Nonempty then h.choose else 0

lemma pickMem {C : Set ℂ} (h : C.Nonempty) : pick C ∈ C := by
  classical
  simp only [pick,dif_pos h]; exact h.choose_spec

-- One exterior representative per plane component suffices. Local connectivity
-- prevents representatives of distinct components accumulating at the boundary.
theorem exercise_9_2_7_a_corrected (u : PlaneDomain U) (l : localExterior U)
    (m : ∀ p ∉ U, (connectedComponentIn Uᶜ p \ closure U).Nonempty) :
    ∃ W, IsOpen W ∧ closure U ⊆ W ∧
      ∀ f, DifferentiableOn ℂ f U → approximatedFrom U W f := by
  let R := fun p => pick (connectedComponentIn Uᶜ p \ closure U)
  let S := R '' Uᶜ
  have a {z} (hz : z ∈ S) : z ∉ closure U ∧ R z = z := by
    obtain ⟨p,hp,rfl⟩ := hz
    have w : R p ∈ connectedComponentIn Uᶜ p \ closure U := pickMem (m p hp)
    refine ⟨w.2,?_⟩
    change pick (connectedComponentIn Uᶜ (R p) \ closure U) = _
    rw [← connectedComponentIn_eq w.1]
  have sub : U ⊆ (closure S)ᶜ := fun z hz h => by
    obtain ⟨w,i,j⟩ := mem_closure_iff_nhds.mp h _ (u.1.mem_nhds hz)
    exact (a j).1 (subset_closure i)
  refine ⟨(closure S)ᶜ,isClosed_closure.isOpen_compl,?_,fun _ d =>
    exercise_9_2_3 u.1 isClosed_closure.isOpen_compl sub ?_ d⟩
  · intro z hz
    by_cases n : z ∈ U
    · exact sub n
    obtain ⟨r,h,⟨⟨x,hx⟩,c⟩⟩ := l z ⟨hz,fun j => n (interior_subset j)⟩
    have v := pickMem (m x (fun i => hx.2 (subset_closure i)))
    intro b
    obtain ⟨w,⟨i,j⟩,t⟩ := mem_closure_iff_nhds.mp b _
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds
        (show z ∈ ball z r \ {R x} from ⟨mem_ball_self h,fun e => v.2 (show R x ∈ closure U by rw [← (show z = R x from e)]; exact hz)⟩))
    have e := c.subset_connectedComponentIn hx
      (show ball z r \ closure U ⊆ Uᶜ from fun _ j p => j.2 (subset_closure p))
      (show w ∈ ball z r \ closure U from ⟨i,(a t).1⟩)
    apply j
    change w = R x
    calc w = R w := (a t).2.symm
         _ = R x := by unfold R; rw [connectedComponentIn_eq e]
  intro x hx
  cases x using OnePoint.rec with
  | infty => exact ⟨∞,infinityOutside,mem_connectedComponentIn hx⟩
  | coe z =>
    have n := finiteOutside.mp hx
    refine ⟨finPt (R z),finiteOutside.mpr (fun t => t (subset_closure (mem_image_of_mem _ n))),?_⟩
    apply (isPreconnected_connectedComponentIn.image finPt OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn n)) _
        (mem_image_of_mem _ (pickMem (m z n)).1)
    rintro _ ⟨w,hw,rfl⟩; exact finiteOutside.mpr (connectedComponentIn_subset _ _ hw)
abbrev EnlargementWithExteriorRepresentatives := @exercise_9_2_7_a_corrected

lemma punctureClosure (o : IsOpen U) (p : ℂ) : closure (U \ {p}) = closure U := by
  apply Subset.antisymm (closure_mono sdiff_subset)
  apply closure_minimal _ isClosed_closure
  exact fun z hz => o.inter_closure (t := ({p} : Set ℂ)ᶜ) ⟨hz,by rw [closure_compl_singleton]; trivial⟩

lemma punctureDomain (u : PlaneDomain U) (hp : p ∈ U) : PlaneDomain (U \ {p}) := by
  obtain ⟨r,h,s⟩ := Metric.isOpen_iff.mp u.1 p hp
  let B := ball p r \ {p}
  have c := puncturedConnected p h
  have b : p ∈ closure B := by rw [show B = _ from rfl,punctureClosure isOpen_ball]
                               exact subset_closure (mem_ball_self h)
  obtain ⟨z,hz⟩ := closure_nonempty_iff.mp ⟨p,b⟩
  let V := U \ {p}
  let D := connectedComponentIn V z
  have o := u.1.sdiff (isClosed_singleton (x := p))
  have e : B ⊆ D := c.subset_connectedComponentIn hz (sdiff_subset_sdiff_left s)
  have j : U ⊆ D ∪ ball p r := by
    apply u.2.isPreconnected.subset_of_closure_inter_subset (o.connectedComponentIn.union isOpen_ball)
      ⟨p,hp,.inr (mem_ball_self h)⟩
    rintro w ⟨i,t⟩
    by_cases a : w = p
    · exact .inr (a.symm ▸ mem_ball_self h)
    have q : ball p r ⊆ closure D := fun y hy => by
      by_cases k : y = p
      · exact k.symm ▸ closure_mono e b
      exact subset_closure (e ⟨hy,k⟩)
    exact .inl (componentClosure o ⟨closure_minimal (union_subset subset_closure q)
      isClosed_closure i,⟨t,a⟩⟩)
  have v : V = D := Subset.antisymm
    (fun _ i => (j i.1).elim id fun t => e ⟨t,i.2⟩) (connectedComponentIn_subset _ _)
  exact ⟨o,⟨z,s hz.1,hz.2⟩,by change IsPreconnected V; rw [v]; exact isPreconnected_connectedComponentIn⟩

lemma holeObstruction (o : IsOpen U) (hp : p ∈ U) :
    DifferentiableOn ℂ (kernel p) (U \ {p}) ∧
    ∀ W, IsOpen W → closure (U \ {p}) ⊆ W → ¬approximatedFrom (U \ {p}) W (kernel p) := by
  refine ⟨(differentiableOn_id.sub_const _).inv (fun _ h => sub_ne_zero.mpr h.2),?_⟩
  rintro W v m ⟨F,d,t⟩
  rw [punctureClosure o] at m
  obtain ⟨r,h,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hp)
  have u : sphere p r ⊆ U \ {p} := fun z hz => ⟨s (sphere_subset_closedBall hz),
    fun e => by simpa [mem_sphere,show z = p from e,h.ne] using hz⟩
  obtain ⟨n,b⟩ := (Metric.tendstoUniformlyOn_iff.mp (t _ u (isCompact_sphere ..))
    (1/2/r) (by positivity)).exists
  let g := fun z => (z-p)*F n z-1
  have a : DifferentiableOn ℂ g (closedBall p r) := ((differentiableOn_id.sub_const p).mul
    ((d n).mono (s.trans (subset_closure.trans m)))).sub_const _
  have i : DiffContOnCl ℂ g (ball p r) :=
    ⟨a.mono ball_subset_closedBall,a.continuousOn.mono closure_ball_subset_closedBall⟩
  have l : ∀ z ∈ frontier (ball p r), ‖g z‖ ≤ 1/2 := by
    rw [frontier_ball _ h.ne']
    intro z hz
    have e : ‖z-p‖ = r := by rwa [← dist_eq_norm]
    have j := b z hz
    rw [dist_comm,dist_eq_norm] at j
    rw [show g z = (F n z-kernel p z)*(z-p) by
      unfold g kernel; field_simp [norm_pos_iff.mp (e.symm ▸ h : 0 < ‖z-p‖)],
      norm_mul,e]
    exact ((lt_div_iff₀ h).mp j).le
  have y := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball i l
    (subset_closure (mem_ball_self h))
  norm_num [g] at y

def upperHole := {z : ℂ | 0 < z.im} \ {I}

theorem exercise_9_2_7_b :
    PlaneDomain upperHole ∧ I ∈ frontier upperHole ∧
    (∃ r > 0, ball I r \ closure upperHole = ∅) ∧
    DifferentiableOn ℂ (kernel I) upperHole ∧
    ∀ W, IsOpen W → closure upperHole ⊆ W → ¬approximatedFrom upperHole W (kernel I) := by
  have o : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have h : I ∈ {z : ℂ | 0 < z.im} := by simp
  have u : PlaneDomain {z : ℂ | 0 < z.im} :=
    ⟨o,⟨I,h⟩,(convex_halfSpace_gt imCLM.toLinearMap.isLinear _).isPreconnected⟩
  obtain ⟨r,l,s⟩ := Metric.isOpen_iff.mp o I h
  refine ⟨punctureDomain u h,⟨by rw [upperHole,punctureClosure o]; exact subset_closure h,
    fun i => (interior_subset i).2 rfl⟩,⟨r,l,?_⟩,holeObstruction o h⟩
  rw [upperHole,punctureClosure o]
  exact sdiff_eq_empty.mpr (s.trans subset_closure)
abbrev PunctureBlocksEnlargement := exercise_9_2_7_b

theorem exercise_9_2_7_a_counterexample : localExterior upperHole ∧
    ¬∃ W, IsOpen W ∧ closure upperHole ⊆ W ∧
      ∀ f, DifferentiableOn ℂ f upperHole → approximatedFrom upperHole W f := by
  refine ⟨fun p _ => ?_,?_⟩
  · have o : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
    rw [upperHole,punctureClosure o]
    have e : closure {z : ℂ | 0 < z.im} = {z | 0 ≤ z.im} := by
      refine Subset.antisymm (closure_minimal (fun z h => (show 0 < z.im from h).le)
        (isClosed_le continuous_const continuous_im)) ?_
      intro z hz
      apply Metric.mem_closure_iff.mpr
      intro ε h
      refine ⟨z+(ε/2:ℝ)*I,by simp; linarith [show 0 ≤ z.im from hz],?_⟩
      simpa [dist_eq_norm,norm_mul,abs_of_pos h] using half_lt_self h
    rw [e]
    let r := dist (-I) p + 1
    have j : ball p r \ {z : ℂ | 0 ≤ z.im} = ball p r ∩ {z | z.im < 0} := by
      ext; simp
    refine ⟨r,by unfold r; positivity,?_⟩
    rw [j]
    exact ⟨⟨-I,by simp [mem_ball,r]⟩,((convex_ball p r).inter
      (convex_halfSpace_lt imCLM.toLinearMap.isLinear _)).isPreconnected⟩
  rintro ⟨W,o,m,a⟩
  obtain ⟨_,_,_,d,b⟩ := exercise_9_2_7_b
  exact b W o m (a _ d)
abbrev OneLargeDiscDoesNotSuffice := exercise_9_2_7_a_counterexample

def wings := (closedBall (0:ℂ) 1)ᶜ ∪ {z : ℂ | |z.re| < z.im} ∪ {z : ℂ | |z.re| < -z.im}

lemma wingsDomain : PlaneDomain wings := by
  have a : Convex ℝ {z : ℂ | |z.re| < z.im} := by
    intro z hz w hw s t hs ht e
    simp only [mem_setOf_eq,real_smul,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,
      sub_zero,add_im,mul_im,add_zero,abs_lt] at *
    rcases hs.eq_or_lt with i|i
    · subst s; simp_all
    constructor <;> nlinarith [mul_lt_mul_of_pos_left hz.1 i, mul_lt_mul_of_pos_left hz.2 i,
      mul_le_mul_of_nonneg_left hw.1.le ht, mul_le_mul_of_nonneg_left hw.2.le ht]
  have b : Convex ℝ {z : ℂ | |z.re| < -z.im} := by
    intro z hz w hw s t hs ht e
    simp only [mem_setOf_eq,real_smul,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,
      sub_zero,add_im,mul_im,add_zero,abs_lt] at *
    rcases hs.eq_or_lt with i|i
    · subst s; simp_all
    constructor <;> nlinarith [mul_lt_mul_of_pos_left hz.1 i, mul_lt_mul_of_pos_left hz.2 i,
      mul_le_mul_of_nonneg_left hw.1.le ht, mul_le_mul_of_nonneg_left hw.2.le ht]
  exact ⟨(isClosed_closedBall.isOpen_compl.union (isOpen_lt continuous_re.abs continuous_im)).union
    (isOpen_lt continuous_re.abs continuous_im.neg),⟨3,by norm_num [wings,mem_closedBall]⟩,
    ((outerConnected 0 zero_le_one).union (2*I) (by norm_num [mem_closedBall,norm_mul])
      (by norm_num) a.isPreconnected).union (-2*I)
      (.inl (by norm_num [mem_closedBall,norm_mul])) (by norm_num) b.isPreconnected⟩

theorem exercise_9_2_7_c :
    let V := wings \ {3}
    PlaneDomain V ∧ 0 ∈ frontier V ∧
    (∀ r > 0, (ball 0 r \ closure V).Nonempty ∧ ¬IsConnected (ball 0 r \ closure V)) ∧
    DifferentiableOn ℂ (kernel 3) V ∧
    ∀ W, IsOpen W → closure V ⊆ W → ¬approximatedFrom V W (kernel 3) := by
  intro V
  have x : (3:ℂ) ∈ wings := by norm_num [wings,mem_closedBall]
  have axis (z : ℂ) (h : z.re = 0) : z ∈ closure V := by
    rw [show V = _ from rfl,punctureClosure wingsDomain.1]
    rcases lt_trichotomy z.im 0 with j|j|j
    · exact subset_closure (.inr (by simp [h,j]))
    · have e : z = 0 := by apply Complex.ext <;> simp [h,j]
      subst z
      apply Metric.mem_closure_iff.mpr
      intro ε v
      exact ⟨(ε/2:ℝ)*I,.inl (.inr (by simp [half_pos v])),
        by simpa [norm_mul,abs_of_pos v] using half_lt_self v⟩
    exact subset_closure (.inl (.inr (by simp [h,j])))
  refine ⟨punctureDomain wingsDomain x,⟨axis 0 rfl,fun j => by
    have h := (interior_subset j).1; norm_num [wings,mem_closedBall] at h⟩,
    fun r hr => ?_,holeObstruction wingsDomain.1 x⟩
  obtain ⟨t,l,u⟩ := exists_between (lt_min hr one_pos)
  have b (y : ℝ) (h : |y| = t) : (y:ℂ) ∈ ball 0 r \ closure V := by
    refine ⟨by simpa [mem_ball,h] using (lt_min_iff.mp u).1,?_⟩
    have e : V ⊆ {z : ℂ | 1 ≤ ‖z‖} ∪ {z | |z.re| ≤ |z.im|} := by
      rintro z ⟨(a|a)|a,_⟩
      · exact .inl (le_of_lt (by simpa [mem_closedBall] using a))
      · exact .inr ((show |z.re| < z.im from a).le.trans (le_abs_self _))
      exact .inr ((show |z.re| < -z.im from a).le.trans (neg_le_abs _))
    intro j
    have d := closure_minimal e ((isClosed_le continuous_const continuous_norm).union
      (isClosed_le continuous_re.abs continuous_im.abs)) j
    simp [h,l.not_ge,(lt_min_iff.mp u).2.not_ge] at d
  have m := b t (abs_of_pos l)
  refine ⟨⟨_,m⟩,fun j => ?_⟩
  obtain ⟨z,h,e⟩ := j.isPreconnected.intermediate_value (b (-t) (by simp [abs_of_pos l]))
    m continuous_re.continuousOn (show (0:ℝ) ∈ Icc _ _ by simp [l.le])
  exact h.2 (axis _ e)
abbrev SplitExteriorWithPuncture := exercise_9_2_7_c

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09
