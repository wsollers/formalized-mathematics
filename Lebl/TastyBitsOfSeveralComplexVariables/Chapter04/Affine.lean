import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Obstruction

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter02 Set Metric Filter Function
open scoped Topology ContDiff
variable {n k : ℕ} {U W V : Set (Space n)}

structure p146_l04 (k n : ℕ) where
  origin : Space n
  axes : Space k →L[ℂ] Space n
  proj : Space n →L[ℂ] Space k
  left : LeftInverse proj axes
abbrev AffineChart := p146_l04

def place (A : AffineChart k n) (x : Space k) := A.origin + A.axes x
def read (A : AffineChart k n) (y : Space n) := A.proj (y - A.origin)

lemma read_place (A : AffineChart k n) : LeftInverse (read A) (place A) := by
  intro x; simp [read,place,A.left x]

lemma place_diff (A : AffineChart k n) : Differentiable ℂ (place A) := by unfold place; fun_prop

def p146_l07 (A : AffineChart k n) (U : Set (Space n)) (f : Space k → ℂ) :=
  DifferentiableOn ℂ f (place A ⁻¹' U)
abbrev HolomorphicOnFlat := @p146_l07

theorem p146_l10 (A : AffineChart k n) {f : Space n → ℂ}
    (h : DifferentiableOn ℂ f U) : p146_l07 A U (f ∘ place A) :=
  h.comp (place_diff A).differentiableOn (fun _ hx => hx)
abbrev AffineRestriction := @p146_l10

theorem p149_l03 (A : AffineChart k n) (o : IsOpen U) : IsOpen (place A ⁻¹' U) :=
  o.preimage (place_diff A).continuous
abbrev RelativeOpenInIntrinsicDimension := @p149_l03

def p146_l12 (A : AffineChart k n) (U : Set (Space n)) :=
  ∀ f : Space k → ℂ, p146_l07 A U f →
    ∃ F : Space n → ℂ, DifferentiableOn ℂ F U ∧ EqOn (F ∘ place A) f (place A ⁻¹' U)
abbrev FlatExtensionProperty := @p146_l12

theorem exercise_4_5_10 (A : AffineChart k n) (d : definition_2_1_1 U)
    {x} (hx : x ∈ place A ⁻¹' U) : definition_2_1_1 (connectedComponentIn (place A ⁻¹' U) x) := by
  let D := place A ⁻¹' U
  let C := connectedComponentIn D x
  have o := p149_l03 A d.1.1
  have c : Chapter00.p006_l08 C := ⟨o.connectedComponentIn,isConnected_connectedComponentIn_iff.mpr hx⟩
  have s : C ⊆ D := connectedComponentIn_subset _ _
  apply theorem_2_6_3_iii_i
  refine ⟨c,fun K k => ⟨hull_bound_norm k,fun y hy => ?_⟩⟩
  have m : place A y ∈ U := by
    by_cases e : U = univ
    · simp [e]
    have convex := (theorem_2_6_3 d.1 e).2.mp (theorem_2_6_3_i_ii d e)
    have p := (place_diff A).continuous
    have b : p090_l48 (place A '' K) U :=
      k.image p.continuousOn (fun _ h => s h)
    have h : MapsTo (place A) (definition_2_6_1 C K) (definition_2_6_1 U (place A '' K)) := by
      intro z hz
      exact ⟨s hz.1,fun f df M t => hz.2 (f ∘ place A) ((p146_l10 A df).mono s) M
        (fun _ h => t _ (mem_image_of_mem _ h))⟩
    exact (convex.2 _ b).2 (h.closure p hy)
  have t : y ∈ closure C := closure_mono (show definition_2_6_1 C K ⊆ C from
    fun _ h => h.1) hy
  exact (isPreconnected_connectedComponentIn.subset_closure (subset_insert y C)
    (insert_subset t subset_closure)).subset_connectedComponentIn
      (mem_insert_of_mem _ (mem_connectedComponentIn hx)) (insert_subset m s) (mem_insert _ _)
abbrev FlatSectionsOfDomainsOfHolomorphy := @exercise_4_5_10

theorem exercise_4_5_8 (o : IsOpen U) (h : patch U W V) (no : ¬ W ⊆ U) {x}
    (hx : x ∈ V) : ∃ y q : Space n, ∃ r : ℝ, 0 < r ∧
      ball y r ⊆ connectedComponentIn (U ∩ W) x ∧ q ∈ frontier (ball y r) ∧
      q ∈ frontier U ∧ q ∈ W ∧ ball y (2*r) ⊆ W := by
  let C := connectedComponentIn (U ∩ W) x
  have d := h.2.2.2.1
  have cx := mem_connectedComponentIn (h.2.2.1 hx)
  have c : IsPreconnected C := isPreconnected_connectedComponentIn
  have s : C ⊆ U ∩ W := connectedComponentIn_subset _ _
  have openC : IsOpen C := (o.inter d.1).connectedComponentIn
  obtain ⟨p,hp,pw,pu⟩ : ∃ p ∈ closure C, p ∈ W ∧ p ∉ U := by
    by_contra! e
    apply no
    suffices W ⊆ C from this.trans (s.trans inter_subset_left)
    apply d.2.isPreconnected.subset_of_closure_inter_subset openC
      ⟨x,(h.2.2.1 hx).2,cx⟩
    rintro z ⟨t,zW⟩
    exact (c.subset_closure (subset_insert z C) (insert_subset t subset_closure)
      ).subset_connectedComponentIn (mem_insert_of_mem _ cx)
        (insert_subset (show z ∈ U ∩ W from ⟨e z t zW,zW⟩) s) (mem_insert _ _)
  obtain ⟨R,pR,b⟩ := Metric.isOpen_iff.mp d.1 p pw
  obtain ⟨y,hy,cy⟩ := mem_closure_iff_nhds.mp hp _ (ball_mem_nhds p (show 0 < R/4 by positivity))
  let r := infDist y Uᶜ
  have e := (s cy).1
  have z : U ≠ univ := fun t => pu (t.symm ▸ mem_univ p)
  have pr : 0 < r := (o.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr z)).mp
    (notMem_compl_iff.mpr e)
  obtain ⟨q,t,v⟩ := exists_mem_frontier_infDist_compl_eq_dist e z
  have big : ball y (2*r) ⊆ W := by
    intro u hu
    have m : r ≤ dist y p := infDist_le_dist_of_mem (show p ∈ Uᶜ from pu)
    exact b (mem_ball.mpr (by linarith [dist_triangle u y p,mem_ball.mp hu,mem_ball.mp hy]))
  have a : dist q y = r := (dist_comm _ _).trans v.symm
  have i : ball y r ⊆ U ∩ W := subset_inter ball_infDist_compl_subset
    ((ball_subset_ball (by linarith : r ≤ 2*r)).trans big)
  have inC := (convex_ball y r).isPreconnected.subset_connectedComponentIn (mem_ball_self pr) i
  rw [← connectedComponentIn_eq cy] at inC
  exact ⟨y,q,r,pr,inC,by rw [frontier_ball _ pr.ne']; exact a,t,
    big (mem_ball.mpr (by linarith)),big⟩
abbrev TangentBallInAgreementComponent := @exercise_4_5_8

def p150_l24 (U : Set (Space n)) :=
  ∀ a v : Space n, v ≠ 0 → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Chapter01.line a v ⁻¹' U) →
    ∃ F : Space n → ℂ, DifferentiableOn ℂ F U ∧
      EqOn (F ∘ Chapter01.line a v) f (Chapter01.line a v ⁻¹' U)
abbrev LineExtensionProperty := @p150_l24

theorem theorem_4_5_7 (u : Chapter00.p006_l08 U) (ext : p150_l24 U) : definition_2_1_1 U := by
  refine ⟨u,fun W V h => ?_⟩
  by_contra no
  obtain ⟨x,hx⟩ := h.2.1
  obtain ⟨y,q,r,p,s,t,e,_,b⟩ := exercise_4_5_8 u.1 h no hx
  have nq : q ∉ U := by simpa [u.1.interior_eq] using e.2
  have m : ‖q-y‖ = r := by rw [← dist_eq_norm]; rwa [frontier_ball _ p.ne'] at t
  let L := Chapter01.line y (q-y)
  have d : Differentiable ℂ L := Chapter01.line_diff _ _
  have nz : q-y ≠ 0 := norm_ne_zero_iff.mp (m.trans_ne p.ne')
  have ne (z) (hz : z ∈ L ⁻¹' U) : z - 1 ≠ 0 := by
    intro t
    exact nq (by simpa [L,Chapter01.line,sub_eq_zero.mp t] using hz)
  obtain ⟨F,dF,eq⟩ := ext y (q-y) nz (fun z => (z-1)⁻¹)
    ((differentiableOn_id.sub (differentiableOn_const _)).inv ne)
  obtain ⟨G,dG,a⟩ := h.2.2.2.2 F dF
  let C := connectedComponentIn (U ∩ W) x
  have mw := h.2.2.2.1.1
  have o : IsOpen C := (u.1.inter mw).connectedComponentIn
  have i : C ⊆ U ∩ W := connectedComponentIn_subset _ _
  have id := p025_l23 ⟨o,isConnected_connectedComponentIn_iff.mpr (h.2.2.1 hx)⟩
    (of_joint o (dG.mono (i.trans inter_subset_right)))
    (of_joint o (dF.mono (i.trans inter_subset_left))) (mem_connectedComponentIn (h.2.2.1 hx))
    (a.eventuallyEq_of_mem (h.1.mem_nhds hx))
  have map : MapsTo L (ball 0 2) W := by
    intro z hz
    apply b
    rw [mem_ball,dist_eq_norm,show L z - y = z • (q-y) by simp [L,Chapter01.line],
      norm_smul,m]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hz) p
  have l : DifferentiableOn ℂ (fun z => (z-1) * G (L z)) (ball 0 2) :=
    (differentiableOn_id.sub (differentiableOn_const _)).mul (dG.comp d.differentiableOn map)
  have near : (fun z => (z-1) * G (L z)) =ᶠ[𝓝 0] fun _ => (1:ℂ) := by
    have hy : L 0 ∈ C := by simpa [L,Chapter01.line] using s (mem_ball_self p)
    filter_upwards [d.continuous.continuousAt.preimage_mem_nhds (o.mem_nhds hy)] with z hz
    have h₁ : z ∈ L ⁻¹' U := (i hz).1
    rw [id hz,show F (L z) = (z-1)⁻¹ from eq h₁,mul_inv_cancel₀ (ne z h₁)]
  have bad := (l.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (convex_ball _ _).isPreconnected (mem_ball_self (by norm_num)) near
    (show (1:ℂ) ∈ ball 0 2 by norm_num [mem_ball])
  simp at bad
abbrev LineExtensionForcesHolomorphy := @theorem_4_5_7

abbrev exercise_4_5_9 := @theorem_4_5_7
abbrev ProveLineCriterion := @exercise_4_5_9

theorem exercise_4_5_12 :
    ∃ D : Set (Space 3), Chapter00.p006_l08 D ∧ ¬ definition_2_1_1 D ∧
      ∀ A : AffineChart 2 3, p146_l12 A D := by
  let D : Set (Space 3) := univ \ {0}
  have rank : 1 < Module.rank ℝ (Space 3) := by
    rw [← Module.finrank_eq_rank]
    have t : 1 < Module.finrank ℝ (Space 3) := by
      simp [Space,p013_l04,Module.finrank_pi_fintype,Complex.finrank_real_complex]
    exact_mod_cast t
  have u : Chapter00.p006_l08 D := ⟨isOpen_univ.sdiff isClosed_singleton,
    by simpa [D,compl_eq_univ_sdiff] using isConnected_compl_singleton_of_one_lt_rank rank (0 : Space 3)⟩
  refine ⟨D,u,fun b => ?_,fun A f d => ?_⟩
  · have h : patch D univ D := ⟨u.1,u.2.nonempty,fun _ t => ⟨t,mem_univ _⟩,
      ⟨isOpen_univ,isConnected_univ⟩,fun _ t =>
        (corollary_2_1_5 (by decide) isOpen_univ 0 (mem_univ _) t).2⟩
    exact (b.2 _ _ h (mem_univ 0)).2 rfl
  obtain ⟨g,h,e⟩ : ∃ g, DifferentiableOn ℂ g univ ∧ EqOn g f (place A ⁻¹' D) := by
    by_cases hit : ∃ z, place A z = 0
    · obtain ⟨z,p⟩ := hit
      have eq : place A ⁻¹' D = univ \ {z} := by
        ext x
        simp [D,← p,(read_place A).injective.eq_iff]
      rw [p146_l07,eq] at d
      rw [eq]
      exact (corollary_2_1_5 le_rfl isOpen_univ z (mem_univ _) d).2
    exact ⟨f,d.mono (fun z _ => ⟨mem_univ _,fun t => hit ⟨z,t⟩⟩),fun _ _ => rfl⟩
  refine ⟨g ∘ read A,h.comp (by unfold read; fun_prop) (fun _ _ => mem_univ _),fun z hz => ?_⟩
  simp only [comp_apply,read_place A z,e hz]
abbrev PuncturedThreeSpaceExtendsFromPlanes := exercise_4_5_12

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
