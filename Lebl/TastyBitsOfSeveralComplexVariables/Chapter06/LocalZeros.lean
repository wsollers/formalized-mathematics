import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Preparation

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Metric Filter Chapter01 Polynomial Function
open scoped Topology
variable {n k : ℕ} {f : Space n × ℂ → ℂ}

def DividesWithRemainder (f : Space n × ℂ → ℂ) (c : Space n → Space k)
    (q : Space n × ℂ → ℂ) (b : Space n → Space k) :=
  (∀ᶠ x in 𝓝 0, DifferentiableAt ℂ b x) ∧ ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ q y ∧
    f y = q y * (universal (c y.1)).eval y.2 + (low (b y.1)).eval y.2

theorem exercise_6_2_11 (h : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ f y)
    {c : Space n → Space k} (z : c 0 = 0) (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) :
    ∃ q b, DividesWithRemainder f c q b ∧
      ∀ u a, DividesWithRemainder f c u a → u =ᶠ[𝓝 0] q ∧ a =ᶠ[𝓝 0] b := by
  obtain ⟨V,r,Q,R,o,m,rp,dq,dr,e⟩ := p175_l19 k h
  let A (x : Space n) := (x,c x)
  have a : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ A x :=
    d.mono fun _ i => differentiableAt_id.prodMk i
  have l : ∀ᶠ x in 𝓝 0, A x ∈ V := a.self_of_nhds.continuousAt.preimage_mem_nhds
    (o.mem_nhds (by simpa [A,z] using m))
  let q (y : Space n × ℂ) := Q (A y.1,y.2)
  have t : DividesWithRemainder f c q (R ∘ A) := by
    refine ⟨(a.and l).mono fun _ i => (dr.differentiableAt (o.mem_nhds i.2)).comp _ i.1,?_⟩
    have w : Tendsto (@Prod.fst (Space n) ℂ) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
    filter_upwards [w.eventually (a.and l),continuous_snd.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (0:ℂ) rp)] with y i j
    exact ⟨(dq.differentiableAt ((o.prod isOpen_ball).mem_nhds (show (A y.1,y.2) ∈ V ×ˢ ball (0:ℂ) r from ⟨i.2,j⟩))).comp y (f := fun y => (A y.1,y.2))
      ((i.1.comp _ differentiableAt_fst).prodMk differentiableAt_snd),(e _ i.2).2 _ j⟩
  refine ⟨q,R ∘ A,t,?_⟩
  rintro u b ⟨_,v⟩
  obtain ⟨s,sp,j⟩ := Metric.mem_nhds_iff.mp (v.and t.2)
  have cc : Tendsto c (𝓝 0) (𝓝 0) := z ▸ d.self_of_nhds.continuousAt.tendsto
  have eq : ∀ᶠ x in 𝓝 (0:Space n), b x = R (A x) ∧ ∀ w ∈ ball (0:ℂ) s, u (x,w) = q (x,w) := by
    filter_upwards [ball_mem_nhds (0:Space n) sp,
      cc.eventually (p170_l18 (universal_distinguished k) sp)] with x hx roots
    have y (w) (hw : w ∈ ball (0:ℂ) s) := j (show (x,w) ∈ ball (0:Space n × ℂ) s by
      rw [mem_ball,Prod.dist_eq]; exact max_lt hx hw)
    have g : Differentiable ℂ (fun w : ℂ => (x,w)) := by fun_prop
    have i := remainder_unique (u := fun w => u (x,w)) (v := fun w => q (x,w))
      (R := low (b x)) (S := low (R (A x))) isOpen_ball
      ((universal_distinguished k).2.2.1 _ trivial).1 roots
      ((low_degree _).trans_eq (universal_deg _).symm)
      ((low_degree _).trans_eq (universal_deg _).symm)
      (fun w hw => ((y w hw).1.1.comp _ (g w)).differentiableWithinAt)
      (fun w hw => ((y w hw).2.1.comp _ (g w)).differentiableWithinAt)
      (fun w hw => (y w hw).1.2.symm.trans (y w hw).2.2)
    exact ⟨low_injective i.1,fun _ hw => i.2 hw⟩
  refine ⟨?_,eq.mono fun _ i => i.1⟩
  filter_upwards [continuous_fst.continuousAt.eventually eq,
    continuous_snd.continuousAt.preimage_mem_nhds (ball_mem_nhds (0:ℂ) sp)]
    with y i j using i.2 _ j
abbrev DivisionOfGerms := @exercise_6_2_11

theorem p177_l12 (P : ℂ[X]) (m : P.Monic) (d : P.natDegree = k) (hk : k ≠ 0)
    (a : ℂ) (h : ∀ t ∈ P.roots, t = a) :
    P = (X - C a)^k ∧ P.coeff (k-1) = -(k:ℂ) * a := by
  have q := (IsAlgClosed.splits P).eq_prod_roots_of_monic m
  rw [Multiset.eq_replicate_card.mpr h,← (IsAlgClosed.splits P).natDegree_eq_card_roots,
    d,Multiset.map_replicate,Multiset.prod_replicate] at q
  refine ⟨q,?_⟩
  have l : P.nextCoeff = P.coeff (k-1) := by simp [nextCoeff,d,hk]
  rw [← l,q,(monic_X_sub_C a).nextCoeff_pow,nextCoeff_X_sub_C,nsmul_eq_mul]
  ring
abbrev SingleRootCoefficient := @p177_l12

theorem proposition_6_3_1 {U : Set (Space n)} {D : Set ℂ} (o : IsOpen U) (b : IsOpen D)
    (d : DifferentiableOn ℂ f (U ×ˢ D)) {α : Space n → ℂ} (m : MapsTo α U D)
    (e : ∀ x ∈ U, ∀ t ∈ D, f (x,t) = 0 ↔ t = α x) : DifferentiableOn ℂ α U := by
  intro p hp
  let L (y : Space n × ℂ) := (p + y.1,α p + y.2)
  let F := f ∘ L
  have l : Differentiable ℂ L := by unfold L; fun_prop
  have u : ∀ᶠ y in 𝓝 0, L y ∈ U ×ˢ D :=
    (l.continuous.continuousAt (x := 0)).preimage_mem_nhds ((o.prod b).mem_nhds
      (by simpa [L] using (show (p,α p) ∈ U ×ˢ D from ⟨hp,m hp⟩)))
  have a : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ F y :=
    u.mono fun y hy => (d.differentiableAt ((o.prod b).mem_nhds hy)).comp y (l y)
  have t : Tendsto (fun w : ℂ => ((0:Space n),w)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have an : AnalyticAt ℂ (fun w => F (0,w)) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((t.eventually a).mono fun _ h => h.comp _ (by fun_prop))
  have ne : ¬ ∀ᶠ w in 𝓝 (0:ℂ), F (0,w) = 0 := by
    intro z
    obtain ⟨w,nw,hw,zw⟩ := (eventually_mem_nhdsWithin.and
      (((t.eventually u).and z).filter_mono
        (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)))).exists
    exact nw (show w = 0 by simpa [L] using (e p hp _ hw.2).mp (by simpa [F,L] using zw))
  obtain ⟨k,g,hg,ng,eg⟩ := an.exists_eventuallyEq_pow_smul_nonzero_iff.mpr ne
  have hk : k ≠ 0 := by
    rintro rfl
    have z := (e p hp _ (m hp)).mpr rfl
    exact ng (by simpa [F,L,z,eq_comm] using eg.self_of_nhds)
  obtain ⟨c,v,⟨cz,dc,dv⟩,_⟩ := exercise_6_2_9 a
    (an.analyticOrderAt_eq_natCast.mpr ⟨g,hg,ng,eg⟩)
  obtain ⟨r,rp,s⟩ := Metric.mem_nhds_iff.mp (u.and dv)
  have cc : Tendsto c (𝓝 0) (𝓝 0) := cz ▸ dc.self_of_nhds.continuousAt.tendsto
  have y : Tendsto (fun x => x-p) (𝓝 p) (𝓝 0) := by
    simpa using (show Continuous (fun x => x-p) by fun_prop).tendsto p
  let i : Fin k := ⟨k-1,by omega⟩
  have h : DifferentiableAt ℂ (fun x => α p - c (x-p) i / (k:ℂ)) p := by
    have v : DifferentiableAt ℂ c (p-p) := by rw [sub_self]; exact dc.self_of_nhds
    simp only [div_eq_mul_inv]
    exact differentiableAt_const _ |>.sub
      (((differentiableAt_pi.mp v i).comp p (f := fun x => x-p) (differentiableAt_id.sub_const p)).mul_const _)
  apply DifferentiableAt.differentiableWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [y.eventually (cc.eventually (p170_l18 (universal_distinguished k) rp)),
    y (ball_mem_nhds _ rp),o.mem_nhds hp] with x roots hx xu
  let P := universal (c (x-p))
  have same (w : ℂ) (hw : w ∈ P.roots) : w = α x - α p := by
    have j := s (show (x-p,w) ∈ ball (0:Space n × ℂ) r by
      rw [mem_ball,Prod.dist_eq]; exact max_lt (mem_ball.mp hx) (mem_ball.mp (roots w hw)))
    have z : F (x-p,w) = 0 := j.2.2.2.trans (by
      rw [show (universal (c (x-p))).eval w = 0 from isRoot_of_mem_roots hw,mul_zero])
    have q := (e x xu _ j.1.2).mp (by simpa [F,L,show p+(x-p) = x by abel] using z)
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans q))
  obtain ⟨mon,deg⟩ := (universal_distinguished k).2.2.1 (c (x-p)) trivial
  have coeff := (p177_l12 P mon deg hk _ same).2
  have v : c (x-p) i = -(k:ℂ) * (α x - α p) := (universal_coeff _ i).symm.trans coeff
  rw [v]
  field_simp [show (k:ℂ) ≠ 0 by exact_mod_cast hk]
  <;> ring
abbrev HolomorphicUniqueGeometricZero := @proposition_6_3_1

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
