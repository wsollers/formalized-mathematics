import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Support
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Domains
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Severi

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter03 Filter Set Function Complex Metric
open scoped ContDiff Topology
variable {n : ℕ} {U K : Set (Space n)} {f : Space n → ℂ}

theorem exercise_4_3_1 (o : IsOpen U) (k : IsCompact K) (s : K ⊆ U) :
    ∃ φ : Space n → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      ∀ x ∈ K, φ =ᶠ[𝓝 x] 1 := by
  obtain ⟨A,cA,u,v⟩ := exists_compact_between k o s
  obtain ⟨D,cD,w,t⟩ := exists_compact_between cA o v
  obtain ⟨a,ea,da,ra⟩ := (isOpen_interior (s := D)).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨b,eb,db,rb⟩ := cA.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have na (x) (hx : x ∈ A) : a x ≠ 0 := show x ∈ support a by rw [ea]; exact w hx
  have ne (x) : a x + b x ≠ 0 := by
    have h := (ra (mem_range_self x)).1
    have j := (rb (mem_range_self x)).1
    by_cases e : x ∈ A
    · have := (na x e).symm.lt_of_le h
      linarith
    have q : b x ≠ 0 := show x ∈ support b by rw [eb]; exact e
    linarith [q.symm.lt_of_le j]
  let φ (x) : ℂ := (a x / (a x + b x) : ℝ)
  have sub : tsupport φ ⊆ D := by
    refine closure_minimal (fun x hx => interior_subset ?_) cD.isClosed
    rw [← ea]
    exact fun z => hx (by simp [φ,show a x = 0 from z])
  refine ⟨φ,ofRealCLM.contDiff.comp (da.div (da.add db) ne),
    cD.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans t,fun x hx => ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (u hx)] with y hy
  have m := interior_subset hy
  have z : b y = 0 := by
    by_contra nz
    exact (show y ∈ Aᶜ by rw [← eb]; exact nz) m
  simp [φ,z,na y m]
abbrev SmoothCompactCutoff := @exercise_4_3_1

lemma holo_smooth (o : IsOpen U) (d : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ ∞ f U := (proposition_1_1_3 o (of_joint o d)).1

lemma holomorphic_difference {a b : Space n → ℂ} (o : IsOpen U)
    (d : ContDiffOn ℝ ∞ a U) (e : ContDiffOn ℝ ∞ b U)
    (h : ∀ i, EqOn (B i a) (B i b) U) :
    DifferentiableOn ℂ (fun x => a x - b x) U := by
  apply (p132_l43 o ((d.sub e).of_le (by simp))).mpr
  intro x hx i
  rw [bar_sub ((d.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp))
    ((e.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)), h i hx, sub_self]

theorem p135_l20 (o : IsOpen U) (k : IsCompact K) (s : K ⊆ U)
    (d : DifferentiableOn ℂ f (U \ K)) :
    ∃ (a : Space n → ℂ) (g : FormOne n), Solves U g a ∧
      (∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i)) ∧ Compatible univ g ∧
      dataSupport g ⊆ U \ K ∧
      ∃ v : Space n → ℂ, HasCompactSupport v ∧ Solves Kᶜ g v ∧
        EqOn (fun x => a x - v x) f (U \ K) := by
  obtain ⟨φ,c,t,r,one⟩ := exercise_4_3_1 o k s
  let a (x) := (1 - φ x) * f x
  let v (x) := (0 - φ x) * f x
  let g : FormOne n := fun i x => -(B i φ x) * f x
  have m := o.sdiff k.isClosed
  have h := holo_smooth m d
  have bar := (p132_l43 m (h.of_le (by simp))).mp d
  have van {x : Space n} {b : ℂ} (e : φ =ᶠ[𝓝 x] fun _ => b) (i) :
      g i =ᶠ[𝓝 x] 0 := by
    filter_upwards [e.eventuallyEq_nhds] with y hy
    simp [g,bar_local hy i,B,p132_l37,barred,hy.fderiv_eq]
  have off {x} (hx : x ∉ tsupport φ) : φ =ᶠ[𝓝 x] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have z {b : ℂ} {x} (e : φ =ᶠ[𝓝 x] fun _ => b) :
      (fun y => (b - φ y) * f y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [e] with y hy
    simp [hy]
  have reg (b : ℂ) : Solves (U \ K) g (fun x => (b - φ x) * f x) := by
    refine ⟨(contDiffOn_const.sub c.contDiffOn).mul h,fun i x hx => ?_⟩
    have u := c.differentiable (by simp) x
    have w := (h.contDiffAt (m.mem_nhds hx)).differentiableAt (by simp)
    erw [bar_mul ((differentiableAt_const b).sub u) w,bar_sub (differentiableAt_const b) u,bar x hx i]
    simp [g,show B i (fun _ => b) x = 0 by simp [B,p132_l37,barred]]
  have extend (b : ℂ) (W) (e : ∀ x ∈ W, x ∉ U \ K → φ =ᶠ[𝓝 x] fun _ => b) :
      Solves W g (fun x => (b - φ x) * f x) := by
    constructor
    · intro x hx
      by_cases y : x ∈ U \ K
      · exact ((reg b).1.contDiffAt (m.mem_nhds y)).contDiffWithinAt
      exact (contDiffAt_const.congr_of_eventuallyEq (z (e x hx y))).contDiffWithinAt
    intro i x hx
    by_cases y : x ∈ U \ K
    · exact (reg b).2 i y
    rw [bar_local (z (e x hx y)) i,(van (e x hx y) i).eq_of_nhds]
    simp [B,p132_l37,barred]
  have sa : Solves U g a := extend 1 U fun x hx y =>
    one x (by by_contra no; exact y ⟨hx,no⟩)
  have sv : Solves Kᶜ g v := extend 0 Kᶜ fun x hx y => off fun q => y ⟨r q,hx⟩
  have sub (i) : tsupport (g i) ⊆ tsupport φ :=
    fun _ hx => Classical.byContradiction fun e =>
      notMem_tsupport_iff_eventuallyEq.mpr (van (off e) i) hx
  refine ⟨a,g,sa,fun i => ⟨?_,(show IsCompact (tsupport φ) from t).of_isClosed_subset
    (isClosed_tsupport _) (sub i)⟩,?_,iUnion_subset (fun i x hx => ⟨r (sub i hx),
      fun y => notMem_tsupport_iff_eventuallyEq.mpr (van (one x y) i) hx⟩),v,?_,sv,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases y : x ∈ U
    · exact ((smooth_bar o sa.1 i).contDiffAt (o.mem_nhds y)).congr_of_eventuallyEq
        ((sa.2 i).eventuallyEq_of_mem (o.mem_nhds y)).symm
    exact contDiffAt_const.congr_of_eventuallyEq (van (off fun q => y (r q)) i)
  · intro i j x _
    by_cases y : x ∈ U
    · exact p132_l50 o sa i j y
    exact p132_l50 k.isClosed.isOpen_compl sv i j (fun q => y (s q))
  · exact (show IsCompact (tsupport φ) from t).of_isClosed_subset (isClosed_tsupport _)
      (fun _ hx => Classical.byContradiction fun y =>
        notMem_tsupport_iff_eventuallyEq.mpr (z (off y)) hx)
  · intro x _; unfold a v; ring
abbrev CompactCompatibleDefect := @p135_l20

theorem p136_l03 (hn : 2 ≤ n) (o : IsOpen U) (k : IsCompact K) (s : K ⊆ U)
    (d : DifferentiableOn ℂ f (U \ K)) :
    ∃ F H, DifferentiableOn ℂ F U ∧ DifferentiableOn ℂ H Kᶜ ∧ HasCompactSupport H ∧
      EqOn (fun x => F x - H x) f (U \ K) := by
  obtain ⟨a,g,l,c,b,_,v,t,r,e⟩ := p135_l20 o k s d
  obtain ⟨ψ,⟨q,p⟩,_⟩ := theorem_4_2_1 hn (fun i => (c i).1) (fun i => (c i).2) b
  have z {W} {u} (ow : IsOpen W) (h : Solves W g u) :=
    holomorphic_difference ow h.1 (q.1.mono (subset_univ W))
      (fun i x hx => (h.2 i hx).trans (q.2 i (mem_univ x)).symm)
  refine ⟨_,_,z o l,z k.isClosed.isOpen_compl r,t.sub p,fun x hx => ?_⟩
  rw [← e hx]
  ring
abbrev InteriorAndExteriorCorrections := @p136_l03

theorem exercise_4_3_2 (hn : 2 ≤ n) (o : IsOpen U) (k : IsCompact K) (s : K ⊆ U)
    (d : DifferentiableOn ℂ f (U \ K)) :
    ∃ F, DifferentiableOn ℂ F U ∧ ∀ x ∈ U \ K,
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x) → F x = f x := by
  obtain ⟨F,H,a,b,c,e⟩ := p136_l03 hn o k s d
  refine ⟨F,a,fun x hx t => ?_⟩
  have z := exterior_zero k.isClosed.isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn t (b.mono (connectedComponentIn_subset _ _)) c
    (mem_connectedComponentIn hx.2)
  simpa [show H x = 0 from z] using e hx
abbrev ExtensionFromExteriorComponents := @exercise_4_3_2

lemma connected_outside (o : IsOpen U) (u : U.Nonempty) (k : IsCompact K) (s : K ⊆ U)
    (c : IsPreconnected (U \ K)) : IsPreconnected Kᶜ := by
  refine isPreconnected_iff_subset_of_disjoint.mpr fun A D a b cover dis => ?_
  have use (A D) (a : IsOpen A) (b : IsOpen D) (v : Kᶜ ⊆ A ∪ D)
      (w : Kᶜ ∩ (A ∩ D) = ∅) (t : U \ K ⊆ A) : Kᶜ ⊆ A := by
    let P := U ∪ (Kᶜ ∩ A)
    let Q := Kᶜ ∩ D
    have cov : univ ⊆ P ∪ Q := by
      intro x _
      by_cases m : x ∈ K
      · exact Or.inl (Or.inl (s m))
      rcases v m with h|h
      · exact Or.inl (Or.inr ⟨m,h⟩)
      exact Or.inr ⟨m,h⟩
    have sep : univ ∩ (P ∩ Q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨_,p,u,d⟩
      exact Set.notMem_empty x (w ▸ (show x ∈ Kᶜ ∩ (A ∩ D) from
        ⟨u,p.elim (fun z => t ⟨z,u⟩) And.right,d⟩))
    rcases isPreconnected_iff_subset_of_disjoint.mp isPreconnected_univ P Q
      (o.union (k.isClosed.isOpen_compl.inter a)) (k.isClosed.isOpen_compl.inter b) cov sep with h|h
    · exact fun x hx => (h (mem_univ x)).elim (fun y => t ⟨y,hx⟩) And.right
    · obtain ⟨x,hx⟩ := u
      obtain ⟨nx,dx⟩ := h (mem_univ x)
      exact False.elim (Set.notMem_empty x (w ▸ (show x ∈ Kᶜ ∩ (A ∩ D) from
        ⟨nx,t ⟨hx,nx⟩,dx⟩)))
  have v : U \ K ⊆ A ∪ D := fun _ hx => cover hx.2
  have w : (U \ K) ∩ (A ∩ D) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => Set.notMem_empty x
      (dis ▸ (show x ∈ Kᶜ ∩ (A ∩ D) from ⟨hx.1.2,hx.2⟩))
  rcases isPreconnected_iff_subset_of_disjoint.mp c A D a b v w with h|h
  · exact Or.inl (use A D a b cover dis h)
  exact Or.inr (use D A b a (by rwa [union_comm]) (by rwa [inter_comm D]) h)

theorem theorem_4_3_1 (hn : 2 ≤ n) (u : Chapter00.p006_l08 U) (k : IsCompact K)
    (s : K ⊆ U) (c : IsConnected (U \ K)) (d : DifferentiableOn ℂ f (U \ K)) :
    ∃ F, DifferentiableOn ℂ F U ∧ EqOn F f (U \ K) ∧
      ∀ G, DifferentiableOn ℂ G U → EqOn G f (U \ K) → EqOn G F U := by
  obtain ⟨F,H,a,b,t,e⟩ := p136_l03 hn u.1 k s d
  have z := exterior_zero k.isClosed.isOpen_compl
    (connected_outside u.1 u.2.nonempty k s c.isPreconnected)
    (unbounded_compl ⟨0,by omega⟩ k) b t
  have r : EqOn F f (U \ K) := fun x hx => by simpa [show H x = 0 from z hx.2] using e hx
  obtain ⟨x,hx⟩ := c.nonempty
  exact ⟨F,a,r,fun G h q => p025_l23 u (of_joint u.1 h) (of_joint u.1 a) hx.1
    ((q.trans r.symm).eventuallyEq_of_mem ((u.1.sdiff k.isClosed).mem_nhds hx))⟩
abbrev HartogsCompactHole := @theorem_4_3_1

theorem p135_l11_convex (hn : 2 ≤ n) (o : IsOpen U) (k : IsCompact K) (s : K ⊆ U)
    (v : Convex ℝ K) (d : DifferentiableOn ℂ f (U \ K)) :
    ∃ F, DifferentiableOn ℂ F U ∧ EqOn F f (U \ K) := by
  obtain ⟨F,h,e⟩ := exercise_4_3_2 hn o k s d
  refine ⟨F,h,fun x hx => e x hx ?_⟩
  rcases K.eq_empty_or_nonempty with z|⟨a,ha⟩
  · simpa [z,isPreconnected_univ.connectedComponentIn (mem_univ x)] using unbounded_space (n := n) ⟨0,by omega⟩
  let R (t : ℝ) := x + t • (x-a)
  have sub : R '' Ici 0 ⊆ Kᶜ := by
    rintro _ ⟨t,ht,rfl⟩ bad
    have u : 0 ≤ t := ht
    have p : 0 < 1 + t := by linarith
    have m := v ha bad (show 0 ≤ t/(1+t) by positivity)
      (show 0 ≤ 1/(1+t) by positivity) (by field_simp; ring)
    apply hx.2
    convert m using 1
    unfold R
    rw [smul_add,smul_smul,smul_sub,show 1 / (1+t) * t = t / (1+t) by ring]
    have q : 1 / (1+t) + t / (1+t) = 1 := by field_simp
    calc
      x = (1 / (1+t) + t / (1+t)) • x := by rw [q,one_smul]
      _ = _ := by rw [add_smul]; abel
  have hit : x ∈ R '' Ici 0 := ⟨0,mem_Ici.mpr le_rfl,by simp [R]⟩
  have ray := (isPreconnected_Ici.image R (by unfold R; fun_prop)).subset_connectedComponentIn hit sub
  intro b
  obtain ⟨M,p,l⟩ := b.exists_pos_norm_lt
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr (show x ≠ a from fun q => hx.2 (q ▸ ha)))
  let t := (M + ‖x‖) / ‖x-a‖
  have nt : 0 ≤ t := by unfold t; positivity
  have q := norm_sub_le (R t) x
  rw [show R t - x = t • (x-a) by unfold R; abel,norm_smul,Real.norm_of_nonneg nt,
    show t * ‖x-a‖ = M + ‖x‖ from div_mul_cancel₀ _ pos.ne'] at q
  linarith [l _ (ray (mem_image_of_mem R (show t ∈ Ici 0 from nt)))]
abbrev ConvexHoleOnOpenSet := @p135_l11_convex

theorem p135_l11_shell (hn : 2 ≤ n) {ε : ℝ} (h : 0 < ε)
    (d : DifferentiableOn ℂ f {z | 1 - ε < EuclideanLength z ∧ EuclideanLength z < 1}) :
    ∃ F, DifferentiableOn ℂ F (UnitBall n) ∧
      EqOn F f {z | 1 - ε < EuclideanLength z ∧ EuclideanLength z < 1} := by
  let K := euclid n ⁻¹' closedBall 0 (1-ε)
  have e : UnitBall n \ K = {z | 1 - ε < EuclideanLength z ∧ EuclideanLength z < 1} := by
    ext z
    simp [K,mem_ball_euclid,mem_closedBall,mem_ball,norm_euclid,EuclideanLength,and_comm]
  have k : IsCompact K := by
    have q : K = (euclid n).symm '' closedBall 0 (1-ε) := by
      ext z
      exact ⟨fun h => ⟨euclid n z,h,(euclid n).symm_apply_apply z⟩,by
        rintro ⟨w,hw,rfl⟩
        simpa [K] using hw⟩
    rw [q]
    exact (isCompact_closedBall _ _).image (euclid n).symm.continuous
  rw [← e] at d ⊢
  exact p135_l11_convex hn (Chapter02.example_2_1_2 n).1.1 k
    (fun _ hz => mem_ball_euclid.mpr (closedBall_subset_ball (by linarith : 1-ε < 1) hz))
    ((convex_closedBall _ _).linear_preimage
      ((euclid n).toLinearEquiv.toLinearMap.restrictScalars ℝ)) d
abbrev EuclideanShellFillsUnitBall := @p135_l11_shell

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
