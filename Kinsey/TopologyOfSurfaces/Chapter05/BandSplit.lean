import Kinsey.TopologyOfSurfaces.Chapter05.CappedCharts
import Kinsey.TopologyOfSurfaces.Chapter04.SumUnique
import Kinsey.TopologyOfSurfaces.Chapter05.AngleSurfaces

/-!
A compact connected surface which contains a Möbius band is a connected sum with a
projective plane: cut along the circle halfway across the band and close the outside
piece with a disc.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Set Topology Function Metric
noncomputable section

/-- Invariance of domain between surfaces. -/
theorem domain_between {W X : Type} [TopologicalSpace W] [TopologicalSpace X] [T2Space X]
    (fW : ∀ w : W, Angles.Flat w) (fX : ∀ x : X, Angles.Flat x) {U : Set W} (oU : IsOpen U)
    {E : W → X} (hc : ContinuousOn E U) (hi : InjOn E U) : IsOpen (E '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨ψ,hψ,rfl⟩ := fW a
  have := Nets.domain fX (oU.preimage hψ.continuous) (E := E ∘ ψ)
    (hc.comp hψ.continuous.continuousOn fun _ h => h)
    (hi.comp hψ.injective.injOn fun _ h => h)
  refine Filter.mem_of_superset (this.mem_nhds ⟨0,ha,rfl⟩) ?_
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,hz,rfl⟩

/-- Closing a hole with a disc leaves a patch whose outside is the old space. -/
lemma cap_patch {A : Type} [TopologicalSpace A] [T2Space A] {a : Circle → A} (ca : Continuous a)
    (ia : Injective a) :
    ∃ (p : Patch (Glue a Chapter01.rim)) (e : A ≃ₜ p.rest), (∀ z, e (a z) = p.edge z) ∧
      (∀ z, p.map z = Quotient.mk _ (.inr z)) ∧ ∀ x, (e x).val = Quotient.mk _ (.inl x) := by
  have s : Sewn (fun z => (.inl (a z) : A ⊕ Chapter01.Disc)) (fun z => .inr (Chapter01.rim z))
      (fun y => (Quotient.mk _ y : Glue a Chapter01.rim)) :=
    sewn (continuous_inl.comp ca) (continuous_inr.comp Chapter01.rim_continuous)
      (Sum.inl_injective.comp ia) (Sum.inr_injective.comp fun _ _ h => rim_inj' h)
      fun _ _ => Sum.inl_ne_inr
  haveI := s.hausdorff
  let P := fun y => (Quotient.mk _ y : Glue a Chapter01.rim)
  have ld (x y) (h : P (.inl x) = P (.inl y)) : x = y := by
    rcases (s.fib _ _).mp h with h | ⟨_,_,h⟩ | ⟨_,h,_⟩
    · exact Sum.inl_injective h
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inl_ne_inr
  have rd (x y) (h : P (.inr x) = P (.inr y)) : x = y := by
    rcases (s.fib _ _).mp h with h | ⟨_,h,_⟩ | ⟨_,_,h⟩
    · exact Sum.inr_injective h
    · exact absurd h Sum.inr_ne_inl
    · exact absurd h Sum.inr_ne_inl
  have lr (x y) (h : P (.inl x) = P (.inr y)) : ‖y.val‖ = 1 := by
    rcases (s.fib _ _).mp h with h | ⟨u,_,h⟩ | ⟨_,h,_⟩
    · exact absurd h Sum.inl_ne_inr
    · rw [Sum.inr_injective h]; exact u.norm_coe
    · exact absurd h Sum.inl_ne_inr
  have cl : IsClosedEmbedding fun x => P (.inl x) :=
    .of_continuous_injective_isClosedMap (s.quot.continuous.comp continuous_inl) ld
      (s.closed.comp IsClosedEmbedding.inl.isClosedMap)
  have out : range (fun x => P (.inl x)) = ((fun z => P (.inr z)) '' {z | ‖z.val‖ < 1})ᶜ := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩ ⟨z,hz,e⟩
      exact (show ‖z.val‖ < 1 from hz).ne (lr x z e.symm)
    · intro h
      obtain ⟨x | z,rfl⟩ := s.quot.surjective y
      · exact ⟨x,rfl⟩
      · have n : ‖z.val‖ = 1 := (mem_closedBall_zero_iff.mp z.2).eq_of_not_lt fun k => h ⟨z,k,rfl⟩
        obtain ⟨u,rfl⟩ := rim_of n
        exact ⟨a u,s.join u⟩
  let p : Patch (Glue a Chapter01.rim) := {
    map := fun z => P (.inr z)
    embedding := (Continuous.isClosedEmbedding (s.quot.continuous.comp continuous_inr) rd).isEmbedding
    openCore := by
      have := cl.isClosed_range.isOpen_compl
      rwa [out,compl_compl] at this }
  refine ⟨p,cl.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr out),fun z => ?_,fun _ => rfl,
    fun _ => rfl⟩
  exact Subtype.ext (s.join z)

/-- The disc of radius three quarters in the projective plane. -/
def wide : Patch ProjectivePlane where
  map z := project ⟨(3/4:ℂ)*z.val,by
    rw [mem_closedBall_zero_iff,norm_mul]
    have := mem_closedBall_zero_iff.mp z.2
    norm_num; linarith⟩
  embedding := by
    refine (Continuous.isClosedEmbedding (project_cont.comp (by fun_prop)) ?_).isEmbedding
    intro z w h
    rcases (figure_4_29.1 _ _).mp h with k | ⟨k,-⟩
    · exact Subtype.ext (mul_left_cancel₀ (by norm_num) (congrArg Subtype.val k))
    · have := mem_closedBall_zero_iff.mp z.2
      change ‖(3/4:ℂ)*z.val‖ = 1 at k
      rw [norm_mul] at k
      norm_num at k
      linarith
  openCore := by
    have c : IsClosed (project '' {z | 3/4 ≤ ‖z.val‖}) :=
      project_cont.isClosedMap _ (isClosed_le continuous_const (by fun_prop))
    convert c.isOpen_compl using 1
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
      change ‖z.val‖ < 1 at hz
      have hw : 3/4 ≤ ‖w.val‖ := hw
      have n : ‖(3/4:ℂ)*z.val‖ < 3/4 := by rw [norm_mul]; norm_num; linarith
      rcases (figure_4_29.1 _ _).mp e with k | ⟨-,k⟩
      · rw [k] at hw; exact absurd hw (not_le.mpr n)
      · rw [k,norm_neg] at hw; exact absurd hw (not_le.mpr n)
    · intro h
      obtain ⟨w,rfl⟩ := (show Surjective project from rangeFactorization_surjective) x
      have n : ‖w.val‖ < 3/4 := not_le.mp fun k => h ⟨w,k,rfl⟩
      have m : ‖(4/3:ℂ)*w.val‖ < 1 := by rw [norm_mul]; norm_num; linarith
      exact ⟨⟨4/3*w.val,mem_closedBall_zero_iff.mpr m.le⟩,m,congrArg project (Subtype.ext (by
        change (3/4:ℂ)*(4/3*w.val) = w.val; ring))⟩

private lemma radial_off {s r : ℝ} (s0 : 0 ≤ s) (rs : r = (1+s)/2) :
    (project '' {z | ‖z.val‖ ≤ r})ᶜ = {y | ∃ p : Cylinder, s < p.2.val ∧ radial (outer p) = y} := by
  ext y
  constructor
  · intro h
    obtain ⟨z,rfl⟩ := (show Surjective project from rangeFactorization_surjective) y
    have n : r < ‖z.val‖ := not_le.mp fun k => h ⟨z,k,rfl⟩
    have n1 := mem_closedBall_zero_iff.mp z.2
    obtain ⟨p,rfl⟩ := polar_surj z
    rw [polar_norm] at n n1
    refine ⟨(p.1,⟨2*p.2.val-1,by constructor <;> linarith⟩),?_,?_⟩
    · change s < 2*p.2.val-1; linarith
    · refine congrArg radial (Prod.ext rfl (Subtype.ext ?_))
      change (1+(2*p.2.val-1))/2 = p.2.val
      ring
  · rintro ⟨p,hp,rfl⟩ ⟨z,hz,e⟩
    have hz : ‖z.val‖ ≤ r := hz
    have n : ‖(polar (outer p)).val‖ = (1+p.2.val)/2 := polar_norm _
    rcases (figure_4_29.1 _ _).mp e with k | ⟨-,k⟩
    · rw [k,n] at hz; linarith
    · rw [k,norm_neg,n] at hz; linarith

/-- A compact connected surface containing a Möbius band is a sum with a projective plane. -/
theorem band_sum {X : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] (hX : Surface X)
    (h : ContainsMobiusBand X) : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (hY : Surface Y) (p : Patch Y) (q : Patch ProjectivePlane),
      Nonempty (X ≃ₜ ConnectedSum hY p077_l04 p q (.refl _)) := by
  classical
  letI := hX.1
  letI := p077_l04.1
  haveI : CompactSpace ProjectivePlane :=
    (show Surjective project from rangeFactorization_surjective).compactSpace project_cont
  have fX (x : X) : Angles.Flat x := Angles.flat_iff.mpr (hX.2 x)
  have fW (x : ProjectivePlane) : Angles.Flat x := Angles.flat_iff.mpr (p077_l04.2 x)
  obtain ⟨f,hf⟩ := h
  obtain ⟨F,hF,Fe⟩ := p077_l08
  let g : Cylinder → X := f ∘ band
  have gc : Continuous g := hf.continuous.comp band_cont
  have ge (p q : Cylinder) : g p = g q ↔ p.2 = q.2 ∧ (p.1 = q.1 ∨ (p.2 = 1 ∧ p.1 = -q.1)) :=
    hf.injective.eq_iff.trans (band_eq p q)
  obtain ⟨k,kc,kF⟩ : ∃ k : ProjectivePlane → X, ContinuousOn k (range F) ∧ ∀ x, k (F x) = f x := by
    let j := hF.toHomeomorph
    refine ⟨fun y => if h : y ∈ range F then f (j.symm ⟨y,h⟩) else g (1,0),?_,fun x => ?_⟩
    · rw [continuousOn_iff_continuous_restrict]
      refine (hf.continuous.comp j.symm.continuous).congr fun y => ?_
      exact (dif_pos (c := y.val ∈ range F) (t := fun h => f (j.symm ⟨y.val,h⟩)) (e := fun _ => g (1,0))
        y.2).symm
    · refine (dif_pos (mem_range_self x)).trans (congrArg f ?_)
      exact (j.toEquiv.symm_apply_apply x)
  have kg (p : Cylinder) : k (radial (outer p)) = g p := by rw [← Fe,kF]; rfl
  have big (p : Cylinder) : radial (outer p) ∈ range F := ⟨band p,Fe p⟩
  have oP : IsOpen {y | ∃ p : Cylinder, 1/2 < p.2.val ∧ radial (outer p) = y} := by
    rw [← radial_off (r := 3/4) (by norm_num) (by norm_num)]
    exact (project_cont.isClosedMap _ (isClosed_le (by fun_prop) continuous_const)).isOpen_compl
  let B : Set X := g '' {p | 1/2 < p.2.val}
  have oB : IsOpen B := by
    have := domain_between fW fX oP (E := k) (kc.mono (by rintro _ ⟨p,-,rfl⟩; exact big p)) (by
      rintro _ ⟨p,-,rfl⟩ _ ⟨q,-,rfl⟩ e
      rw [kg,kg] at e
      exact (outer_fibers _ _).mpr (hf.injective e))
    convert this using 1
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩; exact ⟨_,⟨p,hp,rfl⟩,kg p⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩; exact ⟨p,hp,(kg p).symm⟩
  have inB (p : Cylinder) : g p ∈ B ↔ 1/2 < p.2.val := by
    constructor
    · rintro ⟨q,hq,e⟩
      rw [← ((ge _ _).mp e).1]; exact hq
    · exact fun h => ⟨p,h,rfl⟩
  let A := ↥(Bᶜ)
  haveI : CompactSpace A := isCompact_iff_compactSpace.mp oB.isClosed_compl.isCompact
  let half : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  let a : Circle → A := fun z => ⟨g (z,half),fun h => lt_irrefl (1/2:ℝ) ((inB _).mp h)⟩
  have ca : Continuous a := Continuous.subtype_mk (gc.comp (by fun_prop)) _
  have h1 : half ≠ 1 := fun h => by have := congrArg Subtype.val h; norm_num [half] at this
  have ia : Injective a := fun z w e => by
    rcases ((ge _ _).mp (congrArg Subtype.val e)).2 with h | h
    · exact h
    · exact absurd h.1 h1
  have cB : IsClosed (g '' {p | 1/2 ≤ p.2.val}) :=
    gc.isClosedMap _ (isClosed_le continuous_const (by fun_prop))
  have off (x : A) (hx : x ∉ range a) : x.val ∉ g '' {p | 1/2 ≤ p.2.val} := by
    rintro ⟨p,hp,e⟩
    have hp : 1/2 ≤ p.2.val := hp
    have : p.2.val = 1/2 := le_antisymm (not_lt.mp fun h => x.2 (e ▸ (inB p).mpr h)) hp
    refine hx ⟨p.1,Subtype.ext (Eq.trans ?_ e)⟩
    exact congrArg g (Prod.ext rfl (Subtype.ext this.symm))
  have outer_sub : (g '' {p | 1/2 ≤ p.2.val})ᶜ ⊆ Bᶜ :=
    compl_subset_compl.mpr (image_mono fun p (h : 1/2 < p.2.val) => h.le)
  have hem (u : Circle) : ∃ δ > 0, ∃ α, Hem (fun t => a (u*Circle.exp t)) (range a) δ α := by
    let E : ℂ → X := fun w => g (u*Circle.exp w.re,projIcc 0 1 zero_le_one (1/2-w.im))
    have pv {w : ℂ} (hw : w ∈ box (1/4)) :
        (projIcc (0:ℝ) 1 zero_le_one (1/2-w.im)).val = 1/2-w.im := by
      have := abs_lt.mp hw.2
      rw [projIcc_of_mem zero_le_one ⟨by linarith,by linarith⟩]
    have Ec : Continuous E := gc.comp ((continuous_const.mul
      (Circle.exp.continuous.comp Complex.continuous_re)).prodMk (continuous_projIcc.comp (by fun_prop)))
    have Ei : InjOn E (box (1/4)) := by
      intro v hv w hw e
      obtain ⟨t,o⟩ := (ge _ _).mp e
      have t' := congrArg Subtype.val t
      change (projIcc (0:ℝ) 1 zero_le_one (1/2-v.im)).val = (projIcc (0:ℝ) 1 zero_le_one (1/2-w.im)).val at t'
      rw [pv hv,pv hw] at t'
      have z : u*Circle.exp v.re = u*Circle.exp w.re := by
        rcases o with o | ⟨o,-⟩
        · exact o
        · have := congrArg Subtype.val o
          change (projIcc (0:ℝ) 1 zero_le_one (1/2-v.im)).val = 1 at this
          rw [pv hv] at this
          have := abs_lt.mp hv.2
          linarith
      have s {w : ℂ} (hw : w ∈ box (1/4)) : w.re ∈ Ioo (-1:ℝ) 1 := by
        have := abs_lt.mp hw.1
        constructor <;> linarith
      exact Complex.ext (exp_near u (s hv) (s hw) z) (by linarith)
    refine ⟨1/4,by norm_num,hem_of_box (E := E) Ec.continuousOn Ei (fun V oV s =>
      Nets.domain fX oV Ec.continuousOn (Ei.mono s)) ?_ ?_ ?_⟩
    · intro w hw
      change ¬ (g _ ∈ B) ↔ _
      rw [inB]
      change ¬ 1/2 < (projIcc (0:ℝ) 1 zero_le_one (1/2-w.im)).val ↔ _
      rw [pv hw]
      constructor <;> intro h <;> linarith
    · intro w hw h
      refine congrArg g (Prod.ext rfl (Subtype.ext ((pv hw).trans ?_)))
      change 1/2-w.im = 1/2
      rw [h,sub_zero]
    · rintro w hw h _ ⟨z,rfl⟩ e
      have := congrArg Subtype.val ((ge _ _).mp e).1
      change (projIcc (0:ℝ) 1 zero_le_one (1/2-w.im)).val = 1/2 at this
      rw [pv hw] at this
      linarith
  have s : Sewn (fun z => (.inl (a z) : A ⊕ Chapter01.Disc)) (fun z => .inr (Chapter01.rim z))
      (fun y => (Quotient.mk _ y : Glue a Chapter01.rim)) :=
    sewn (continuous_inl.comp ca) (continuous_inr.comp Chapter01.rim_continuous)
      (Sum.inl_injective.comp ia) (Sum.inr_injective.comp fun _ _ h => rim_inj' h)
      fun _ _ => Sum.inl_ne_inr
  have hY : Surface (Glue a Chapter01.rim) := by
    refine s.surface (fun u t => u*Circle.exp t) (fun u => by simp) (fun u => ?_) (fun u => ?_) ?_
    · obtain ⟨δ,d0,α,h⟩ := hem u
      refine ⟨δ,d0,_,h.push .inl ?_⟩
      rintro y (⟨z,e⟩ | ⟨z,e⟩)
      · exact ⟨z,Sum.inl_injective e⟩
      · exact absurd e Sum.inr_ne_inl
    · obtain ⟨δ,d0,α,h⟩ := hem_inside u
      refine ⟨δ,d0,_,h.push .inr ?_⟩
      rintro y (⟨z,e⟩ | ⟨z,e⟩)
      · exact absurd e Sum.inl_ne_inr
      · exact ⟨_,Sum.inr_injective e⟩
    · rintro (y | z) hy
      · exact round_push .inl (round_pull cB.isOpen_compl outer_sub y
          (off y fun ⟨z,e⟩ => hy (.inl ⟨z,congrArg Sum.inl e⟩)) (hX.2 _))
      · have lt : ‖z.val‖ < 1 := (mem_closedBall_zero_iff.mp z.property).lt_of_ne fun e => by
          obtain ⟨u,rfl⟩ := rim_of e
          exact hy (.inr ⟨u,rfl⟩)
        refine round_push .inr (round_pull isOpen_ball ball_subset_closedBall z
          (mem_ball_zero_iff.mpr lt) ?_)
        exact round_push (f := Subtype.val) isOpen_univ.isOpenEmbedding_subtypeVal
          (round_plane isOpen_univ (⟨z.val,trivial⟩ : (univ : Set ℂ)))
  letI := hY.1
  obtain ⟨p,e,ea,pm,ev⟩ := cap_patch ca ia
  have conn : ConnectedSpace (Glue a Chapter01.rim) := by
    have discC : IsPreconnected (range p.map) := by
      haveI : PreconnectedSpace Chapter01.Disc :=
        Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
      exact isPreconnected_range p.embedding.continuous
    have none (C : Set (Glue a Chapter01.rim)) (hC : IsClopen C) (d : Disjoint (range p.map) C) :
        C = ∅ := by
      let I : A → Glue a Chapter01.rim := fun x => Quotient.mk _ (.inl x)
      have Ic : Continuous I := s.quot.continuous.comp continuous_inl
      have sub : ∀ x : A, x ∈ I ⁻¹' C → x.val ∈ (g '' {p | 1/2 ≤ p.2.val})ᶜ := by
        refine fun x hx => off x ?_
        rintro ⟨z,rfl⟩
        refine disjoint_left.mp d ⟨Chapter01.rim z,pm _⟩ ?_
        have : I (a z) = Quotient.mk _ (.inr (Chapter01.rim z)) := s.join z
        rw [← this]; exact hx
      have cl : IsClopen (Subtype.val '' (I ⁻¹' C)) := by
        refine ⟨oB.isClosed_compl.isClosedMap_subtype_val _ (hC.1.preimage Ic),?_⟩
        obtain ⟨O,oO,eO⟩ := isOpen_induced_iff.mp (hC.2.preimage Ic)
        convert oO.inter cB.isOpen_compl using 1
        ext x
        constructor
        · rintro ⟨y,hy,rfl⟩
          exact ⟨by rw [← eO] at hy; exact hy,sub y hy⟩
        · rintro ⟨hx,hx'⟩
          exact ⟨⟨x,outer_sub hx'⟩,by rw [← eO]; exact hx,rfl⟩
      rcases isClopen_iff.mp cl with z | z
      · have z := image_eq_empty.mp z
        refine eq_empty_of_forall_notMem fun y hy => ?_
        obtain ⟨x | w,rfl⟩ := s.quot.surjective y
        · exact (z ▸ (show x ∈ I ⁻¹' C from hy) : x ∈ (∅ : Set A))
        · exact disjoint_left.mp d ⟨w,pm w⟩ hy
      · obtain ⟨y,-,e⟩ := z.ge (mem_univ (g (1,1)))
        exact absurd ((inB (1,1)).mpr (by norm_num)) (e ▸ y.2)
    haveI : PreconnectedSpace (Glue a Chapter01.rim) := by
      refine preconnectedSpace_iff_clopen.mpr fun C hC => ?_
      by_cases m : p.map ⟨0,mem_closedBall_self zero_le_one⟩ ∈ C
      · refine .inr (compl_empty_iff.mp (none _ hC.compl (disjoint_compl_right.mono_left ?_)))
        exact discC.subset_isClopen hC ⟨_,⟨_,rfl⟩,m⟩
      · refine .inl (none _ hC (disjoint_left.mpr fun x hx k => m ?_))
        exact discC.subset_isClopen hC ⟨x,hx,k⟩ ⟨_,rfl⟩
    exact ⟨⟨p.map ⟨0,mem_closedBall_self zero_le_one⟩⟩⟩
  refine ⟨Glue a Chapter01.rim,inferInstance,inferInstance,conn,hY,p,wide,?_⟩
  have rest (y : wide.rest) : ∃ r : Cylinder, 1/2 ≤ r.2.val ∧ radial (outer r) = y.val := by
    obtain ⟨z,hz⟩ := (show Surjective project from rangeFactorization_surjective) y.val
    have n : 3/4 ≤ ‖z.val‖ := not_lt.mp fun k => y.2 ⟨⟨4/3*z.val,mem_closedBall_zero_iff.mpr (by
      rw [norm_mul]; norm_num; linarith)⟩,by
        change ‖(4/3:ℂ)*z.val‖ < 1
        rw [norm_mul]; norm_num; linarith,(congrArg project (Subtype.ext (by
          change (3/4:ℂ)*(4/3*z.val) = z.val; ring))).trans hz⟩
    have n1 := mem_closedBall_zero_iff.mp z.2
    obtain ⟨r,rfl⟩ := polar_surj z
    rw [polar_norm] at n n1
    refine ⟨(r.1,⟨2*r.2.val-1,by constructor <;> linarith⟩),?_,?_⟩
    · change 1/2 ≤ 2*r.2.val-1; linarith
    · refine Eq.trans (congrArg radial (show outer (r.1,⟨2*r.2.val-1,_⟩) = r from
        Prod.ext rfl (Subtype.ext ?_))) hz
      change (1+(2*r.2.val-1))/2 = r.2.val
      ring
  have edge (z : Circle) : (wide.edge z).val = radial (outer (z,half)) := by
    refine congrArg project (Subtype.ext ?_)
    change (3/4:ℂ)*z = (((1+1/2)/2:ℝ):ℂ)*z
    push_cast; ring
  haveI : CompactSpace wide.rest :=
    isCompact_iff_compactSpace.mp wide.openCore.isClosed_compl.isCompact
  let b : wide.rest → X := fun y => k y.val
  have bc : Continuous b := kc.comp_continuous continuous_subtype_val fun y => by
    obtain ⟨r,-,e⟩ := rest y
    rw [← e]; exact big r
  have bi : Injective b := fun x y e => by
    obtain ⟨r,-,hr⟩ := rest x
    obtain ⟨r',-,hr'⟩ := rest y
    change k x.val = k y.val at e
    rw [← hr,← hr',kg,kg] at e
    exact Subtype.ext (hr ▸ hr' ▸ (outer_fibers _ _).mpr (hf.injective e))
  obtain ⟨m⟩ := glueModel a wide.edge (Subtype.val : A → X) b Subtype.val_injective bi (by
    refine (oB.isClosed_compl.isClosedMap_subtype_val.sumElim bc.isClosedMap).isQuotientMap
      (continuous_subtype_val.sumElim bc) fun x => ?_
    by_cases hx : x ∈ B
    · obtain ⟨r,hr,rfl⟩ := hx
      have : radial (outer r) ∈ wide.coreᶜ := by
        rintro ⟨z,hz,e⟩
        have hz : ‖z.val‖ < 1 := hz
        refine (radial_off (s := 1/2) (r := 3/4) (by norm_num) (by norm_num)).ge ⟨r,hr,rfl⟩
          ⟨⟨(3/4:ℂ)*z.val,_⟩,?_,e⟩
        change ‖(3/4:ℂ)*z.val‖ ≤ 3/4
        rw [norm_mul]; norm_num; linarith
      exact ⟨.inr ⟨_,this⟩,kg r⟩
    · exact ⟨.inl ⟨x,hx⟩,rfl⟩) (by
    intro x y
    constructor
    · intro h
      obtain ⟨r,r0,hr⟩ := rest y
      change x.val = k y.val at h
      rw [← hr,kg] at h
      have : r.2 = half := Subtype.ext (le_antisymm (not_lt.mp fun k => x.2 (h ▸ (inB r).mpr k)) r0)
      have hr' : r = (r.1,half) := Prod.ext rfl this
      refine ⟨r.1,Subtype.ext (h.trans (congrArg g hr')),Subtype.ext ?_⟩
      rw [edge,← hr',hr]
    · rintro ⟨z,rfl,rfl⟩
      change g _ = k (wide.edge z).val
      rw [edge,kg])
  obtain ⟨n⟩ := glue_congr (b := wide.edge) (a' := p.edge) (b' := wide.edge ∘ (Homeomorph.refl Circle)) e
    (.refl _) (.refl _) ea fun _ => rfl
  exact ⟨m.symm.trans n⟩

end
end Kinsey.TopologyOfSurfaces.Chapter05
