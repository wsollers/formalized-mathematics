import Laures.ABasicCourseInTopology.Chapter07.PlaneDomain

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter06 ContinuousMap Topology Set
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X]

abbrev Without (p : X) := {x : X // x ≠ p}

/-- Every point is the centre of an open plane chart. -/
def Charted (X : Type*) [TopologicalSpace X] :=
  ∀ x : X, ∃ c : C(ℂ,X), IsOpenEmbedding c ∧ c 0 = x

lemma scaleZero (r : ℝ) (h : |r| ≤ 1) : scale r h middle = middle :=
  Subtype.ext (by change ((_:ℝ):ℂ) * 0 = 0; rw [mul_zero])

lemma scaleInjective {r : ℝ} (h : |r| ≤ 1) (p : 0 < r) : Function.Injective (scale r h) := by
  intro z w e
  have e' : (r:ℂ) * z.val = (r:ℂ) * w.val := congrArg Subtype.val e
  exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne') e')

lemma scaleContinuous (r : ℝ) (h : |r| ≤ 1) : Continuous (scale r h) :=
  Continuous.subtype_mk (by fun_prop) _

theorem smallDisk (c : C(ℂ,X)) (hc : IsOpenEmbedding c) (e : C(PlaneDisk,X))
    (i : Function.Injective e) (h : e middle ∈ range c) :
    ∃ (r : ℝ) (_ : 0 < r) (_ : r ≤ 1/2) (b : |r| ≤ 1) (g : C(PlaneDisk,ℂ)),
      Function.Injective g ∧ ∀ z, c (g z) = e (scale r b z) := by
  have o : e ⁻¹' range c ∈ 𝓝 middle := (hc.isOpen_range.preimage e.continuous).mem_nhds h
  obtain ⟨d,dp,hd⟩ := Metric.mem_nhds_iff.mp o
  let r := min (d/2) (1/2)
  have rp : 0 < r := lt_min (half_pos dp) (by norm_num)
  have r2 : r ≤ 1/2 := min_le_right _ _
  have b : |r| ≤ 1 := by rw [abs_of_pos rp]; linarith
  have inside (z : PlaneDisk) : e (scale r b z) ∈ range c := by
    apply hd
    have hz := mem_closedBall_zero_iff.mp z.property
    rw [Metric.mem_ball,Subtype.dist_eq]
    change dist ((r:ℂ) * z.val) 0 < d
    rw [dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    have : r ≤ d/2 := min_le_left _ _
    nlinarith [norm_nonneg z.val]
  let k := hc.isEmbedding.toHomeomorph
  let g : C(PlaneDisk,ℂ) := ⟨fun z => k.symm ⟨e (scale r b z),inside z⟩,
    k.symm.continuous.comp ((e.continuous.comp (scaleContinuous r b)).subtype_mk _)⟩
  have hg (z : PlaneDisk) : c (g z) = e (scale r b z) :=
    congrArg Subtype.val (k.apply_symm_apply ⟨e (scale r b z),inside z⟩)
  refine ⟨r,rp,r2,b,g,fun z w h => ?_,hg⟩
  exact scaleInjective b rp (i ((hg z).symm.trans ((congrArg c h).trans (hg w))))

/-- Invariance of domain for disks embedded in a space with plane charts. -/
theorem diskOpen (s : Charted X) (e : C(PlaneDisk,X)) (i : Function.Injective e) :
    IsOpen (e '' {z | ‖z.val‖ < 1}) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨c,hc,h0⟩ := s (e a)
  obtain ⟨r,rp,r2,b,g,gi,hg⟩ := smallDisk c hc (e.comp (recenter a))
    (i.comp (recenterInjective a ha)) ⟨0,h0.trans (congrArg e (recenterMiddle a).symm)⟩
  have m := hc.isOpenMap.image_mem_nhds (middleInterior g gi)
  rw [hg,scaleZero] at m
  have m' : c '' range g ∈ 𝓝 (e a) := by
    have : (e.comp (recenter a)) middle = e a := congrArg e (recenterMiddle a)
    rwa [this] at m
  refine Filter.mem_of_superset m' ?_
  rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
  refine ⟨recenter a (scale r b z),?_,(hg z).symm⟩
  change ‖a.val + (1-‖a.val‖) * ((r:ℂ) * z.val)‖ < 1
  have hz := mem_closedBall_zero_iff.mp z.property
  have ha' : ‖a.val‖ < 1 := ha
  refine (norm_add_le _ _).trans_lt ?_
  rw [show (1-(‖a.val‖:ℂ)) = ((1-‖a.val‖ : ℝ):ℂ) by push_cast; rfl,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr ha'),abs_of_pos rp]
  have : r * ‖z.val‖ ≤ 1/2 := by nlinarith [norm_nonneg z.val]
  nlinarith

/-- An embedded disk in the plane, centred at zero, has a rim of degree one or minus one. -/
theorem rimDegreeUnit (f : C(PlaneDisk,ℂ)) (i : Function.Injective f) (h0 : f middle = 0)
    (nz : ∀ z, (f.comp boundaryIn) z ≠ 0) :
    Degree (heading _ nz) = 1 ∨ Degree (heading _ nz) = -1 := by
  have m := middleInterior f i
  rw [h0] at m
  obtain ⟨d,dp,hd⟩ := Metric.mem_nhds_iff.mp m
  let s := d/2
  have sp : 0 < s := half_pos dp
  have inside (z : PlaneDisk) : (s:ℂ) * z.val ∈ range f := by
    apply hd
    have hz := mem_closedBall_zero_iff.mp z.property
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp]
    change d/2 * ‖z.val‖ < d
    nlinarith [norm_nonneg z.val]
  let k := (f.continuous.isClosedEmbedding i).isEmbedding.toHomeomorph
  let h : C(PlaneDisk,PlaneDisk) := ⟨fun z => k.symm ⟨(s:ℂ)*z.val,inside z⟩,
    k.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩
  have fh (z : PlaneDisk) : f (h z) = (s:ℂ) * z.val :=
    congrArg Subtype.val (k.apply_symm_apply ⟨(s:ℂ)*z.val,inside z⟩)
  let u0 : C(Circle,ℂ) := ⟨fun z => (h (boundaryIn z)).val,by fun_prop⟩
  have hu0 (z : Circle) : u0 z ≠ 0 := by
    intro e
    have e1 : h (boundaryIn z) = middle := Subtype.ext e
    have e2 := fh (boundaryIn z)
    rw [e1,h0] at e2
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr sp.ne') z.coe_ne_zero e2.symm
  let u := heading u0 hu0
  have fac (t : I) (z : Circle) : 0 < (1-t.val) + t.val * ‖u0 z‖⁻¹ := by
    have p := inv_pos.mpr (norm_pos_iff.mpr (hu0 z))
    rcases eq_or_lt_of_le t.property.1 with e|l
    · rw [← e]; norm_num
    · have := mul_pos l p
      linarith [t.property.2]
  let K (p : I × Circle) : PlaneDisk := ⟨(((1-p.1.val) + p.1.val * ‖u0 p.2‖⁻¹ : ℝ):ℂ) * u0 p.2,by
    have n := norm_pos_iff.mpr (hu0 p.2)
    have n1 : ‖u0 p.2‖ ≤ 1 := mem_closedBall_zero_iff.mp (h (boundaryIn p.2)).property
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (fac p.1 p.2),add_mul,mul_assoc,inv_mul_cancel₀ n.ne']
    nlinarith [p.1.property.1,p.1.property.2]⟩
  have cK : Continuous K := by
    apply Continuous.subtype_mk
    refine (Complex.continuous_ofReal.comp ?_).mul (u0.continuous.comp continuous_snd)
    exact (by fun_prop : Continuous fun p : I × Circle => 1-p.1.val).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((u0.continuous.comp continuous_snd).norm.inv₀ fun p => norm_ne_zero_iff.mpr (hu0 _)))
  have nK (p : I × Circle) : f (K p) ≠ 0 := by
    intro e
    have e1 := congrArg Subtype.val (i (e.trans h0.symm))
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (fac p.1 p.2).ne') (hu0 p.2) e1
  let g0 : C(Circle,ℂ) := ⟨fun z => (s:ℂ) * z.val,by fun_prop⟩
  have hg0 (z : Circle) : g0 z ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr sp.ne') z.coe_ne_zero
  let g1 : C(Circle,ℂ) := (f.comp boundaryIn).comp u
  have hg1 (z : Circle) : g1 z ≠ 0 := nz (u z)
  have st := headingStable hg0 hg1 (fun p => f (K p)) (f.continuous.comp cK) nK
    (fun z => by
      refine (congrArg f (Subtype.ext ?_)).trans (fh (boundaryIn z))
      change (((1-(0:ℝ)) + (0:ℝ) * ‖u0 z‖⁻¹ : ℝ):ℂ) * u0 z = u0 z
      norm_num)
    (fun z => by
      refine congrArg f (Subtype.ext ?_)
      change (((1-(1:ℝ)) + (1:ℝ) * ‖u0 z‖⁻¹ : ℝ):ℂ) * u0 z = (heading u0 hu0 z : ℂ)
      rw [heading_val,NormedSpace.normalize]
      norm_num)
  have l : heading g0 hg0 = ContinuousMap.id Circle := by
    ext z
    rw [heading_val]
    change NormedSpace.normalize ((s:ℂ) * z.val) = z.val
    rw [NormedSpace.normalize,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp,
      Circle.norm_coe,mul_one,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,
      inv_mul_cancel₀ sp.ne',Complex.ofReal_one,one_mul]
  have r : heading g1 hg1 = (heading _ nz).comp u := rfl
  rw [l,r,degree_id,exercise_6_4_108] at st
  exact Int.eq_one_or_neg_one_of_mul_eq_one st.symm

/-- The rim of an embedded disk, as a loop off its centre. -/
def rimAt (e : C(PlaneDisk,X)) (i : Function.Injective e) {p : X} (h : e middle = p) :
    C(Circle,Without p) :=
  ⟨fun z => ⟨e (boundaryIn z),fun q => z.coe_ne_zero (congrArg Subtype.val (i (q.trans h.symm)))⟩,
    (e.continuous.comp boundaryIn.continuous).subtype_mk _⟩

/-- A circle map, placed on the unit circle of a chart. -/
def chartRim (c : C(ℂ,X)) (hc : IsOpenEmbedding c) {p : X} (h : c 0 = p) (u : CircleMaps) :
    C(Circle,Without p) :=
  ⟨fun z => ⟨c (u z),fun q => (u z).coe_ne_zero (hc.injective (q.trans h.symm))⟩,
    (c.continuous.comp (continuous_subtype_val.comp u.continuous)).subtype_mk _⟩

abbrev flip : CircleMaps := PowerMap (-1)

theorem rimInChart (c : C(ℂ,X)) (hc : IsOpenEmbedding c) (e : C(PlaneDisk,X))
    (i : Function.Injective e) {p : X} (h : c 0 = p) (k : e middle = p) :
    (rimAt e i k).Homotopic (chartRim c hc h (ContinuousMap.id Circle)) ∨
      (rimAt e i k).Homotopic (chartRim c hc h flip) := by
  obtain ⟨r,rp,r2,b,g,gi,hg⟩ := smallDisk c hc e i ⟨0,h.trans k.symm⟩
  have g0 : g middle = 0 := by
    apply hc.injective
    rw [hg,scaleZero,k,h]
  have nz (z : Circle) : (g.comp boundaryIn) z ≠ 0 := fun q =>
    z.coe_ne_zero (congrArg Subtype.val (gi (q.trans g0.symm)))
  let u := heading _ nz
  have b' (t : I) : |(1-t.val) + t.val * r| ≤ 1 := by
    have := t.property
    rw [abs_of_nonneg (by nlinarith [this.1,this.2])]
    nlinarith [this.1,this.2]
  have pos (t : I) : 0 < (1-t.val) + t.val * r := by
    have := t.property
    rcases eq_or_lt_of_le this.1 with e|l
    · rw [← e]; norm_num
    · nlinarith [mul_pos l rp,this.2]
  have one : (rimAt e i k).Homotopic (chartRim c hc h u) := by
    let mid : C(Circle,Without p) := ⟨fun z => ⟨c (g (boundaryIn z)),fun q =>
      nz z (hc.injective (q.trans h.symm))⟩,by
        exact (by fun_prop : Continuous fun z => c (g (boundaryIn z))).subtype_mk _⟩
    refine Homotopic.trans (g := mid) ?_ ?_
    · refine ⟨⟨⟨fun w => ⟨e (scale _ (b' w.1) (boundaryIn w.2)),fun q => ?_⟩,?_⟩,?_,?_⟩⟩
      · have q' := congrArg Subtype.val (i (q.trans k.symm))
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (pos w.1).ne') w.2.coe_ne_zero q'
      · refine (e.continuous.comp (Continuous.subtype_mk ?_ _)).subtype_mk _
        exact (Complex.continuous_ofReal.comp (by fun_prop)).mul
          (continuous_subtype_val.comp (boundaryIn.continuous.comp continuous_snd))
      · intro z
        refine Subtype.ext (congrArg e (Subtype.ext ?_))
        change (((1-(0:ℝ)) + (0:ℝ) * r : ℝ):ℂ) * z.val = z.val
        norm_num
      · intro z
        refine Subtype.ext ((congrArg e (Subtype.ext ?_)).trans (hg (boundaryIn z)).symm)
        change (((1-(1:ℝ)) + (1:ℝ) * r : ℝ):ℂ) * z.val = (r:ℂ) * z.val
        norm_num
    · have fac (t : I) (z : Circle) :
          0 < (1-t.val) + t.val * ‖g (boundaryIn z)‖⁻¹ := by
        have p := inv_pos.mpr (norm_pos_iff.mpr (nz z))
        rcases eq_or_lt_of_le t.property.1 with e|l
        · rw [← e]; norm_num
        · have := mul_pos l p
          change 0 < (1-t.val) + t.val * ‖(g.comp boundaryIn) z‖⁻¹
          linarith [t.property.2]
      refine ⟨⟨⟨fun w => ⟨c ((((1-w.1.val) + w.1.val * ‖g (boundaryIn w.2)‖⁻¹ : ℝ):ℂ) *
        g (boundaryIn w.2)),fun q => ?_⟩,?_⟩,?_,?_⟩⟩
      · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (fac w.1 w.2).ne') (nz w.2)
          (hc.injective (q.trans h.symm))
      · have cg : Continuous fun w : I × Circle => g (boundaryIn w.2) := by fun_prop
        refine (c.continuous.comp ((Complex.continuous_ofReal.comp ?_).mul cg)).subtype_mk _
        exact (by fun_prop : Continuous fun p : I × Circle => 1-p.1.val).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (cg.norm.inv₀ fun p => norm_ne_zero_iff.mpr (nz _)))
      · intro z
        refine Subtype.ext (congrArg c ?_)
        change (((1-(0:ℝ)) + (0:ℝ) * ‖g (boundaryIn z)‖⁻¹ : ℝ):ℂ) * g (boundaryIn z) = _
        norm_num
      · intro z
        refine Subtype.ext (congrArg c ?_)
        change (((1-(1:ℝ)) + (1:ℝ) * ‖g (boundaryIn z)‖⁻¹ : ℝ):ℂ) * g (boundaryIn z) =
          (heading _ nz z : ℂ)
        rw [heading_val,NormedSpace.normalize]
        norm_num
  have two (v : CircleMaps) (q : Degree u = Degree v) :
      (rimAt e i k).Homotopic (chartRim c hc h v) := by
    refine one.trans ?_
    obtain ⟨H⟩ := (degree_eq_iff u v).mp q
    refine ⟨⟨⟨fun w => ⟨c (H w),fun q => (H w).coe_ne_zero (hc.injective (q.trans h.symm))⟩,
      (c.continuous.comp (continuous_subtype_val.comp H.continuous)).subtype_mk _⟩,?_,?_⟩⟩
    · intro z; exact Subtype.ext (congrArg (fun w : Circle => c w) (H.apply_zero z))
    · intro z; exact Subtype.ext (congrArg (fun w : Circle => c w) (H.apply_one z))
  rcases rimDegreeUnit g gi g0 nz with q|q
  · exact .inl (two _ (q.trans degree_id.symm))
  · exact .inr (two _ (q.trans (example_6_4_3_degree _).symm))

/-- Two embedded disks with one centre have freely homotopic rims, up to orientation. -/
theorem twoRims (s : Charted X) (e d : C(PlaneDisk,X)) (i : Function.Injective e)
    (j : Function.Injective d) {p : X} (h : e middle = p) (k : d middle = p) :
    (rimAt e i h).Homotopic (rimAt d j k) ∨
      (rimAt e i h).Homotopic ((rimAt d j k).comp flip) := by
  obtain ⟨c,hc,h0⟩ := s p
  have ff : flip.comp flip = ContinuousMap.id Circle := by
    ext z
    change (((z^(-1:ℤ))^(-1:ℤ) : Circle):ℂ) = z
    rw [zpow_neg_one,zpow_neg_one,inv_inv]
  have back {v : CircleMaps} (H : (rimAt d j k).Homotopic (chartRim c hc h0 v)) :
      ((rimAt d j k).comp flip).Homotopic (chartRim c hc h0 (v.comp flip)) :=
    Homotopic.comp H (Homotopic.refl flip)
  rcases rimInChart c hc e i h0 h with a|a <;> rcases rimInChart c hc d j h0 k with b|b
  · exact .inl (a.trans b.symm)
  · have := back b
    rw [ff] at this
    exact .inr (a.trans this.symm)
  · exact .inr (a.trans (back b).symm)
  · exact .inl (a.trans b.symm)

end Laures.ABasicCourseInTopology.Chapter07
