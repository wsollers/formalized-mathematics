import Laures.ABasicCourseInTopology.Chapter06.Winding
import Laures.ABasicCourseInTopology.Chapter06.FixedPoints
import Mathlib.Algebra.Ring.Int.Parity

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter06 ContinuousMap Topology Set
open scoped unitInterval

/-- The heading of a loop that misses the origin. -/
def heading (g : C(Circle,ℂ)) (h : ∀ z, g z ≠ 0) : CircleMaps :=
  (bearing 0).comp ⟨fun z => ⟨g z,h z⟩,g.continuous.subtype_mk _⟩

lemma heading_val (g : C(Circle,ℂ)) (h : ∀ z, g z ≠ 0) (z : Circle) :
    (heading g h z : ℂ) = NormedSpace.normalize (g z) := by
  change NormedSpace.normalize (g z - 0) = _
  rw [sub_zero]

theorem headingStable {f g : C(Circle,ℂ)} (hf : ∀ z, f z ≠ 0) (hg : ∀ z, g z ≠ 0)
    (G : I × Circle → ℂ) (c : Continuous G) (n : ∀ p, G p ≠ 0)
    (h0 : ∀ z, G (0,z) = f z) (h1 : ∀ z, G (1,z) = g z) :
    Degree (heading f hf) = Degree (heading g hg) := by
  apply theorem_6_4_4
  refine ⟨⟨(bearing 0).comp ⟨fun p => ⟨G p,n p⟩,c.subtype_mk _⟩,fun z => ?_,fun z => ?_⟩⟩
  · exact congrArg (bearing 0) (Subtype.ext (h0 z))
  · exact congrArg (bearing 0) (Subtype.ext (h1 z))

theorem oddDegree (f : CircleMaps) (h : ∀ z, f (-z) = -f z) : Odd (Degree f) := by
  obtain ⟨L,hL⟩ := (p126_l08 (f.comp Wrap)).mpr
    ((id_nullhomotopic ℝ).comp_right (f.comp Wrap))
  have hw (x : ℝ) : Wrap (L x) = f (Wrap x) := congrArg (fun k : C(ℝ,Circle) => k x) hL
  have half : Wrap (1/2) = -1 := by
    rw [wrap_exp,show 2 * Real.pi * (1/2) = Real.pi by ring]
    exact Circle.ext (by rw [Circle.coe_exp,Complex.exp_pi_mul_I,Circle.coe_neg,Circle.coe_one])
  have step (x : ℝ) : ∃ n : ℤ, L (x+1/2) - L x = n + 1/2 := by
    have e : Wrap (L (x+1/2)) = Wrap (L x + 1/2) := by
      rw [hw,wrap_add,wrap_add,half,hw,mul_neg_one,mul_neg_one,h]
    obtain ⟨n,hn⟩ := (p125_l36 _ _).mp e
    exact ⟨n,by linarith⟩
  have const : ∀ x, L (x+1/2) - L x = L (0+1/2) - L 0 := by
    intro x
    let D : C(ℝ,ℝ) := ⟨fun x => L (x+1/2) - L x,by fun_prop⟩
    by_contra ne
    have cov : ∃ y, ∃ n : ℤ, D y = n := by
      obtain ⟨m,hm⟩ := step x
      obtain ⟨n,hn⟩ := step 0
      have mn : m ≠ n := fun e => ne (by rw [hm,hn,e])
      rcases lt_or_gt_of_ne mn with l|l
      · have l' : (m:ℝ)+1 ≤ n := by exact_mod_cast l
        obtain ⟨y,hy⟩ := mem_range_of_exists_le_of_exists_ge D.continuous
          (c := ((m+1 : ℤ):ℝ)) ⟨x,by change L _ - L _ ≤ _; rw [hm]; push_cast; linarith⟩
          ⟨0,by change _ ≤ L _ - L _; rw [hn]; push_cast; linarith⟩
        exact ⟨y,_,hy⟩
      · have l' : (n:ℝ)+1 ≤ m := by exact_mod_cast l
        obtain ⟨y,hy⟩ := mem_range_of_exists_le_of_exists_ge D.continuous
          (c := ((n+1 : ℤ):ℝ)) ⟨0,by change L _ - L _ ≤ _; rw [hn]; push_cast; linarith⟩
          ⟨x,by change _ ≤ L _ - L _; rw [hm]; push_cast; linarith⟩
        exact ⟨y,_,hy⟩
    obtain ⟨y,n,hn⟩ := cov
    obtain ⟨m,hm⟩ := step y
    have e : ((2*n : ℤ):ℝ) = ((2*m+1 : ℤ):ℝ) := by
      change L (y+1/2) - L y = n at hn
      push_cast
      linarith
    have e' : 2*n = 2*m+1 := by exact_mod_cast e
    omega
  obtain ⟨n,hn⟩ := step 0
  have d := p127_l24 f (L.comp ⟨Subtype.val,continuous_subtype_val⟩) (by
    ext t
    exact congrArg Subtype.val ((hw t.val).trans rfl))
  have a := const (1/2)
  change (Degree f : ℝ) = L 1 - L 0 at d
  rw [show (1/2:ℝ)+1/2 = 1 by norm_num] at a
  rw [show (0:ℝ)+1/2 = 1/2 by norm_num] at a hn
  exact ⟨n,by
    have : (Degree f : ℝ) = ((2*n+1 : ℤ):ℝ) := by push_cast; linarith
    exact_mod_cast this⟩

/-- The point `s • z` of the closed disk. -/
def scale (s : ℝ) (h : |s| ≤ 1) (z : PlaneDisk) : PlaneDisk :=
  ⟨s * z.val,by
    have := mem_closedBall_zero_iff.mp z.property
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_one₀ h (norm_nonneg _) this⟩

abbrev middle : PlaneDisk := ⟨0,by simp⟩

theorem rimMisses (f : C(PlaneDisk,ℂ)) (i : Function.Injective f) (z : Circle) :
    (f.comp boundaryIn - ContinuousMap.const Circle (f middle)) z ≠ 0 := by
  intro h
  have e := i (sub_eq_zero.mp h)
  exact z.coe_ne_zero (congrArg Subtype.val e)

theorem rimDegreeOdd (f : C(PlaneDisk,ℂ)) (i : Function.Injective f) :
    Odd (Degree (heading _ (rimMisses f i))) := by
  have b0 (t : I) : |1/(1+t.val)| ≤ 1 := by
    have := t.property.1
    rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
    linarith
  have b1 (t : I) : |-(t.val/(1+t.val))| ≤ 1 := by
    have := t.property.1
    rw [abs_neg,abs_of_nonneg (by positivity),div_le_one (by positivity)]
    linarith
  let G (p : I × Circle) : ℂ :=
    f (scale (1/(1+p.1.val)) (b0 p.1) (boundaryIn p.2)) -
      f (scale (-(p.1.val/(1+p.1.val))) (b1 p.1) (boundaryIn p.2))
  have den (p : I × Circle) : 1 + p.1.val ≠ 0 := by linarith [p.1.property.1]
  have cG : Continuous G := by
    refine (f.continuous.comp (Continuous.subtype_mk ?_ _)).sub
      (f.continuous.comp (Continuous.subtype_mk ?_ _))
    · exact (Complex.continuous_ofReal.comp (Continuous.div₀ (by fun_prop) (by fun_prop) den)).mul
        (continuous_subtype_val.comp (boundaryIn.continuous.comp continuous_snd))
    · exact (Complex.continuous_ofReal.comp
        (Continuous.div₀ (by fun_prop) (by fun_prop) den).neg).mul
        (continuous_subtype_val.comp (boundaryIn.continuous.comp continuous_snd))
  have nz (p : I × Circle) : G p ≠ 0 := by
    intro h
    have e := congrArg Subtype.val (i (sub_eq_zero.mp h))
    have e' := mul_right_cancel₀ p.2.coe_ne_zero e
    have e'' : 1/(1+p.1.val) = -(p.1.val/(1+p.1.val)) := by exact_mod_cast e'
    have d := den p
    field_simp at e''
    linarith [p.1.property.1]
  let g1 : C(Circle,ℂ) := ⟨fun z => G (1,z),cG.comp (by fun_prop)⟩
  rw [headingStable (rimMisses f i) (g := g1) (fun z => nz (1,z)) G cG nz ?_ fun _ => rfl]
  · apply oddDegree
    intro z
    apply Subtype.ext
    change _ = -(heading g1 _ z : ℂ)
    rw [heading_val,heading_val,← NormedSpace.normalize_neg]
    congr 1
    change f _ - f _ = -(f _ - f _)
    rw [neg_sub]
    congr 2 <;> apply Subtype.ext
    · change ((_:ℝ):ℂ) * ((-z : Circle):ℂ) = ((_:ℝ):ℂ) * (z:ℂ)
      rw [Circle.coe_neg]; push_cast; norm_num
    · change ((_:ℝ):ℂ) * ((-z : Circle):ℂ) = ((_:ℝ):ℂ) * (z:ℂ)
      rw [Circle.coe_neg]; push_cast; norm_num
  · intro z
    change f _ - f _ = f _ - f _
    congr 2 <;> apply Subtype.ext
    · change ((_:ℝ):ℂ) * (z:ℂ) = z; norm_num
    · change ((_:ℝ):ℂ) * (z:ℂ) = 0; norm_num

theorem middleInterior (f : C(PlaneDisk,ℂ)) (i : Function.Injective f) :
    range f ∈ 𝓝 (f middle) := by
  obtain ⟨z0,_,hz0⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := Circle))
    (f := fun z => ‖f (boundaryIn z) - f middle‖) (by fun_prop)
  have pos : 0 < ‖f (boundaryIn z0) - f middle‖ := norm_pos_iff.mpr (rimMisses f i z0)
  refine Filter.mem_of_superset (Metric.ball_mem_nhds _ pos) fun q hq => ?_
  by_contra out
  have far (t : I) (z : Circle) : f (boundaryIn z) - (f middle + t.val * (q - f middle)) ≠ 0 := by
    intro h
    have e : f (boundaryIn z) - f middle = t.val * (q - f middle) := by linear_combination h
    have l : ‖f (boundaryIn z0) - f middle‖ ≤ ‖f (boundaryIn z) - f middle‖ := hz0 (mem_univ z)
    rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1] at l
    have s : ‖q - f middle‖ < ‖f (boundaryIn z0) - f middle‖ := by
      rwa [Metric.mem_ball,dist_eq_norm] at hq
    nlinarith [t.property.2,norm_nonneg (q - f middle)]
  let g : C(Circle,ℂ) := ⟨fun z => f (boundaryIn z) - q,by fun_prop⟩
  have hg (z : Circle) : g z ≠ 0 := fun h => out ⟨_,sub_eq_zero.mp h⟩
  let k : C(Circle,ℂ) := ⟨fun z => f middle - q,by fun_prop⟩
  have hk (z : Circle) : k z ≠ 0 := fun h => out ⟨_,sub_eq_zero.mp h⟩
  have one := headingStable (rimMisses f i) hg
    (fun p => f (boundaryIn p.2) - (f middle + p.1.val * (q - f middle))) (by fun_prop)
    (fun p => far p.1 p.2) (fun z => by simp) (fun z => by simp [g])
  have b (t : I) : |t.val| ≤ 1 := by rw [abs_of_nonneg t.property.1]; exact t.property.2
  have two := headingStable hk hg (fun p => f (scale p.1.val (b p.1) (boundaryIn p.2)) - q)
    ((f.continuous.comp (Continuous.subtype_mk ((Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (boundaryIn.continuous.comp continuous_snd))) _)).sub continuous_const)
    (fun p h => out ⟨_,sub_eq_zero.mp h⟩)
    (fun z => by
      change f _ - q = f _ - q
      congr 2
      exact Subtype.ext (by change ((_:ℝ):ℂ) * (z:ℂ) = 0; norm_num))
    (fun z => by
      change f _ - q = f _ - q
      congr 2
      exact Subtype.ext (by change ((_:ℝ):ℂ) * (z:ℂ) = z; norm_num))
  have zero : Degree (heading k hk) = 0 := degree_const (heading k hk 1)
  have odd := rimDegreeOdd f i
  rw [one,← two,zero] at odd
  exact absurd odd (by decide)

/-- Recentre the disk at `a`, keeping it inside the original disk. -/
def recenter (a : PlaneDisk) : C(PlaneDisk,PlaneDisk) where
  toFun z := ⟨a.val + (1-‖a.val‖) * z.val,by
    have ha := mem_closedBall_zero_iff.mp a.property
    have hz := mem_closedBall_zero_iff.mp z.property
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,show (1-(‖a.val‖:ℂ)) = ((1-‖a.val‖ : ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ha)]
    nlinarith⟩
  continuous_toFun := by fun_prop

theorem recenterMiddle (a : PlaneDisk) : recenter a middle = a :=
  Subtype.ext (by change a.val + _ * 0 = _; rw [mul_zero,add_zero])

theorem recenterInjective (a : PlaneDisk) (h : ‖a.val‖ < 1) :
    Function.Injective (recenter a) := by
  intro z w e
  have e' : a.val + (1-‖a.val‖) * z.val = a.val + (1-‖a.val‖) * w.val := congrArg Subtype.val e
  refine Subtype.ext (mul_left_cancel₀ ?_ (add_left_cancel e'))
  have : ((1-‖a.val‖ : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  simpa using! this

/-- Invariance of domain in the plane, for the interior of an embedded closed disk. -/
theorem planeDomain (f : C(PlaneDisk,ℂ)) (i : Function.Injective f) :
    IsOpen (f '' {z | ‖z.val‖ < 1}) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a,ha,rfl⟩
  -- Recentre at the midpoint scale so that the small disk stays in the interior.
  let s : C(PlaneDisk,PlaneDisk) := ⟨fun z => scale (1/2) (by norm_num [abs_of_pos]) z,
    Continuous.subtype_mk (by fun_prop) _⟩
  have si : Function.Injective s := by
    intro z w e
    have e' : ((1/2:ℝ):ℂ) * z.val = ((1/2:ℝ):ℂ) * w.val := congrArg Subtype.val e
    exact Subtype.ext (mul_left_cancel₀ (by norm_num) e')
  have m := middleInterior (f.comp ((recenter a).comp s))
    (i.comp ((recenterInjective a ha).comp si))
  have c : (f.comp ((recenter a).comp s)) middle = f a := by
    change f (recenter a (s middle)) = f a
    rw [show s middle = middle from Subtype.ext (by change ((_:ℝ):ℂ) * 0 = 0; rw [mul_zero]),
      recenterMiddle]
  rw [c] at m
  refine Filter.mem_of_superset m ?_
  rintro _ ⟨z,rfl⟩
  refine ⟨recenter a (s z),?_,rfl⟩
  change ‖a.val + (1-‖a.val‖) * (((1/2:ℝ):ℂ) * z.val)‖ < 1
  have hz := mem_closedBall_zero_iff.mp z.property
  refine (norm_add_le _ _).trans_lt ?_
  rw [show (1-(‖a.val‖:ℂ)) = ((1-‖a.val‖ : ℝ):ℂ) by push_cast; rfl,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr ha),abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have ha' : ‖a.val‖ < 1 := ha
  nlinarith

end Laures.ABasicCourseInTopology.Chapter07
