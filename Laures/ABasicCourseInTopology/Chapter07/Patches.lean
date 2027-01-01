import Laures.ABasicCourseInTopology.Chapter07.SlitPush

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Topology Set
open scoped unitInterval

lemma wrap_half : Wrap (1/2) = -1 := by
  rw [wrap_exp]
  refine Circle.ext ?_
  rw [Circle.coe_exp,show 2*Real.pi*(1/2) = Real.pi by ring,Complex.exp_pi_mul_I]
  rfl
lemma wrap_one : Wrap 1 = 1 := by
  rw [← wrap_zero]
  exact (p125_l36 _ _).mpr ⟨1,by simp⟩

lemma wrap_re (t : ℝ) : (Wrap t : ℂ).re = Real.cos (2*Real.pi*t) := by
  rw [wrap_exp,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
lemma wrap_im (t : ℝ) : (Wrap t : ℂ).im = Real.sin (2*Real.pi*t) := by
  rw [wrap_exp,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]

lemma reBound (z : PlaneDisk) : -1 ≤ z.val.re ∧ z.val.re ≤ 1 :=
  abs_le.mp ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.mp z.property))
lemma imBound (z : PlaneDisk) : -1 ≤ z.val.im ∧ z.val.im ≤ 1 :=
  abs_le.mp ((Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.mp z.property))

/-- Radius and turning number of a disk that covers the neck once. -/
def waveSize : C(PlaneDisk,I) :=
  ⟨fun z => ⟨1/2 + z.val.im/4,by
    constructor <;> linarith [(imBound z).1,(imBound z).2]⟩,by
    exact (by fun_prop : Continuous fun z : PlaneDisk => 1/2 + z.val.im/4).subtype_mk _⟩
def waveTurn : C(PlaneDisk,I) :=
  ⟨fun z => ⟨(1 - z.val.re)/2,by
    constructor <;> linarith [(reBound z).1,(reBound z).2]⟩,by
    exact (by fun_prop : Continuous fun z : PlaneDisk => (1 - z.val.re)/2).subtype_mk _⟩
def wave : C(PlaneDisk,I × Circle) := waveSize.prodMk (around.comp waveTurn)

lemma wave_pos (z : PlaneDisk) : 0 < (wave z).1 := by
  change (0:ℝ) < 1/2 + z.val.im/4
  linarith [(imBound z).1]
lemma wave_lt (z : PlaneDisk) : (wave z).1 < 1 := by
  change 1/2 + z.val.im/4 < (1:ℝ)
  linarith [(imBound z).2]
lemma wave_neg (z : PlaneDisk) : (wave z).2 = -1 ↔ z.val.re = 0 := by
  change Wrap ((1 - z.val.re)/2) = -1 ↔ _
  rw [← wrap_half,p125_l36]
  constructor
  · rintro ⟨n,h⟩
    have a := reBound z
    have l : (-1:ℝ) < n := by linarith
    have u : (n:ℝ) < 1 := by linarith
    have : n = 0 := by
      have l' : -1 < n := by exact_mod_cast l
      have u' : n < 1 := by exact_mod_cast u
      omega
    rw [this] at h
    norm_num at h
    linarith
  · intro h
    exact ⟨0,by rw [h]; norm_num⟩
lemma wave_middle : wave middle = (mid,-1) := by
  refine Prod.ext (Subtype.ext ?_) ((wave_neg _).mpr rfl)
  change 1/2 + (0:ℂ).im/4 = (1/2:ℝ)
  norm_num
lemma wave_one : wave (boundaryIn 1) = (mid,1) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · change 1/2 + (1:ℂ).im/4 = (1/2:ℝ)
    norm_num
  · change Wrap ((1 - (1:ℂ).re)/2) = 1
    norm_num

def mirror : C(PlaneDisk,PlaneDisk) :=
  ⟨fun z => ⟨starRingEnd ℂ z.val,by
    rw [mem_closedBall_zero_iff,RCLike.norm_conj]
    exact mem_closedBall_zero_iff.mp z.property⟩,by
    exact (by fun_prop : Continuous fun z : PlaneDisk => starRingEnd ℂ z.val).subtype_mk _⟩

lemma wave_mirror (z : PlaneDisk) :
    wave (mirror z) = (unitInterval.symm (wave z).1,(wave z).2) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · change 1/2 + (starRingEnd ℂ z.val).im/4 = 1 - (1/2 + z.val.im/4)
    rw [Complex.conj_im]; ring
  · change Wrap ((1 - (starRingEnd ℂ z.val).re)/2) = Wrap ((1 - z.val.re)/2)
    rw [Complex.conj_re]

def upperRim : C(I,PlaneDisk) :=
  ⟨fun t => boundaryIn (Wrap (t.val/2)),by
    exact boundaryIn.continuous.comp (Wrap.continuous.comp (by fun_prop))⟩
lemma upper_im (t : I) : 0 ≤ (upperRim t).val.im := by
  change 0 ≤ (Wrap (t.val/2) : ℂ).im
  rw [wrap_im]
  refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
  · exact mul_nonneg (by positivity) (by linarith [t.property.1])
  · nlinarith [t.property.2,Real.pi_pos]
lemma wave_upper_ends : wave (upperRim 0) = (mid,1) ∧ wave (upperRim 1) = (mid,1) := by
  constructor
  · change wave (boundaryIn (Wrap ((0:ℝ)/2))) = _
    rw [zero_div,wrap_zero,wave_one]
  · refine Prod.ext (Subtype.ext ?_) ?_
    · change 1/2 + (Wrap ((1:ℝ)/2) : ℂ).im/4 = 1/2
      rw [wrap_half]; norm_num
    · change Wrap ((1 - (Wrap ((1:ℝ)/2) : ℂ).re)/2) = 1
      exact (congrArg Wrap (by rw [wrap_half]; norm_num)).trans wrap_one

lemma upper_off (t : I) : ¬((wave (upperRim t)).1 ≤ mid ∧ (wave (upperRim t)).2 = -1) := by
  rintro ⟨h,k⟩
  have r := (wave_neg _).mp k
  have h' : 1/2 + (upperRim t).val.im/4 ≤ (1/2:ℝ) := h
  have m : (upperRim t).val.im = 0 := le_antisymm (by linarith) (upper_im t)
  have z : (upperRim t).val = 0 := Complex.ext r m
  exact Circle.coe_ne_zero (Wrap (t.val/2)) z

section
variable {X Y N : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N]
variable {e : C(PlaneDisk,X)} {d : C(PlaneDisk,Y)} (J : Joined e d N)
  (i : Function.Injective e) (j : Function.Injective d)
namespace Joined

/-- A disk in the sum that runs once around the neck. -/
def patch : C(PlaneDisk,N) :=
  J.a.comp ⟨fun z => ⟨e (spot (wave z)),fun k => spot_middle (wave_pos z) (i k)⟩,by
    exact (by fun_prop : Continuous fun z => e (spot (wave z))).subtype_mk _⟩

lemma patch_toX (z : PlaneDisk) : J.toX (J.patch i z) = e (spot (wave z)) := J.backX _

lemma patch_symm (z : PlaneDisk) :
    (J.symm j).patch j z = J.patch i (mirror z) := by
  have q : spot (wave z) = spot (unitInterval.symm (wave (mirror z)).1,(wave (mirror z)).2) := by
    rw [wave_mirror,unitInterval.symm_symm]
  have n : d (spot (unitInterval.symm (wave (mirror z)).1,(wave (mirror z)).2)) ≠ d middle := by
    rw [← q]; exact fun k => spot_middle (wave_pos z) (j k)
  refine Eq.trans (congrArg J.b (Subtype.ext (congrArg d q)))
    (J.neck _ _ (wave_pos _) (wave_lt _) (fun k => spot_middle (wave_pos _) (i k)) n).symm

include i in
theorem sideWord [T2Space X] {F : Type} [Group F] {w : F} (s : Charted X) (p : N)
    (hp : J.toX p = e (spot (mid,-1))) (x : ↥(J.Side p))
    (hx : J.toX x.val.val = e (spot (mid,1)))
    (R : Reads (rimAt e i rfl : C(Circle,Without (e middle))) w) :
    ∃ γ : Path x x, (∀ t, (γ t).val.val = J.patch i (upperRim t)) ∧ Spells γ w := by
  have hs : J.toX p ∈ Slit e := ⟨mid,le_rfl,hp.symm⟩
  have off (t : I) : J.toX (J.patch i (upperRim t)) ∉ Slit e := by
    rw [patch_toX,slitPolar i (wave_pos _)]
    exact upper_off t
  have ends (t : I) (h : wave (upperRim t) = (mid,1)) : J.patch i (upperRim t) = x.val.val := by
    refine J.toX_inj ?_ ?_
    · rw [patch_toX]; exact fun k => spot_middle (wave_pos _) (i k)
    · rw [patch_toX,h,hx]
  let g : C(I,↥(J.Side p)) := ⟨fun t => ⟨⟨J.patch i (upperRim t),fun k => off t (k ▸ hs)⟩,off t⟩,by
    exact (((J.patch i).continuous.comp upperRim.continuous).subtype_mk _).subtype_mk _⟩
  let γ : Path x x := ⟨g,Subtype.ext (Subtype.ext (ends 0 wave_upper_ends.1)),
    Subtype.ext (Subtype.ext (ends 1 wave_upper_ends.2))⟩
  obtain ⟨E,hE⟩ := J.sideEquiv s i p hs
  refine ⟨γ,fun t => rfl,?_⟩
  refine Spells.back E.toFun ?_ (corollary_7_1_17 E x).bijective
  let rr : C(I × I,I) := ⟨fun w => ⟨w.1.val*(waveSize (upperRim w.2)).val + (1-w.1.val),by
      have a := w.1.property
      have b := (waveSize (upperRim w.2)).property
      constructor
      · nlinarith [mul_nonneg a.1 b.1,a.2]
      · nlinarith [mul_le_mul_of_nonneg_left b.2 a.1]⟩,by
    exact (by fun_prop : Continuous fun w : I × I =>
      w.1.val*(waveSize (upperRim w.2)).val + (1-w.1.val)).subtype_mk _⟩
  have rpos (w : I × I) : 0 < rr w := by
    change (0:ℝ) < w.1.val*(waveSize (upperRim w.2)).val + (1-w.1.val)
    have a := w.1.property
    have b : (0:ℝ) < (waveSize (upperRim w.2)).val := wave_pos (upperRim w.2)
    rcases a.1.eq_or_lt with h|h
    · rw [← h]; norm_num
    · have := mul_pos h b; linarith [a.2]
  let θ : C(I × I,ℝ) := ⟨fun w => w.1.val*(waveTurn (upperRim w.2)).val + (1-w.1.val)*w.2.val,
    by fun_prop⟩
  let H : C(I × I,Without (e middle)) :=
    ⟨fun w => ⟨e (spot (rr w,Wrap (θ w))),fun k => spot_middle (rpos w) (i k)⟩,by
      exact (by fun_prop : Continuous fun w => e (spot (rr w,Wrap (θ w)))).subtype_mk _⟩
  have t0 : (waveTurn (upperRim 0)).val = 0 := by
    change (1 - (Wrap ((0:ℝ)/2) : ℂ).re)/2 = 0
    rw [zero_div,wrap_zero]; norm_num
  have t1 : (waveTurn (upperRim 1)).val = 1 := by
    change (1 - (Wrap ((1:ℝ)/2) : ℂ).re)/2 = 1
    rw [wrap_half]; norm_num
  have e0 : waveSize (upperRim 0) = mid := congrArg Prod.fst wave_upper_ends.1
  have e1 : waveSize (upperRim 1) = mid := congrArg Prod.fst wave_upper_ends.2
  refine Spells.slide R H (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_)
    fun u => Subtype.ext ?_
  · change e (spot (rr (0,t),Wrap (θ (0,t)))) = e (boundaryIn (Wrap t.val))
    rw [← spot_one]
    refine congrArg (fun w => e (spot w)) (Prod.ext (Subtype.ext ?_) (congrArg Wrap ?_))
    · change (0:ℝ)*_ + (1-0) = 1; ring
    · change (0:ℝ)*_ + (1-0)*t.val = t.val; ring
  · refine Eq.trans ?_ (hE _).symm
    refine Eq.trans ?_ (J.patch_toX i (upperRim t)).symm
    change e (spot (rr (1,t),Wrap (θ (1,t)))) = _
    refine congrArg (fun w => e (spot w)) (Prod.ext (Subtype.ext ?_) (congrArg Wrap ?_))
    · change (1:ℝ)*(waveSize (upperRim t)).val + (1-1) = (waveSize (upperRim t)).val; ring
    · change (1:ℝ)*(waveTurn (upperRim t)).val + (1-1)*t.val = (waveTurn (upperRim t)).val; ring
  · change e (spot (rr (u,0),Wrap (θ (u,0)))) = e (spot (rr (u,1),Wrap (θ (u,1))))
    have a : rr (u,0) = rr (u,1) := Subtype.ext (by
      change u.val*(waveSize (upperRim 0)).val + _ = u.val*(waveSize (upperRim 1)).val + _
      rw [e0,e1])
    have b : θ (u,0) = 0 := by
      change u.val*(waveTurn (upperRim 0)).val + (1-u.val)*0 = 0
      rw [t0]; ring
    have c : θ (u,1) = 1 := by
      change u.val*(waveTurn (upperRim 1)).val + (1-u.val)*1 = 1
      rw [t1]; ring
    rw [a,b,c,wrap_zero,wrap_one]

end Joined
end
end Laures.ABasicCourseInTopology.Chapter07
