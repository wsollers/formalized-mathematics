import Laures.ABasicCourseInTopology.Chapter07.NeckJoin
import Laures.ABasicCourseInTopology.Chapter07.WordSum

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Topology Set
open scoped unitInterval

def mid : I := ⟨1/2,by norm_num,by norm_num⟩

section
variable {X : Type*} [TopologicalSpace X]

/-- A radius from the centre of a disk halfway to its rim. -/
def Slit (e : C(PlaneDisk,X)) : Set X := {x | ∃ r : I, r ≤ mid ∧ e (spot (r,-1)) = x}

lemma slitClosed [T2Space X] (e : C(PlaneDisk,X)) : IsClosed (Slit e) := by
  have h : Slit e = (fun r : I => e (spot (r,-1))) '' Iic mid := rfl
  rw [h]
  exact (isClosed_Iic.isCompact.image (by fun_prop)).isClosed

lemma middleSlit (e : C(PlaneDisk,X)) : e middle ∈ Slit e :=
  ⟨0,mid.property.1,by rw [spot_zero]⟩

lemma slitPolar {e : C(PlaneDisk,X)} (i : Function.Injective e) {r : I} {z : Circle}
    (h : 0 < r) : e (spot (r,z)) ∈ Slit e ↔ r ≤ mid ∧ z = -1 := by
  constructor
  · rintro ⟨s,hs,q⟩
    obtain ⟨rfl,rfl⟩ := spot_injective h (i q).symm
    exact ⟨hs,rfl⟩
  · rintro ⟨hr,rfl⟩
    exact ⟨r,hr,rfl⟩

/-- Move a radius outward by two thirds of the remaining distance. -/
def raise : C(I × I,I) :=
  ⟨fun w => ⟨w.1.val + w.2.val*(2/3*(1-w.1.val)),by
    have a := w.1.property.1
    have b := w.1.property.2
    have c := w.2.property.1
    have d := w.2.property.2
    constructor
    · have := mul_nonneg c (by linarith : 0 ≤ 2/3*(1-w.1.val)); linarith
    · have := mul_le_mul_of_nonneg_right d (by linarith : 0 ≤ 2/3*(1-w.1.val)); linarith⟩,by
    exact (by fun_prop : Continuous fun w : I × I =>
      w.1.val + w.2.val*(2/3*(1-w.1.val))).subtype_mk _⟩

lemma raise_zero (r : I) : raise (r,0) = r :=
  Subtype.ext (by change r.val + 0*_ = r.val; ring)
lemma raise_top (t : I) : raise (1,t) = 1 :=
  Subtype.ext (by change (1:ℝ) + t.val*(2/3*(1-1)) = 1; ring)
lemma raise_le (r t : I) : r ≤ raise (r,t) := by
  change r.val ≤ r.val + _
  have := mul_nonneg t.property.1 (by linarith [r.property.2] : 0 ≤ 2/3*(1-r.val))
  linarith
lemma raise_one (r : I) : mid < raise (r,1) := by
  change (1/2:ℝ) < r.val + 1*(2/3*(1-r.val))
  linarith [r.property.1]

/-- The complement of the centre deforms into the complement of the slit. -/
theorem outward [T2Space X] (s : Charted X) (e : C(PlaneDisk,X)) (i : Function.Injective e) :
    ∃ H : C(I × Without (e middle),Without (e middle)), (∀ x, H (0,x) = x) ∧
      (∀ t x, x.val ∉ Slit e → (H (t,x)).val ∉ Slit e) ∧ ∀ x, (H (1,x)).val ∉ Slit e := by
  let P : C(Trimmed e,C(I,X)) := ⟨fun x => ContinuousMap.const I x.val,
    ContinuousMap.continuous_const'.comp continuous_subtype_val⟩
  let tube : C(I × Circle,C(I,X)) := ContinuousMap.curry
    ⟨fun w => e (spot (raise (w.1.1,w.2),w.1.2)),by fun_prop⟩
  obtain ⟨a,aP,aT⟩ := halfMap s e i P tube fun z => ContinuousMap.ext fun t => by
    change e (spot (raise (1,t),z)) = e (boundaryIn z)
    rw [raise_top,spot_one]
  have out (x : Without (e middle)) (h : x.val ∉ e '' {z | ‖z.val‖ < 1}) (t : I) :
      a x t = x.val := DFunLike.congr_fun (aP ⟨x.val,h⟩) t
  have on (x : Without (e middle)) (r : I) (z : Circle) (h : 0 < r)
      (q : e (spot (r,z)) = x.val) (t : I) : a x t = e (spot (raise (r,t),z)) := by
    have q' : x = ⟨e (spot (r,z)),q.trans_ne x.property⟩ := Subtype.ext q.symm
    rw [q',aT r z h]; rfl
  have far (x : X) (h : x ∉ e '' {z | ‖z.val‖ < 1}) : x ∉ Slit e := by
    rintro ⟨r,hr,rfl⟩
    refine h ⟨_,?_,rfl⟩
    change ‖(spot (r,-1)).val‖ < 1
    rw [spot_norm]
    exact lt_of_le_of_lt (show r.val ≤ 1/2 from hr) (by norm_num)
  have away (t : I) (x : Without (e middle)) : a x t ≠ e middle := by
    rcases trimCases x with h|⟨r,z,rp,q⟩
    · rw [out x h]; exact x.property
    · rw [on x r z rp q]
      exact fun k => spot_middle (lt_of_lt_of_le rp (raise_le r t)) (i k)
  let H : C(I × Without (e middle),Without (e middle)) :=
    ⟨fun w => ⟨a w.2 w.1,away _ _⟩,by
      exact ((ContinuousMap.uncurry a).continuous.comp continuous_swap).subtype_mk _⟩
  refine ⟨H,fun x => Subtype.ext ?_,fun t x hx => ?_,fun x => ?_⟩
  · change a x 0 = x.val
    rcases trimCases x with h|⟨r,z,rp,q⟩
    · exact out x h 0
    · rw [on x r z rp q,raise_zero,q]
  · change a x t ∉ Slit e
    rcases trimCases x with h|⟨r,z,rp,q⟩
    · rw [out x h]; exact hx
    · rw [on x r z rp q,slitPolar i (lt_of_lt_of_le rp (raise_le r t))]
      rw [← q,slitPolar i rp] at hx
      exact fun k => hx ⟨(raise_le r t).trans k.1,k.2⟩
  · change a x 1 ∉ Slit e
    rcases trimCases x with h|⟨r,z,rp,q⟩
    · rw [out x h]; exact far _ h
    · rw [on x r z rp q,slitPolar i (lt_of_lt_of_le rp (raise_le r 1))]
      exact fun k => (raise_one r).not_ge k.1

end

section
variable {X Y N : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N]
variable {e : C(PlaneDisk,X)} {d : C(PlaneDisk,Y)} (J : Joined e d N)
namespace Joined

lemma toX_inj {n m : N} (h : J.toX n ≠ e middle) (q : J.toX n = J.toX m) : n = m := by
  rw [← J.a_toX n h,← J.a_toX m (q ▸ h)]
  exact congrArg J.a (Subtype.ext q)

/-- The same sum seen from the other side. -/
def symm (j : Function.Injective d) : Joined d e N where
  a := J.b
  b := J.a
  toX := J.toY
  toY := J.toX
  backX := J.backY
  backY := J.backX
  rangeA := J.rangeB
  rangeB := J.rangeA
  either n := (J.either n).symm
  neck r z h0 h1 p q := by
    have k := J.neck (unitInterval.symm r) z (by
      change (0:ℝ) < 1 - r.val; exact sub_pos.mpr h1) (by
      change 1 - r.val < (1:ℝ); exact sub_lt_self _ h0) q
      (by rw [unitInterval.symm_symm]; exact p)
    refine Eq.trans ?_ k.symm
    exact congrArg J.b (Subtype.ext (by
      change d (spot (r,z)) = d (spot (unitInterval.symm (unitInterval.symm r),z))
      rw [unitInterval.symm_symm]))
  overlap n hy hx := by
    obtain ⟨r,z,h0,h1,q⟩ := J.overlap n hx hy
    refine ⟨unitInterval.symm r,z,show (0:ℝ) < 1 - r.val from sub_pos.mpr h1,
      show 1 - r.val < (1:ℝ) from sub_lt_self _ h0,?_⟩
    have p : d (spot (unitInterval.symm r,z)) ≠ d middle :=
      fun k => spot_middle (show (0:ℝ) < 1 - r.val from sub_pos.mpr h1) (j k)
    have n' : n = J.b ⟨_,p⟩ := by
      rw [← J.neck r z h0 h1 (q ▸ hx) p]
      exact (J.a_toX n hx).symm.trans (congrArg J.a (Subtype.ext q))
    rw [n',J.backY]

/-- One side of the sum with its slit removed, inside the punctured sum. -/
def Side (p : N) : Set (Without p) := {n | J.toX n.val ∉ Slit e}

theorem sideEquiv [T2Space X] (s : Charted X) (i : Function.Injective e) (p : N)
    (hp : J.toX p ∈ Slit e) :
    ∃ E : ↥(J.Side p) ≃ₕ Without (e middle), ∀ n, (E n).val = J.toX n.val.val := by
  obtain ⟨H,H0,HS,H1⟩ := outward s e i
  have ne (x : Without (e middle)) (h : x.val ∉ Slit e) : J.a x ≠ p := by
    rintro rfl
    rw [J.backX] at hp
    exact h hp
  let f : C(↥(J.Side p),Without (e middle)) :=
    ⟨fun n => ⟨J.toX n.val.val,fun k => n.property (k ▸ middleSlit e)⟩,by
      exact (J.toX.continuous.comp (continuous_subtype_val.comp
        continuous_subtype_val)).subtype_mk _⟩
  let g : C(Without (e middle),↥(J.Side p)) :=
    ⟨fun x => ⟨⟨J.a (H (1,x)),ne _ (H1 x)⟩,by
      change J.toX (J.a _) ∉ Slit e
      rw [J.backX]; exact H1 x⟩,by
      exact ((J.a.continuous.comp (H.continuous.comp (by fun_prop))).subtype_mk _).subtype_mk _⟩
  let K : C(I × ↥(J.Side p),↥(J.Side p)) :=
    ⟨fun w => ⟨⟨J.a (H (unitInterval.symm w.1,f w.2)),ne _ (HS _ _ w.2.property)⟩,by
      change J.toX (J.a _) ∉ Slit e
      rw [J.backX]; exact HS _ _ w.2.property⟩,by
      exact ((J.a.continuous.comp (H.continuous.comp (by fun_prop))).subtype_mk _).subtype_mk _⟩
  refine ⟨⟨f,g,⟨⟨K,fun n => ?_,fun n => ?_⟩⟩,
    ⟨⟨⟨fun w => H (unitInterval.symm w.1,w.2),by fun_prop⟩,fun x => ?_,fun x => ?_⟩⟩⟩,
    fun _ => rfl⟩
  · refine Subtype.ext (Subtype.ext ?_)
    change J.a (H (unitInterval.symm 0,f n)) = J.a (H (1,f n))
    rw [unitInterval.symm_zero]
  · refine Subtype.ext (Subtype.ext ?_)
    change J.a (H (unitInterval.symm 1,f n)) = n.val.val
    rw [unitInterval.symm_one,H0]
    exact J.a_toX _ _
  · refine Subtype.ext ?_
    change (H (unitInterval.symm 0,x)).val = J.toX (J.a (H (1,x)))
    rw [unitInterval.symm_zero,J.backX]
  · change H (unitInterval.symm 1,x) = x
    rw [unitInterval.symm_one,H0]

end Joined
end
end Laures.ABasicCourseInTopology.Chapter07
