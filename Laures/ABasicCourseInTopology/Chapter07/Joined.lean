import Laures.ABasicCourseInTopology.Chapter07.Homogeneous
import Laures.ABasicCourseInTopology.Chapter07.RimWords
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter06 ContinuousMap Topology Set
open scoped unitInterval

/-- Polar coordinates on the plane disk. -/
def spot : C(I × Circle,PlaneDisk) :=
  ⟨fun w => ⟨(w.1.val:ℂ) * w.2,by
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Circle.norm_coe,mul_one,
      Real.norm_eq_abs,abs_of_nonneg w.1.property.1]
    exact w.1.property.2⟩,by
    exact (by fun_prop : Continuous fun w : I × Circle => (w.1.val:ℂ) * w.2).subtype_mk _⟩

lemma spot_val (r : I) (z : Circle) : (spot (r,z)).val = (r.val:ℂ) * z := rfl
lemma spot_norm (r : I) (z : Circle) : ‖(spot (r,z)).val‖ = r := by
  rw [spot_val,norm_mul,Complex.norm_real,Circle.norm_coe,mul_one,
      Real.norm_eq_abs,abs_of_nonneg r.property.1]
@[simp] lemma spot_zero (z : Circle) : spot (0,z) = middle :=
  Subtype.ext (by change ((0:ℝ):ℂ) * _ = 0; simp)
@[simp] lemma spot_one (z : Circle) : spot (1,z) = boundaryIn z :=
  Subtype.ext (by change ((1:ℝ):ℂ) * z = z; simp)

lemma spot_injective {r s : I} {z w : Circle} (h : 0 < r) (e : spot (r,z) = spot (s,w)) :
    r = s ∧ z = w := by
  have q : r = s := Subtype.ext (by rw [← spot_norm r z,e,spot_norm])
  subst q
  refine ⟨rfl,Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ?_)
    (congrArg Subtype.val e))⟩
  exact (show (0:ℝ) < r from h).ne'

lemma spot_middle {r : I} {z : Circle} (h : 0 < r) : spot (r,z) ≠ middle := by
  intro e
  rw [← spot_zero z] at e
  exact h.ne' (spot_injective h e).1

def size (w : PlaneDisk) : I := ⟨‖w.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp w.property⟩
lemma size_continuous : Continuous size := by
  exact (continuous_subtype_val.norm).subtype_mk _

lemma size_pos {w : PlaneDisk} (h : w ≠ middle) : 0 < size w :=
  norm_pos_iff.mpr fun e => h (Subtype.ext e)

/-- The angular coordinate off the centre. -/
def aim : C(Without middle,Circle) :=
  ⟨fun w => ⟨(‖w.val.val‖:ℂ)⁻¹ * w.val.val,by
    have n : ‖w.val.val‖ ≠ 0 := norm_ne_zero_iff.mpr fun e => w.property (Subtype.ext e)
    refine mem_sphere_zero_iff_norm.mpr ?_
    rw [norm_mul,norm_inv,Complex.norm_real,norm_norm,inv_mul_cancel₀ n]⟩,by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.mul (Continuous.inv₀ (by fun_prop) fun w => ?_) (by fun_prop)
    exact Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr fun e => w.property (Subtype.ext e))⟩

lemma spot_aim (w : Without middle) : spot (size w.val,aim w) = w.val := by
  refine Subtype.ext ?_
  change (‖w.val.val‖:ℂ) * ((‖w.val.val‖:ℂ)⁻¹ * w.val.val) = _
  rw [← mul_assoc,mul_inv_cancel₀,one_mul]
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr fun e => w.property (Subtype.ext e))

lemma spot_onto (w : PlaneDisk) : ∃ r z, spot (r,z) = w := by
  by_cases h : w = middle
  · exact ⟨0,1,h ▸ spot_zero 1⟩
  · exact ⟨_,_,spot_aim ⟨w,h⟩⟩

/-- Continuity can be tested on a closed set and a closed map covering the rest. -/
lemma glueClosed {P Q T : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace T]
    {f : Q → T} {g : P → Q} (hg : IsClosedMap g) {A : Set Q} (hA : IsClosed A)
    (cov : ∀ q, q ∈ A ∨ q ∈ range g) (h1 : ContinuousOn f A) (h2 : Continuous (f ∘ g)) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro C hC
  have e : f ⁻¹' C = (A ∩ f ⁻¹' C) ∪ g '' ((f ∘ g) ⁻¹' C) := by
    ext q
    constructor
    · intro h
      rcases cov q with a|⟨p,rfl⟩
      · exact .inl ⟨a,h⟩
      · exact .inr ⟨p,h,rfl⟩
    · rintro (⟨_,h⟩|⟨p,h,rfl⟩)
      · exact h
      · exact h
  rw [e]
  exact (h1.preimage_isClosed_of_isClosed hA hC).union (hg _ (hC.preimage h2))

section
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- An embedded disk with its centre removed. -/
def holed (e : C(PlaneDisk,X)) (i : Function.Injective e) (w : Without middle) :
    Without (e middle) := ⟨e w.val,fun q => w.property (i q)⟩

lemma holedClosed (e : C(PlaneDisk,X)) (i : Function.Injective e) :
    IsClosedMap (holed e i) := by
  intro C hC
  obtain ⟨D,hD,rfl⟩ := isClosed_induced_iff.mp hC
  refine isClosed_induced_iff.mpr ⟨e '' D,(hD.isCompact.image e.continuous).isClosed,?_⟩
  ext x
  constructor
  · rintro ⟨w,hw,q⟩
    exact ⟨⟨w,fun k => x.property (by rw [← q,k])⟩,hw,Subtype.ext q⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w.val,hw,rfl⟩

omit [T2Space X] in
lemma holedCover (e : C(PlaneDisk,X)) (i : Function.Injective e) (x : Without (e middle)) :
    x ∈ {x : Without (e middle) | x.val ∉ e '' {z | ‖z.val‖ < 1}} ∨ x ∈ range (holed e i) := by
  by_cases h : x.val ∈ e '' {z | ‖z.val‖ < 1}
  · obtain ⟨z,_,q⟩ := h
    exact .inr ⟨⟨z,fun k => x.property (by rw [← q,k])⟩,Subtype.ext q⟩
  · exact .inl h

/-- A chart can be shrunk to avoid another point. -/
theorem chartAway (s : Charted X) {x p : X} (h : x ≠ p) :
    ∃ c : C(ℂ,X), IsOpenEmbedding c ∧ c 0 = x ∧ ∀ z, c z ≠ p := by
  obtain ⟨c,hc,h0⟩ := s x
  have o : IsOpen (c ⁻¹' {p}ᶜ) := isOpen_compl_singleton.preimage c.continuous
  obtain ⟨r,rp,hr⟩ := Metric.isOpen_iff.mp o 0 (by rw [← h0] at h; exact h)
  let u := OpenPartialHomeomorph.univBall (0:ℂ) r
  have uo : IsOpenEmbedding u := u.to_isOpenEmbedding (OpenPartialHomeomorph.univBall_source 0 r)
  refine ⟨c.comp ⟨u,uo.continuous⟩,hc.comp uo,?_,fun z => ?_⟩
  · exact (congrArg c (OpenPartialHomeomorph.univBall_apply_zero 0 r)).trans h0
  · refine hr ?_
    rw [← OpenPartialHomeomorph.univBall_target (0:ℂ) rp]
    exact u.map_source (by rw [OpenPartialHomeomorph.univBall_source]; trivial)

end

section
variable {X Y N : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N]

/-- Two surfaces joined along a neck that runs between embedded disks. Each side minus a
point is an open piece of the sum, and the two pieces share the neck. -/
structure Joined (e : C(PlaneDisk,X)) (d : C(PlaneDisk,Y)) (N : Type*) [TopologicalSpace N] where
  a : C(Without (e middle),N)
  b : C(Without (d middle),N)
  toX : C(N,X)
  toY : C(N,Y)
  backX : ∀ x, toX (a x) = x.val
  backY : ∀ y, toY (b y) = y.val
  rangeA : ∀ n, toX n ≠ e middle → n ∈ range a
  rangeB : ∀ n, toY n ≠ d middle → n ∈ range b
  either : ∀ n, toX n ≠ e middle ∨ toY n ≠ d middle
  neck : ∀ (r : I) (z : Circle), 0 < r → r < 1 → ∀ p q,
    a ⟨e (spot (r,z)),p⟩ = b ⟨d (spot (unitInterval.symm r,z)),q⟩
  overlap : ∀ n, toX n ≠ e middle → toY n ≠ d middle →
    ∃ r z, 0 < r ∧ r < 1 ∧ toX n = e (spot (r,z))

variable {e : C(PlaneDisk,X)} {d : C(PlaneDisk,Y)} (J : Joined e d N)
namespace Joined

lemma a_toX (n : N) (h : J.toX n ≠ e middle) : J.a ⟨J.toX n,h⟩ = n := by
  obtain ⟨x,rfl⟩ := J.rangeA n h
  exact congrArg J.a (Subtype.ext (J.backX x))
lemma b_toY (n : N) (h : J.toY n ≠ d middle) : J.b ⟨J.toY n,h⟩ = n := by
  obtain ⟨x,rfl⟩ := J.rangeB n h
  exact congrArg J.b (Subtype.ext (J.backY x))

lemma range_a : range J.a = {n | J.toX n ≠ e middle} := by
  ext n
  refine ⟨?_,J.rangeA n⟩
  rintro ⟨x,rfl⟩
  exact (J.backX x).trans_ne x.property
lemma range_b : range J.b = {n | J.toY n ≠ d middle} := by
  ext n
  refine ⟨?_,J.rangeB n⟩
  rintro ⟨x,rfl⟩
  exact (J.backY x).trans_ne x.property

lemma a_open [T2Space X] : IsOpenEmbedding J.a := by
  refine ⟨IsEmbedding.of_comp J.a.continuous J.toX.continuous ?_,?_⟩
  · rw [show J.toX ∘ J.a = Subtype.val from funext J.backX]
    exact IsEmbedding.subtypeVal
  · rw [range_a]
    exact isOpen_compl_singleton.preimage J.toX.continuous
lemma b_open [T2Space Y] : IsOpenEmbedding J.b := by
  refine ⟨IsEmbedding.of_comp J.b.continuous J.toY.continuous ?_,?_⟩
  · rw [show J.toY ∘ J.b = Subtype.val from funext J.backY]
    exact IsEmbedding.subtypeVal
  · rw [range_b]
    exact isOpen_compl_singleton.preimage J.toY.continuous

include J in
theorem t2 [T2Space X] [T2Space Y] : T2Space N := by
  refine ⟨fun n m h => ?_⟩
  by_cases hx : J.toX n = J.toX m
  · by_cases hy : J.toY n = J.toY m
    · refine (h ?_).elim
      rcases J.either n with k|k
      · rw [← J.a_toX n k,← J.a_toX m (hx ▸ k)]
        exact congrArg J.a (Subtype.ext hx)
      · rw [← J.b_toY n k,← J.b_toY m (hy ▸ k)]
        exact congrArg J.b (Subtype.ext hy)
    · exact separated_by_continuous J.toY.continuous hy
  · exact separated_by_continuous J.toX.continuous hx

include J in
theorem charted [T2Space X] [T2Space Y] (s : Charted X) (t : Charted Y) : Charted N := by
  intro n
  rcases J.either n with k|k
  · obtain ⟨c,hc,h0,hp⟩ := chartAway s k
    let c' : C(ℂ,Without (e middle)) := ⟨fun z => ⟨c z,hp z⟩,c.continuous.subtype_mk _⟩
    have hc' : IsOpenEmbedding c' :=
      IsOpenEmbedding.of_comp _ (isOpen_compl_singleton.isOpenEmbedding_subtypeVal) hc
    refine ⟨J.a.comp c',J.a_open.comp hc',?_⟩
    exact (congrArg J.a (Subtype.ext h0)).trans (J.a_toX n k)
  · obtain ⟨c,hc,h0,hp⟩ := chartAway t k
    let c' : C(ℂ,Without (d middle)) := ⟨fun z => ⟨c z,hp z⟩,c.continuous.subtype_mk _⟩
    have hc' : IsOpenEmbedding c' :=
      IsOpenEmbedding.of_comp _ (isOpen_compl_singleton.isOpenEmbedding_subtypeVal) hc
    refine ⟨J.b.comp c',J.b_open.comp hc',?_⟩
    exact (congrArg J.b (Subtype.ext h0)).trans (J.b_toY n k)

end Joined
end
end Laures.ABasicCourseInTopology.Chapter07
