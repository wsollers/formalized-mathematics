import Kinsey.TopologyOfSurfaces.Chapter11.SphereDegrees
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-! Figure 11.8: the sphere as the boundary of a simplex with two opposite
vertices on the first axis and the others in the perpendicular hyperplane. The
sphere is projected radially from the barycenter, which the reflection fixes. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter08 Metric
noncomputable section
namespace Swapped

section Lowest
variable {V : Type} [Fintype V] [Nonempty V]

def low (ξ : V → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty ξ

lemma low_le (ξ : V → ℝ) (v : V) : low ξ ≤ ξ v := Finset.inf'_le _ (Finset.mem_univ v)

lemma low_at (ξ : V → ℝ) : ∃ v, ξ v = low ξ := by
  obtain ⟨v,_,h⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty ξ
  exact ⟨v,h.symm⟩

lemma low_eq {ξ : V → ℝ} {r : ℝ} (h : ∀ v, r ≤ ξ v) (a : ∃ v, ξ v = r) : low ξ = r := by
  obtain ⟨v,hv⟩ := a
  obtain ⟨u,hu⟩ := low_at ξ
  exact le_antisymm ((low_le ξ v).trans hv.le) ((h u).trans hu.le)

lemma low_neg {ξ : V → ℝ} (z : ∑ v, ξ v = 0) (ne : ξ ≠ 0) : low ξ < 0 := by
  by_contra! h
  refine ne (funext fun v => ?_)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ => h.trans (low_le ξ v)).mp z v
    (Finset.mem_univ v)

def size (ξ : V → ℝ) : ℝ := Fintype.card V * -low ξ

lemma size_pos {ξ : V → ℝ} (z : ∑ v, ξ v = 0) (ne : ξ ≠ 0) : 0 < size ξ :=
  mul_pos (by exact_mod_cast Fintype.card_pos) (neg_pos.mpr (low_neg z ne))

def lift (ξ : V → ℝ) (v : V) : ℝ := (ξ v - low ξ) / size ξ

lemma lift_total {ξ : V → ℝ} (z : ∑ v, ξ v = 0) (ne : ξ ≠ 0) : ∑ v, lift ξ v = 1 := by
  simp only [lift]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,z,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,zero_sub,← mul_neg]
  exact div_self (size_pos z ne).ne'

lemma low_scale {c : ℝ} (hc : 0 < c) (ξ : V → ℝ) : low (c • ξ) = c * low ξ := by
  obtain ⟨v,hv⟩ := low_at ξ
  exact low_eq (fun u => mul_le_mul_of_nonneg_left (low_le ξ u) hc.le)
    ⟨v,congrArg (c * ·) hv⟩

lemma lift_scale {c : ℝ} (hc : 0 < c) (ξ : V → ℝ) : lift (c • ξ) = lift ξ := by
  funext v
  simp only [lift,size,low_scale hc,Pi.smul_apply,smul_eq_mul]
  rw [← mul_sub,show (Fintype.card V : ℝ) * -(c * low ξ) = c * (Fintype.card V * -low ξ) by ring,
    mul_div_mul_left _ _ hc.ne']

lemma lift_perm (ξ : V → ℝ) (s : Equiv.Perm V) (v : V) : lift (ξ ∘ s) v = lift ξ (s v) := by
  have h : low (ξ ∘ s) = low ξ := by
    obtain ⟨u,hu⟩ := low_at ξ
    exact low_eq (fun v => low_le ξ (s v)) ⟨s.symm u,by simpa using hu⟩
  simp only [lift,size,h,Function.comp_apply]
end Lowest

variable {n : ℕ}
abbrev Vert (n : ℕ) := Bool ⊕ Fin n

/-- The coefficients, of sum zero, of a vector along the vertices. -/
def coef (x : Point (n+1)) : Vert n → ℝ
  | .inl b => ((if b then x 0 else -x 0) - ∑ j : Fin n, x j.succ) / 2
  | .inr j => x j.succ

def vertexPoint : Vert n → Point (n+1)
  | .inl b => EuclideanSpace.single 0 (if b then 1 else -1)
  | .inr j => EuclideanSpace.single j.succ 1

lemma sum_points (c : Vert n → ℝ) : ∑ v, c v • vertexPoint v =
    WithLp.toLp 2 (Fin.cons (c (.inl true) - c (.inl false)) fun j => c (.inr j)) := by
  ext i
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [vertexPoint,sub_eq_add_neg]
  · simp [vertexPoint,Pi.single_apply]

lemma coef_sum (x : Point (n+1)) : ∑ v, coef x v = 0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [coef,if_true,Bool.false_eq_true,if_false]
  ring

lemma coef_points (x : Point (n+1)) : ∑ v, coef x v • vertexPoint v = x := by
  rw [sum_points]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [coef]
    ring
  · simp [coef]

lemma coef_back {c : Vert n → ℝ} (z : ∑ v, c v = 0) : coef (∑ v, c v • vertexPoint v) = c := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool] at z
  rw [sum_points]
  funext v
  rcases v with b | j
  · cases b <;> simp [coef] <;> linarith
  · simp [coef]

lemma coef_scale (r : ℝ) (x : Point (n+1)) : coef (r • x) = r • coef x := by
  funext v
  rcases v with b | j
  · cases b <;> simp [coef,← Finset.mul_sum] <;> ring
  · simp [coef]

lemma coef_ne {x : Point (n+1)} (h : x ≠ 0) : coef x ≠ 0 := by
  intro z
  apply h
  rw [← coef_points x,z]
  simp

def radial (x : Point (n+1)) : Vert n → ℝ := lift (coef x)

lemma radial_scale {r : ℝ} (hr : 0 < r) (x : Point (n+1)) : radial (r • x) = radial x := by
  rw [radial,coef_scale,lift_scale hr]
  rfl

def center (n : ℕ) : Point (n+1) := (Fintype.card (Vert n) : ℝ)⁻¹ • ∑ v, vertexPoint v

/-- The barycentric combination lies on the ray from the center. -/
lemma radial_ray {x : Point (n+1)} (h : x ≠ 0) :
    ∑ v, radial x v • vertexPoint v = center n + (size (coef x))⁻¹ • x := by
  have pos := size_pos (coef_sum x) (coef_ne h)
  have low0 : low (coef x) ≠ 0 := (low_neg (coef_sum x) (coef_ne h)).ne
  have card0 : (Fintype.card (Vert n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have each (v : Vert n) : radial x v • vertexPoint v =
      (size (coef x))⁻¹ • (coef x v • vertexPoint v) +
        (Fintype.card (Vert n) : ℝ)⁻¹ • vertexPoint v := by
    rw [smul_smul,← add_smul]
    congr 1
    simp only [radial,lift,size]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun v _ => each v,Finset.sum_add_distrib,← Finset.smul_sum,
    ← Finset.smul_sum,coef_points]
  exact add_comm _ _

lemma radial_inj (x y : Sphere n) (h : radial x.val = radial y.val) : x = y := by
  have px := size_pos (coef_sum x.val) (coef_ne (sphere_ne x))
  have py := size_pos (coef_sum y.val) (coef_ne (sphere_ne y))
  have e := radial_ray (sphere_ne x)
  rw [h,radial_ray (sphere_ne y)] at e
  have e' := add_left_cancel e
  have k := congrArg norm e'
  rw [norm_smul,norm_smul,Chapter10.unit,Chapter10.unit,mul_one,mul_one,
    Real.norm_of_nonneg (inv_pos.mpr px).le,Real.norm_of_nonneg (inv_pos.mpr py).le] at k
  rw [k] at e'
  exact Subtype.ext ((smul_right_injective _ (inv_pos.mpr px).ne') e').symm

lemma realize (a : Vert n → ℝ) (nn : ∀ v, 0 ≤ a v) (one : ∑ v, a v = 1)
    (gap : ∃ v, a v = 0) : ∃ y : Sphere n, radial y.val = a := by
  have card0 : (Fintype.card (Vert n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let r : ℝ := (Fintype.card (Vert n) : ℝ)⁻¹
  let c (v : Vert n) := a v - r
  have z : ∑ v, c v = 0 := by
    change ∑ v, (a v - r) = 0
    rw [Finset.sum_sub_distrib,one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_inv_cancel₀ card0,sub_self]
  have lc : low c = -r := low_eq (fun v => by change -r ≤ a v - r; linarith [nn v])
    (gap.imp fun v hv => by change a v - r = -r; rw [hv,zero_sub])
  have sc : size c = 1 := by rw [size,lc,neg_neg,mul_inv_cancel₀ card0]
  let q := ∑ v, c v • vertexPoint v
  have cq : coef q = c := coef_back z
  have ne : q ≠ 0 := by
    intro h
    obtain ⟨v,hv⟩ := gap
    have t : c = 0 := by
      rw [← cq,h]
      funext v
      rcases v with b | j <;> simp [coef]
    have s := congrFun t v
    change a v - r = 0 at s
    rw [hv,zero_sub,neg_eq_zero] at s
    exact inv_ne_zero card0 s
  refine ⟨direct q ne,?_⟩
  change radial (‖q‖⁻¹ • q) = a
  rw [radial_scale (inv_pos.mpr (norm_pos_iff.mpr ne)),radial,cq]
  funext v
  rw [lift,sc,lc,div_one]
  change a v - r - -r = a v
  ring

lemma radial_gap (x : Point (n+1)) : ∃ v, radial x v = 0 := by
  obtain ⟨v,hv⟩ := low_at (coef x)
  exact ⟨v,by rw [radial,lift,hv,sub_self,zero_div]⟩

lemma coef_cont (v : Vert n) : Continuous fun x : Sphere n => coef x.val v := by
  rcases v with b | j
  · cases b
    · change Continuous fun x : Sphere n => (-x.val 0 - ∑ j : Fin n, x.val j.succ) / 2
      fun_prop
    · change Continuous fun x : Sphere n => (x.val 0 - ∑ j : Fin n, x.val j.succ) / 2
      fun_prop
  · simp only [coef]
    fun_prop

lemma low_cont : Continuous fun x : Sphere n => low (coef x.val) :=
  Continuous.finset_inf'_apply _ fun v _ => coef_cont v

/-- The boundary of the simplex as a triangulation of the round sphere. -/
def simplexFrame (n : ℕ) : Frame (Sphere n) where
  V := Vert n
  w x := radial x.val
  cont v := ((coef_cont v).sub low_cont).div (continuous_const.mul low_cont.neg)
    fun x => (size_pos (coef_sum _) (coef_ne (sphere_ne x))).ne'
  inj x y h := radial_inj x y h
  nn x v := div_nonneg (sub_nonneg.mpr (low_le _ v))
    (size_pos (coef_sum _) (coef_ne (sphere_ne x))).le
  total x := lift_total (coef_sum _) (coef_ne (sphere_ne x))
  used v := by
    classical
    obtain ⟨y,hy⟩ := realize (Pi.single v (1 : ℝ)) (fun u => by
      by_cases h : u = v
      · subst u; simp
      · simp [h]) (by simp) (by
        obtain ⟨u,hu⟩ : ∃ u : Vert n, u ≠ v := by
          rcases v with b | j
          · exact ⟨.inl (!b),by simp⟩
          · exact ⟨.inl true,by simp⟩
        exact ⟨u,by simp [hu]⟩)
    exact ⟨y,by rw [hy]; simp⟩
  fill x a nn one sub := realize a nn one (by
    obtain ⟨v,hv⟩ := radial_gap x.val
    refine ⟨v,?_⟩
    by_contra h
    exact (sub v ((nn v).lt_of_ne' h)).ne' hv)

def exchange (n : ℕ) : Equiv.Perm (Vert n) := Equiv.sumCongr (Equiv.swap true false) (.refl _)

lemma coef_reflect (x : Sphere n) :
    coef (reflect {0} x).val = coef x.val ∘ exchange n := by
  have head : (reflect {0} x).val 0 = -x.val 0 := by rw [p232_l17]; simp
  have tail (j : Fin n) : (reflect {0} x).val j.succ = x.val j.succ := by
    rw [p232_l17]; simp [Fin.succ_ne_zero]
  funext v
  rcases v with b | j
  · cases b <;> simp [coef,exchange,head,tail]
  · exact tail j

lemma points_independent : AffineIndependent ℝ (vertexPoint (n := n)) := by
  rw [affineIndependent_iff_of_fintype]
  intro c z h
  rw [Finset.weightedVSub_eq_linear_combination (s := Finset.univ) (hw := z)] at h
  have e := coef_back z
  rw [h] at e
  intro v
  rw [← e]
  rcases v with b | j <;> simp [coef]

end Swapped
open Swapped

theorem figure_11_8 (n : ℕ) : ∃ K : Frame (Sphere n), ∃ p : K.V → Point (n+1),
    ∃ a b : K.V, ∃ s : Equiv.Perm K.V, ∃ c : Point (n+1),
      Fintype.card K.V = n+2 ∧ AffineIndependent ℝ p ∧ a ≠ b ∧
      p a = EuclideanSpace.single 0 1 ∧ p b = EuclideanSpace.single 0 (-1) ∧
      (∀ v, v ≠ a → v ≠ b → p v 0 = 0 ∧ s v = v) ∧ s a = b ∧ s b = a ∧
      c = (Fintype.card K.V : ℝ)⁻¹ • ∑ v, p v ∧
      (∀ x, ∃ t : ℝ, 0 < t ∧ ∑ v, K.w x v • p v = c + t • x.val) ∧
      (∀ x, ∃ v, K.w x v = 0) ∧
      (∀ y : K.V → ℝ, (∀ v, 0 ≤ y v) → ∑ v, y v = 1 → (∃ v, y v = 0) → ∃ x, K.w x = y) ∧
      ∀ x v, K.w (reflect {0} x) v = K.w x (s v) := by
  refine ⟨simplexFrame n,vertexPoint,.inl true,.inl false,exchange n,center n,?_,
    points_independent,?_,?_,?_,?_,?_,?_,rfl,?_,fun x => radial_gap x.val,realize,?_⟩
  · change Fintype.card (Bool ⊕ Fin n) = n+2
    simp [add_comm]
  · exact fun h => by cases h
  · rfl
  · rfl
  · intro v ha hb
    rcases v with b | j
    · cases b
      · exact (hb rfl).elim
      · exact (ha rfl).elim
    · exact ⟨by simp [vertexPoint],rfl⟩
  · exact congrArg Sum.inl (Equiv.swap_apply_left _ _)
  · exact congrArg Sum.inl (Equiv.swap_apply_right _ _)
  · exact fun x => ⟨_,inv_pos.mpr (size_pos (coef_sum _) (coef_ne (sphere_ne x))),
      radial_ray (sphere_ne x)⟩
  · intro x v
    change lift (coef (reflect {0} x).val) v = lift (coef x.val) (exchange n v)
    rw [coef_reflect,lift_perm]
abbrev SwappedSimplexSphere := figure_11_8

end
end Kinsey.TopologyOfSurfaces.Chapter11
