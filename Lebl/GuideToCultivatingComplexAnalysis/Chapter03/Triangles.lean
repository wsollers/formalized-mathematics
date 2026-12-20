import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Chains
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Join
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Filter Set Metric MeasureTheory Chapter02
open scoped ComplexConjugate Topology
variable {U : Set ℂ} {x y z p : ℂ} {f : ℂ → ℂ}

abbrev definition_3_2_8 (U : Set ℂ) := Convex ℝ U
abbrev PlaneConvex := definition_3_2_8

def p062_l38 (x y z : ℂ) := convexHull ℝ ({x,y,z} : Set ℂ)
abbrev Triangle := p062_l38

theorem p063_l07 (x y z : ℂ) :
    IsLeast {S : Set ℂ | Convex ℝ S ∧ x ∈ S ∧ y ∈ S ∧ z ∈ S} (Triangle x y z) := by
  refine ⟨⟨convex_convexHull _ _,subset_convexHull _ _ (by simp),
    subset_convexHull _ _ (by simp),subset_convexHull _ _ (by simp)⟩,?_⟩
  rintro S ⟨k,a,b,c⟩
  apply convexHull_min _ k
  intro t ht
  simp only [mem_insert_iff,mem_singleton_iff] at ht
  rcases ht with rfl|rfl|rfl <;> assumption
abbrev LeastTriangle := @p063_l07

def p063_l10 (x y z : ℂ) := 0 < ((z-x)*conj (y-x)).im
abbrev PositiveOrder := p063_l10

def p063_l15 (x y z : ℂ) (f : ℂ → ℂ) := side x y f + side y z f + side z x f
abbrev Around := p063_l15

lemma edgeMem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Edge x y t ∈ segment ℝ x y :=
  ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,by
    simp [Edge,definition_3_1_12,Complex.real_smul]⟩

lemma sidePrimitive {F : ℂ → ℂ} (m : segment ℝ x y ⊆ U) (k : ContinuousOn f U)
    (D : ∀ z ∈ U, HasDerivWithinAt F (f z) U z) : side x y f = F y - F x := by
  have H : MapsTo (Edge x y) (Icc 0 1) U := fun _ ht => m (edgeMem ht)
  have c : Continuous (Edge x y) := by unfold Edge definition_3_1_12; fun_prop
  have j : ContinuousOn F U := fun z hz => (D z hz).continuousWithinAt
  have e : side x y f = F (Edge x y 1) - F (Edge x y 0) := by
    unfold side Line definition_3_1_3
    simp_rw [(edgeD x y _).deriv]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (j.comp c.continuousOn H)
    · intro t ht
      have h := D _ (H (Ioo_subset_Icc_self ht))
      have d := h.scomp t (edgeD x y t).hasDerivWithinAt H
      simpa [smul_eq_mul,mul_comm] using d.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact ((k.comp c.continuousOn H).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  simpa [Edge,definition_3_1_12] using e

theorem theorem_3_2_9 (hu : IsOpen U) (hf : Holomorphic f U) (s : Triangle x y z ⊆ U) :
    Around x y z f = 0 := by
  have c : Convex ℝ (Triangle x y z) := convex_convexHull _ _
  have d := ((p027_l15 hu).mp hf).mono s
  obtain ⟨F,D⟩ := c.exists_forall_hasDerivWithinAt d
  have hx : x ∈ Triangle x y z := subset_convexHull ℝ _ (by simp)
  have hy : y ∈ Triangle x y z := subset_convexHull ℝ _ (by simp)
  have hz : z ∈ Triangle x y z := subset_convexHull ℝ _ (by simp)
  unfold Around p063_l15
  rw [sidePrimitive (c.segment_subset hx hy) d.continuousOn D,
      sidePrimitive (c.segment_subset hy hz) d.continuousOn D,
      sidePrimitive (c.segment_subset hz hx) d.continuousOn D]; abel
abbrev TriangleGoursat := @theorem_3_2_9

theorem exercise_3_2_8 (hu : IsOpen U) (hf : Holomorphic f U)
    (m : Rectangle x y ⊆ U) : wedgeIntegral x y f + wedgeIntegral y x f = 0 :=
  eq_neg_iff_add_eq_zero.mp (((p027_l15 hu).mp hf).isConservativeOn _ _ m)
abbrev RectangleGoursat := @exercise_3_2_8

theorem p065_l89 (t : ℝ) :
    1 / ((t : ℂ) - I) = t / ((t : ℂ)^2 + 1) + I / ((t : ℂ)^2 + 1) := by
  have d : (t : ℂ)^2 + 1 ≠ 0 := by exact_mod_cast (show t^2 + 1 ≠ 0 by positivity)
  have e : (t : ℂ) - I ≠ 0 := sub_ne_zero.mpr fun h => by
    simpa using congrArg Complex.im h
  field_simp
  linear_combination Complex.I_sq
abbrev RationalizeBottomEdge := p065_l89

theorem exercise_3_2_9 :
    let x := -1-I
    let y := 1+I
    let g := fun z : ℂ => z⁻¹
    wedgeIntegral x y g + wedgeIntegral y x g = 2*Real.pi*I ∧
    0 ∈ Rectangle x y ∧ ¬ DifferentiableAt ℂ g 0 := by
  intro x y g
  refine ⟨?_,by norm_num [Rectangle,x,y,Complex.mem_reProdIm],?_⟩
  swap
  · intro h
    have k : DifferentiableAt ℂ (fun z : ℂ => z ^ (-1:ℤ)) 0 := by simpa [g] using h
    simpa using differentiableAt_zpow.mp k
  let j := fun t : ℝ => (1 / (1 + t^2) : ℝ)
  have d : ∀ t : ℝ, ((t:ℂ) - I)⁻¹ - ((t:ℂ)+I)⁻¹ = 2*I*j t := by
    intro t
    have u := p065_l89 t
    have v := congrArg (starRingEnd ℂ) u
    simp [map_div₀] at u v
    rw [u,v]; unfold j; push_cast; ring
  have e : ∀ t : ℝ, I * ((1:ℂ)+t*I)⁻¹ - I * (-1+(t:ℂ)*I)⁻¹ = 2*I*j t := by
    intro t
    rw [← d, show (1:ℂ)+t*I = I*(t-I) by linear_combination Complex.I_sq,
      show (-1:ℂ)+t*I = I*(t+I) by linear_combination -Complex.I_sq]
    simp [mul_inv,← mul_assoc, I_ne_zero, mul_comm, mul_left_comm, mul_assoc]
    simp [← mul_assoc,sub_eq_add_neg]
  have eval : ∀ a b : ℝ → ℂ, Continuous a → Continuous b →
      (∀ t, a t - b t = 2*I*j t) →
      (∫ t in (-1:ℝ)..1, a t) - (∫ t in (-1:ℝ)..1, b t) = Real.pi*I := by
    intro a b ca cb k
    rw [← intervalIntegral.integral_sub (ca.intervalIntegrable _ _) (cb.intervalIntegrable _ _)]
    simp_rw [k]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    simp [j,integral_one_div_one_add_sq,Real.arctan_one]; ring
  have E := eval _ _ (by apply Continuous.inv₀ <;> first | fun_prop |
    exact fun t h => by simpa using congrArg Complex.im h)
    (by apply Continuous.inv₀ <;> first | fun_prop |
      exact fun t h => by simpa using congrArg Complex.im h) d
  have H := eval _ _ (continuous_const.mul (Continuous.inv₀ (by fun_prop)
    (fun t h => by simpa using congrArg Complex.re h)))
    (continuous_const.mul (Continuous.inv₀ (by fun_prop)
    (fun t h => by simpa using congrArg Complex.re h))) e
  simp only [Pi.mul_def,intervalIntegral.integral_const_mul] at H
  norm_num [x,y,g,wedgeIntegral,smul_eq_mul,← sub_eq_add_neg,
    intervalIntegral.integral_symm (-1:ℝ) 1]
  linear_combination E + H
abbrev ReciprocalSquareCircuit := exercise_3_2_9

theorem exercise_3_2_10_a {S : Set (Set ℂ)} (k : ∀ s ∈ S, Convex ℝ s) :
    Convex ℝ (⋂₀ S) := convex_sInter k
abbrev ConvexIntersection := @exercise_3_2_10_a

theorem exercise_3_2_10_b (h : Convex ℝ U) : Convex ℝ (interior U) := h.interior
abbrev ConvexInterior := @exercise_3_2_10_b

theorem exercise_3_2_10_c (h : Convex ℝ U) : Convex ℝ (closure U) := h.closure
abbrev ConvexClosure := @exercise_3_2_10_c

theorem p066_l06 (z w : ℂ) : (z * conj w).re = z.re*w.re + z.im*w.im := by simp [mul_re]
abbrev NormalDotProduct := p066_l06

theorem exercise_3_2_12 (h : Convex ℝ U) (c : IsClosed U) :
    (⋂ (l : StrongDual ℂ ℂ) (_ : l ≠ 0) (r : ℝ) (_ : ∀ z ∈ U, (l z).re ≤ r),
      {z | (l z).re ≤ r}) = U := by
  simp_rw [Set.iInter_setOf]
  refine Subset.antisymm (fun x hx => ?_) (fun x hx l _ r k => k x hx)
  by_contra n
  rcases U.eq_empty_or_nonempty with e|⟨y,hy⟩
  · have i : (ContinuousLinearMap.id ℂ ℂ) ≠ 0 := fun q => by
      simpa using DFunLike.congr_fun q 1
    have v : x.re ≤ x.re-1 := hx _ i (x.re-1) (by simp [e])
    linarith
  obtain ⟨l,r,k,p⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) h c n
  have i : l ≠ 0 := by
    intro j
    have u := (k y hy).trans p
    simp [j] at u
  exact p.not_ge (hx l i r (fun z hz => (k z hz).le))
abbrev HalfPlaneIntersection := @exercise_3_2_12

theorem exercise_3_2_13 (S : ℕ → Set ℂ) (h : ∀ n, Convex ℝ (S n))
    (m : ∀ n, S n ⊆ S (n+1)) : Convex ℝ (⋃ n, S n) :=
  (monotone_nat_of_le_succ m).directed_le.convex_iUnion (fun {i} => h i)
abbrev IncreasingConvexUnion := exercise_3_2_13

def definition_3_2_10 (U : Set ℂ) := ∃ p ∈ U, StarConvex ℝ p U
abbrev StarLike := definition_3_2_10

theorem p066_l21 (h : Convex ℝ U) (s : U.Nonempty) : StarLike U ∧
    ∃ V : Set ℂ, StarLike V ∧ ¬ Convex ℝ V := by
  obtain ⟨p,hp⟩ := s
  refine ⟨⟨p,hp,h.starConvex hp⟩,slitPlane,⟨1,one_mem_slitPlane,starConvex_one_slitPlane⟩,?_⟩
  intro k
  have q := k (show I ∈ slitPlane by simp [mem_slitPlane_iff])
    (show -I ∈ slitPlane by simp [mem_slitPlane_iff])
    (show 0 ≤ (1:ℝ)/2 by norm_num) (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)
  simpa using q
abbrev ConvexVersusStar := @p066_l21

theorem exercise_3_2_14 (h : StarConvex ℝ p U) (s : segment ℝ x y ⊆ U) :
    Triangle p x y ⊆ U := by
  unfold Triangle p062_l38
  rw [convexHull_insert (show ({x,y} : Set ℂ).Nonempty by simp),convexHull_pair]
  intro z hz
  obtain ⟨a,ha,b,hb,k⟩ := mem_convexJoin.mp hz
  rw [mem_singleton_iff.mp ha] at k
  exact h.segment_subset (s hb) k
abbrev ConeFilledSegment := @exercise_3_2_14

theorem exercise_3_2_15 (h : StarLike U) : IsConnected U := by
  obtain ⟨p,hp,c⟩ := h
  exact (c.isPathConnected hp).isConnected
abbrev StarConnected := @exercise_3_2_15

theorem exercise_3_2_16_a {ι : Type*} [Nonempty ι] {S : ι → Set ℂ}
    (k : ∀ i, Convex ℝ (S i)) (e : (⋂ i, S i).Nonempty) : StarLike (⋃ i, S i) := by
  obtain ⟨p,h⟩ := e
  exact ⟨p,mem_iUnion.mpr ⟨Classical.arbitrary ι,mem_iInter.mp h _⟩,
    starConvex_iUnion fun i => (k i).starConvex (mem_iInter.mp h i)⟩
abbrev SharedCentreUnion := @exercise_3_2_16_a

theorem exercise_3_2_16_b : ∃ A B C : Set ℂ, Convex ℝ A ∧ Convex ℝ B ∧ Convex ℝ C ∧
    (A ∩ B).Nonempty ∧ (A ∩ C).Nonempty ∧ (B ∩ C).Nonempty ∧ ¬ StarLike (A ∪ B ∪ C) := by
  let A := {z : ℂ | z.re ≤ 0}
  let B := {z : ℂ | z.im ≤ 0}
  let C := {z : ℂ | 1 ≤ z.re + z.im}
  refine ⟨A,B,C,?_,?_,?_,⟨0,by simp [A,B]⟩,⟨I,by simp [A,C]⟩,⟨1,by simp [B,C]⟩,?_⟩
  · exact convex_halfSpace_re_le _
  · exact convex_halfSpace_im_le _
  · exact convex_halfSpace_ge (Complex.reCLM + Complex.imCLM).toLinearMap.isLinear _
  rintro ⟨p,hp,k⟩
  let q := (1+I)/4
  have hq : q ∉ A ∪ B ∪ C := by norm_num [A,B,C,q,Complex.div_re,Complex.div_im]
  have h : ∃ t : ℝ, 1 < t ∧ q + t • (q-p) ∈ A ∪ B ∪ C := by
    have outside : p.re ≠ 1/4 ∨ p.im ≠ 1/4 := by
      simp [A,B,C] at hp; by_contra! k; rcases hp with (u|u)|u <;> linarith [k.1,k.2]
    by_cases l : 1/4 < p.re
    · obtain ⟨t,ht⟩ := exists_gt (max 1 (1/(p.re-1/4)))
      have u := (div_lt_iff₀ (by linarith : 0 < p.re-1/4)).mp (max_lt_iff.mp ht).2
      exact ⟨t,(max_lt_iff.mp ht).1,.inl (.inl (by
        simp [A,q,Complex.div_re,Complex.div_im]; nlinarith))⟩
    by_cases r : 1/4 < p.im
    · obtain ⟨t,ht⟩ := exists_gt (max 1 (1/(p.im-1/4)))
      have u := (div_lt_iff₀ (by linarith : 0 < p.im-1/4)).mp (max_lt_iff.mp ht).2
      exact ⟨t,(max_lt_iff.mp ht).1,.inl (.inr (by
        simp [B,q,Complex.div_re,Complex.div_im]; nlinarith))⟩
    have lt : 0 < 1/2-p.re-p.im := by rcases outside with h|h <;> grind
    obtain ⟨t,ht⟩ := exists_gt (max 1 (1/(1/2-p.re-p.im)))
    have u := (div_lt_iff₀ lt).mp (max_lt_iff.mp ht).2
    exact ⟨t,(max_lt_iff.mp ht).1,.inr (by simp [C,q,Complex.div_re,Complex.div_im]; nlinarith)⟩
  obtain ⟨t,ht,hy⟩ := h
  have v := k hy (show 0 ≤ t/(1+t) by positivity) (show 0 ≤ 1/(1+t) by positivity)
    (by field_simp <;> ring)
  apply hq
  convert v using 1
  rw [Complex.real_smul,Complex.real_smul,Complex.real_smul]
  push_cast
  have n : 1+(t:ℂ) ≠ 0 := by exact_mod_cast (show 1+t ≠ 0 by positivity)
  field_simp; ring
abbrev ThreeHalfPlanes := exercise_3_2_16_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
