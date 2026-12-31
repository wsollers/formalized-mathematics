import Kinsey.TopologyOfSurfaces.Chapter04.Zipper

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Metric Complex Topology
noncomputable section

namespace ZipperChart

abbrev Core := ↥(ball (0 : ℂ) 1)

def inside (z : Core) : Chapter01.Disc := ⟨z.val,ball_subset_closedBall z.property⟩

lemma interior_norm (z : Core) : normSq (inside z).val < 1 := by
  change normSq z.val < 1
  rw [normSq_eq_norm_sq]
  nlinarith [mem_ball_zero_iff.mp z.property,norm_nonneg z.val]

private lemma unpaired (z : Core) (x : Chapter01.Disc) (h : zipper (inside z) = zipper x) :
    inside z = x :=
  ((zip_fiber _ _).mp h).resolve_right fun e => (interior_norm z).ne e.1

private lemma coreChart : IsOpenEmbedding (zipper ∘ inside) := by
  have hc : Continuous inside := continuous_subtype_val.subtype_mk _
  refine .of_continuous_injective_isOpenMap (zipper_cont.comp hc)
    (fun z w h => Subtype.ext (congrArg (fun x : Chapter01.Disc => x.val)
      (unpaired z (inside w) h))) ?_
  intro U hU
  have he : zipper ⁻¹' ((zipper ∘ inside) '' U) =
      (Subtype.val : Chapter01.Disc → ℂ) ⁻¹' ((Subtype.val : Core → ℂ) '' U) := by
    ext x
    constructor
    · rintro ⟨z,hz,eq⟩
      exact ⟨z,hz,congrArg Subtype.val (unpaired z x eq)⟩
    · rintro ⟨z,hz,eq⟩
      exact ⟨z,hz,congrArg zipper (show inside z = x from Subtype.ext eq)⟩
  rw [← (IsQuotientMap.of_surjective_continuous zipper_surj zipper_cont).isCoinducing.isOpen_preimage,
    he]
  exact (isOpen_ball.isOpenMap_subtype_val _ hU).preimage continuous_subtype_val

/-- A half-turn in the squared transverse coordinate puts the join on
the diameter of the chart, instead of on the omitted rim. -/
def turn : Oval ≃ₜ Oval where
  toFun x := ⟨(-x.val.1,x.val.2),by
    change ‖-x.val.1‖ + x.val.2^2 = 1
    rw [norm_neg]; exact x.property⟩
  invFun x := ⟨(-x.val.1,x.val.2),by
    change ‖-x.val.1‖ + x.val.2^2 = 1
    rw [norm_neg]; exact x.property⟩
  left_inv x := Subtype.ext (Prod.ext (neg_neg _) rfl)
  right_inv x := Subtype.ext (Prod.ext (neg_neg _) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def sewn := turn ∘ zipper ∘ inside

def bank (s : ℝ) (hs : s^2 = 1) (z : Core) : Chapter01.Disc :=
  ⟨(z.val.re : ℂ) + (s * shrink (inside z) : ℝ) * Complex.I,by
    rw [mem_closedBall,dist_zero_right,← not_lt,← one_lt_normSq_iff,normSq_add_mul_I,
      mul_pow,hs,one_mul,sq (shrink _),shrink_sq]
    change ¬ 1 < z.val.re ^ 2 + (1 - normSq z.val)
    rw [normSq_apply]
    nlinarith [sq_nonneg z.val.im]⟩

lemma bank_cont (s : ℝ) (hs : s^2 = 1) : Continuous (bank s hs) := by
  have hc : Continuous inside := continuous_subtype_val.subtype_mk _
  have h : Continuous shrink := (continuous_const.sub
    (continuous_normSq.comp continuous_subtype_val)).sqrt
  unfold bank
  fun_prop

private lemma height (s : ℝ) (hs : s^2 = 1) (z : Core) :
    shrink (bank s hs z) = |z.val.im| := by
  have h : normSq (bank s hs z).val = 1 - z.val.im^2 := by
    change normSq ((z.val.re : ℂ) + (s * shrink (inside z) : ℝ) * Complex.I) = _
    rw [normSq_add_mul_I,mul_pow,hs,one_mul,sq (shrink _),shrink_sq]
    change z.val.re^2 + (1 - normSq z.val) = _
    rw [normSq_apply]
    ring
  unfold shrink
  rw [h,sub_sub_cancel,Real.sqrt_sq_eq_abs]

def lower := bank (-1) (by norm_num)
def upper := bank 1 (by norm_num)

lemma representatives (z : Core) (x : Chapter01.Disc) :
    zipper x = sewn z ↔ (0 ≤ z.val.im ∧ x = lower z) ∨ (z.val.im ≤ 0 ∧ x = upper z) := by
  have rot : (Complex.I * transverse (inside z))^2 = -(transverse (inside z)^2) := by
    rw [mul_pow,Complex.I_sq,neg_one_mul]
  rw [Subtype.ext_iff]
  change (transverse x ^ 2,x.val.re) = (-(transverse (inside z)^2),z.val.re) ↔ _
  rw [Prod.mk.injEq,← rot,sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro ⟨e|e,hr⟩
    · have a := congrArg Complex.re e
      have b := congrArg Complex.im e
      simp [transverse] at a b
      refine .inl ⟨?_,Subtype.ext (Complex.ext ?_ ?_)⟩
      · change shrink x = z.val.im at b
        rw [← b]
        exact Real.sqrt_nonneg _
      · simpa [lower,bank] using hr
      · simpa [lower,bank] using a
    · have a := congrArg Complex.re e
      have b := congrArg Complex.im e
      simp [transverse] at a b
      refine .inr ⟨?_,Subtype.ext (Complex.ext ?_ ?_)⟩
      · change shrink x = -z.val.im at b
        linarith [show 0 ≤ shrink x from Real.sqrt_nonneg _]
      · simpa [upper,bank] using hr
      · simpa [upper,bank] using a
  · rintro (⟨hz,rfl⟩ | ⟨hz,rfl⟩)
    · refine ⟨.inl ?_,by simp [lower,bank]⟩
      rw [lower,transverse,height,abs_of_nonneg hz]
      apply Complex.ext <;> simp [transverse,bank,inside]
    · refine ⟨.inr ?_,by simp [upper,bank]⟩
      rw [upper,transverse,height,abs_of_nonpos hz]
      apply Complex.ext <;> simp [transverse,bank,inside]

end ZipperChart

open ZipperChart

theorem figure_4_18 :
    IsOpenEmbedding sewn ∧ Continuous lower ∧ Continuous upper ∧
    (∀ z x, zipper x = sewn z ↔
      (0 ≤ z.val.im ∧ x = lower z) ∨ (z.val.im ≤ 0 ∧ x = upper z)) ∧
    ∀ z : Core, z.val.im = 0 → lower z ≠ upper z := by
  refine ⟨turn.isOpenEmbedding.comp coreChart,bank_cont _ _,bank_cont _ _,representatives,?_⟩
  intro z _ h
  have he := congrArg (fun x : Chapter01.Disc => x.val.im) h
  simp [lower,upper,bank] at he
  have pos : 0 < shrink (inside z) := Real.sqrt_pos.mpr (sub_pos.mpr (interior_norm z))
  linarith
abbrev TwoHalfDiscsAcrossZipper := figure_4_18

end
end Kinsey.TopologyOfSurfaces.Chapter04
