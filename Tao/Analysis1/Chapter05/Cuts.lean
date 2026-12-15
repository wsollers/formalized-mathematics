import Tao.Analysis1.Chapter05.Supremum

/-! §5.5. Extended answers, the square cut and reflected bounds. -/

noncomputable section
namespace Tao.Analysis1.Chapter05
open Chapter04

-- 136:21-28 Use the constructed value in the bounded case and distinct endpoint symbols otherwise.
def definition_5_5_10 (E : Set ℝ) : EReal := by
  classical
  exact if h : E.Nonempty then
    if b : BddAbove E then ((ConstructLeastUpper E h b).exists.choose : EReal) else ⊤
  else ⊥

abbrev ExtendedSup := definition_5_5_10

-- 136:21-24 In the nonempty bounded case the value is the embedded real supremum.
theorem definition_5_5_10_finite (E : Set ℝ) (h : E.Nonempty) (b : BddAbove E) :
    ExtendedSup E = ((sSup E : ℝ) : EReal) := by
  simp [ExtendedSup,definition_5_5_10,h,b,ConstructedSupremumBridge]

abbrev FiniteSupremum := definition_5_5_10_finite

-- 136:25-27 The positive infinity convention applies to nonempty unbounded sets.
theorem definition_5_5_10_top (E : Set ℝ) (h : E.Nonempty) (b : ¬ BddAbove E) :
    ExtendedSup E = ⊤ := by simp [ExtendedSup,definition_5_5_10,h,b]

abbrev UnboundedSupremum := definition_5_5_10_top

-- 136:26-28 The empty set has formal supremum minus infinity.
theorem definition_5_5_10_bot : ExtendedSup ∅ = ⊥ := by simp [ExtendedSup,definition_5_5_10]

abbrev EmptySupremum := definition_5_5_10_bot

-- 133:26-28 Every set has a supremum in the extended order, not necessarily in the reals.
theorem p133_l26 (E : Set ℝ) : IsLUB (Real.toEReal '' E) (ExtendedSup E) := by
  by_cases ne : E.Nonempty
  · obtain ⟨x,hx⟩ := ne
    by_cases bd : BddAbove E
    · rw [FiniteSupremum E ⟨x,hx⟩ bd]
      have H := isLUB_csSup (show E.Nonempty from ⟨x,hx⟩) bd
      constructor
      · rintro _ ⟨y,hy,rfl⟩
        exact EReal.coe_le_coe_iff.mpr (H.1 hy)
      · intro z hz
        induction z using EReal.rec with
        | bot => exact False.elim ((EReal.bot_lt_coe x).not_ge (hz ⟨x,hx,rfl⟩))
        | coe z =>
          exact EReal.coe_le_coe_iff.mpr (H.2 (fun y hy => EReal.coe_le_coe_iff.mp (hz ⟨y,hy,rfl⟩)))
        | top => exact le_top
    · rw [UnboundedSupremum E ⟨x,hx⟩ bd]
      refine ⟨fun _ _ => le_top,?_⟩
      intro z hz
      induction z using EReal.rec with
      | bot => exact False.elim ((EReal.bot_lt_coe x).not_ge (hz ⟨x,hx,rfl⟩))
      | coe z => exact False.elim (bd ⟨z,fun y hy => EReal.coe_le_coe_iff.mp (hz ⟨y,hy,rfl⟩)⟩)
      | top => exact le_rfl
  · rw [Set.not_nonempty_iff_eq_empty.mp ne,EmptySupremum,Set.image_empty]
    exact ⟨fun _ h => False.elim h,fun _ _ => bot_le⟩

abbrev ExtendedLeastUpper := p133_l26

-- 136:29-31 Neither extra endpoint is a real number.
theorem remark_5_5_11 (x : ℝ) : (x:EReal) ≠ ⊤ ∧ (x:EReal) ≠ ⊥ :=
  ⟨EReal.coe_ne_top x,EReal.coe_ne_bot x⟩

abbrev InfiniteEndpoints := remark_5_5_11

-- 136:32-36 Forcing opposite infinities to sum to zero breaks associativity with one.
theorem remark_5_5_11_obstruction (op : EReal → EReal → EReal)
    (h : op ⊤ ⊥ = 0) (k : op 1 ⊤ = ⊤) (u : op 1 0 = 1) :
    op (op 1 ⊤) ⊥ ≠ op 1 (op ⊤ ⊥) := by rw [k,h,u]; exact zero_ne_one

abbrev InfinityAssociativityFailure := remark_5_5_11_obstruction

-- 137:7-10 The strict square cut consists of nonnegative reals whose square lies below two.
def p137_l07 : Set ℝ := {y | 0 ≤ y ∧ y^2 < 2}

abbrev SquareCut := p137_l07

-- 137:9-14 Bounds on the cut give the same bounds on its least upper bound.
theorem p137_l09 : 1 ∈ SquareCut ∧ Upper SquareCut 2 ∧
    ∀ x, IsLUB SquareCut x → 1 ≤ x ∧ x ≤ 2 := by
  have a : (1:ℝ) ∈ SquareCut := ⟨zero_le_one,by norm_num⟩
  have b : Upper SquareCut 2 := by
    intro y h
    by_contra! k
    nlinarith [h.2]
  exact ⟨a,b,fun _ h => ⟨h.1 a,h.2 b⟩⟩

abbrev SquareCutBounds := p137_l09

-- 137:17-27 For a step between zero and one the two square errors cost at most five and four steps.
theorem p137_l17 (x e : ℝ) (hx : x ≤ 2) (p : 0<e) (b : e<1) :
    (x+e)^2 ≤ x^2+5*e ∧ x^2-4*e ≤ (x-e)^2 := by
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hx p.le,
    mul_le_mul_of_nonneg_left b.le p.le,sq_nonneg e]

abbrev SquarePerturbation := p137_l17

-- 137:15-23 A square below two allows a larger admissible point.
theorem p137_l20 (x : ℝ) (h : IsLUB SquareCut x) : 2 ≤ x^2 := by
  obtain ⟨l,u⟩ := SquareCutBounds.2.2 x h
  by_contra! k
  let e := (2-x^2)/10
  have p : 0 < e := by unfold e; linarith
  have b : e < 1 := by unfold e; nlinarith
  have v : x+e ∈ SquareCut := by
    refine ⟨by linarith,(SquarePerturbation x e u p b).1.trans_lt ?_⟩
    unfold e
    linarith
  linarith [h.1 v]

abbrev CannotUndershootTwo := p137_l20

-- 137:24-32 A square above two allows a smaller upper bound.
theorem p137_l24 (x : ℝ) (h : IsLUB SquareCut x) : x^2 ≤ 2 := by
  obtain ⟨l,u⟩ := SquareCutBounds.2.2 x h
  by_contra! k
  let e := (x^2-2)/8
  have p : 0 < e := by unfold e; linarith
  have b : e < 1 := by unfold e; nlinarith
  have v : 2 < (x-e)^2 := lt_of_lt_of_le (by unfold e; linarith)
    (SquarePerturbation x e u p b).2
  have B : Upper SquareCut (x-e) := by
    intro y hy
    exact (sq_le_sq₀ hy.1 (by linarith)).mp (hy.2.trans v).le
  linarith [h.2 B]

abbrev CannotOvershootTwo := p137_l24

-- 136:39-137:32 The least upper bound of the strict cut is a positive square root of two.
theorem proposition_5_5_12 : ∃ x : ℝ, 0<x ∧ x^2 = 2 := by
  obtain ⟨a,b,c⟩ := SquareCutBounds
  obtain ⟨x,h,_⟩ := ConstructLeastUpper SquareCut ⟨1,a⟩ ⟨2,b⟩
  exact ⟨x,zero_lt_one.trans_le (c x h).1,
    le_antisymm (CannotOvershootTwo x h) (CannotUndershootTwo x h)⟩

abbrev ConstructSquareRootTwo := proposition_5_5_12

-- 136:41-137:6 This constructed root is outside the rational image.
theorem remark_5_5_13 : ∃ x : ℝ, 0 < x ∧ x^2 = 2 ∧ Irrational x := by
  obtain ⟨x,p,h⟩ := ConstructSquareRootTwo
  refine ⟨x,p,h,?_⟩
  rintro ⟨q,rfl⟩
  exact NoRationalSquareRootTwo ⟨q,by exact_mod_cast h⟩

abbrev NewRealNumber := remark_5_5_13

-- 137:4-6 A nonempty bounded rational set can lack a rational least upper bound.
theorem remark_5_5_13_gap :
    ¬∀ E : Set ℚ, E.Nonempty → BddAbove E → ∃ x, IsLUB E x := by
  obtain ⟨E,n,b,_,h⟩ := RationalOrderIncomplete
  exact fun t => h (t E n b)

abbrev NoRationalCompleteness := remark_5_5_13_gap

-- 137:36-138:7 The infimum, when real, is the greatest lower bound.
abbrev remark_5_5_15 (E : Set ℝ) (x : ℝ) := IsGLB E x

abbrev GreatestLower := remark_5_5_15

-- 138:9-13 Reflection turns a real least upper bound into a greatest lower bound.
theorem exercise_5_5_1 (E : Set ℝ) (M : ℝ) (h : IsLUB E M) :
    IsGLB ((fun x => -x) '' E) (-M) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact neg_le_neg (h.1 hx)
  · intro y hy
    have u : Upper E (-y) := by
      intro x hx
      have k : y ≤ -x := hy ⟨x,hx,rfl⟩
      linarith
    linarith [h.2 u]

abbrev ReflectSupremum := exercise_5_5_1

-- 138:4-7 The dual existence and uniqueness statement follows by reflecting twice.
theorem remark_5_5_15_exists (E : Set ℝ) (h : E.Nonempty) (b : BddBelow E) :
    ∃! y, IsGLB E y := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := b
  let F := (fun t : ℝ => -t) '' E
  have bd : Upper F (-y) := by
    rintro _ ⟨z,hz,rfl⟩
    exact neg_le_neg (hy hz)
  obtain ⟨s,H,_⟩ := ConstructLeastUpper F ⟨-x,x,hx,rfl⟩ ⟨_,bd⟩
  have u : IsGLB E (-s) := by
    simpa [F,Set.image_image] using ReflectSupremum F s H
  exact ⟨-s,u,fun _ k => k.unique u⟩

abbrev ConstructGreatestLower := remark_5_5_15_exists

-- 138:33-34 Translate a rational inside the shifted interval by the constructed irrational.
theorem exercise_5_5_5 (x y : ℝ) (h : x<y) :
    ∃ u : ℝ, Irrational u ∧ x<u ∧ u<y := by
  obtain ⟨r,_,_,hr⟩ := NewRealNumber
  obtain ⟨q,l,u⟩ := DenseRationals (x-r) (y-r) (by linarith)
  exact ⟨q+r,hr.ratCast_add q,by linarith,by linarith⟩

abbrev DenseIrrationals := exercise_5_5_5

end Tao.Analysis1.Chapter05
