import Tao.Analysis1.Chapter05.Order
import Mathlib.Algebra.Order.Floor.Ring

/-! §5.4. Real error budgets, integer bounds and density. -/

noncomputable section
namespace Tao.Analysis1.Chapter05
open Chapter04

-- 131:29-30 The real metric is absolute difference.
theorem p131_l29 (x y : ℝ) : dist x y = |x-y| := Real.dist_eq _ _

abbrev RealDistance := p131_l29

-- 131:30-32 Absolute value: definiteness, triangle bound, interval test, product and reflection.
theorem p131_l30_abs (x y : ℝ) :
    (0 ≤ |x| ∧ (|x|=0 ↔ x=0)) ∧ |x+y| ≤ |x|+|y| ∧
    ((-y ≤ x ∧ x ≤ y) ↔ |x| ≤ y) ∧ (-|x| ≤ x ∧ x ≤ |x|) ∧
    |x*y| = |x| * |y| ∧ |-x| = |x| :=
  ⟨⟨abs_nonneg _,abs_eq_zero⟩,abs_add_le _ _,abs_le.symm,abs_le.mp le_rfl,abs_mul _ _,abs_neg _⟩

abbrev RealAbsoluteLaws := p131_l30_abs

-- 131:30-32 Distance is definite, symmetric and subadditive along chains.
theorem p131_l30_dist (x y z : ℝ) :
    0 ≤ dist x y ∧ (dist x y=0 ↔ x=y) ∧ dist x y = dist y x ∧
    dist x z ≤ dist x y + dist y z :=
  ⟨dist_nonneg,dist_eq_zero,dist_comm _ _,dist_triangle _ _ _⟩

abbrev RealDistanceLaws := p131_l30_dist

-- 133:12-14 The open error interval is equivalent to strict control.
theorem exercise_5_4_6_strict (x y e : ℝ) (_he : 0<e) :
    |x-y| < e ↔ y-e < x ∧ x < y+e := by
  rw [abs_lt]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

abbrev StrictErrorInterval := exercise_5_4_6_strict

-- 133:12-14 The closed interval corresponds to weak control.
theorem exercise_5_4_6_weak (x y e : ℝ) (_he : 0<e) :
    |x-y| ≤ e ↔ y-e ≤ x ∧ x ≤ y+e := by
  rw [abs_le]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

abbrev WeakErrorInterval := exercise_5_4_6_weak

-- 133:15-16 Arbitrarily small slack in an upper estimate can be removed.
theorem exercise_5_4_7_order (x y : ℝ) : (∀ e : ℝ, 0<e → x ≤ y+e) ↔ x ≤ y := by
  constructor
  · intro h
    by_contra! k
    linarith [h _ (half_pos (sub_pos.mpr k))]
  · exact fun h e p => h.trans (le_add_of_nonneg_right p.le)

abbrev RemoveSlack := exercise_5_4_7_order

-- 133:16-17 All positive absolute error bounds characterize equality.
theorem exercise_5_4_7_distance (x y : ℝ) : (∀ e : ℝ, 0<e → |x-y| ≤ e) ↔ x=y := by
  constructor
  · intro h
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      ((RemoveSlack |x-y| 0).mp (fun e p => by simpa using h e p)) (abs_nonneg _)))
  · rintro rfl e p
    simpa using p.le

abbrev ZeroRealError := exercise_5_4_7_distance

-- 131:30-32 Real closeness has a positive tolerance and weak metric bound.
def p131_l30_close (e x y : ℝ) := 0<e ∧ |x-y| ≤ e

abbrev RealClose := p131_l30_close

-- 131:30-32 Equality at all scales, symmetry and chaining of positive error budgets.
theorem p131_l30_chain (x y z e d : ℝ) :
    (x=y ↔ ∀ r : ℝ, 0<r → RealClose r x y) ∧
    (RealClose e x y → RealClose e y x) ∧
    (RealClose e x y → RealClose d y z → RealClose (e+d) x z) :=
  ⟨⟨fun h r p => ⟨p,(ZeroRealError _ _).mpr h r p⟩,
    fun h => (ZeroRealError _ _).mp (fun r p => (h r p).2)⟩,
    fun h => ⟨h.1,by rw [abs_sub_comm]; exact h.2⟩,
    fun h k => ⟨add_pos h.1 k.1,(abs_sub_le x y z).trans (add_le_add h.2 k.2)⟩⟩

abbrev RealErrorChain := p131_l30_chain

-- 131:30-32 Sum and difference errors are bounded by the sum of the budgets.
theorem p131_l30_add (x y z w e d : ℝ) (h : RealClose e x y) (k : RealClose d z w) :
    RealClose (e+d) (x+z) (y+w) ∧ RealClose (e+d) (x-z) (y-w) := by
  refine ⟨⟨add_pos h.1 k.1,?_⟩,add_pos h.1 k.1,?_⟩
  · rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add h.2 k.2)
  · rw [show x-z-(y-w) = (x-y) + -(z-w) by ring]
    exact (abs_add_le _ _).trans (add_le_add h.2 (by rw [abs_neg]; exact k.2))

abbrev RealErrorSums := p131_l30_add

-- 131:30-32 Enlarge a budget or interpolate between two points of its closed interval.
theorem p131_l30_interval (x y z w e : ℝ) (h : RealClose e y x) :
    (∀ d, e<d → RealClose d y x) ∧
    (RealClose e z x → (y ≤ w ∧ w ≤ z) ∨ (z ≤ w ∧ w ≤ y) → RealClose e w x) := by
  refine ⟨fun d p => ⟨h.1.trans p,h.2.trans p.le⟩, fun k H => ⟨h.1,abs_le.mpr ?_⟩⟩
  obtain ⟨a,b⟩ := abs_le.mp h.2
  obtain ⟨c,d⟩ := abs_le.mp k.2
  rcases H with ⟨u,v⟩ | ⟨u,v⟩ <;> constructor <;> linarith

abbrev RealErrorIntervals := p131_l30_interval

-- 131:30-32 Scaling by a nonzero number scales the tolerance by its magnitude.
theorem p131_l30_scale (x y z e : ℝ) (h : RealClose e x y) (hz : z ≠ 0) :
    RealClose (e*|z|) (x*z) (y*z) := by
  refine ⟨mul_pos h.1 (abs_pos.mpr hz),?_⟩
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)

abbrev RealErrorScaling := p131_l30_scale

-- 131:30-32 The two-input product budget includes the mixed error term.
theorem p131_l30_product (x y z w e d : ℝ) (h : RealClose e x y) (k : RealClose d z w) :
    RealClose (e*|z| + d*|x| + e*d) (x*z) (y*w) := by
  have he := h.1
  have hd := k.1
  refine ⟨by positivity,?_⟩
  have u : |y| ≤ |x|+e := by
    have := abs_add_le x (y-x)
    rw [show x + (y-x) = y by ring,abs_sub_comm] at this
    exact this.trans (add_le_add le_rfl h.2)
  rw [show x*z-y*w = (x-y)*z + y*(z-w) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  nlinarith [mul_le_mul_of_nonneg_right h.2 (abs_nonneg z),
    mul_le_mul u k.2 (abs_nonneg _) (by positivity)]

abbrev RealErrorProduct := p131_l30_product

-- 131:33-35 The positive ray has neither a least nor a greatest point.
theorem p131_l33 (x : ℝ) (hx : 0 < x) :
    (∃ y : ℝ, 0 < y ∧ y < x) ∧ ∃ z : ℝ, x < z ∧ 0 < z :=
  ⟨⟨x/2,half_pos hx,half_lt_self hx⟩,x+1,by linarith,by linarith⟩

abbrev PositiveRayExtremes := p131_l33

-- 131:36-48 Bound a positive class below by its rational gap and above by a positive integer.
theorem proposition_5_4_12 (x : ℝ) (hx : 0 < x) :
    (∃ q : ℚ, 0<q ∧ (q:ℝ) ≤ x) ∧ ∃ N : ℤ, 0<N ∧ x ≤ N := by
  obtain ⟨a,rfl,q,p,H⟩ := (PositiveClassIff _).mpr hx
  obtain ⟨r,_,K⟩ := CauchyBound _ (unpack a)
  obtain ⟨N,hN⟩ := NaturalAboveRational r
  have L := CompareClasses a (fixed q) H
  have U := CompareClasses (fixed N) a (fun i => ((le_abs_self _).trans (K i)).trans hN.le)
  rw [ConstantClass] at L U
  have T : FormalLimit a ≤ ((N:ℤ):ℝ) := by simpa using U
  exact ⟨⟨q,p,L⟩,(N:ℤ),by exact_mod_cast hx.trans_le T,T⟩

abbrev ClassSandwich := proposition_5_4_12

-- 132:4-11 A positive integer multiple of any positive step exceeds the target.
theorem corollary_5_4_13 (x e : ℝ) (hx : 0<x) (he : 0<e) :
    ∃ M : ℤ, 0<M ∧ x < M*e := by
  obtain ⟨N,p,h⟩ := (ClassSandwich _ (div_pos hx he)).2
  exact ⟨N+1,by omega,(div_lt_iff₀ he).mp (by push_cast; linarith)⟩

abbrev StepPastTarget := corollary_5_4_13

-- 133:5-7 There is exactly one integer in the specified floor relation.
theorem exercise_5_4_3 (x : ℝ) : ∃! N : ℤ, (N:ℝ) ≤ x ∧ x < N+1 :=
  ⟨⌊x⌋,Int.floor_eq_iff.mp rfl,fun _ h => (Int.floor_eq_iff.mpr h).symm⟩

abbrev RealIntegerPart := exercise_5_4_3

-- 133:8-9 Positive unit fractions can be made strictly smaller than a positive real.
theorem exercise_5_4_4 (x : ℝ) (hx : 0<x) :
    ∃ N : ℤ, 0<N ∧ x > 1/(N:ℝ) ∧ 0 < 1/(N:ℝ) := by
  obtain ⟨N,p,h⟩ := StepPastTarget 1 x zero_lt_one hx
  exact ⟨N,p,(div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm]),by positivity⟩

abbrev SmallUnitFraction := exercise_5_4_4

-- 133:10-11 Choose a mesh narrower than the gap and go one grid point beyond the floor.
theorem exercise_5_4_5 (x y : ℝ) (h : x < y) : ∃ q : ℚ, x < q ∧ (q:ℝ) < y := by
  obtain ⟨N,p,u,_⟩ := SmallUnitFraction _ (sub_pos.mpr h)
  obtain ⟨m,⟨l,r⟩,_⟩ := RealIntegerPart (x*N)
  have hn : 0 < (N:ℝ) := by exact_mod_cast p
  have H := (div_lt_iff₀ hn).mp u
  refine ⟨((m:ℚ)+1)/N,?_⟩
  push_cast
  exact ⟨(lt_div_iff₀ hn).mpr r,(div_lt_iff₀ hn).mpr (by linarith)⟩

abbrev MeshDensity := exercise_5_4_5

-- 132:12-14 There is an embedded rational strictly between any ordered pair.
theorem proposition_5_4_14 (x y : ℝ) (h : x < y) : ∃ q : ℚ, x < q ∧ (q:ℝ) < y :=
  MeshDensity x y h

abbrev DenseRationals := proposition_5_4_14

-- 133:18-23 Insert a rational separator to pass an upper bound to the formal limit.
theorem exercise_5_4_8_upper (a : Rep) (x : ℝ) (h : ∀ i, (a i:ℝ) ≤ x) :
    FormalLimit a ≤ x := by
  by_contra! H
  obtain ⟨q,p,u⟩ := DenseRationals _ _ H
  have b := CompareClasses (fixed q) a (fun i => Rat.cast_le.mp ((h i).trans p.le))
  rw [ConstantClass] at b
  exact u.not_ge b

abbrev ClassUpperBound := exercise_5_4_8_upper

-- 133:21-23 The reversed comparison passes a lower bound to the limit.
theorem exercise_5_4_8_lower (a : Rep) (x : ℝ) (h : ∀ i, x ≤ (a i:ℝ)) :
    x ≤ FormalLimit a := by
  by_contra! H
  obtain ⟨q,p,u⟩ := DenseRationals _ _ H
  have b := CompareClasses a (fixed q) (fun i => Rat.cast_le.mp (u.le.trans (h i)))
  rw [ConstantClass] at b
  exact p.not_ge b

abbrev ClassLowerBound := exercise_5_4_8_lower

-- 117:21-25 The common class of the two decimal streams is the nonnegative square root of two.
theorem p117_l22 : FormalLimit (pack decimal DecimalIsCauchy) = Real.sqrt 2 ∧
    FormalLimit (pack upperDecimal TwoDecimalStreams.2.1) = Real.sqrt 2 := by
  let a := pack decimal DecimalIsCauchy
  have h : FormalLimit (a*a) = FormalLimit (fixed 2) := by
    apply (SameClass _ _).mpr
    intro e he
    obtain ⟨N,H⟩ := DecimalSquaresApproachTwo e he
    refine ⟨he,N,fun n hn => ?_⟩
    change |decimal n * decimal n - 2| ≤ e
    rw [← sq]
    exact (H (n+1) (by omega)).2
  rw [← MultiplyClasses,ConstantClass] at h
  have p : 0 ≤ FormalLimit a := NonnegativeClass a (fun i => (DecimalSquareBracket (i+1)).1)
  have H : FormalLimit a = Real.sqrt 2 := (UnitDiagonal _ p (by norm_num at h; nlinarith)).1
  exact ⟨H,SameDecimalClass.symm.trans H⟩

abbrev DecimalRoot := p117_l22

-- 132:24-28 Every real is represented by its decimal truncations with error below a last-place unit.
theorem remark_5_4_15 (x : ℝ) :
    ∃ a : Rep, FormalLimit a = x ∧ ∀ i, a i = (⌊x * 10^(i+1)⌋ : ℚ) / 10^(i+1) ∧
      (a i : ℝ) ≤ x ∧ x < a i + (mesh i : ℝ) := by
  let f : StreamQ := fun i => (⌊x * 10^(i+1)⌋ : ℚ) / 10^(i+1)
  have H (i) : (f i:ℝ) ≤ x ∧ x < f i + (mesh i:ℝ) := by
    unfold f mesh
    push_cast
    rw [← add_div]
    exact ⟨(div_le_iff₀ (by positivity)).mpr (Int.floor_le _),
      (lt_div_iff₀ (by positivity)).mpr (Int.lt_floor_add_one _)⟩
  have b (e : ℚ) (p : 0<e) : ∃ N, ∀ i ≥ N, |(f i : ℝ)-x| ≤ e := by
    obtain ⟨N,h⟩ := SmallMeshes e p
    refine ⟨N,fun i hi => ?_⟩
    have u : (mesh i : ℝ) < e := by exact_mod_cast (h i hi).2
    rw [abs_of_nonpos (sub_nonpos.mpr (H i).1)]
    linarith [(H i).2]
  have c : RationalCauchy f := by
    intro e p
    obtain ⟨N,h⟩ := b _ (half_pos p)
    refine ⟨p,N,fun i hi j hj => ?_⟩
    have v := abs_sub_le (f i : ℝ) x (f j : ℝ)
    rw [abs_sub_comm x] at v
    have u := v.trans (add_le_add (h i hi) (h j hj))
    rw [← Rat.cast_add,add_halves] at u
    exact_mod_cast u
  refine ⟨pack f c, (ZeroRealError _ _).mp ?_,fun i => ⟨rfl,H i⟩⟩
  intro e p
  obtain ⟨q,r,s⟩ := DenseRationals _ _ p
  exact (Real.mk_near_of_forall_near (f := pack f c) (b q (by exact_mod_cast r))).trans s.le

abbrev DecimalPresentation := remark_5_4_15

-- 132:28-31 Two different decimal streams can represent one.
theorem remark_5_4_15_nines : ∃ a : Rep, a ≠ fixed 1 ∧ (∀ i, a i = nines i) ∧
    FormalLimit a = FormalLimit (fixed 1) := by
  obtain ⟨h,H⟩ := ZeroTermAtOne.2.2
  refine ⟨pack nines h,fun k => ?_,fun _ => rfl,H.trans Real.mk_one.symm⟩
  have e : nines 0 = 1 := congrArg (fun a : Rep => a 0) k
  exact zero_ne_one (ZeroTermAtOne.1.symm.trans e)

abbrev DifferentDecimalRepresentatives := remark_5_4_15_nines

end Tao.Analysis1.Chapter05
