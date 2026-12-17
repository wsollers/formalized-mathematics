import Lebl.BasicAnalysis1.Chapter07.Contractions

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Metric Function
open scoped Topology

theorem exercise_7_6_4_a {k : ℝ} (i : 0 < k) (j : k < 1) (b : ℝ) :
    Contraction (fun x : ℝ => k*x+b) := by
  refine ⟨k,j,fun x y => ?_⟩
  rw [Real.dist_eq,Real.dist_eq,add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_pos i]
  exact le_rfl
abbrev AffineContraction := @exercise_7_6_4_a -- 299:94-95 A positive slope below one contracts the line.

theorem exercise_7_6_4_b {k : ℝ} (j : k < 1) (b x : ℝ) :
    k*x+b = x ↔ x = b/(1-k) := by
  rw [eq_div_iff (sub_pos.mpr j).ne']
  constructor <;> intro h <;> linarith
abbrev UniqueAffineFixedPoint := @exercise_7_6_4_b -- 299:96-96 Solve the fixed equation by division by the positive slope deficit.

abbrev Quarter := Icc (0:ℝ) (1/4)
def quarterSquare (x : Quarter) : Quarter :=
  ⟨x.val^2,sq_nonneg _,by nlinarith [x.property.1,x.property.2]⟩

theorem exercise_7_6_5_a : Contraction quarterSquare ∧
    IsLeast {k | Slope quarterSquare k} (1/2) := by
  have h : Slope quarterSquare (1/2) := by
    intro x y
    change dist (x.val^2) (y.val^2) ≤ (1/2) * dist x.val y.val
    rw [Real.dist_eq,Real.dist_eq,sq_sub_sq,abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (by
      constructor <;> linarith [x.property.1,x.property.2,y.property.1,y.property.2])) (abs_nonneg _)
  refine ⟨⟨1/2,by norm_num,h⟩,h,fun k m => ?_⟩
  by_contra! j
  let y := max 0 (k/2)
  have a : y < 1/4 := max_lt (by norm_num) (by linarith)
  have b : 0 ≤ y := le_max_left ..
  have t := m ⟨1/4,by norm_num⟩ ⟨y,b,a.le⟩
  change dist ((1/4:ℝ)^2) (y^2) ≤ k * dist (1/4) y at t
  rw [Real.dist_eq,Real.dist_eq,sq_sub_sq,abs_mul,abs_of_pos (sub_pos.mpr a),
    abs_of_pos (by linarith : 0 < (1:ℝ)/4+y)] at t
  linarith [le_of_mul_le_mul_right t (sub_pos.mpr a),show k/2 ≤ y from le_max_right ..]
abbrev SharpQuarterSquareConstant := exercise_7_6_5_a -- 300:3-4 Secants with one endpoint at the upper end show the optimal constant is one half.

theorem exercise_7_6_5_b (x : Quarter) : quarterSquare x = x ↔ x.val = 0 := by
  rw [Subtype.ext_iff]
  change x.val^2 = x.val ↔ x.val = 0
  constructor
  · intro e
    nlinarith [x.property.1,x.property.2]
  · intro e; simp [e]
abbrev QuarterSquareFixedPoint := exercise_7_6_5_b -- 300:5-5 Of the two algebraic roots only zero lies in the quarter interval.

theorem exercise_7_6_6_a : ¬CompleteSpace (Ioc (0:ℝ) 1) ∧
    ∃ g : Ioc (0:ℝ) 1 → Ioc (0:ℝ) 1, Contraction g ∧ ∀ x, g x ≠ x := by
  let g : Ioc (0:ℝ) 1 → Ioc (0:ℝ) 1 :=
    fun x => ⟨x.val/2,half_pos x.property.1,by linarith [x.property.2]⟩
  refine ⟨p280_l12.2.2.2,g,⟨1/2,by norm_num,fun x y => ?_⟩,fun x e => ?_⟩
  · change dist (x.val/2) (y.val/2) ≤ 1/2 * dist x.val y.val
    rw [Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  · have : x.val/2 = x.val := congrArg Subtype.val e
    linarith [x.property.1]
abbrev MissingEndpointContraction := exercise_7_6_6_a -- 300:6-7 Halving in the incomplete half-open unit interval has no fixed point.

theorem exercise_7_6_6_b : CompleteSpace ℝ ∧ Slope (fun x : ℝ => x+1) 1 ∧
    ∀ x : ℝ, x+1 ≠ x := ⟨inferInstance,fun x y => by simp [Real.dist_eq],fun x => by linarith⟩
abbrev NonexpandingTranslation := exercise_7_6_6_b -- 300:8-8 Translation on the complete real line has slope one but no fixed point.

def newton (x : ℝ) := x-(x^2-2)/(2*x)
theorem exercise_7_6_9_a : MapsTo newton (Ici 1) (Ici 1) := by
  intro x hx
  change 1 ≤ x-(x^2-2)/(2*x)
  have p : 0 < x := zero_lt_one.trans_le hx
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,(div_le_iff₀ (by positivity))]
  nlinarith [sq_nonneg (x-1)]
abbrev NewtonInvariantRay := exercise_7_6_9_a -- 300:23-29 The Newton update preserves the closed ray starting at one.

def rootStep (x : Ici (1:ℝ)) : Ici (1:ℝ) := ⟨newton x,exercise_7_6_9_a x.property⟩
theorem exercise_7_6_9_b : Contraction rootStep := by
  refine ⟨1/2,by norm_num,fun x y => ?_⟩
  have i := show 1 ≤ x.val from x.property
  have j := show 1 ≤ y.val from y.property
  have p : 0 < x.val := by linarith
  have q : 0 < y.val := by linarith
  have a : 1 ≤ x.val*y.val := one_le_mul_of_one_le_of_one_le i j
  have e : newton x.val - newton y.val = (1/2-1/(x.val*y.val))*(x.val-y.val) := by
    unfold newton; field_simp; ring
  change dist (newton x.val) (newton y.val) ≤ 1/2 * dist x.val y.val
  rw [Real.dist_eq,Real.dist_eq,e,abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (by
    constructor <;> linarith [div_le_one_of_le₀ a (mul_pos p q).le,
      one_div_pos.mpr (mul_pos p q)])) (abs_nonneg _)
abbrev NewtonContraction := exercise_7_6_9_b -- 300:30-30 Factoring the change in the update yields a one-half Lipschitz bound.

theorem exercise_7_6_9_c : (∃! x, rootStep x = x) ∧
    (∀ x, rootStep x = x ↔ x.val = Real.sqrt 2) ∧
    ∀ x, SeqLim (fun n => (rootStep^[n] x).val) (Real.sqrt 2) := by
  letI : Nonempty (Ici (1:ℝ)) := ⟨⟨1,le_rfl⟩⟩
  letI : CompleteSpace (Ici (1:ℝ)) := proposition_7_4_6 isClosed_Ici
  have k := theorem_7_6_2 exercise_7_6_9_b
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  let r : Ici (1:ℝ) := ⟨Real.sqrt 2,by
    change 1 ≤ Real.sqrt 2; nlinarith [Real.sqrt_nonneg 2]⟩
  have e : rootStep r = r := Subtype.ext (by simp [rootStep,newton,r,s])
  refine ⟨k,fun x => ⟨fun i => congrArg Subtype.val (k.unique i e),
    fun i => (show x = r from Subtype.ext i).symm ▸ e⟩,fun x => ?_⟩
  obtain ⟨p,i,t⟩ := p297_l17 exercise_7_6_9_b x
  rw [k.unique i e] at t
  exact (continuous_subtype_val.tendsto r).comp t
abbrev NewtonLimitAndUniqueness := exercise_7_6_9_c -- 300:31-36 The ray is complete and every orbit tends to the unique fixed point, the positive square root of two.

end Lebl.BasicAnalysis1.Chapter07
