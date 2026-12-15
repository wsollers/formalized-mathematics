import Zorich.MathematicalAnalysis1.Chapter08.Contact
import Mathlib.Analysis.InnerProductSpace.Orientation

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Metric Module Real
open scoped RealInnerProductSpace ContDiff
variable {n k : ℕ}

-- 562:47-57 The free index j specifies columns. Hⱼ is their squared Euclidean length, including the possibility of zero.
def p562_l47 (H : Fin n → ℝ) := {A : Matrix (Fin n) (Fin n) ℝ | ∀ j, ∑ i, (A i j)^2=H j}

-- 563:4-5 Two equal nonzero columns give minimum zero, and their two rows have dot product two.
theorem exercise_8_7_9_a_obstruction : let A := !![(1:ℝ),1;1,1]
    A∈p562_l47 (fun _ => 2) ∧ IsMinOn (fun B : Matrix (Fin 2) (Fin 2) ℝ => B.det^2) (p562_l47 (fun _ => 2)) A ∧ (∑ i, A 0 i*A 1 i)≠0 := by
  intro A;refine ⟨fun j => ?_,fun B _ => ?_,?_⟩
  · fin_cases j <;> norm_num [A,Fin.sum_univ_two]
  · simpa [A,Matrix.det_fin_two] using sq_nonneg B.det
  · norm_num [A,Fin.sum_univ_two]

-- 563:6-10 The determinant square equals the Gram determinant for either row or column order.
theorem exercise_8_7_9_b_gram (A : Matrix (Fin n) (Fin n) ℝ) : A.det^2=(A*A.transpose).det ∧ A.det^2=(A.transpose*A).det := by simp [Matrix.det_mul,sq]

-- 563:11-30 Hadamard inequality for arbitrary real matrices, obtained from the Euclidean volume estimate in an orthonormal basis.
theorem exercise_8_7_9_c (A : Matrix (Fin n) (Fin n) ℝ) : A.det^2 ≤ ∏ j, ∑ i, (A i j)^2 := by
  letI : Fact (finrank ℝ (Point n)=n) := ⟨by simp [Point]⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → Point n := fun j => WithLp.toLp 2 (fun i => A i j)
  have e : b.toBasis.toMatrix v=A := by ext i j; rfl
  have h := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust' b v,Basis.det_apply,e] at h
  have r := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,← Finset.prod_pow] at r
  simpa only [EuclideanSpace.real_norm_sq_eq,v,WithLp.ofLp_toLp] using r

-- 563:6-10 For every nonnegative H the diagonal square-root matrix attains the upper bound, even with zero entries.
theorem exercise_8_7_9_b (H : Fin n → ℝ) (h : ∀ i, 0≤H i) : IsGreatest ((fun A : Matrix (Fin n) (Fin n) ℝ => A.det^2) '' p562_l47 H) (∏ i,H i) := by
  let B := Matrix.diagonal (fun i => √(H i))
  have b : B ∈ p562_l47 H := by
    intro j;rw [Finset.sum_eq_single j];simp [B,sq_sqrt (h j)]
    · intro i _ k;simp [B,Matrix.diagonal_apply_ne _ k]
    · simp
  refine ⟨⟨B,b,?_⟩,?_⟩
  · dsimp only [B]; rw [Matrix.det_diagonal,← Finset.prod_pow];simp [sq_sqrt,h]
  · rintro _ ⟨A,a,rfl⟩;exact (exercise_8_7_9_c A).trans_eq (Finset.prod_congr rfl (fun j _ => a j))

-- 563:4-5 Even at a maximum two orthogonal columns of unequal lengths need not give orthogonal rows.
theorem exercise_8_7_9_a_max : let A := !![(1:ℝ),2;1,-2]
    A∈p562_l47 ![2,8] ∧ IsMaxOn (fun B : Matrix (Fin 2) (Fin 2) ℝ => B.det^2) (p562_l47 ![2,8]) A ∧ (∑ i, A 0 i*A 1 i)≠0 := by
  intro A;refine ⟨fun j => ?_,fun B b => ?_,?_⟩
  · fin_cases j <;> norm_num [A,Fin.sum_univ_two]
  · have k := (exercise_8_7_9_b ![2,8] (by intro i;fin_cases i <;> norm_num)).2 (mem_image_of_mem (fun B : Matrix (Fin 2) (Fin 2) ℝ => B.det^2) b)
    convert! k using 1 <;> norm_num [A,Matrix.det_fin_two,Fin.prod_univ_two]
  · norm_num [A,Fin.sum_univ_two]

-- 563:31-31 The volume of a parallelepiped is bounded by that of the rectangular box with equal edge lengths. Orthogonal edges attain the bound.
theorem exercise_8_7_9_d (o : Orientation ℝ (Point n) (Fin n)) [Fact (finrank ℝ (Point n)=n)] (v : Fin n → Point n) :
    |o.volumeForm v| ≤ ∏ i, ‖v i‖ ∧ ((Pairwise fun i j => ⟪v i,v j⟫=0) → |o.volumeForm v|=∏ i, ‖v i‖) :=
  ⟨o.abs_volumeForm_apply_le v,fun h => o.abs_volumeForm_apply_of_pairwise_orthogonal h⟩

-- 563:32-33 Plane sections of the levels are v²−3u²=c−3, a crossing at the stationary value separating the two types of hyperbola.
theorem exercise_8_7_10_a (u v c : ℝ) : (2+u)^2-(1+2*u)^2+v^2=c ↔ v^2-3*u^2=c-3 := by rw [(p555_l45 u v).1];constructor <;> intro <;> linarith

-- 563:34-35 In the two-dimensional drawing the line has two intersections below the maximum, one at contact and none above, since u²=(3−c)/3.
theorem exercise_8_7_10_b (u c : ℝ) : (2+u)^2-(1+2*u)^2=c ↔ u^2=(3-c)/3 := by constructor <;> intro <;> nlinarith

-- 563:36-38 Yes. Along each interface curve through the crossing, travel time stationarity equates tangential components of the two unit rays divided by speed.
theorem exercise_8_7_11 (A B v : Point n) (γ : ℝ → Point n) (u w : ℝ) (hu : 0<u) (hw : 0<w) (a : γ 0≠A) (b : B≠γ 0)
    (h : HasDerivAt γ v 0) (k : IsLocalMin (fun t => ‖γ t-A‖/u+‖B-γ t‖/w) 0) :
    ⟪γ 0-A,v⟫ / ‖γ 0-A‖ / u = ⟪B-γ 0,v⟫ / ‖B-γ 0‖ / w := by
  have d := ((h.sub_const A).norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr a)))).div_const u
  have e := ((h.const_sub B).norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr b)))).div_const w
  have l := d.add e
  simp only [Real.sqrt_sq (norm_nonneg _),inner_neg_right] at l
  have r := k.hasDerivAt_eq_zero l
  have g : ‖γ 0-A‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr a)
  have j : ‖B-γ 0‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr b)
  field_simp at r ⊢;linarith

-- 563:39-43 For positive mass, zero acceleration under force −∇U is equivalent to a critical point of U.
theorem exercise_8_7_12_a (m : ℝ) (h : 0<m) (U : Point n → ℝ) (x a : Point n) (k : m • a= -gradient U x) : a=0 ↔ gradient U x=0 := by
  have l := congrArg (fun v => v=(0:Point n)) k
  simpa [h.ne'] using (iff_of_eq l)

-- 563:39-43 A state with conserved energy below a barrier cannot reach that potential when kinetic energy is nonnegative.
theorem exercise_8_7_12_a_energy (U barrier m v e : ℝ) (h : 0<m) (k : e=U+m*v^2/2) (d : e<barrier) : U<barrier := by nlinarith [mul_nonneg h.le (sq_nonneg v)]

-- 563:39-43 A strict well has a uniform energy barrier on each sufficiently small sphere.
-- Low-energy initial data in the ball stay there: any exit would pass through the minimizing sphere level.
theorem exercise_8_7_12_a_well (U : Point n → ℝ) (x : Point n) (c : Continuous U) (r m : ℝ) (p : 0<r) (h : 0<m)
    (b : (sphere x r).Nonempty) (k : ∀ y ∈ sphere x r, U x < U y) :
    ∃ W ∈ 𝓝 (x,(0:ℝ)), ∀ q : ℝ → Point n, ∀ v : ℝ → ℝ, Continuous q → (q 0,v 0) ∈ W →
      (∀ t : ℝ, 0≤t → U (q 0)+m*(v 0)^2/2 = U (q t)+m*(v t)^2/2) → ∀ t : ℝ, 0≤t → q t ∈ ball x r := by
  obtain ⟨y,hy,l⟩ := (isCompact_sphere x r).exists_isMinOn b c.continuousOn
  let H := fun z : Point n × ℝ => U z.1+m*z.2^2/2
  have hc : Continuous H := by unfold H; fun_prop
  have gap : H (x,0) < U y := by simpa [H] using k y hy
  refine ⟨{z | z.1 ∈ ball x r} ∩ {z | H z < U y},inter_mem
    (continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds _ p))
    (hc.continuousAt.preimage_mem_nhds (gt_mem_nhds gap)),?_⟩
  intro q v cq z energy t ht
  by_contra e
  have d : Continuous (fun s => dist (q s) x) := cq.dist continuous_const
  obtain ⟨s,hs,g⟩ := intermediate_value_Icc ht d.continuousOn
    (show r ∈ Icc (dist (q 0) x) (dist (q t) x) from ⟨(mem_ball.mp z.1).le,le_of_not_gt e⟩)
  exact not_lt_of_ge (l (mem_sphere.mpr g)) (exercise_8_7_12_a_energy _ _ _ _ _ h (energy s hs.1) z.2)

-- 563:39-43 For U=(y²−x²)/2 the unit-mass x-mode x=ε exp t, y=0 has arbitrarily small initial position and speed but escapes to 1. U takes both signs near zero.
theorem exercise_8_7_12_a_obstruction (δ : ℝ) (h : 0<δ) : ∃ ε T : ℝ, 0<ε ∧ ε<δ ∧ 0<T ∧ ε*exp 0=ε ∧ ε*exp T=1 ∧
    (∀ t, HasDerivAt (fun t => ε*exp t) (ε*exp t) t) ∧ (0-ε^2)/2<0 ∧ 0<(ε^2-0)/2 := by
  let ε := min (δ/2) (1/2)
  have p : 0<ε := by unfold ε;positivity
  have q : ε<1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨ε,log (ε⁻¹),p,(min_le_left _ _).trans_lt (by linarith),log_pos (one_lt_inv₀ p |>.mpr q),by simp,?_,fun t => (hasDerivAt_exp t).const_mul ε,?_,?_⟩
  · rw [exp_log (inv_pos.mpr p),mul_inv_cancel₀ p.ne']
  · nlinarith
  · nlinarith

-- 563:44-49 Constrained stationary potential is exactly force balance with a reaction annihilating every tangent displacement; a constrained extremum is sufficient but not required.
theorem exercise_8_7_12_b (P : Point n) (S : Set (Point n)) : (∃ R : Point n, -P+R=0 ∧ ∀ v∈S, ⟪R,v⟫=0) ↔ ∀ v∈S, ⟪P,v⟫=0 := by
  constructor
  · rintro ⟨R,h,k⟩;rw [show P=R by simpa using (neg_add_eq_zero.mp h)];exact k
  · exact fun k => ⟨P,neg_add_cancel _,k⟩

-- 563:50-52 For unit normals, the multipliers are signed components of the reaction. Each individual reaction has magnitude |λᵢ|, not in general the magnitude of the total reaction.
theorem exercise_8_7_12_c (N : Fin n → Point k) (l : Fin n → ℝ) (h : ∀ i, ‖N i‖=1) (P : Point k) :
    (-P+∑ i,l i • N i=0 ↔ P=∑ i,l i • N i) ∧ ∀ i, ‖l i • N i‖=|l i| := by
  exact ⟨by rw [neg_add_eq_zero],fun i => by simp [norm_smul,h]⟩

-- 563:53-56 Dividing by a nonzero gradient length preserves the level. At a zero the derivative scales by that length alone; only continuity of the denominator is needed.
theorem exercise_8_7_12_c_normalize (F g : ℝ → ℝ) (x d : ℝ) (h : HasDerivAt F d x) (e : F x=0) (c : ContinuousAt g x) (p : g x≠0) :
    (∀ᶠ y in 𝓝 x, F y/g y=0 ↔ F y=0) ∧ HasDerivAt (fun y => F y/g y) (d/g x) x := by
  refine ⟨(c.eventually_ne p).mono fun y k => by simp [div_eq_zero_iff,k],?_⟩
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  convert! h.div (c.tendsto.mono_left nhdsWithin_le_nhds) p using 1
  ext t;simp [slope_def_field,e];ring

-- 563:53-56 At a regular zero the scaled partials form a unit vector. Restrict the continuous denominator to each axis.
theorem p563_l53 (F : Point n → ℝ) (x : Point n) (h : DifferentiableAt ℝ F x) (z : F x=0)
    (g : ContinuousAt (gradient F) x) (j : gradient F x≠0) :
    let H := fun y => F y/‖gradient F y‖
    (∀ᶠ y in 𝓝 x, H y=0 ↔ F y=0) ∧ ‖‖gradient F x‖⁻¹ • gradient F x‖=1 ∧
      ∀ i, HasLineDerivAt ℝ H ((‖gradient F x‖⁻¹ • gradient F x) i) x (p447_l32 i) := by
  intro H
  have u := norm_ne_zero_iff.mpr j
  refine ⟨(g.norm.eventually_ne u).mono fun y e => by simp [H,div_eq_zero_iff,e],norm_smul_inv_norm j,?_⟩
  intro i
  let c := chord x (p447_l32 i)
  have e : c 0=x := by simp [c,chord]
  have d : HasDerivAt (F ∘ c) (gradient F x i) 0 := by
    rw [p465_l39 h.hasFDerivAt];exact (proposition_8_2_2 (s:=univ) univ_mem h.hasFDerivAt.hasFDerivWithinAt).1 i
  have l := (exercise_8_7_12_c_normalize (F ∘ c) (fun t => ‖gradient F (c t)‖) 0 _ d (by simp [e,z])
    ((show ContinuousAt (gradient F) (c 0) by rwa [e]).norm.comp (chord_deriv x (p447_l32 i) 0).continuousAt) (by rwa [e])).2
  simp only [e,div_eq_inv_mul] at l
  simpa [HasLineDerivAt,H,c,chord,div_eq_mul_inv,mul_comm,Function.comp_def] using l

-- 563:57-58 The mathematical content of the interpretation is zero virtual work on every feasible displacement.
theorem exercise_8_7_12_d (N : Fin n → Point k) (l : Fin n → ℝ) (v : Point k) (h : ∀ i, ⟪N i,v⟫=0) : ⟪∑ i,l i • N i,v⟫=0 := by simp [sum_inner,real_inner_smul_left,h]

abbrev UnitConstraintPartials := @p563_l53
abbrev PrescribedColumns := @p562_l47
abbrev ParallelMinimizer := @exercise_8_7_9_a_obstruction
abbrev GramDeterminant := @exercise_8_7_9_b_gram
abbrev ColumnHadamard := @exercise_8_7_9_c
abbrev MaximumSquaredDeterminant := @exercise_8_7_9_b
abbrev RowNonorthogonalMax := @exercise_8_7_9_a_max
abbrev ParallelepipedVolume := @exercise_8_7_9_d
abbrev SaddleSections := @exercise_8_7_10_a
abbrev TangentHyperbola := @exercise_8_7_10_b
abbrev SnellAcrossSurface := @exercise_8_7_11
abbrev EquilibriumCondition := @exercise_8_7_12_a
abbrev PotentialBarrier := @exercise_8_7_12_a_energy
abbrev EnergyWellConfinement := @exercise_8_7_12_a_well
abbrev UnstableSaddle := @exercise_8_7_12_a_obstruction
abbrev IdealConstraintEquilibrium := @exercise_8_7_12_b
abbrev ReactionComponents := @exercise_8_7_12_c
abbrev NormalizeConstraint := @exercise_8_7_12_c_normalize
abbrev VirtualWork := @exercise_8_7_12_d

end
end Zorich.MathematicalAnalysis1.Chapter08
