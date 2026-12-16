import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.PlanarObstruction

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

/-- A change of weighted averages. U and V represent the pure second
derivatives u_yy and v_xx. The three errors come from the two tangential
derivatives of u, the tangential derivative of v_x and the scalar data. -/
theorem helper_strip_increment {t b U V A C D F B e : ℝ}
    (ht : |t| ≤ 1) (hv : |V| ≤ 2*B)
    (h : F = A + C)
    (hu : |U - t*D| ≤ e) (hd : |D - t*A| ≤ e)
    (hc : |C - t*V| ≤ e) (hf : |F - b| ≤ e) :
    t^2*b - 2*B*|t|^3 - 4*e ≤ U := by
  have h2 : |t^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ht
  have bd {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ e) : |x*y| ≤ e :=
    (abs_mul x y).le.trans ((mul_le_of_le_one_left (abs_nonneg _) hx).trans hy)
  have v : t^3*V ≤ |t|^3*(2*B) := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  linarith only [v,(abs_le.mp hu).1,(abs_le.mp (bd ht hd)).1,
    (abs_le.mp (bd h2 hc)).2,(abs_le.mp (bd h2 hf)).1,
    congrArg (fun x => t^2*x) h]
noncomputable abbrev TangentialAverageIncrement := @helper_strip_increment

/-- The three slopes a, -a, 0 and the scalar increments 1, 1, -2
reset both first derivatives after each block. -/
theorem helper_strip_blocks (U : ℕ → ℝ) {B e a : ℝ} (M : ℕ)
    (bound : ∀ i ≤ 3*M, |U i| ≤ B)
    (step : ∀ i < M,
      a^2 - 2*B*a^3 - 4*e ≤ U (3*i+1) - U (3*i) ∧
      a^2 - 2*B*a^3 - 4*e ≤ U (3*i+2) - U (3*i+1) ∧
      -4*e ≤ U (3*i+3) - U (3*i+2)) :
    M*(2*a^2 - 4*B*a^3 - 12*e) ≤ 2*B := by
  have aux (n : ℕ) (hn : n ≤ M) :
      n*(2*a^2 - 4*B*a^3 - 12*e) ≤ U (3*n) - U 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨p,q,r⟩ := step n hn
      rw [Nat.cast_succ, Nat.mul_succ]
      linarith [ih (by omega)]
  linarith [aux M le_rfl,(abs_le.mp (bound 0 (by omega))).1,
    (abs_le.mp (bound (3*M) le_rfl)).2]
noncomputable abbrev ThreeSlopeAverageBound := @helper_strip_blocks

theorem helper_strip_growth (n : ℕ) (hn : 0 < n) (B : ℝ)
    (h : ((n^3 : ℕ) : ℝ)*(2*(1/(n:ℝ))^2 - 4*B*(1/(n:ℝ))^3 -
      12*((1+B)/(12*(n:ℝ)^3))) ≤ 2*B) : 2*(n:ℝ) ≤ 1 + 7*B := by
  push_cast at h
  have he : (n:ℝ) ≠ 0 := by positivity
  have eq : (n:ℝ)^3*(2*(1/(n:ℝ))^2 - 4*B*(1/(n:ℝ))^3 -
      12*((1+B)/(12*(n:ℝ)^3))) = 2*n - 4*B - (1+B) := by
    field_simp
  rw [eq] at h
  linarith
noncomputable abbrev PlanarSecondDerivativeLowerBound := @helper_strip_growth

theorem helper_strip_obstruction (n : ℕ) (hn : 0 < n)
    (U : ℕ → ℝ) (B : ℝ) (bound : ∀ i ≤ 3*n^3, |U i| ≤ B)
    (step : ∀ i < n^3, ∀ (j : ℕ) (t b : ℝ),
      (j = 0 ∧ t = 1/(n:ℝ) ∧ b = 1) ∨ (j = 1 ∧ t = -(1/(n:ℝ)) ∧ b = 1) ∨
      (j = 2 ∧ t = 0 ∧ b = -2) →
      ∃ V A C D F : ℝ, let e := (1+B)/(12*(n:ℝ)^3)
      |V| ≤ 2*B ∧ F = A + C ∧
      |U (3*i+j+1) - U (3*i+j) - t*D| ≤ e ∧ |D - t*A| ≤ e ∧
      |C - t*V| ≤ e ∧ |F - b| ≤ e) :
    2*(n:ℝ) ≤ 1 + 7*B := by
  apply helper_strip_growth n hn
  apply helper_strip_blocks U _ bound
  intro i hi
  have ha : 0 ≤ 1/(n:ℝ) := by positivity
  have hl : 1/(n:ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (by exact_mod_cast hn) |>.trans (by norm_num)
  have k := step i hi
  obtain ⟨_,_,_,_,_,v,f,u,d,c,r⟩ := k 0 _ _ (.inl ⟨rfl,rfl,rfl⟩)
  have p := helper_strip_increment (by rwa [abs_of_nonneg ha] : |1/(n:ℝ)| ≤ 1) v f u d c r
  obtain ⟨_,_,_,_,_,v,f,u,d,c,r⟩ := k 1 _ _ (.inr (.inl ⟨rfl,rfl,rfl⟩))
  have q := helper_strip_increment (by rwa [abs_neg, abs_of_nonneg ha] : |-(1/(n:ℝ))| ≤ 1) v f u d c r
  obtain ⟨_,_,_,_,_,v,f,u,d,c,r⟩ := k 2 _ _ (.inr (.inr ⟨rfl,rfl,rfl⟩))
  have s := helper_strip_increment (by norm_num : |(0:ℝ)| ≤ 1) v f u d c r
  refine ⟨?_,?_,?_⟩
  · simpa [abs_of_nonneg ha] using p
  · simpa [abs_of_nonneg ha] using q
  · simpa using s
noncomputable abbrev PlanarStripObstruction := @helper_strip_obstruction

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
