import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Rectangles
import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Cotangent
import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Meromorphic
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Set Filter Complex Chapter02 Chapter03 Chapter04 Chapter05
open scoped Real
open scoped Topology Classical
variable {z w : ℂ} {n : ℕ}

def numerator (w : ℂ) := (π : ℂ)*cos (π*w)
def denominator (z w : ℂ) := sine w * (w^2-z^2)
def kernel (z : ℂ) := numerator / denominator z
def cotIntegral (n : ℕ) (z : ℂ) := rectangle (n+1/2) n (kernel z)
def strip (n : ℕ) := {w : ℂ | |w.re| < (n:ℝ)+1}
def grid (n : ℕ) := (Finset.Icc (-(n:ℤ)) n).image ((↑) : ℤ → ℂ)

lemma kernelEq (z w : ℂ) : kernel z w = π*cot (π*w)/(w^2-z^2) := by
  simp only [kernel,Pi.div_apply,numerator,denominator,sine,cot,div_eq_mul_inv,mul_inv_rev]
  ring

lemma numAna (w : ℂ) : AnalyticAt ℂ numerator w := by
  unfold numerator; fun_prop

lemma denD (z w : ℂ) : HasDerivAt (denominator z)
    (numerator w * (w^2-z^2) + sine w * (2*w)) w := by
  simpa [numerator,denominator,Pi.mul_def] using!
    (sineD w).mul (((hasDerivAt_id' w).pow 2).sub_const (z^2))

lemma denZero (e : denominator z w = 0) (d : deriv (denominator z) w ≠ 0) :
    SimpleZero (denominator z) w := by
  have a := Differentiable.analyticAt (fun x => (denD z x).differentiableAt) w
  exact ⟨one_pos,a,by simpa using a.analyticOrderAt_eq_one_of_zero_deriv_ne_zero e d⟩

lemma denAtMoving (hz : z ∈ integerComplement) (e : w = z ∨ w = -z) :
    SimpleZero (denominator z) w := by
  have q := sq_eq_sq_iff_eq_or_eq_neg.mpr e
  have b : w ≠ 0 := fun h => integerComplement.ne_zero hz
    (by simpa [h] using q.symm)
  have t : sine w ≠ 0 := by
    rcases e with rfl|rfl
    · exact sin_pi_mul_ne_zero hz
    simpa [sine] using sin_pi_mul_ne_zero hz
  apply denZero (by simp [denominator,q])
  rw [(denD _ _).deriv,q,sub_self,mul_zero,zero_add]
  exact mul_ne_zero t (mul_ne_zero two_ne_zero b)

lemma movingResidues (hz : z ∈ integerComplement) :
    Res (kernel z) z + Res (kernel z) (-z) = π*cot (π*z)/z := by
  have v := integerComplement.ne_zero hz
  have w := sin_pi_mul_ne_zero hz
  rw [kernel,proposition_5_3_5 (numAna z) (denAtMoving hz (.inl rfl)),
    proposition_5_3_5 (numAna (-z)) (denAtMoving hz (.inr rfl)),
    (denD _ _).deriv,(denD _ _).deriv]
  simp only [numerator,sine,cot,neg_sq,sub_self,mul_zero,zero_add,mul_neg,sin_neg,cos_neg]
  field_simp; ring

lemma fixedResidue (hz : z ∈ integerComplement) (i : ℤ) :
    Res (kernel z) i = 1/((i:ℂ)^2-z^2) := by
  have v : sine i = 0 := (p203_l05 i).1.mpr ⟨i,rfl⟩
  have b : numerator i ≠ 0 := by
    simpa [numerator,(sineD _).deriv] using simpleDeriv ((p203_l05 _).2 v)
  have q := sub_ne_zero.mpr (integerComplement_pow_two_ne_pow_two hz i).symm
  have E : deriv (denominator z) i = numerator i * ((i:ℂ)^2-z^2) := by
    rw [(denD _ _).deriv,v,zero_mul,add_zero]
  have d : SimpleZero (denominator z) i :=
    denZero (by simp [denominator,v]) (by rw [E]; exact mul_ne_zero b q)
  rw [kernel,proposition_5_3_5 (numAna _) d,E]; field_simp

lemma gridSum (hz : z ∈ integerComplement) (n : ℕ) :
    ∑ w ∈ grid n, Res (kernel z) w = -(cotPrefix n z)/z := by
  let F := fun i : ℤ => 1/((i:ℂ)^2-z^2)
  have e : F.Even := by intro i; simp [F]
  rw [grid,Finset.sum_image (Int.cast_injective (α := ℂ)).injOn]
  simp_rw [fixedResidue hz]
  change (∑ i ∈ Finset.Icc (-(n:ℤ)) n, F i) = _
  rw [Finset.sum_Icc_of_even_eq_range e,Finset.sum_range_succ',two_smul]
  have v := integerComplement.ne_zero hz
  have B (i : ℕ) : F ↑(i+1) = -(fraction i z)/(2*z) := by
    have t : z^2 - (i+1:ℂ)^2 ≠ 0 := by
      simpa using sub_ne_zero.mpr (integerComplement_pow_two_ne_pow_two hz ((i:ℤ)+1))
    simp only [F,Int.cast_natCast,Nat.cast_add,Nat.cast_one,fraction,Int.cast_add,Int.cast_one]
    rw [← neg_sub (z^2),div_neg]
    field_simp
  simp_rw [B]
  rw [← Finset.sum_div,Finset.sum_neg_distrib,cotPrefix]
  simp only [F,Int.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_sub,div_neg]
  field_simp; ring

lemma gridInside (h : 0 < n) : ∀ w ∈ grid n, inside (n+1/2) n w := by
  intro w hw
  obtain ⟨i,r,rfl⟩ := Finset.mem_image.mp hw
  have l : |(i:ℝ)| ≤ n := by exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp r)
  simp [inside,h]
  linarith

lemma inGrid (e : sine w = 0) (hw : w ∈ strip n) : w ∈ grid n := by
  obtain ⟨i,rfl⟩ := (p203_l05 _).1.mp e
  have h : |(i:ℝ)| < (n:ℝ)+1 := by simpa [strip] using hw
  have l : |i| < (n:ℤ)+1 := by exact_mod_cast h
  exact Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr (abs_le.mp (by omega : |i| ≤ n)),rfl⟩

lemma kernelHolo (hw : w ∈ strip n) (u : w ∉ grid n) (s : w ≠ z) (t : w ≠ -z) :
    DifferentiableAt ℂ (kernel z) w :=
  (numAna w).differentiableAt.div (denD z w).differentiableAt
    (mul_ne_zero (fun e => u (inGrid e hw))
      (sub_ne_zero.mpr (mt sq_eq_sq_iff_eq_or_eq_neg.mp (not_or.mpr ⟨s,t⟩))))

lemma boxResidues (h : 0 < n) (S : Finset ℂ) (V : Set ℂ) (o : IsOpen V)
    (t : ∀ w ∉ V, outside (n+1/2) n w) (j : ∀ w ∈ S, inside (n+1/2) n w)
    (d : Holomorphic (kernel z) (V \ ↑S)) :
    cotIntegral n z = τ * ∑ w ∈ S, Res (kernel z) w := by
  have v : (0:ℝ) < n := by exact_mod_cast h
  have u : (0:ℝ) < n+1/2 := by positivity
  obtain ⟨A,c,m,e⟩ := rectangleChain u v
  have k : (S : Set ℂ) ⊆ V := by
    intro w hw
    by_contra l
    exact (t w l).elim (j w hw).1.not_gt (j w hw).2.not_gt
  have a : NullIn A V := by
    intro w hw
    rw [Winding,definition_4_1_1,e,outerPole u v (t w hw),mul_zero]
  have b : trace A ⊆ V \ ↑S := by
    intro w hw
    exact ⟨by_contra fun l => awayRim (.inr (t w l)) (m hw),
      fun l => awayRim (.inl (j w l)) (m hw)⟩
  have r := theorem_5_3_2 S o (subset_univ _) k c a b d
  rw [e] at r
  have E (w) (hw : w ∈ S) : Winding A w = 1 := by
    rw [Winding,definition_4_1_1,e,innerPole u v (j w hw),inv_mul_cancel₀ tau_ne]
  rw [← mul_inv_cancel_left₀ tau_ne (cotIntegral n z),cotIntegral,r]
  exact congrArg (τ * ·) (Finset.sum_congr rfl fun w hw => by rw [E w hw,one_mul])

theorem exercise_8_2_6_a_counterexample :
    I ∈ integerComplement ∧ Edge (corner (1+1/2) 1) (corner (-(1+1/2)) 1) (1/2) = I ∧
      SimplePole (kernel I) I := by
  have v : I ∈ integerComplement := by
    rintro ⟨i,e⟩
    simpa using congrArg im e
  refine ⟨v,by apply Complex.ext <;> norm_num [Edge,definition_3_1_12,corner],?_⟩
  apply ratioPole (numAna I) _ (denAtMoving v (.inl rfl))
  rw [numerator,cos_mul_I,← ofReal_cosh]
  exact mul_ne_zero piNZ (ofReal_ne_zero.mpr (Real.cosh_pos _).ne')
abbrev PoleOnUpperEdge := exercise_8_2_6_a_counterexample

theorem exercise_8_2_6_a_corrected (h : 0 < n) (hz : z ∈ integerComplement)
    (s : inside (n+1/2) n z ∨ outside (n+1/2) n z) :
    cotIntegral n z = τ * (((if inside (n+1/2) n z then π*cot (π*z) else 0)
      - cotPrefix n z)/z) := by
  have o : IsOpen (strip n) := isOpen_lt continuous_re.abs continuous_const
  have t (w : ℂ) (v : w ∉ strip n) : outside (n+1/2) n w :=
    Or.inl (by unfold strip at v; simp only [mem_setOf_eq,not_lt] at v; linarith)
  have j := gridInside h
  rcases s with k|k
  · have u : inside (n+1/2) n (-z) := by simpa [inside] using k
    have q : z ≠ -z := fun e => integerComplement.ne_zero hz (by linear_combination e/2)
    have r : z ∉ grid n := fun v => by
      obtain ⟨i,_,e⟩ := Finset.mem_image.mp v
      exact hz ⟨i,e⟩
    have l : -z ∉ grid n := fun v => by
      obtain ⟨i,_,e⟩ := Finset.mem_image.mp v
      exact hz ⟨-i,by rw [Int.cast_neg,e,neg_neg]⟩
    let A := insert z (insert (-z) (grid n))
    have i : ∀ w ∈ A, inside (n+1/2) n w := by
      intro w hw
      simp only [A,Finset.mem_insert] at hw
      rcases hw with rfl|rfl|hw
      · exact k
      · exact u
      exact j _ hw
    have D : Holomorphic (kernel z) (strip n \ ↑A) := by
      rintro w ⟨hw,b⟩
      simp only [A,Finset.mem_coe,Finset.mem_insert,not_or] at b
      exact kernelHolo hw b.2.2 b.1 b.2.1
    rw [boxResidues h A _ o t i D,if_pos k]
    unfold A
    rw [Finset.sum_insert (by simp [r,q]),Finset.sum_insert l,← add_assoc,movingResidues hz,gridSum hz]
    ring
  have l : outside (n+1/2) n (-z) := by simpa [outside] using k
  have m : ¬ inside (n+1/2) n z := fun i => k.elim i.1.not_gt i.2.not_gt
  let V := strip n \ {z,-z}
  have O : IsOpen V := o.sdiff ((finite_singleton (-z)).insert z).isClosed
  have b (w : ℂ) (v : w ∉ V) : outside (n+1/2) n w := by
    by_cases a : w ∈ strip n
    · have e : w ∈ ({z,-z} : Set ℂ) := by_contra fun q => v ⟨a,q⟩
      rcases e with rfl|rfl
      · exact k
      exact l
    exact t w a
  have D : Holomorphic (kernel z) (V \ ↑(grid n)) := fun w hw =>
    kernelHolo hw.1.1 hw.2 (fun e => hw.1.2 (.inl e)) (fun e => hw.1.2 (.inr e))
  rw [boxResidues h _ _ O b j D,if_neg m,zero_sub,gridSum hz]
abbrev RectangularCotangentResidues := @exercise_8_2_6_a_corrected

theorem exercise_8_2_6_b (hz : z ∈ integerComplement) :
    Tendsto (fun n => cotIntegral n z) atTop (𝓝 0) := by
  have t := (exercise_8_2_6_c.1 _ (singleton_subset_iff.mpr hz) isCompact_singleton).tendsto_at
    (mem_singleton z)
  have l := ((t.const_sub (π*cot (π*z))).div_const z).const_mul τ
  rw [sub_self,zero_div,mul_zero] at l
  apply l.congr'
  obtain ⟨N,b⟩ := exists_nat_gt ‖z‖
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn p
  have w : ‖z‖ < n := b.trans_le (by exact_mod_cast hn)
  have i : inside (n+1/2) n z := ⟨by linarith [abs_re_le_norm z],(abs_im_le_norm _).trans_lt w⟩
  exact (by rw [exercise_8_2_6_a_corrected p hz (.inl i),if_pos i])
abbrev ExpandingRectangleLimit := @exercise_8_2_6_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
