import Trench.IntroductionToRealAnalysis.Chapter04.Discrepancy
import Lebl.BasicAnalysis1.Chapter05.PowerTest

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02
open scoped Topology
variable {p q r : ℝ}

open Lebl.BasicAnalysis1.Chapter05 in
lemma integralPowerCriterion (p : ℝ) : seriesConv (fun n => 1/(n:ℝ)^p) ↔ 1 < p := by
  have h : 1 < p → seriesConv (fun n => 1/(n:ℝ)^p) := by
      intro t
      have d : AntitoneOn (kernel p) (Ici 1) := by
        intro x hx y hy e
        have z : 0 < x := zero_lt_one.trans_le hx
        exact one_div_le_one_div_of_le (rpow_pos_of_pos z _) (rpow_le_rpow z.le e (by linarith))
      have s := (theorem_4_3_10 (f := kernel p) 1 (by simpa using d)
        (fun x hx => by unfold kernel; positivity)).1.mpr ⟨_,by simpa using upperPower t⟩
      rw [proposition_2_5_6 1]
      obtain ⟨v,hv⟩ := s
      refine ⟨v,?_⟩
      unfold OrderedSum definition_2_5_1 Lim
      unfold SampleSum at hv
      convert! hv using 1
      funext n; simp [prefixSum,Tail,definition_2_1_14,samples,kernel,add_comm]
  refine ⟨fun s => lt_of_not_ge fun t => harmonicFails (eventualCompare ?_ s),h⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have e : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact ⟨by positivity,one_div_le_one_div_of_le (by positivity)
    ((rpow_le_rpow_of_exponent_le e t).trans_eq (rpow_one _))⟩

def shifted (p q : ℝ) (n : ℕ) := 1/(((n:ℝ)+1)^p*(n-1)^q)
def sixthSine (p q : ℝ) (n : ℕ) := (2+sin (n*π/6))*shifted p q n

-- @219:37-69 SixthAngleComparisonExtremes
theorem example_4_3_9 (p q : ℝ) :
    Extremes (sixthSine p q / (fun n : ℕ => 1/(n:ℝ)^(p+q))) 3 1 ∧
    (seriesConv (sixthSine p q) ↔ 1 < p+q) := by
  let w := fun n : ℕ => 1/(n:ℝ)^(p+q)
  have e : Lim (shifted p q / w) 1 := by
    have h := ((invN.const_add 1).rpow_const (p := p) (.inl (by norm_num))).mul
      ((invN.const_sub 1).rpow_const (p := q) (.inl (by norm_num)))
    norm_num at h
    apply (show Lim (fun n : ℕ => ((1+1/(n:ℝ))^p*(1-1/n)^q)⁻¹) 1 by
      simpa using h.inv₀ one_ne_zero).congr'
    filter_upwards [eventually_gt_atTop 1] with n hn
    have v : 1 < (n:ℝ) := by exact_mod_cast hn
    have u : 0 < 1-1/(n:ℝ) := sub_pos.mpr (by simpa using one_div_lt_one_div_of_lt one_pos v)
    rw [Pi.div_apply,shifted,show (n:ℝ)+1 = (1+1/n)*n by field_simp <;> ring,
      show (n:ℝ)-1 = (1-1/n)*n by field_simp <;> ring,
      mul_rpow (by positivity) (by positivity),mul_rpow u.le (by positivity)]
    unfold w; rw [rpow_add (by positivity)]; field_simp
  let v := fun n : ℕ => 2+sin (n*π/6)
  have t := periodicTimes (d := 12) (by decide) v e (by
    intro j n; unfold v; rw [show ((↑(12*n+j:ℕ):ℝ)*π/6) = j*π/6+n*(2*π) by push_cast; ring,sin_add_nat_mul_two_pi])
  have a : v 3 = 3 := by norm_num [v,show (3:ℝ)*π/6 = π/2 by ring]
  have b : v 9 = 1 := by norm_num [v,show (9:ℝ)*π/6 = π/2+π by ring,sin_add_pi]
  have l := extremes t 3 9
    (by intro i; apply EReal.coe_le_coe_iff.mpr; change v _ ≤ v 3; rw [a]; unfold v; linarith [sin_le_one (i.val*π/6)])
    (by intro i; apply EReal.coe_le_coe_iff.mpr; change v 9 ≤ v _; rw [b]; unfold v; linarith [neg_one_le_sin (i.val*π/6)])
  have z : Extremes (sixthSine p q / w) 3 1 := by
    rw [show sixthSine p q / w = fun n => (shifted p q / w) n*v n by
      ext n; simp [sixthSine,v,mul_div_assoc,mul_comm]]
    norm_num [a,b] at l; exact l
  have d : ∀ᶠ i in atTop, 0 ≤ sixthSine p q i ∧ 0 < w i := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have y : 1 < (n:ℝ) := by exact_mod_cast hn
    have k : 0 < 2+sin (n*π/6) := by linarith [neg_one_le_sin (n*π/6)]
    unfold sixthSine shifted w; constructor <;> positivity
  refine ⟨z,?_⟩
  rw [← integralPowerCriterion]
  exact ⟨fun u => by_contra fun h => theorem_4_3_11_b d (by rw [z.2]; norm_num) h u,
    theorem_4_3_11_a d (by rw [z.1]; exact EReal.coe_lt_top (3:ℝ))⟩

def quarterWeight (r : ℝ) (n : ℕ) := (2+sin (n*π/2))*r^n

-- @221:52-82 QuarterAngleSuccessiveRatios
theorem example_4_3_11 (h : 0 < r) :
    Table (ratio (quarterWeight r)) ![↑(3*r/2),↑(2*r/3),↑(r/2),↑(2*r)] ∧
    Extremes (ratio (quarterWeight r)) ↑(2*r) ↑(r/2) ∧
    (seriesConv (quarterWeight r) ↔ r < 1) := by
  have p (n : ℕ) : 0 < 2+sin (n*π/2) := by linarith [neg_one_le_sin (n*π/2)]
  let v : Fin 4 → EReal := ![↑(3*r/2),↑(2*r/3),↑(r/2),↑(2*r)]
  have e : Table (ratio (quarterWeight r)) v := by
    apply table (by decide)
    intro j
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    simp only [liftSeq,ratio,quarterWeight,abs_of_pos (mul_pos (p _) (pow_pos h _)),pow_succ,
      add_assoc (4*n),angleFour,sin_add_nat_mul_two_pi]
    fin_cases j <;> norm_num [v,show (3:ℝ)*π/2 = π/2+π by ring,
      show (4:ℝ)*π/2 = 2*π by ring,sin_add_pi] <;> (try simp only [pow_add]) <;> field_simp <;> ring
    rw [← EReal.coe_mul, mul_comm]
  refine ⟨e,extremes e 3 2 ?_ ?_,?_⟩
  · intro j; fin_cases j <;> apply EReal.coe_le_coe_iff.mpr <;> norm_num [v] <;> linarith
  · intro j; fin_cases j <;> apply EReal.coe_le_coe_iff.mpr <;> norm_num [v] <;> linarith
  rw [← abs_of_pos h,← (example_4_3_1 r).1, abs_of_pos h]
  constructor
  · apply eventualCompare
    filter_upwards with n
    unfold quarterWeight
    exact ⟨(pow_pos h n).le,le_mul_of_one_le_left (pow_pos h n).le (by linarith [p n,neg_one_le_sin (n*π/2)])⟩
  rintro ⟨s,t⟩
  apply eventualCompare _ ⟨_,scaleOrdered 3 t⟩
  filter_upwards with n
  unfold quarterWeight
  exact ⟨(mul_pos (p n) (pow_pos h n)).le,mul_le_mul_of_nonneg_right
    (by linarith [sin_le_one (n*π/2)]) (pow_pos h n).le⟩

def interlaced (a b : ℝ) (n : ℕ) : ℝ :=
  let m := n/2
  if n%2 = 0 then (m.factorial:ℝ)^2/(rising a (m+1)*rising b (m+1))
  else (m.factorial:ℝ)^2*idx m/(rising a (m+1)*rising b (m+2))

-- @224:56-108 AlternatingRaabeExtremes
theorem example_4_3_14 (a b : ℝ) (p : 0 < a) (q : a < b) :
    Extremes (forward (interlaced a b)) ↑(-2*a) ↑(-2*b) ∧
    (1/2 < a → seriesConv (interlaced a b)) ∧
    (b < 1/2 → Tendsto (prefixSum (interlaced a b)) atTop atTop) := by
  have r := p.trans q
  have u (i) : 0 < interlaced a b i := by
    simp only [interlaced,idx]; split <;> exact div_pos (by positivity)
      (mul_pos (risingPos p _) (risingPos r _))
  have e : Lim (forward (interlaced a b) ∘ odds) (-2*b) := by
    have t := (exercise_4_1_14_a 0 (show 0 < b+1 by linarith)).mul_const (-2*b)
    rw [one_mul] at t
    apply t.congr
    intro n
    simp only [Function.comp_apply,odds,forward,interlaced,
      show 2*n/2 = n by omega,show (2*n+1)/2 = n by omega,
      show (2*n)%2 = 0 by omega,show (2*n+1)%2 = 1 by omega,if_true,if_neg one_ne_zero,
      show rising b (n+2) = rising b (n+1)*(b+↑(n+1:ℕ)) from Finset.prod_range_succ _ _,idx]
    push_cast; field_simp [(risingPos p (n+1)).ne',(risingPos r (n+1)).ne',(risingPos r (n+2)).ne']; ring
  have o : Lim (forward (interlaced a b) ∘ evens) (-2*a) := by
    have t := (exercise_4_1_14_a (1/2) (show 0 < a+1 by linarith)).mul_const (-2*a)
    rw [one_mul] at t
    apply t.congr
    intro n
    simp only [Function.comp_apply,evens,forward,interlaced,
      show (2*n+1+1)/2 = n+1 by omega,show (2*n+1)/2 = n by omega,
      show (2*n+1+1)%2 = 0 by omega,show (2*n+1)%2 = 1 by omega,if_true,if_neg one_ne_zero,
      Nat.factorial_succ,idx,show rising a (n+2) = rising a (n+1)*(a+↑(n+1:ℕ)) from
        Finset.prod_range_succ _ _]
    push_cast; field_simp [(risingPos p (n+1)).ne',(risingPos r (n+1)).ne',(risingPos r (n+2)).ne']; ring
  have t := parity (x := forward (interlaced a b)) (EReal.tendsto_coe.mpr e) (EReal.tendsto_coe.mpr o)
  have l : ((-2*b:ℝ):EReal) ≤ ↑(-2*a) := EReal.coe_le_coe_iff.mpr (by linarith)
  rw [max_eq_right l,min_eq_left l] at t
  have k := theorem_4_3_16 (Eventually.of_forall u)
  rw [t.1,t.2] at k
  exact ⟨t,fun h => k.1 (by rw [← EReal.coe_one,← EReal.coe_neg]; exact EReal.coe_lt_coe_iff.mpr (by linarith)),
    fun h => k.2 (by rw [← EReal.coe_one,← EReal.coe_neg]; exact EReal.coe_lt_coe_iff.mpr (by linarith))⟩

def pairedSigns (n : ℕ) : ℝ := if n%4 < 2 then 1 else -1

-- @242:32-38 PairedSignsOverRoots
theorem exercise_4_3_27_a : Conditional (fun n => pairedSigns n/√(n:ℝ)) := by
  let s : ℕ → ℝ := fun n => if n%4 = 0 then 0 else if n%4 = 2 then 2 else 1
  have k (n : ℕ) : ∑ i ∈ Finset.range n, pairedSigns (i+1) = s (n+1)-s 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      unfold s pairedSigns
      split_ifs <;> first | omega | norm_num
  have m : Antitone (fun n : ℕ => 1/√(idx n)) := fun i j e =>
    one_div_le_one_div_of_le (sqrt_pos.mpr (idxPos _))
      (sqrt_le_sqrt (by unfold idx; exact add_le_add_left (Nat.cast_le.mpr e) _))
  have t : Lim (fun n => 1/√(idx n)) 0 := by
    simpa [idx,Lim,Function.comp_def] using rootInv.comp (tendsto_add_atTop_nat 1)
  have h := corollary_4_3_21 (a := fun n => pairedSigns (n+1)) m t
    (M := 1) (fun n => by rw [k]; unfold s; split_ifs <;> norm_num <;> omega)
  constructor
  · rw [proposition_2_5_6 1]
    obtain ⟨v,hv⟩ := h
    refine ⟨v,?_⟩
    unfold OrderedSum definition_2_5_1 Lim
    unfold Bruckner.ElementaryRealAnalysis.Chapter03.OrderedSum Bruckner.ElementaryRealAnalysis.Chapter03.definition_3_6 at hv
    convert! hv using 1
    funext n; simp [prefixSum,Tail,definition_2_1_14,idx,div_eq_mul_inv]
  intro z
  apply harmonicFails
  apply eventualCompare _ z
  filter_upwards [eventually_ge_atTop 1] with i hi
  have e : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  simp only [abs_div,show |pairedSigns i| = 1 by unfold pairedSigns; split <;> norm_num,
    abs_of_nonneg (sqrt_nonneg _)]
  exact ⟨by positivity,one_div_le_one_div_of_le (by positivity) (by
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) i),sqrt_nonneg (i:ℝ)])⟩

abbrev SixthAngleComparisonExtremes := @example_4_3_9 -- 219:37-69
abbrev QuarterAngleSuccessiveRatios := @example_4_3_11 -- 221:52-82
abbrev AlternatingRaabeExtremes := @example_4_3_14 -- 224:56-108
abbrev PairedSignsOverRoots := @exercise_4_3_27_a -- 242:32-38

end Trench.IntroductionToRealAnalysis.Chapter04
