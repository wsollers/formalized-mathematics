import Lebl.BasicAnalysis1.Chapter05.Fundamental
import Lebl.BasicAnalysis1.Chapter05.Steps
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Set Filter Real
open scoped Topology
variable {a b c x ε : ℝ} {f : ℝ → ℝ}

theorem balance (h : Continuous f) (a b c : ℝ) :
    area f a b = area f c b-area f c a :=
  everywhere h (primitiveD h c) a b

theorem p203_l13 :
    let f := fun x : ℝ => if x < 0 then (-1:ℝ) else 1
    ¬ ContinuousAt f 0 ∧ area f 0 = abs ∧ ¬ DifferentiableAt ℝ (area f 0) 0 := by
  intro f
  have h : area f 0 = abs := by
    funext t
    rcases le_total 0 t with e|e
    · simpa [abs_of_nonneg e] using (flat e 1 (f := f) fun _ i => if_neg (not_lt.mpr i.1.le)).2
    rw [(p188_l49 f 0 t).1,(flat e (-1) (f := f) fun _ i => if_pos i.2).2,abs_of_nonpos e]
    ring
  refine ⟨fun k => ?_,h,by rw [h]; exact not_differentiableAt_abs_zero⟩
  have i : Tendsto f (𝓝[<] 0) (𝓝 (-1)) := tendsto_const_nhds.congr'
    (by filter_upwards [self_mem_nhdsWithin] with t ht using (show f t = -1 from if_pos ht).symm)
  have t := tendsto_nhds_unique i k.continuousWithinAt
  norm_num [f] at t
abbrev JumpPrimitiveCorner := p203_l13

theorem p203_l19 :
    let g := fun x : ℝ => if x = 0 then (1:ℝ) else 0
    ¬ ContinuousAt g 0 ∧ area g 0 = (fun _ => 0) ∧ HasDerivAt (area g 0) 0 0 := by
  intro g
  have h : area g 0 = fun _ => 0 := by
    funext t
    rcases le_total 0 t with e|e
    · simpa using (flat e 0 (f := g) fun _ i => if_neg i.1.ne').2
    rw [(p188_l49 g 0 t).1,(flat e 0 (f := g) fun _ i => if_neg i.2.ne).2]; ring
  refine ⟨fun k => ?_,h,by rw [h]; exact hasDerivAt_const _ _⟩
  have i : Tendsto g (𝓝[≠] 0) (𝓝 0) := tendsto_const_nhds.congr'
    (by filter_upwards [self_mem_nhdsWithin] with t ht using (show g t = 0 from if_neg ht).symm)
  have t := tendsto_nhds_unique i k.continuousWithinAt
  norm_num [g] at t
abbrev DifferentiableDespiteSpike := p203_l19

def p203_l45 (x : ℝ) := 2/√π * area (fun t => exp (-(t^2))) 0 x
abbrev ErrorFunction := p203_l45
theorem p203_l52 : ErrorFunction 0 = 0 ∧
    ∀ x, HasDerivAt ErrorFunction (2/√π * exp (-(x^2))) x :=
  ⟨by simp [ErrorFunction,p203_l45,(point _ _).2],fun x =>
    (primitiveD (f := fun t => exp (-(t^2))) (by fun_prop) 0 x).const_mul _⟩
abbrev ErrorFunctionNormalization := p203_l52

theorem example_5_3_7 (F G : ℝ → ℝ)
    (u : ∀ x ≠ 0, F x = log |x| / x) (v : ∀ x ≠ 0, G x = log |x|) :
    G (-1) = G 1 ∧ ¬ ContinuousOn G (Icc (-1) 1) ∧ ¬ Bd F (-1) 1 ∧
    ¬ RI F (-1) 1 ∧ ¬ ContinuousOn F (Icc (-1) 1) := by
  have k (m : ℝ) : ∃ x ∈ Icc (-1:ℝ) 1, G x < m ∧ F x < m := by
    obtain ⟨x,i,j⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (min m 0)))).exists
    have hx : 0 < x := i
    obtain ⟨l,r⟩ := lt_min_iff.mp (show log x < min m 0 from j)
    have t : x < 1 := (log_lt_log_iff hx one_pos).mp (by simpa using r)
    refine ⟨x,⟨by linarith,t.le⟩,?_,?_⟩
    · rw [v x hx.ne',abs_of_pos hx]; exact l
    · rw [u x hx.ne',abs_of_pos hx]; exact lt_of_le_of_lt ((div_le_iff₀ hx).mpr (by nlinarith : log x ≤ log x * x)) l
  have e : (-1:ℝ) ≤ 1 := by norm_num
  have n : ¬ Bd F (-1) 1 := by
    rintro ⟨m,M,w⟩
    obtain ⟨x,i,_,j⟩ := k m
    exact j.not_ge (w x i).1
  refine ⟨by rw [v _ (by norm_num),v _ one_ne_zero]; simp,fun h => ?_,n,
    fun h => n h.2.1,fun h => n (compactBounds e h)⟩
  obtain ⟨m,M,w⟩ := compactBounds e h
  obtain ⟨x,i,j,_⟩ := k m
  exact j.not_ge (w x i).1
abbrev SingularLogSubstitutionFails := example_5_3_7

theorem exercise_5_3_1 (x : ℝ) :
    HasDerivAt (fun y => area (fun t => exp (t^2)) (-y) y) (2*exp (x^2)) x := by
  let f := fun t : ℝ => exp (t^2)
  have h : Continuous f := by unfold f; fun_prop
  change HasDerivAt (fun y => area f (-y) y) _ _
  rw [show (fun y => area f (-y) y) = (fun y => area f 0 y - area f 0 (-y)) from funext fun y => balance h _ _ 0]
  convert! (primitiveD h 0 x).sub ((primitiveD h 0 (-x)).comp x (hasDerivAt_id' x).neg) using 1
  simp [f]; ring
abbrev SymmetricMovingBounds := exercise_5_3_1

theorem exercise_5_3_2 (x : ℝ) :
    HasDerivAt (fun y => area (fun t => sin (t^2)) 0 (y^2)) (2*x*sin (x^4)) x := by
  convert! (primitiveD (f := fun t => sin (t^2)) (by fun_prop) 0 (x^2)).comp x
    ((hasDerivAt_id' x).fun_pow 2) using 1
  norm_num; ring_nf
abbrev SquareUpperLimit := exercise_5_3_2

def meanWindow (f : ℝ → ℝ) (ε x : ℝ) := area f (x-ε) (x+ε)/(2*ε)

theorem exercise_5_3_7_a (h : ContinuousOn f (Icc a b)) (i : 0 < ε) (k : a+ε < b-ε)
    (hx : x ∈ Icc (a+ε) (b-ε)) :
    HasDerivWithinAt (meanWindow f ε) ((f (x+ε)-f (x-ε))/(2*ε)) (Icc (a+ε) (b-ε)) x := by
  have l : MapsTo (fun y => y+ε) (Icc (a+ε) (b-ε)) (Icc a b) :=
    fun y hy => ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have r : MapsTo (fun y => y-ε) (Icc (a+ε) (b-ε)) (Icc a b) :=
    fun y hy => ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have e : a ≤ b := by linarith
  have w := exercise_5_3_4 h (left_mem_Icc.mpr e)
  have t := (w _ (l hx)).comp x ((hasDerivAt_id' x).add_const ε).hasDerivWithinAt l
  have s := (w _ (r hx)).comp x ((hasDerivAt_id' x).sub_const ε).hasDerivWithinAt r
  have q (y) (hy : y ∈ Icc (a+ε) (b-ε)) := (lemma_5_2_7 e h).diff (r hy) (l hy)
  simp only [mul_one] at t s
  exact ((t.sub s).div_const _).congr (fun y hy => by rw [meanWindow,q y hy]; rfl)
    (by rw [meanWindow,q x hx]; rfl)
abbrev MovingAverageDerivative := @exercise_5_3_7_a

theorem exercise_5_3_7_b (h : HasDerivAt f c x) :
    Tendsto (fun d => (f (x+d)-f (x-d))/(2*d)) (𝓝[>] 0) (𝓝 c) := by
  have l := hasDerivAt_iff_tendsto_slope_zero.mp h
  have s := l.mono_left (nhdsGT_le_nhdsNE (a := (0:ℝ)))
  have r := l.comp (show Tendsto (fun d : ℝ => -d) (𝓝[>] 0) (𝓝[≠] 0) from
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (continuous_neg.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto,
        by filter_upwards [self_mem_nhdsWithin] with d hd using neg_ne_zero.mpr (ne_of_gt hd)⟩)
  have w := (s.add r).div_const 2
  rw [show (c+c)/2 = c by ring] at w
  refine w.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have n : d ≠ 0 := ne_of_gt hd
  simp only [Function.comp_apply,smul_eq_mul,sub_eq_add_neg]
  field_simp; ring
abbrev SymmetricDifferencesLimit := @exercise_5_3_7_b

theorem exercise_5_3_7_c (x : ℝ) :
    meanWindow abs 1 x = if |x| ≤ 1 then (x^2+1)/2 else |x| := by
  have k (y : ℝ) : area abs 0 y = y*|y|/2 := by
    have i := everywhere (f := id) (F := fun t => t^2/2) continuous_id
      (fun t => by convert! ((hasDerivAt_id' t).fun_pow 2).div_const 2 using 1; norm_num)
    rcases le_total 0 y with e|e
    · rw [(p188_l43 (lemma_5_2_7 e continuousOn_id) (g := abs) (fun _ h => (abs_of_nonneg h.1).symm)).2,
        i,abs_of_nonneg e]; ring
    have j := exercise_5_2_1 (lemma_5_2_7 e continuousOn_id)
    rw [(p188_l49 abs 0 y).1,(p188_l43 j.1 (g := abs) (fun _ h => (abs_of_nonpos h.2).symm)).2,
      j.2,i,abs_of_nonpos e]; ring
  rw [meanWindow,balance continuous_abs _ _ 0,k,k]
  split_ifs with h
  · obtain ⟨l,r⟩ := abs_le.mp h
    rw [abs_of_nonneg (show 0 ≤ x+1 by linarith),abs_of_nonpos (show x-1 ≤ 0 by linarith)]; ring
  rcases lt_or_ge x 0 with i|i
  · rw [abs_of_neg i] at h
    rw [abs_of_neg (show x+1 < 0 by linarith),abs_of_neg (show x-1 < 0 by linarith),abs_of_neg i]; ring
  rw [abs_of_nonneg i] at h
  rw [abs_of_pos (show 0 < x+1 by linarith),abs_of_pos (show 0 < x-1 by linarith),abs_of_nonneg i]; ring
abbrev RoundedAbsoluteValue := exercise_5_3_7_c

theorem exercise_5_3_13 (n : ℕ) :
    Tendsto (fun m : ℕ => ∑ i ∈ Finset.range m, (i+1:ℝ)^n/(m:ℝ)^(n+1))
      atTop (𝓝 (1/(n+1:ℝ))) := by
  have h : Continuous (fun t : ℝ => t^n) := by fun_prop
  have t := exercise_5_1_11_a (lemma_5_2_7 zero_le_one h.continuousOn)
  have k (x : ℝ) : HasDerivAt (fun y : ℝ => y^(n+1)/(n+1:ℝ)) (x^n) x := by
    convert! ((hasDerivAt_id' x).fun_pow (n+1)).div_const (n+1:ℝ) using 1
    simp; field_simp
  rw [everywhere h k] at t
  simp only [one_pow,zero_pow (Nat.succ_ne_zero n),zero_div,sub_zero] at t
  refine t.congr' (Eventually.of_forall fun m => ?_)
  rw [rightRule,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_pow,pow_succ]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
abbrev NormalizedPowerSumLimit := exercise_5_3_13

end Lebl.BasicAnalysis1.Chapter05
