import Trench.IntroductionToRealAnalysis.Chapter02.RealFunctions
import Trench.IntroductionToRealAnalysis.Chapter03.Partitions
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open scoped Topology
variable {a b d η v u : ℝ} {f F : ℝ → ℝ}

private theorem tag_error (p : Part a b) (hp : p.fine d) (hv : p.tag f v) (hu : p.tag f u)
    (k : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist x y < d → dist (f x) (f y) < η) :
    |v-u| ≤ η*(b-a) := by
  induction p generalizing u v with
  | point => simp [show v = 0 from hv,show u = 0 from hu]
  | @cell x y e =>
    obtain ⟨r,hr,rfl⟩ := hv
    obtain ⟨s,hs,rfl⟩ := hu
    have l := k r hr s hs (by
      change y-x < d at hp
      rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hr.1,hr.2,hs.1,hs.2])
    rw [← sub_mul, abs_mul, abs_of_pos (sub_pos.mpr e)]
    rw [Real.dist_eq] at l
    exact mul_le_mul_of_nonneg_right l.le (sub_nonneg.mpr e.le)
  | @join x y z p q i j =>
    obtain ⟨r,s,hr,hs,rfl⟩ := hv
    obtain ⟨t,w,ht,hw,rfl⟩ := hu
    have l := i hp.1 hr ht fun a ha b hb =>
      k a ⟨ha.1,ha.2.trans q.le⟩ b ⟨hb.1,hb.2.trans q.le⟩
    have m := j hp.2 hs hw fun a ha b hb =>
      k a ⟨p.le.trans ha.1,ha.2⟩ b ⟨p.le.trans hb.1,hb.2⟩
    rw [show r+s-(t+w) = (r-t)+(s-w) by ring]
    exact (abs_add_le _ _).trans ((add_le_add l m).trans_eq (by ring))

theorem direct_primitive (hc : ContinuousOn f (Icc a b)) (h : ContinuousOn F (Icc a b))
    (k : Chapter02.RealFunctions.InteriorD F f a b) :
    TaggedLimit f a b (F b-F a) := by
  intro ε he
  obtain ⟨η,t,j⟩ := smallProduct (b-a) he
  obtain ⟨δ,l,r⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) η t
  exact ⟨δ,l,fun p hp v hv =>
    (tag_error p hp hv (p200_l23 h k p) r).trans_lt (by rwa [mul_comm])⟩

theorem exercise_3_1_5 (a b : ℝ) (m : ℕ) :
    TaggedLimit (fun x => x^m) a b ((b^(m+1)-a^(m+1))/(m+1:ℝ)) := by
  rw [sub_div]
  apply direct_primitive (F := fun x => x^(m+1)/(m+1:ℝ)) (by fun_prop) (by fun_prop)
  intro x _
  convert! ((hasDerivAt_id' x).fun_pow (m+1)).div_const (m+1:ℝ) using 1
  simp only [Nat.cast_succ,Nat.add_sub_cancel,mul_one]
  field_simp
abbrev PowersByMeanValueTags := exercise_3_1_5 -- 135:33-39

theorem exercise_3_1_4 (a b : ℝ) :
    TaggedLimit (fun x => x^2) a b ((b^3-a^3)/3) := by
  convert! exercise_3_1_5 a b 2 using 1 <;> norm_num
abbrev SquareIntegralFromMeshDefinition := exercise_3_1_4 -- 135:13-32

theorem p135_l21 (x : ℕ → ℝ) (n : ℕ) (h : ∀ j < n, x j < x (j+1)) :
    ∃ d : ℕ → ℝ, (∀ j < n, d j ∈ Ioo (x j) (x (j+1))) ∧
      ∑ j ∈ Finset.range n, d j ^ 2 * (x (j+1)-x j) = (x n ^ 3-x 0 ^ 3)/3 := by
  let F := fun t : ℝ => t^3/3
  have D (t : ℝ) : HasDerivAt F (t^2) t := by
    convert! ((hasDerivAt_id' t).pow 3).div_const 3 using 1
    norm_num <;> ring
  have E (j : ℕ) : ∃ z, j < n → z ∈ Ioo (x j) (x (j+1)) ∧
      F (x (j+1))-F (x j) = z^2*(x (j+1)-x j) := by
    by_cases k : j < n
    · obtain ⟨z,hz,w⟩ := Chapter02.RealFunctions.meanValue (h _ k)
        (f := F) (F := fun t => t^2) (by unfold F; fun_prop) (fun t _ => D t)
      exact ⟨z,fun _ => ⟨hz,w⟩⟩
    exact ⟨0,fun w => (k w).elim⟩
  choose d hd using E
  refine ⟨d,fun j hj => (hd j hj).1,?_⟩
  rw [Finset.sum_congr rfl (fun j hj => (hd j (Finset.mem_range.mp hj)).2.symm),
    Finset.sum_range_sub (fun i => F (x i))]
  unfold F; ring
abbrev InteriorSquareTagsByTheMeanValueTheorem := p135_l21 -- 135:21-32

theorem example_3_1_4 : p126_l03 (fun x => x^2) 1 2 (7/3) := by
  refine ⟨fun _ _ => sq_nonneg _, ?_⟩
  convert exercise_3_1_4 1 2 using 1; norm_num
abbrev AreaBelowParabola := example_3_1_4 -- 127:15-25

private theorem reflect_sample (p : Part a b) (i : p.fine d) (h : p.tag f v) :
    ∃ q : Part (-b) (-a), q.fine d ∧ q.tag (fun x => f (-x)) v := by
  induction p generalizing v with
  | point => exact ⟨.point _,trivial,h⟩
  | @cell x y e =>
    obtain ⟨t,ht,rfl⟩ := h
    change y-x < d at i
    refine ⟨.cell (neg_lt_neg e),show -x - -y < d by linarith,-t,
      ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩,?_⟩
    simp <;> ring_nf <;> simp
  | join p q l r =>
    obtain ⟨s,t,hs,ht,rfl⟩ := h
    obtain ⟨p',ip,jp⟩ := l i.1 hs
    obtain ⟨q',iq,jq⟩ := r i.2 ht
    exact ⟨q'.join p',⟨iq,ip⟩,_,_,jq,jp,add_comm _ _⟩

private theorem reflect_limit (h : TaggedLimit (fun x => f (-x)) (-b) (-a) v) :
    TaggedLimit f a b v := by
  intro ε t
  obtain ⟨d,i,j⟩ := h ε t
  refine ⟨d,i,fun p hp r hr => ?_⟩
  obtain ⟨q,hq,k⟩ := reflect_sample p hp hr
  exact j q hq r k

theorem exercise_3_1_6 :
    TaggedLimit f a b v ↔ TaggedLimit (fun x => f (-x)) (-b) (-a) v :=
  ⟨fun h => reflect_limit (by simpa using h), reflect_limit⟩
abbrev ReverseAndNegateAllTags := @exercise_3_1_6 -- 135:40-48

def sampleGrid (a b : ℝ) (s : ℝ → ℝ → ℝ) (n : ℕ) :=
  let d := (b-a)/n
  ∑ i ∈ Finset.range n, s (a+i*d) (a+(i+1:ℝ)*d) * d

private theorem grid_limit (e : a < b) (h : TaggedLimit f a b v) (t : ℝ → ℝ → ℝ)
    (ht : ∀ x y : ℝ, x < y → t x y ∈ Icc x y) :
    Tendsto (sampleGrid a b (fun x y => f (t x y))) atTop (𝓝 v) := by
  have w {x y} (p : Part x y) : p.tag f (p.sum fun l r => f (t l r)) := by
    induction p with
    | point => rfl
    | cell l => exact ⟨_,ht _ _ l,rfl⟩
    | join _ _ i j => exact ⟨_,_,i,j,rfl⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨d,hd,H⟩ := h ε he
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (b-a)).eventually (gt_mem_nhds hd)] with n hn l
  obtain ⟨p,i,j⟩ := grid e n hn
  rw [Real.dist_eq, sampleGrid, ← j (fun l r => f (t l r))]
  exact H p (p.imp i fun _ _ _ _ _ r => r.trans_lt l) _ (w p)

private theorem slope_factor (g : ℝ → ℝ) (h : HasDerivAt g 1 0) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (g (c/n)-g 0)/(c/n)) atTop (𝓝 1) := by
  have t : Tendsto (fun n : ℕ => c/n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat c,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (div_pos hc (by positivity : (0:ℝ) < n)).ne'
  simpa [Function.comp_def,smul_eq_mul,div_eq_mul_inv,mul_comm] using
    h.tendsto_slope_zero.comp t

theorem exercise_3_1_10 (e : a < b) (h : TaggedLimit exp a b v) : v = exp b - exp a := by
  have l := grid_limit e h (fun x _ => x) (fun _ _ k => left_mem_Icc.mpr k.le)
  have r := slope_factor exp (by simpa using hasDerivAt_exp (0:ℝ)) _ (sub_pos.mpr e)
  have w := l.mul r
  rw [mul_one] at w
  refine tendsto_nhds_unique w (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let d := (b-a)/n
  have h₁ : (0:ℝ) < n := by positivity
  have h₂ : 0 < d := div_pos (sub_pos.mpr e) h₁
  have u : (n:ℝ)*d = b-a := mul_div_cancel₀ _ h₁.ne'
  change exp b-exp a = (∑ i ∈ Finset.range n, exp (a+i*d)*d)*((exp d-exp 0)/d)
  simp only [exp_add,exp_nat_mul,exp_zero,← Finset.sum_mul,← Finset.mul_sum]
  have m := geom_sum_mul (exp d) n
  rw [← exp_nat_mul,u,exp_sub] at m
  field_simp at m ⊢
  linear_combination -m
abbrev GeometricLeftSamplesOfExponential := @exercise_3_1_10 -- 136:18-24

private theorem trig_grid (hb : 0 < b) (h : TaggedLimit f 0 b v)
    (H : ∀ x t, F (x+t)-F (x-t) = 2*sin t*f x) : v = F b-F 0 := by
  have l := grid_limit hb h (fun x y => (x+y)/2) fun _ _ k => ⟨by linarith,by linarith⟩
  have r := slope_factor sin (by simpa using hasDerivAt_sin (0:ℝ)) _ (half_pos hb)
  have w := l.mul r
  rw [mul_one] at w
  refine tendsto_nhds_unique w (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let d := b/(n:ℝ)
  have hn' : (0:ℝ) < n := by positivity
  have hd : 0 < d := div_pos hb hn'
  have k : (n:ℝ)*d = b := mul_div_cancel₀ _ hn'.ne'
  simp only [sampleGrid,sub_zero,zero_add,sin_zero,show b/2/(n:ℝ) = d/2 by unfold d; ring]
  rw [Finset.sum_mul]
  calc
    _ = ∑ i ∈ Finset.range n, (F (((i+1:ℕ):ℝ)*d)-F ((i:ℝ)*d)) := by
      rw [Finset.sum_range_sub (fun i : ℕ => F ((i:ℝ)*d)), k]; simp
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      let x := (i*d+(i+1:ℝ)*d)/2
      have m := H x (d/2)
      rw [show x+d/2 = (i+1:ℝ)*d by unfold x; ring,
        show x-d/2 = i*d by unfold x; ring] at m
      rw [Nat.cast_succ,m]
      change 2*sin (d/2)*f x = f x*d*(sin (d/2)/(d/2))
      field_simp

theorem exercise_3_1_11 (hb : 0 < b) (h : TaggedLimit sin 0 b v) : v = 1-cos b := by
  simpa [sub_eq_add_neg,add_comm] using trig_grid (F := fun x => -cos x) hb h
    (fun x t => by rw [cos_add,cos_sub]; ring)
abbrev SineByCentralCosineDifferences := @exercise_3_1_11 -- 136:25-29
theorem exercise_3_1_12 (hb : 0 < b) (h : TaggedLimit cos 0 b v) : v = sin b := by
  simpa using trig_grid (F := sin) hb h (fun x t => by rw [sin_add,sin_sub]; ring)
abbrev CosineByCentralSineDifferences := @exercise_3_1_12 -- 136:30-34

end Trench.IntroductionToRealAnalysis.Chapter03
