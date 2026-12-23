import Zorich.MathematicalAnalysis1.Chapter05.Sketches
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Semicontinuity.Basic

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set Filter Topology
variable {n : ℕ} {x y a b p q : ℝ} {f : ℝ → ℝ}

-- 280:43-281:7 definition OrderMean | Normalized positive weights; use the geometric mean at zero and extend negative orders by zero when a coordinate vanishes.
def p280_l43 (w X : Fin n → ℝ) (t : ℝ) :=
  if t = 0 then ∏ i, (X i)^(w i)
  else if t < 0 ∧ ∃ i, X i = 0 then 0 else (∑ i, w i*X i^t)^(1/t)

variable {w X : Fin n → ℝ}

-- 281:4-6 claim UniformOrders | On positive data uniform weights give harmonic, arithmetic and root-mean-square values at −1,1,2.
theorem p281_l04 (_hn : 0 < n) (hx : ∀ i, 0 < X i) :
    let M := p280_l43 (fun _ => 1/(n:ℝ)) X
    M (-1) = ((∑ i, (X i)⁻¹)/n)⁻¹ ∧ M 1 = (∑ i, X i)/n ∧
    M 2 = √((∑ i, X i^2)/n) := by
  have h : ¬ ∃ i, X i = 0 := by rintro ⟨i,e⟩; exact (hx i).ne' e
  dsimp
  simp only [p280_l43,h,and_false,if_false,if_neg (by norm_num : (-1:ℝ) ≠ 0),
    if_neg one_ne_zero,if_neg (by norm_num : (2:ℝ) ≠ 0),rpow_neg_one,rpow_one,rpow_two,
    ← Finset.mul_sum,inv_neg,inv_one,div_eq_mul_inv,sqrt_eq_rpow]
  simp [rpow_neg_one,rpow_one,mul_comm]

-- 281:8-11 exercise GeometricOrderLimit | Differentiate the logarithm of the positive weighted sum at zero and exponentiate.
theorem exercise_5_4_1_a_positive (_hw : ∀ i, 0 < w i) (h : ∑ i, w i = 1) (hx : ∀ i, 0 < X i) :
    Tendsto (p280_l43 w X) (𝓝[≠] 0) (𝓝 (∏ i, X i ^ w i)) := by
  let S := fun t : ℝ => ∑ i, w i*X i^t
  have s : S 0 = 1 := by simp [S,h]
  have d : HasDerivAt S (∑ i, w i*log (X i)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (example_5_1_10_corrected 0 (hx i)).const_mul (w i)
  have l := hasDerivAt_iff_tendsto_slope.mp (d.log (by rw [s]; norm_num))
  simp only [s,div_one] at l
  have r : exp (∑ i, w i*log (X i)) = ∏ i, X i^w i := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [rpow_def_of_pos (hx i),mul_comm]
  rw [← r]
  apply l.rexp.congr'
  filter_upwards [self_mem_nhdsWithin,d.continuousAt.eventually
    (lt_mem_nhds (show 0 < S 0 by rw [s]; norm_num)) |>.filter_mono nhdsWithin_le_nhds] with t ht p
  rw [p280_l43,if_neg (show t ≠ 0 from ht),if_neg (by
    rintro ⟨_,i,e⟩; exact (hx i).ne' e),rpow_def_of_pos (show 0 < S t from p)]
  change rexp (slope (fun y => log (S y)) 0 t) = rexp (log (S t) * (1/t))
  simp [slope_def_field, s, div_eq_mul_inv]

-- 280:46-56 open claim p280_l46 | A negative-order mean is not literally defined by real powers if an entry vanishes. Use the zero extension, with αᵢ for the weight in term i.
-- 280:46-56 counterexample NegativeOrderPole | A single zero with unit weight would require a reciprocal of zero at order −1.
theorem p280_l46_obstruction : (∑ _ : Fin 1, (1:ℝ)) = 1 ∧ ¬ ∃ y : ℝ, 0*y = 1 := by simp

-- 281:8-11 exercise GeometricMeanExtension | For zero data the negative side is zero. On the right the missing positive weight keeps the base strictly below one.
theorem exercise_5_4_1_a (hw : ∀ i, 0 < w i) (h : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ X i) :
    Tendsto (p280_l43 w X) (𝓝[≠] 0) (𝓝 (∏ i, X i ^ w i)) := by
  by_cases k : ∀ i, 0 < X i
  · exact exercise_5_4_1_a_positive hw h k
  push Not at k
  obtain ⟨j,hj⟩ := k
  have e := le_antisymm hj (hx j)
  have z : (∏ i, X i ^ w i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [e,zero_rpow (hw j).ne'])
  rw [z,← nhdsLT_sup_nhdsGT,tendsto_sup]
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have q : t < 0 := ht
    rw [p280_l43,if_neg q.ne,if_pos ⟨q,j,e⟩]
  let S := fun t : ℝ => ∑ i, w i * X i^t
  let W := fun i => if X i = 0 then 0 else w i
  have v : Tendsto S (𝓝[>] 0) (𝓝 (∑ i, W i)) := by
    apply tendsto_finsetSum
    intro i _
    by_cases a : X i = 0
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [W,a,zero_rpow (show (0:ℝ) < t from ht).ne']
    have u := (example_5_1_10_corrected 0 ((hx i).lt_of_ne (Ne.symm a))).continuousAt
    simpa [W,a] using (u.continuousWithinAt (s := Ioi 0)).tendsto.const_mul (w i)
  have b : ∑ i, W i < 1 := by
    rw [← h]
    exact Finset.sum_lt_sum (fun i _ => by unfold W; split <;> simp [(hw i).le])
      ⟨j,Finset.mem_univ j,by simp [W,e,hw j]⟩
  have a : 0 ≤ ∑ i, W i := Finset.sum_nonneg fun i _ => by unfold W; split <;> simp [(hw i).le]
  obtain ⟨c,hc,cl⟩ := exists_between b
  have r := (tendsto_rpow_atTop_of_base_lt_one c (by linarith) cl).comp tendsto_inv_nhdsGT_zero
  have d (t : ℝ) : 0 ≤ S t :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (rpow_nonneg (hx i) _)
  have l : Tendsto (fun t : ℝ => S t ^ t⁻¹) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
      (Eventually.of_forall fun t => rpow_nonneg (d t) _) ?_
    filter_upwards [self_mem_nhdsWithin,v.eventually (gt_mem_nhds hc)] with t ht hp
    exact rpow_le_rpow (d t) (show S t < c from hp).le (inv_nonneg.mpr (show 0 < t from ht).le)
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have p : 0 < t := ht
  rw [p280_l43,if_neg p.ne',if_neg (fun u => p.not_gt u.1),one_div]

-- 281:12-12 exercise MaximumOrderLimit | Squeeze at a maximizing index; weights need not be equal and entries may vanish.
theorem exercise_5_4_1_b (hw : ∀ i, 0 < w i) (h : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ X i)
    (j : Fin n) (hj : ∀ i, X i ≤ X j) :
    Tendsto (p280_l43 w X) atTop (𝓝 (X j)) := by
  have v : Tendsto (fun t : ℝ => (w j)^(1/t)*X j) atTop (𝓝 (X j)) := by
    simpa using ((tendsto_const_nhds (x := w j)).rpow
      (tendsto_id.const_div_atTop (1:ℝ)) (Or.inl (hw j).ne')).mul_const (X j)
  have b (t : ℝ) (ht : 0 < t) :
      (w j)^(1/t)*X j ≤ p280_l43 w X t ∧ p280_l43 w X t ≤ X j := by
    have e (i) : 0 ≤ w i*X i^t := mul_nonneg (hw i).le (rpow_nonneg (hx i) _)
    have p : (X j^t)^(1/t) = X j := by rw [one_div,rpow_rpow_inv (hx j) ht.ne']
    rw [p280_l43,if_neg ht.ne',if_neg (fun k => ht.not_gt k.1)]
    constructor
    · calc
        _ = (w j*X j^t)^(1/t) := by rw [mul_rpow (hw j).le (rpow_nonneg (hx j) _),p]
        _ ≤ _ := rpow_le_rpow (e j) (Finset.single_le_sum (fun i _ => e i)
          (Finset.mem_univ j)) (by positivity)
    apply le_trans _ p.le
    refine rpow_le_rpow (Finset.sum_nonneg (fun i _ => e i)) ?_ (by positivity)
    calc
      _ ≤ ∑ i, w i * X j^t := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (rpow_le_rpow (hx i) (hj i) ht.le) (hw i).le
      _ = _ := by rw [← Finset.sum_mul,h,one_mul]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' v tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun t ht => (b t ht).1)
    ((eventually_gt_atTop 0).mono fun t ht => (b t ht).2)

-- 281:13-13 exercise MinimumOrderLimit | Reciprocate positive data. When a coordinate is zero all negative orders use the continuous extension.
theorem exercise_5_4_1_c (hw : ∀ i, 0 < w i) (h : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ X i)
    (j : Fin n) (hj : ∀ i, X j ≤ X i) :
    Tendsto (p280_l43 w X) atBot (𝓝 (X j)) := by
  rcases (hx j).eq_or_lt with e|e
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
    rw [p280_l43,if_neg ht.ne,if_pos ⟨ht,j,e.symm⟩,e]
  have u (i) := e.trans_le (hj i)
  have l := exercise_5_4_1_b (X := fun i => (X i)⁻¹) hw h
    (fun i => (inv_pos.mpr (u i)).le) j (fun i => inv_anti₀ e (hj i))
  have k := (l.comp tendsto_neg_atBot_atTop).inv₀ (inv_ne_zero e.ne')
  rw [inv_inv] at k
  apply k.congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
  have p : 0 ≤ ∑ i, w i*X i^t :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (rpow_nonneg (hx i) t)
  simp only [Function.comp_apply,p280_l43,if_neg ht.ne,if_neg (neg_ne_zero.mpr ht.ne),
    if_neg (show ¬(-t < 0 ∧ ∃ i, (X i)⁻¹ = 0) from fun k => by linarith [k.1]),
    if_neg (show ¬(t < 0 ∧ ∃ i, X i = 0) by rintro ⟨_,i,k⟩; exact (u i).ne' k),
    rpow_neg_eq_inv_rpow,inv_inv]
  rw [div_neg_eq_neg_div,rpow_neg p,inv_inv]

-- 281:14-15 open exercise exercise_5_4_1_d | Positive entries may all coincide. Strict increase requires distinct entries, not just more than one position.
-- 281:14-15 counterexample ConstantMean | Two unit entries with equal positive weights give no strict increase.
theorem exercise_5_4_1_d_obstruction :
    1 < (2:ℕ) ∧ (∀ _ : Fin 2, (0:ℝ) < 1/2 ∧ (0:ℝ) < 1) ∧
    (∑ _ : Fin 2, (1:ℝ)/2) = 1 ∧
    ¬ StrictMono (p280_l43 (fun _ : Fin 2 => 1/2) (fun _ => 1)) := by
  refine ⟨by decide,fun _ => by norm_num,by norm_num [Fin.sum_univ_two],?_⟩
  intro k
  have h := k (show (1:ℝ) < 2 by norm_num)
  norm_num [p280_l43,Fin.sum_univ_two] at h

private lemma powerMeanStep (hw : ∀ i, 0 < w i) (h : ∑ i, w i = 1)
    (hx : ∀ i, 0 ≤ X i) (ha : a ≠ 0) (r : 1 < b/a) :
    (∑ i, w i*X i^a)^(b/a) ≤ ∑ i, w i*X i^b ∧
    ((∑ i, w i*X i^a)^(b/a) = ∑ i, w i*X i^b → ∀ i j, X i = X j) := by
  have e : ∑ i, w i*X i^b = ∑ i, w i*(X i^a)^(b/a) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← rpow_mul (hx i),mul_div_cancel₀ _ ha]
  rw [e]
  have p (i) : 0 ≤ X i ^ a := rpow_nonneg (hx i) _
  refine ⟨example_5_4_18 (fun i => (hw i).le) h p r,?_⟩
  intro k i j
  have eq := (strictConvexOn_rpow r).map_sum_eq_iff_of_pos (fun i _ => hw i) h
    (p := fun i => X i^a) (fun i _ => p i)
  exact (rpow_left_inj (hx i) (hx j) ha).mp
    (eq.mp (by simpa [smul_eq_mul] using k) (Finset.mem_univ i) (Finset.mem_univ j))

-- 281:14-15 correction OrderMeanComparison | Jensen on each ray, joined by the geometric limit. Positive nonconstant data give strict increase.
theorem exercise_5_4_1_d_corrected (hw : ∀ i, 0 < w i) (h : ∑ i, w i = 1)
    (hx : ∀ i, 0 ≤ X i) :
    Monotone (p280_l43 w X) ∧
      ((∀ i, 0 < X i) → (∃ i j, X i ≠ X j) → StrictMono (p280_l43 w X)) := by
  let M := p280_l43 w X
  let S := fun t : ℝ => ∑ i, w i*X i^t
  have nn (t : ℝ) : 0 ≤ S t :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (rpow_nonneg (hx i) _)
  have same (a b : ℝ) (l : a < b) (s : 0 < a ∨ b < 0) :
      M a ≤ M b ∧ (M a = M b → (∀ i, 0 < X i) → ∀ i j, X i = X j) := by
    rcases s with u|u
    · have v := u.trans l
      have z := powerMeanStep hw h hx u.ne' ((one_lt_div u).mpr l)
      have e : M a = (S a ^ (b/a))^(1/b) := by
        unfold M
        rw [p280_l43,if_neg u.ne',if_neg (fun k => u.not_gt k.1),← rpow_mul (nn a),
          show b/a*(1/b) = 1/a by field_simp]
      have d : M b = S b ^ (1/b) := by
        unfold M; rw [p280_l43,if_neg v.ne',if_neg (fun k => v.not_gt k.1)]
      rw [e,d]
      exact ⟨rpow_le_rpow (rpow_nonneg (nn a) _) z.1 (by positivity),fun k _ =>
        z.2 ((rpow_left_inj (rpow_nonneg (nn a) _) (nn b) (by positivity)).mp k)⟩
    have v := l.trans u
    by_cases ex : ∃ i, X i = 0
    · obtain ⟨i,hi⟩ := ex
      have z (t : ℝ) (ht : t < 0) : M t = 0 := by
        unfold M; rw [p280_l43,if_neg ht.ne,if_pos ⟨ht,i,hi⟩]
      exact ⟨(z a v).le.trans (z b u).ge,fun _ pos => ((pos i).ne' hi).elim⟩
    have pos (t : ℝ) : 0 < S t := by
      have ne : (Finset.univ : Finset (Fin n)).Nonempty := by
        by_contra k; rw [Finset.not_nonempty_iff_eq_empty.mp k,Finset.sum_empty] at h
        exact zero_ne_one h
      exact Finset.sum_pos (fun i _ => mul_pos (hw i)
        (rpow_pos_of_pos ((hx i).lt_of_ne (fun e => ex ⟨i,e.symm⟩)) _)) ne
    have z := powerMeanStep hw h hx u.ne ((one_lt_div_of_neg u).mpr l)
    have e : M b = (S b ^ (a/b))^(1/a) := by
      unfold M
      rw [p280_l43,if_neg u.ne,if_neg (fun k => ex k.2),← rpow_mul (nn b),
        show a/b*(1/a) = 1/b by field_simp [v.ne,u.ne]]
    have d : M a = S a ^ (1/a) := by
      unfold M; rw [p280_l43,if_neg v.ne,if_neg (fun k => ex k.2)]
    rw [e,d]
    have r : 1/a < 0 := div_neg_of_pos_of_neg one_pos v
    exact ⟨(rpow_le_rpow_iff_of_neg (pos a) (rpow_pos_of_pos (pos b) _) r).mpr z.1,
      fun k _ => z.2 ((rpow_left_inj (rpow_nonneg (nn b) _) (nn a) r.ne).mp k.symm)⟩
  have lim : Tendsto M (𝓝[≠] 0) (𝓝 (M 0)) := by
    simpa only [M,show p280_l43 w X 0 = ∏ i, X i^w i by simp [p280_l43]] using
      exercise_5_4_1_a hw h hx
  have m : Monotone M := by
    intro a b l
    rcases l.eq_or_lt with rfl|l
    · exact le_rfl
    by_cases s : 0 < a ∨ b < 0
    · exact (same a b l s).1
    push Not at s
    apply le_trans (b := M 0)
    · rcases s.1.eq_or_lt with rfl|v
      · exact le_rfl
      refine ge_of_tendsto (lim.mono_left (nhdsLT_le_nhdsNE 0)) ?_
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds v)] with t ht h
      exact (same a t h (.inr ht)).1
    rcases s.2.eq_or_lt with e|v
    · exact (congrArg M e).le
    refine le_of_tendsto (lim.mono_left (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds v)] with t ht h
    exact (same t b h (.inl ht)).1
  refine ⟨m,?_⟩
  rintro pos ⟨i,j,ne⟩ a b l
  have k (x y : ℝ) (hxy : x < y) (s : 0 < x ∨ y < 0) : M x < M y :=
    (same x y hxy s).1.lt_of_ne (fun e => ne ((same x y hxy s).2 e pos i j))
  rcases lt_or_ge a 0 with u|u
  · obtain ⟨t,ht,v⟩ := exists_between (lt_min l u)
    exact (k a t ht (.inr (lt_min_iff.mp v).2)).trans_le (m (lt_min_iff.mp v).1.le)
  obtain ⟨t,ht,v⟩ := exists_between l
  exact (m ht.le).trans_lt (k t b v (.inl (u.trans_lt ht)))

-- 281:16-25 definition UniformConvexityError | Piecewise power modulus for 1<p≤2; pure power when p>2.
def p281_l16 (p x : ℝ) := if p ≤ 2 ∧ |x| ≤ 1 then |x|^2 else |x|^p

private lemma powerTangentBound (exponent : 1 < p) (x scale : ℝ)
    (unit : 1 ≤ scale) (covers : |x| ≤ scale) :
    (p-1)*|x|^2 ≤ 6*scale*(|1+x|^p-1-p*x) := by
  have excess := sub_pos.mpr exponent
  have scalePositive := zero_lt_one.trans_le unit
  by_cases nonnegative : 0 ≤ 1+x
  · rw [abs_of_nonneg nonnegative, sq_abs]
    let root := √(1+x)
    have rootNonnegative : 0 ≤ root := sqrt_nonneg _
    have square : root^2 = 1+x := sq_sqrt nonnegative
    -- Multiplying the tangent inequality for exponent 2p−1 by the root
    -- leaves a square in the error term, even at the endpoint x = −1.
    have tangent : 1+(2*p-1)*(root-1) ≤ root^(2*p-1) := by
      rcases rootNonnegative.eq_or_lt with zero | positive
      · rw [← zero, zero_rpow (by linarith : 2*p-1 ≠ 0)]
        linarith
      by_cases atOne : root = 1
      · simp [atOne]
      linarith [(example_5_4_7 (p := 2*p-1) positive atOne).2 (by linarith)]
    have power : root^(2*p-1)*root = (1+x)^p := by
      rw [← rpow_add_one' rootNonnegative (by linarith : 2*p-1+1 ≠ 0),
        sub_add_cancel, rpow_mul rootNonnegative, rpow_two, square]
    have remainder : (p-1)*(root-1)^2 ≤ (1+x)^p-1-p*x := by
      have weighted := mul_le_mul_of_nonneg_right tangent rootNonnegative
      rw [power] at weighted
      linarith only [weighted, congrArg (fun u => p*u) square, square]
    have factor : (root+1)^2 ≤ 6*scale := by
      nlinarith [sq_nonneg (root-1), (le_abs_self x).trans covers]
    calc
      _ = (root+1)^2*((p-1)*(root-1)^2) := by
        rw [show x = (root+1)*(root-1) by linarith [square]]
        ring
      _ ≤ 6*scale*((p-1)*(root-1)^2) :=
        mul_le_mul_of_nonneg_right factor (mul_nonneg excess.le (sq_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left remainder (by positivity)
  · have negative : x < -1 := by linarith
    have linear : (p-1)*|x| ≤ |1+x|^p-1-p*x := by
      rw [abs_of_neg (show x < 0 by linarith)]
      linarith [rpow_nonneg (abs_nonneg (1+x)) p]
    calc
      _ = |x| * ((p-1)*|x|) := by ring
      _ ≤ 6*scale*((p-1)*|x|) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg excess.le (abs_nonneg x))
      _ ≤ _ := mul_le_mul_of_nonneg_left linear (by positivity)

-- 281:16-25 exercise UniformPowerTangent | Compare the square-root error near zero and absorb the linear term on the tails.
theorem exercise_5_4_2 (exponent : 1 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 1+p*x+c*p281_l16 p x ≤ |1+x|^p := by
  let cost := (p-1)+6*(2+p)
  have excess := sub_pos.mpr exponent
  have positive := zero_lt_one.trans exponent
  have costPositive : 0 < cost := by unfold cost; positivity
  let c := min ((p-1)/6) ((p-1)/(2^p*cost))
  have cPositive : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, cPositive, fun x => ?_⟩
  by_cases small : |x| ≤ 1
  · have modulus : p281_l16 p x ≤ |x|^2 := by
      by_cases atMostTwo : p ≤ 2
      · rw [p281_l16, if_pos ⟨atMostTwo, small⟩]
      rw [p281_l16, if_neg (fun inside : p ≤ 2 ∧ |x| ≤ 1 => atMostTwo inside.1), ← rpow_two]
      exact rpow_le_rpow_of_exponent_ge' (abs_nonneg x) small (by norm_num) (le_of_not_ge atMostTwo)
    have bound : c*p281_l16 p x ≤ (p-1)/6*|x|^2 :=
      (mul_le_mul_of_nonneg_left modulus cPositive.le).trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    linarith only [bound, powerTangentBound exponent x 1 le_rfl small]
  have large : 1 < |x| := lt_of_not_ge small
  have linear : (p-1)*|x| ≤ 6*(|1+x|^p-1-p*x) := by
    refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans large)
    linarith only [powerTangentBound exponent x |x| large.le le_rfl]
  have absorb : (p-1)*(|1+x|^p+1) ≤ cost*(|1+x|^p-1-p*x) := by
    have affine : 2+p*x ≤ (2+p)*|x| := by
      linarith [mul_le_mul_of_nonneg_left (le_abs_self x) positive.le]
    unfold cost
    linarith only [mul_le_mul_of_nonneg_left affine excess.le,
      mul_le_mul_of_nonneg_left linear (show 0 ≤ 2+p by linarith)]
  have shifted : |x|^p ≤ 2^p*(|1+x|^p+1) := by
    have triangle : |x| ≤ |1+x|+1 := by
      simpa only [add_sub_cancel_left, abs_one] using abs_sub (1+x) 1
    rcases le_total |1+x| 1 with below | above
    · exact (rpow_le_rpow (abs_nonneg x) (show |x| ≤ 2 by linarith) positive.le).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [rpow_nonneg (abs_nonneg (1+x)) p]))
    have estimate := rpow_le_rpow (abs_nonneg x) (show |x| ≤ 2*|1+x| by linarith) positive.le
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _)] at estimate
    exact estimate.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have bound : c*|x|^p ≤ |1+x|^p-1-p*x := by
    have tailCost : c ≤ (p-1)/(2^p*cost) := min_le_right _ _
    refine (mul_le_mul_of_nonneg_right tailCost (rpow_nonneg (abs_nonneg x) p)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left shifted excess.le,
      mul_le_mul_of_nonneg_left absorb (show 0 ≤ (2:ℝ)^p by positivity)]
  rw [p281_l16, if_neg (fun inside : p ≤ 2 ∧ |x| ≤ 1 => small inside.2)]
  linarith only [bound]

-- 281:26-28 exercise CubicSineComparison | Differentiate the difference after clearing the cube.
theorem exercise_5_4_3 (nonzero : 0 < |x|) (inside : |x| < π/2) :
    cos x < (sin x / x)^3 := by
  let gap (t : ℝ) := sin t ^ 3 - t^3 * cos t
  have increasing : StrictMonoOn gap (Icc 0 (π/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold gap; fun_prop)
    rw [interior_Icc]
    intro t bounds
    have positive : 0 < t := bounds.1
    have cosinePositive := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
      ⟨(neg_lt_zero.mpr pi_div_two_pos).trans positive, bounds.2⟩)
    have tangentBound := lt_tan positive bounds.2
    rw [tan_eq_sin_div_cos, lt_div_iff₀ cosinePositive] at tangentBound
    -- The square of the sine error upgrades the cubic estimate to a fourth-order bound.
    have squareGap : 3 * (t^2 - sin t ^ 2) < t^4 := by
      nlinarith only [mul_lt_mul_of_pos_left (sin_gt_sub_cube positive) positive,
        sq_nonneg (t - sin t)]
    have gapDerivative : HasDerivAt gap
        (t^3 * sin t - 3 * (t^2 - sin t ^ 2) * cos t) t := by
      convert! ((Real.hasDerivAt_sin t).pow 3).sub
        ((hasDerivAt_pow 3 t).mul (Real.hasDerivAt_cos t)) using 1
      norm_num
      ring
    rw [gapDerivative.deriv, sub_pos]
    calc
      _ < t^4 * cos t := mul_lt_mul_of_pos_right squareGap cosinePositive
      _ = t^3 * (t * cos t) := by ring
      _ < _ := mul_lt_mul_of_pos_left tangentBound (pow_pos positive 3)
  have positiveCase (t : ℝ) (positive : 0 < t) (upper : t < π/2) : cos t < (sin t / t)^3 := by
    have gapPositive := increasing (left_mem_Icc.mpr pi_div_two_pos.le)
      ⟨positive.le, upper.le⟩ positive
    rw [div_pow, lt_div_iff₀ (pow_pos positive 3)]
    simpa [gap, sub_pos, mul_comm] using gapPositive
  rcases (abs_pos.mp nonzero).lt_or_gt with negative | positive
  · rw [abs_of_neg negative] at inside
    simpa only [cos_neg, sin_neg, neg_div_neg_eq] using
      positiveCase (-x) (neg_pos.mpr negative) inside
  · rw [abs_of_pos positive] at inside
    exact positiveCase x positive inside

-- 281:29-31 exercise LogCosineDomain | Real log₂ of the shifted cosine requires positivity; its arctangent is nonpositive.
theorem exercise_5_4_4_a (h : 0 < cos (π*x+π/4)) :
    arctan (logb 2 (cos (π*x+π/4))) ≤ 0 := by
  rw [← arctan_zero]
  exact arctan_strictMono.monotone (div_nonpos_of_nonpos_of_nonneg
    (log_nonpos h.le (cos_le_one _)) (log_pos (by norm_num)).le)

-- 281:32-33 exercise ShiftedArccosDomain | Real domain of arccos(3/2−sin x).
theorem exercise_5_4_4_b (x : ℝ) :
    3/2-sin x ∈ Icc (-1:ℝ) 1 ↔ 1/2 ≤ sin x := by
  rw [mem_Icc]; constructor
  · intro h; linarith [h.2]
  intro h; constructor <;> linarith [sin_le_one x]

-- 281:34-36 exercise CubicRadicand | The real cube root has critical radicand points at −3 and −1 and roots at −3,0.
theorem exercise_5_4_4_c (x : ℝ) :
    HasDerivAt (fun t : ℝ => t*(t+3)^2) (3*(x+1)*(x+3)) x ∧
    (x*(x+3)^2 = 0 ↔ x = 0 ∨ x = -3) := by
  refine ⟨?_,by simp [mul_eq_zero,add_eq_zero_iff_eq_neg]⟩
  convert! (hasDerivAt_id' x).mul (((hasDerivAt_id' x).add_const 3).pow 2) using 1
  norm_num; ring

-- 281:29-36 open claim p281_l29 | Complete the periodic sign and curvature charts in 4(a,b), and classify both vertical tangencies, turning points and additive asymptote of the real cubic root in 4(c).
-- 281:37-40 exercise PolarAngleMaximum | Nonnegative radius gives an angle in [0,1/2], with equality at radius one.
theorem exercise_5_4_4_d (h : 0 ≤ x) :
    x/(x^2+1) ∈ Icc (0:ℝ) (1/2) ∧ (x/(x^2+1) = 1/2 ↔ x = 1) := by
  have e : 0 < x^2+1 := by positivity
  rw [mem_Icc,div_le_iff₀ e,div_eq_iff e.ne']
  exact ⟨⟨by positivity,by nlinarith [sq_nonneg (x-1)]⟩,by constructor <;> intro k <;> nlinarith⟩

-- 281:37-40 claim PolarAsymptote | The angle tends to zero, but the Cartesian ordinate tends to one.
theorem p281_l38 :
    Tendsto (fun r : ℝ => r*cos (r/(r^2+1))) atTop atTop ∧
    Tendsto (fun r : ℝ => r*sin (r/(r^2+1))) atTop (𝓝 1) := by
  have v : Tendsto (fun r : ℝ => 1/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have w : Tendsto (fun r : ℝ => 1+(1/r)^2) atTop (𝓝 1) := by
    simpa using (v.pow 2).const_add 1
  have u : Tendsto (fun r : ℝ => r/(r^2+1)) atTop (𝓝 0) := by
    apply (show Tendsto (fun r : ℝ => (1/r)/(1+(1/r)^2)) atTop (𝓝 0) by
      simpa [Pi.div_def] using v.div w one_ne_zero).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    field_simp
  have j : Tendsto (fun r : ℝ => r*(r/(r^2+1))) atTop (𝓝 1) := by
    apply (show Tendsto (fun r : ℝ => 1/(1+(1/r)^2)) atTop (𝓝 1) by
      simpa [Pi.div_def] using (tendsto_const_nhds (x := (1:ℝ))).div w one_ne_zero).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    field_simp
  have k : Tendsto (fun r : ℝ => r/(r^2+1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨u,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact ne_of_gt (by positivity : 0 < r/(r^2+1))
  refine ⟨tendsto_id.atTop_mul_pos (show 0 < cos 0 by simp) (continuous_cos.continuousAt.tendsto.comp u),?_⟩
  have e := j.mul (example_5_4_19.comp k)
  rw [one_mul] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simp only [Function.comp_apply]
  rw [mul_assoc,mul_div_cancel₀ _ (by positivity : r/(r^2+1) ≠ 0)]

-- 281:41-43 exercise GraphTransport | Combined shifts, dilations and reflections; zero horizontal factor is constant.
theorem exercise_5_4_4_e (A B a b x y : ℝ) (f : ℝ → ℝ) :
    y = A*f (a*x+b)+B ↔ ∃ u v, u = a*x+b ∧ v = f u ∧ y = A*v+B := by
  simp

-- 281:44-53 exercise MidpointCriterion | The maximum chord defect on a closed subsegment cannot exceed half of itself.
theorem exercise_5_4_5 (hf : ContinuousOn f (Ioo a b))
    (hm : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, f ((x+y)/2) ≤ (f x+f y)/2) :
    ConvexOn ℝ (Ioo a b) f := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy r s hr hs hsum
  let z := fun t : ℝ => t*x+(1-t)*y
  let D := fun t : ℝ => f (z t)-(t*f x+(1-t)*f y)
  have hz : MapsTo z (Icc 0 1) (Ioo a b) := by
    intro t ht
    exact (convex_Ioo a b) hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring)
  have d : ContinuousOn D (Icc 0 1) :=
    (hf.comp (show ContinuousOn z (Icc 0 1) by unfold z; fun_prop) hz).sub (by fun_prop)
  obtain ⟨t,ht,k⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) d
  have e : D t ≤ 0 := by
    rcases le_total (2*t) 1 with l|l
    · have h : 2*t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],l⟩
      have m := hm (z (2*t)) (hz h) y hy
      rw [show (z (2*t)+y)/2 = z t by unfold z; ring] at m
      have p : D (2*t) ≤ D t := k h
      unfold D at p ⊢; linarith
    have h : 2*t-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [ht.2]⟩
    have m := hm (z (2*t-1)) (hz h) x hx
    rw [show (z (2*t-1)+x)/2 = z t by unfold z; ring] at m
    have p : D (2*t-1) ≤ D t := k h
    unfold D at p ⊢; linarith
  have p := sub_nonpos.mp ((k (show r ∈ Icc (0:ℝ) 1 from ⟨hr,by linarith⟩)).trans e)
  simpa only [z,smul_eq_mul,show 1-r = s by linarith] using p

-- 281:55-55 exercise BoundedConvex | A global upper bound already forces constancy.
theorem exercise_5_4_6_a (hf : ConvexOn ℝ univ f) (h : BddAbove (range f)) :
    ∀ x y, f x = f y := by
  obtain ⟨B,hB⟩ := h
  have aux (x y : ℝ) : f x ≤ f y := by
    by_contra! e
    let t := (B-f y+1)/(f x-f y)
    have p : 1 < t := (one_lt_div (sub_pos.mpr e)).mpr (by linarith [hB (mem_range_self x)])
    let z := y+t*(x-y)
    have w : 0 < t := zero_lt_one.trans p
    have k := hf.2 (mem_univ z) (mem_univ y) (inv_nonneg.mpr w.le)
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ p.le)) (show t⁻¹+(1-t⁻¹) = 1 by ring)
    simp only [smul_eq_mul] at k
    rw [show t⁻¹*z+(1-t⁻¹)*y = x by unfold z; field_simp; ring] at k
    have u : t*(f x-f y) = B-f y+1 := div_mul_cancel₀ _ (sub_ne_zero.mpr e.ne')
    field_simp at k
    linarith [hB (mem_range_self z)]
  exact fun x y => le_antisymm (aux x y) (aux y x)

-- 281:56-67 exercise VanishingSecants | A line through two points lies below the graph beyond both; use opposite signs when dividing by the outer abscissa.
theorem exercise_5_4_6_b (hf : ConvexOn ℝ univ f)
    (hl : Tendsto (fun t => f t/t) atBot (𝓝 0))
    (hr : Tendsto (fun t => f t/t) atTop (𝓝 0)) : ∀ x y, f x = f y := by
  have aux (x y : ℝ) (l : x < y) : f x = f y := by
    let m := (f y-f x)/(y-x)
    have p : m ≤ 0 := by
      have k := hr.sub (tendsto_id.const_div_atTop (f y-m*y))
      rw [sub_zero] at k
      apply ge_of_tendsto k
      filter_upwards [eventually_gt_atTop y,eventually_gt_atTop (0:ℝ)] with z hz h
      have e : m ≤ (f z-f y)/(z-y) := hf.slope_mono_adjacent (mem_univ _) (mem_univ _) l hz
      rw [le_div_iff₀ (sub_pos.mpr hz)] at e
      rw [id_eq,← sub_div,le_div_iff₀ h]; linarith
    have q : 0 ≤ m := by
      have k := hl.sub (tendsto_id.const_div_atBot (f x-m*x))
      rw [sub_zero] at k
      apply le_of_tendsto k
      filter_upwards [eventually_lt_atBot x,eventually_lt_atBot (0:ℝ)] with z hz h
      have e : (f x-f z)/(x-z) ≤ m := hf.slope_mono_adjacent (mem_univ _) (mem_univ _) hz l
      rw [div_le_iff₀ (sub_pos.mpr hz)] at e
      rw [id_eq,← sub_div,div_le_iff_of_neg h]; linarith
    have k := (div_eq_iff (sub_ne_zero.mpr l.ne')).mp (le_antisymm p q)
    linarith
  intro x y
  rcases lt_trichotomy x y with l|rfl|l
  · exact aux x y l
  · rfl
  exact (aux y x l).symm

private lemma convexRightRayLimit (convex : ConvexOn ℝ (Ioi a) f) :
    (∃ L : ℝ, Tendsto (fun x => f x / x) atTop (𝓝 L)) ∨
      Tendsto (fun x => f x / x) atTop atTop := by
  let base := a + 1
  have baseInside : a < base := lt_add_one a
  -- Extend the tail constantly to the left so monotone convergence applies on ℝ.
  let endpoint (x : ℝ) := max (base + 1) x
  have beyondBase (x : ℝ) : base < endpoint x :=
    (lt_add_one base).trans_le (le_max_left _ _)
  let secant (x : ℝ) := (f (endpoint x) - f base) / (endpoint x - base)
  have increasing : Monotone secant := by
    intro x y ordered
    exact convex.secant_mono baseInside (baseInside.trans (beyondBase x))
      (baseInside.trans (beyondBase y)) (beyondBase x).ne' (beyondBase y).ne'
      (max_le_max le_rfl ordered)
  have scaleLimit : Tendsto (fun x : ℝ => 1 - base/x) atTop (𝓝 1) := by
    simpa only [id_eq, sub_zero] using (tendsto_id.const_div_atTop base).const_sub 1
  have offsetLimit : Tendsto (fun x : ℝ => f base/x) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop (f base)
  have reconstruct : (fun x => secant x * (1 - base/x) + f base/x) =ᶠ[atTop]
      (fun x => f x/x) := by
    filter_upwards [eventually_gt_atTop (base+1), eventually_gt_atTop (0:ℝ)] with x large positive
    have distinct : x - base ≠ 0 := (sub_pos.mpr ((lt_add_one base).trans large)).ne'
    simp only [secant, endpoint, max_eq_right large.le]
    field_simp
    ring
  by_cases bounded : BddAbove (range secant)
  · have finite := ((tendsto_atTop_ciSup increasing bounded).mul scaleLimit).add offsetLimit
    rw [mul_one, add_zero] at finite
    exact .inl ⟨_, finite.congr' reconstruct⟩
  · have divergent := tendsto_atTop_atTop_of_monotone' increasing bounded
    exact .inr (((divergent.atTop_mul_pos zero_lt_one scaleLimit).atTop_add offsetLimit).congr'
      reconstruct)

-- 281:68-72 exercise ConvexRayLimits | Reflect the left ray, reversing the sign of the quotient.
theorem exercise_5_4_6_c :
    (ConvexOn ℝ (Ioi a) f →
      (∃ L : ℝ, Tendsto (fun x => f x/x) atTop (𝓝 L)) ∨ Tendsto (fun x => f x/x) atTop atTop) ∧
    (ConvexOn ℝ (Iio a) f →
      (∃ L : ℝ, Tendsto (fun x => f x/x) atBot (𝓝 L)) ∨ Tendsto (fun x => f x/x) atBot atBot) := by
  refine ⟨convexRightRayLimit, ?_⟩
  intro convex
  have reflected : ConvexOn ℝ (Ioi (-a)) (fun x => f (-x)) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x xInside y yInside r s rNonnegative sNonnegative normalized
    have leftX : -x ∈ Iio a := by
      change -x < a
      linarith only [show -a < x from xInside]
    have leftY : -y ∈ Iio a := by
      change -y < a
      linarith only [show -a < y from yInside]
    have reflectedSum : r • (-x) + s • (-y) = -(r • x + s • y) := by
      simp only [smul_eq_mul]
      ring
    simpa only [reflectedSum] using convex.2 leftX leftY rNonnegative sNonnegative normalized
  rcases convexRightRayLimit reflected with ⟨L, finite⟩ | divergent
  · refine .inl ⟨-L, ?_⟩
    exact (finite.comp tendsto_neg_atBot_atTop).neg.congr fun x => by
      simp [div_neg_eq_neg_div]
  · refine .inr ?_
    exact (tendsto_neg_atTop_atBot.comp (divergent.comp tendsto_neg_atBot_atTop)).congr
      fun x => by simp [Function.comp_def, div_neg_eq_neg_div]

-- 281:73-282:22 exercise OneSidedConvexRates | The two one-sided derivatives exist everywhere inside and are ordered.
theorem exercise_5_4_7_a (h : ConvexOn ℝ (Ioo a b) f) (hx : x ∈ Ioo a b) :
    HasDerivWithinAt f (derivWithin f (Iio x) x) (Iio x) x ∧
    HasDerivWithinAt f (derivWithin f (Ioi x) x) (Ioi x) x ∧
    derivWithin f (Iio x) x ≤ derivWithin f (Ioi x) x := by
  have k := mem_interior_iff_mem_nhds.mpr (isOpen_Ioo.mem_nhds hx)
  exact ⟨h.hasDerivWithinAt_leftDeriv_of_mem_interior k,
    h.hasDerivWithinAt_rightDeriv_of_mem_interior k,h.leftDeriv_le_rightDeriv_of_mem_interior k⟩

-- 282:23-25 exercise OrderedRateIntervals | Right rate at the earlier point is bounded by the later left rate.
theorem exercise_5_4_7_b (h : ConvexOn ℝ (Ioo a b) f) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (e : x < y) : derivWithin f (Ioi x) x ≤ derivWithin f (Iio y) y :=
  (h.rightDeriv_le_slope_of_mem_interior (by simpa using hx) hy e).trans
    (h.slope_le_leftDeriv_of_mem_interior hx (by simpa using hy) e)

-- 282:26-29 exercise CountablyManyBends | Choose a rational strictly between the rates at each bend.
theorem exercise_5_4_7_c (h : ConvexOn ℝ (Ioo a b) f) :
    {x ∈ Ioo a b | derivWithin f (Iio x) x ≠ derivWithin f (Ioi x) x}.Countable := by
  let s := {x ∈ Ioo a b | derivWithin f (Iio x) x ≠ derivWithin f (Ioi x) x}
  have k (x : s) := exists_rat_btwn (lt_of_le_of_ne (exercise_5_4_7_a h x.2.1).2.2 x.2.2)
  choose r hr using k
  have u : StrictMono r := by
    intro i j hij
    exact_mod_cast (hr i).2.trans_le ((exercise_5_4_7_b h i.2.1 j.2.1 hij).trans (hr j).1.le)
  exact Set.countable_coe_iff.mp (u.injective.countable)

-- 282:30-38 definition LegendrePair | Record the finite domain separately from the real supremum.
def exercise_5_4_8 (I : Set ℝ) (f : ℝ → ℝ) :=
  ({t : ℝ | BddAbove ((fun x => t*x-f x) '' I)},
   fun t : ℝ => sSup ((fun x => t*x-f x) '' I))

-- 282:52-54 exercise FenchelBound | Each affine value is at most the supremum on its finite domain.
theorem exercise_5_4_8_c {I : Set ℝ} (hx : x ∈ I) (ht : y ∈ (exercise_5_4_8 I f).1) :
    x*y ≤ f x + (exercise_5_4_8 I f).2 y := by
  have h : y*x-f x ≤ (exercise_5_4_8 I f).2 y := le_csSup ht (mem_image_of_mem _ hx)
  linarith

-- 282:39-41 exercise ConvexDual | For nonempty domain, the finite domain is convex and the transform is convex there.
theorem exercise_5_4_8_a {I : Set ℝ} (hI : I.Nonempty) (f : ℝ → ℝ) :
    ConvexOn ℝ (exercise_5_4_8 I f).1 (exercise_5_4_8 I f).2 := by
  let D := exercise_5_4_8 I f
  have aux {x y} (hx : x ∈ D.1) (hy : y ∈ D.1) {r s : ℝ}
      (hr : 0 ≤ r) (hs : 0 ≤ s) (e : r+s = 1) :
      r • D.2 x+s • D.2 y ∈ upperBounds ((fun t => (r • x+s • y)*t-f t) '' I) := by
    rintro _ ⟨t,ht,rfl⟩
    have k : t*x ≤ f t+D.2 x := exercise_5_4_8_c ht hx
    have l : t*y ≤ f t+D.2 y := exercise_5_4_8_c ht hy
    simp only [smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left k hr,mul_le_mul_of_nonneg_left l hs,
      congrArg (fun u => u*f t) e]
  exact ⟨fun _ hx _ hy _ _ hr hs e => ⟨_,aux hx hy hr hs e⟩,
    fun _ hx _ hy _ _ hr hs e => csSup_le (hI.image _) (aux hx hy hr hs e)⟩

-- 282:55-58 open exercise exercise_5_4_8_d | Not every finite dual argument is an attained slope: exp at t=0. Use the supporting line formula only for attained slopes.
-- 282:55-58 counterexample UnattainedDualSlope | At zero the exponential conjugate is finite but no derivative is zero.
theorem exercise_5_4_8_d_obstruction :
    (0:ℝ) ∈ (exercise_5_4_8 univ exp).1 ∧ ¬∃ x, deriv exp x = 0 := by
  refine ⟨⟨0,?_⟩,by simp [exp_ne_zero]⟩
  rintro _ ⟨x,_,rfl⟩; simpa using (exp_pos x).le

-- 282:55-58 correction AttainedDualSlope | A supporting tangent of slope t and intercept b yields conjugate −b.
theorem exercise_5_4_8_d_corrected {I : Set ℝ} (hx : x ∈ I)
    (h : ∀ y ∈ I, f x+p*(y-x) ≤ f y) :
    p ∈ (exercise_5_4_8 I f).1 ∧ (exercise_5_4_8 I f).2 p = p*x-f x := by
  have u : IsGreatest ((fun y => p*y-f y) '' I) (p*x-f x) := by
    refine ⟨mem_image_of_mem _ hx,?_⟩
    rintro _ ⟨y,hy,rfl⟩; linarith [h y hy]
  exact ⟨u.bddAbove,u.csSup_eq⟩

-- 282:42-51 The printed involution fails at a raised endpoint.
-- On [0,1] the values away from zero already give the entire transform.
theorem exercise_5_4_8_b_obstruction :
    let I := Icc (0 : ℝ) 1
    let F := fun x : ℝ => if x = 0 then (1 : ℝ) else 0
    let D := exercise_5_4_8 I F
    let B := exercise_5_4_8 D.1 D.2
    ConvexOn ℝ I F ∧ D.1 = univ ∧ ContinuousOn D.2 D.1 ∧
      0 ∈ I ∧ 0 ∈ B.1 ∧ B.2 0 = 0 ∧ B.2 0 ≠ F 0 := by
  intro I F D B
  have nonneg (x) : 0 ≤ F x := by unfold F; split <;> norm_num
  have convex : ConvexOn ℝ I F := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb sum
    simp only [smul_eq_mul]
    by_cases zero : a * x + b * y = 0
    · have left : a * F x = a := by
        rcases mul_eq_zero.mp (show a * x = 0 by
          linarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]) with rfl | rfl <;> simp [F]
      have right : b * F y = b := by
        rcases mul_eq_zero.mp (show b * y = 0 by
          linarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]) with rfl | rfl <;> simp [F]
      simp [left, right, zero, sum, show F 0 = 1 by simp [F]]
    · rw [show F (a * x + b * y) = 0 by simp [F, zero]]
      exact add_nonneg (mul_nonneg ha (nonneg x)) (mul_nonneg hb (nonneg y))
  have upper (t) : max 0 t ∈ upperBounds ((fun x => t * x - F x) '' I) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (sub_le_self _ (nonneg x)).trans
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) hx.1).trans
        (mul_le_of_le_one_right (le_max_left _ _) hx.2))
  have finite (t) : t ∈ D.1 := ⟨_, upper t⟩
  have value (t) : D.2 t = max 0 t := by
    have one : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
    refine le_antisymm (csSup_le ((Set.nonempty_of_mem one).image _) (upper t)) (max_le ?_ ?_)
    · have limit : Tendsto (fun x => t * x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have continuous : Continuous (fun x => t * x) := continuous_const.mul continuous_id
        simpa using (continuous.tendsto 0).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      apply le_of_tendsto limit
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with x hx below
      have positive : 0 < x := hx
      have member : x ∈ I := ⟨positive.le, le_of_lt below⟩
      have bound : t * x - F x ≤ D.2 t := le_csSup (finite t) (mem_image_of_mem _ member)
      simpa [F, positive.ne'] using bound
    · have bound : t * 1 - F 1 ≤ D.2 t := le_csSup (finite t) (mem_image_of_mem _ one)
      simpa [F] using bound
  have greatest : IsGreatest ((fun t => 0 * t - D.2 t) '' D.1) 0 := by
    refine ⟨⟨0, finite 0, by simp [value]⟩, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    simp [value]
  have zero : B.2 0 = 0 := greatest.csSup_eq
  exact ⟨convex, Set.eq_univ_of_forall finite,
    (continuous_const.max continuous_id).continuousOn.congr (fun t _ => value t),
    ⟨le_rfl, zero_le_one⟩, greatest.bddAbove, zero, by simp [F, zero]⟩

-- The first assertion of (b) holds on every nonempty interval.
-- A slope between the one-sided derivatives supports the graph.
private theorem interiorSupport {I : Set ℝ} (convex : ConvexOn ℝ I f)
    (inside : x ∈ interior I) : ∃ p : ℝ, ∀ y ∈ I, f x + p * (y - x) ≤ f y := by
  refine ⟨derivWithin f (Ioi x) x, fun y member => ?_⟩
  rcases lt_trichotomy x y with right | equal | left
  · have bound := convex.rightDeriv_le_slope_of_mem_interior inside member right
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr right)] at bound
    linarith
  · simp [equal]
  · have bound := (convex.slope_le_leftDeriv_of_mem_interior member inside left).trans
      (convex.leftDeriv_le_rightDeriv_of_mem_interior inside)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr left)] at bound
    linarith

theorem exercise_5_4_8_b_domain {I : Set ℝ} (inhabited : I.Nonempty)
    (convex : ConvexOn ℝ I f) : (exercise_5_4_8 I f).1.Nonempty := by
  by_cases multiple : I.Nontrivial
  · obtain ⟨x, inside⟩ := convex.1.nontrivial_iff_nonempty_interior.mp multiple
    obtain ⟨p, support⟩ := interiorSupport convex inside
    exact ⟨p, (exercise_5_4_8_d_corrected (interior_subset inside) support).1⟩
  obtain ⟨x, member⟩ := inhabited
  refine ⟨0, (exercise_5_4_8_d_corrected (f := f) (p := 0) member ?_).1⟩
  intro y hy
  have equal : x = y := Classical.byContradiction fun h => multiple (Set.nontrivial_of_mem_mem_ne member hy h)
  simp [equal]

-- 282:42-51 At an interior point the supporting slope attains the
-- second supremum. At an endpoint approach along a segment and use
-- lower semicontinuity of the original function.
theorem exercise_5_4_8_b_corrected {I : Set ℝ} (convex : ConvexOn ℝ I f)
    (closed : LowerSemicontinuousOn f I) :
    let D := exercise_5_4_8 I f
    let B := exercise_5_4_8 D.1 D.2
    I ⊆ B.1 ∧ EqOn B.2 f I := by
  intro D B
  have upper (x) (hx : x ∈ I) : f x ∈ upperBounds ((fun t => x * t - D.2 t) '' D.1) := by
    rintro _ ⟨t, ht, rfl⟩
    exact sub_le_iff_le_add.mpr (exercise_5_4_8_c hx ht)
  have finite : I ⊆ B.1 := fun x hx => ⟨_, upper x hx⟩
  have contact (x) (hx : x ∈ I) (p) (support : ∀ y ∈ I, f x + p * (y - x) ≤ f y) :
      B.2 x = f x := by
    obtain ⟨hp, value⟩ := exercise_5_4_8_d_corrected hx support
    have greatest : IsGreatest ((fun t => x * t - D.2 t) '' D.1) (f x) :=
      ⟨⟨p, hp, by dsimp [D]; rw [value]; ring⟩, upper x hx⟩
    exact greatest.csSup_eq
  refine ⟨finite, fun x hx => ?_⟩
  by_cases multiple : I.Nontrivial
  · obtain ⟨y, inside⟩ := convex.1.nontrivial_iff_nonempty_interior.mp multiple
    have hy := interior_subset inside
    have dual : D.1.Nonempty := exercise_5_4_8_b_domain ⟨x, hx⟩ convex
    have convexB : ConvexOn ℝ B.1 B.2 := exercise_5_4_8_a dual D.2
    refine le_antisymm (csSup_le (dual.image _) (upper x hx)) ?_
    by_contra! gap
    obtain ⟨r, above, below⟩ := exists_between gap
    let z := fun t : ℝ => t • y + (1 - t) • x
    have points : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 ∧ z t ∈ interior I := by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht small
      have lt : t < 1 := small
      exact ⟨lt, convex.1.combo_interior_self_mem_interior inside hx
        (show 0 < t from ht) (sub_nonneg.mpr lt.le) (by ring)⟩
    have limit : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝[I] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, points.mono fun _ h => interior_subset h.2⟩
      have continuous : Continuous z := by unfold z; fun_prop
      simpa [z] using (continuous.tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • B.2 y + (1 - t) • B.2 x < r := by
      have continuous : Continuous (fun t : ℝ => t • B.2 y + (1 - t) • B.2 x) := by fun_prop
      exact ((continuous.continuousAt.eventually (gt_mem_nhds
        (show (0 : ℝ) • B.2 y + (1 - 0) • B.2 x < r by simpa using above)))).filter_mono
          nhdsWithin_le_nhds
    have right : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have highValues : ∀ᶠ t in 𝓝[>] (0 : ℝ), r < f (z t) :=
      limit.eventually (closed x hx r below)
    obtain ⟨t, positive, ⟨lt, hz⟩, low, high⟩ :=
      (right.and (points.and (small.and highValues))).exists
    obtain ⟨p, support⟩ := interiorSupport convex hz
    have bound : B.2 (z t) ≤ t • B.2 y + (1 - t) • B.2 x :=
      convexB.2 (finite hy) (finite hx) (le_of_lt positive) (sub_nonneg.mpr lt.le) (by ring)
    rw [contact _ (interior_subset hz) p support] at bound
    exact (not_lt_of_ge bound) (low.trans high)
  · apply contact x hx 0
    intro y hy
    have equal : x = y := Classical.byContradiction fun h => multiple (Set.nontrivial_of_mem_mem_ne hx hy h)
    simp [equal]

-- 282:59-68 exercise YoungFromPowers | The resulting nonnegative power inequality including both axes.
abbrev exercise_5_4_8_e := @Real.young_inequality_of_nonneg

-- 282:59-68 AttainedPowerConjugate | See AppendixC.Examples.p282_l59 for the maximizing argument on the closed ray.
-- 283:4-9 exercise ExponentialDual | The logarithmic conjugate on t>0 and its supporting inequality.
theorem exercise_5_4_8_f (hp : 0 < p) :
    (exercise_5_4_8 univ exp).2 p = p*log (p/exp 1) ∧
    ∀ x : ℝ, x*p ≤ exp x+p*log (p/exp 1) := by
  have u := exercise_5_4_8_d_corrected (f := exp) (p := p) (mem_univ (log p)) (by
    intro y _
    have k := mul_le_mul_of_nonneg_right (add_one_le_exp (y-log p)) hp.le
    rw [exp_sub,exp_log hp,div_mul_cancel₀ _ hp.ne'] at k
    rw [exp_log hp]; linarith)
  have e : (exercise_5_4_8 univ exp).2 p = p*log (p/exp 1) := by
    rw [u.2,exp_log hp,log_div hp.ne' (exp_pos _).ne',log_exp]; ring
  exact ⟨e,fun x => by rw [← e]; exact exercise_5_4_8_c (mem_univ _) u.1⟩

abbrev OrderMean := @p280_l43
abbrev UniformOrders := @p281_l04
abbrev GeometricOrderLimit := @exercise_5_4_1_a_positive
abbrev NegativeOrderPole := @p280_l46_obstruction
abbrev GeometricMeanExtension := @exercise_5_4_1_a
abbrev MaximumOrderLimit := @exercise_5_4_1_b
abbrev MinimumOrderLimit := @exercise_5_4_1_c
abbrev ConstantMean := @exercise_5_4_1_d_obstruction
abbrev OrderMeanComparison := @exercise_5_4_1_d_corrected
abbrev UniformConvexityError := @p281_l16
abbrev UniformPowerTangent := @exercise_5_4_2
abbrev CubicSineComparison := @exercise_5_4_3
abbrev LogCosineDomain := @exercise_5_4_4_a
abbrev ShiftedArccosDomain := @exercise_5_4_4_b
abbrev CubicRadicand := @exercise_5_4_4_c
abbrev PolarAngleMaximum := @exercise_5_4_4_d
abbrev PolarAsymptote := @p281_l38
abbrev MidpointCriterion := @exercise_5_4_5
abbrev VanishingSecants := @exercise_5_4_6_b
abbrev GraphTransport := @exercise_5_4_4_e
abbrev BoundedConvex := @exercise_5_4_6_a
abbrev ConvexRayLimits := @exercise_5_4_6_c
abbrev OneSidedConvexRates := @exercise_5_4_7_a
abbrev OrderedRateIntervals := @exercise_5_4_7_b
abbrev CountablyManyBends := @exercise_5_4_7_c
abbrev LegendrePair := @exercise_5_4_8
abbrev FenchelBound := @exercise_5_4_8_c
abbrev ConvexDual := @exercise_5_4_8_a
abbrev RaisedEndpoint := @exercise_5_4_8_b_obstruction
abbrev NonemptyDualDomain := @exercise_5_4_8_b_domain
abbrev LowerSemicontinuousBiconjugacy := @exercise_5_4_8_b_corrected
abbrev UnattainedDualSlope := @exercise_5_4_8_d_obstruction
abbrev AttainedDualSlope := @exercise_5_4_8_d_corrected
abbrev YoungFromPowers := @exercise_5_4_8_e
abbrev ExponentialDual := @exercise_5_4_8_f

end
end Zorich.MathematicalAnalysis1.Chapter05
