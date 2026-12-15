import Zorich.MathematicalAnalysis1.Chapter04.Alternants

namespace Zorich.MathematicalAnalysis1.Chapter04
noncomputable section
open Polynomial Set Filter Topology
variable {a b d : ℝ} {f : ℝ → ℝ} {P Q : ℝ[X]} {n : ℕ}

def extremeRun (r : ℝ → ℝ) (K : Set ℝ) (m : ℕ) (u : ℝ) :=
  ∃ x : ℕ → ℝ, (∀ i ≤ m, x i ∈ K ∧ r (x i) = (-1)^i*u) ∧
    ∀ i j, i < j → j ≤ m → x i < x j

lemma prependRun {K : Set ℝ} {r : ℝ → ℝ} {u z y : ℝ} (i : z ∈ K)
    (e : r z = u) (l : z < y) (h : extremeRun r (K ∩ Ici y) n (-u)) :
    extremeRun r K (n+1) u := by
  obtain ⟨x,k,t⟩ := h
  refine ⟨fun j => Nat.casesOn j z x,?_,?_⟩
  · rintro (_|j) hj
    · simpa using And.intro i e
    obtain ⟨w,v⟩ := k j (by omega)
    exact ⟨w.1,v.trans (by rw [pow_succ]; ring)⟩
  rintro (_|j) (_|m) hj hm
  · omega
  · exact l.trans_le (k m (by omega)).1.2
  · omega
  exact t j m (by omega) (by omega)

lemma compactLevel {K : Set ℝ} {r : ℝ → ℝ} (c : IsCompact K) (h : ContinuousOn r K) (u : ℝ) :
    IsCompact {x ∈ K | r x = u} :=
  c.of_isClosed_subset (h.preimage_isClosed_of_isClosed c.isClosed (isClosed_singleton (x := u)))
    inter_subset_left

-- Peel off the first constant-sign block, using a root in the gap before the next block.
lemma separateExtremes (n : ℕ) {K : Set ℝ} {r : ℝ → ℝ} {z : ℝ}
    (c : IsCompact K) (h : ContinuousOn r K) (i : IsLeast K z) (p : 0 < d)
    (k : ∀ x ∈ K, |r x| = d) :
    extremeRun r K (n+1) (r z) ∨
    ∃ Q : ℝ[X], Q.degree ≤ n ∧ (∀ x ∈ K, 0 < r x*Q.eval x) ∧
      ∀ x ≤ z, 0 < r z*Q.eval x := by
  induction n using Nat.strong_induction_on generalizing K z with
  | _ n ih =>
    have u := abs_pos.mp (p.trans_eq (k z i.1).symm)
    have same (x) (w : x ∈ K) (v : r x ≠ -r z) : r x = r z :=
      (abs_eq_abs.mp ((k x w).trans (k z i.1).symm)).resolve_right v
    by_cases t : {x ∈ K | r x = -r z}.Nonempty
    case neg =>
      right
      refine ⟨C (r z),degree_C_le.trans (by simp),fun x w => ?_,fun x _ => ?_⟩
      · rw [same x w (fun e => t ⟨x,w,e⟩),eval_C,← sq]; exact sq_pos_of_ne_zero u
      rw [eval_C,← sq]; exact sq_pos_of_ne_zero u
    obtain ⟨y,j⟩ := (compactLevel c h _).exists_isLeast t
    have l : z < y := (i.2 j.1.1).lt_of_ne (by
      intro e; have := j.1.2; rw [← e] at this; exact u (by linarith))
    have first : IsLeast (K ∩ Ici y) y := ⟨⟨j.1.1,Set.self_mem_Ici⟩,fun _ w => w.2⟩
    cases n with
    | zero =>
      exact .inl (prependRun i.1 rfl l (n := 0)
        ⟨fun _ => y,fun m hm => by
          obtain rfl := Nat.eq_zero_of_le_zero hm
          exact ⟨first.1,by simpa using j.1.2⟩,by intros; omega⟩)
    | succ n =>
      have tail := ih n (Nat.lt_succ_self n) (c.inter_right isClosed_Ici)
        (h.mono inter_subset_left) first (fun x w => k x w.1)
      rcases tail with a|⟨Q,b,q,v⟩
      · rw [j.1.2] at a
        exact .inl (prependRun i.1 rfl l a)
      obtain ⟨w,m⟩ := ((compactLevel c h (r z)).inter_right (isClosed_Iic (a := y))).exists_isGreatest
        ⟨z,⟨i.1,rfl⟩,l.le⟩
      have wy : w < y := (show w ≤ y from m.1.2).lt_of_ne (by
        intro e; have := m.1.1.2; rw [e,j.1.2] at this; exact u (by linarith))
      obtain ⟨s,ws,sy⟩ := exists_between wy
      have before (x : ℝ) (l' : x ≤ w) : 0 < r z*(Q * (X-C s)).eval x := by
        rw [eval_mul,eval_sub,eval_X,eval_C,← mul_assoc]
        have e := v x (l'.trans wy.le)
        rw [j.1.2,neg_mul] at e
        exact mul_pos_of_neg_of_neg (by linarith) (sub_neg.mpr (l'.trans_lt ws))
      right
      refine ⟨Q * (X-C s),?_,fun x hx => ?_,fun x hx => before x
        (hx.trans (i.2 m.1.1.1))⟩
      · rw [degree_mul,degree_X_sub_C,Nat.cast_succ]
        exact add_le_add b le_rfl
      rcases lt_or_ge x y with xy|yx
      · have e := same x hx (fun e => xy.not_ge (j.2 ⟨hx,e⟩))
        rw [e]
        exact before x (m.2 ⟨⟨hx,e⟩,xy.le⟩)
      rw [eval_mul,eval_sub,eval_X,eval_C,← mul_assoc]
      exact mul_pos (q x ⟨hx,yx⟩) (sub_pos.mpr (sy.trans_le yx))

lemma improveUniformly (p : a ≤ b) (h : ContinuousOn f (Icc a b)) (k : 0 < d)
    (l : ∀ x ∈ Icc a b, |f x| ≤ d)
    (q : ∀ x ∈ Icc a b, |f x| = d → 0 < f x*Q.eval x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ Icc a b, |f x-t*Q.eval x| < d := by
  let w (x : ℝ) := (d^2-(f x)^2+max 0 (f x*Q.eval x)) /
    (1+2*|f x*Q.eval x|+(Q.eval x)^2)
  have hc : ContinuousOn Q.eval (Icc a b) := Q.continuous.continuousOn
  have cw : ContinuousOn w (Icc a b) :=
    ((continuousOn_const.sub (h.pow 2)).add (continuousOn_const.sup (h.mul hc))).div
      ((continuousOn_const.add (continuousOn_const.mul (h.mul hc).abs)).add (hc.pow 2))
      (fun x _ => by positivity)
  obtain ⟨z,i,j⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr p) cw
  have wp : 0 < w z := by
    apply div_pos _ (by positivity)
    rcases (l z i).eq_or_lt with e|e
    · have v := q z i e
      rw [← sq_abs (f z),e,sub_self,zero_add,max_eq_right v.le]
      exact v
    nlinarith [le_max_left (0:ℝ) (f z*Q.eval z),sq_abs (f z),abs_nonneg (f z)]
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos wp)] with t ht
  intro x hx
  have tp := ht.1
  have ts := (lt_min_iff.mp ht.2).1
  have v : t < w x := (lt_min_iff.mp ht.2).2.trans_le (j hx)
  have e := (lt_div_iff₀ (by positivity : 0 < 1+2*|f x*Q.eval x|+(Q.eval x)^2)).mp v
  have r : (f x)^2 ≤ d^2 := by nlinarith [l x hx,abs_nonneg (f x),sq_abs (f x)]
  have s : t^2*(Q.eval x)^2 ≤ t*(Q.eval x)^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have m : (f x-t*Q.eval x)^2 < d^2 := by
    rcases le_total (f x*Q.eval x) 0 with a'|a'
    · rw [max_eq_left a',abs_of_nonpos a'] at e; nlinarith
    rw [max_eq_right a',abs_of_nonneg a'] at e
    have bound : t*(Q.eval x)^2 < d^2-(f x)^2+f x*Q.eval x := by
      nlinarith [mul_nonneg tp.le a']
    nlinarith [mul_lt_mul_of_pos_left bound tp,mul_nonneg (sub_nonneg.mpr ts.le)
      (sub_nonneg.mpr r),mul_nonneg tp.le a']
  nlinarith [sq_abs (f x-t*Q.eval x),abs_nonneg (f x-t*Q.eval x)]

-- 191:10-12 counterexample SingletonAlternation | On a singleton even an exact fit by one cannot have two ordered nodes.
theorem exercise_4_2_13_b_obstruction :
    ContinuousOn (fun _ : ℝ => (1:ℝ)) (Icc 0 0) ∧
      BestApproximation 0 0 (fun _ => 1) (exactClass 0) 1 ∧
      ¬ p191_l05 0 0 (fun _ => 1) 0 1 := by
  have k : boundedTarget 0 0 (fun _ => 1) := ⟨1,by simp⟩
  refine ⟨continuousOn_const,(bestIff le_rfl k).mpr ⟨by simp [exactClass],fun Q _ =>
    (errorLe le_rfl (M := 0) (by simp)).trans
      ((abs_nonneg _).trans (pointError k Q (left_mem_Icc.mpr le_rfl)))⟩,?_⟩
  rintro ⟨x,_,g,_,_⟩
  exact (g.2 0 1 Nat.zero_lt_one le_rfl).not_ge
    ((g.1 1 le_rfl).2.trans (g.1 0 (by decide)).1)

-- 191:10-12 correction AlternationCriterion | On a nondegenerate interval, separate the extremal signs and improve in one small polynomial direction.
theorem exercise_4_2_13_b_corrected (p : a < b) (h : ContinuousOn f (Icc a b)) {D : Set ℝ[X]}
    (u : D = exactClass n ∨ D = polyClass n) (i : P ∈ D) :
    BestApproximation a b f D P ↔ p191_l05 a b f n P := by
  have sub : D ⊆ polyClass n := by
    rcases u with rfl|rfl
    · exact fun _ j => le_of_eq j
    exact Subset.rfl
  refine ⟨fun m => ?_,fun k => (exercise_4_2_13_a h sub i k).1⟩
  let d := PolynomialError a b f P
  let r x := f x - P.eval x
  have c : ContinuousOn r (Icc a b) := h.sub P.continuous.continuousOn
  have v := boundedContinuous h
  have l (x) (hx : x ∈ Icc a b) : |r x| ≤ d := pointError v P hx
  obtain ⟨w,j,e⟩ := exercise_4_2_9 p.le h P.continuous.continuousOn
  have o : d = |r w| := e
  rcases (show 0 ≤ d by rw [o]; exact abs_nonneg _).eq_or_lt with z|z
  · let s := (b-a)/((n:ℝ)+1)
    have sp : 0 < s := div_pos (by linarith) (by positivity)
    have sb : ((n:ℝ)+1)*s = b-a := by unfold s; field_simp
    have g (i : ℕ) (hi : i ≤ n+1) : a+i*s ∈ Icc a b := by
      have : (i:ℝ) ≤ n+1 := by exact_mod_cast hi
      exact ⟨by simp [mul_nonneg (Nat.cast_nonneg i) sp.le],by nlinarith⟩
    refine ⟨fun i => a+i*s,1,⟨g,fun i j ij _ => by
      linarith [mul_lt_mul_of_pos_right (by exact_mod_cast ij : (i:ℝ)<j) sp]⟩,abs_one,fun i hi => ?_⟩
    have eq := abs_nonpos_iff.mp ((l _ (g i hi)).trans_eq z.symm)
    change r _ = _*d*_
    rw [eq,← z,mul_zero,zero_mul]
  let K := {x ∈ Icc a b | |r x| = d}
  have kc : IsCompact K := compactLevel isCompact_Icc c.abs d
  obtain ⟨y,hy⟩ := kc.exists_isLeast ⟨w,j,o.symm⟩
  rcases separateExtremes n kc (c.mono (fun _ hx => hx.1)) hy z (fun _ hx => hx.2) with
    ⟨x,t,g⟩|⟨Q,bq,t,_⟩
  · refine ⟨x,r y/d,⟨fun i hi => (t i hi).1.1,g⟩,?_,fun i hi => ?_⟩
    · rw [abs_div,hy.1.2,abs_of_pos z,div_self z.ne']
    change r _ = _*d*_
    rw [(t i hi).2]; field_simp
  have perturb : ∀ᶠ s in 𝓝[>] (0:ℝ), P+C s*Q ∈ D := by
    have dp : P.degree ≤ n := sub i
    have bound (s : ℝ) : (P+C s*Q).degree ≤ n := by
      by_cases hs : s = 0
      · simpa [hs] using dp
      exact (degree_add_le _ _).trans (max_le dp ((degree_C_mul hs).le.trans bq))
    rcases u with rfl|rfl
    · have co : Continuous (fun s : ℝ => P.coeff n + s * Q.coeff n) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have e0 : P.coeff n + 0 * Q.coeff n ≠ 0 := by
        simpa using coeff_ne_zero_of_eq_degree (show P.degree = n from i)
      have nz : ∀ᶠ s in 𝓝[>] (0:ℝ), P.coeff n + s * Q.coeff n ≠ 0 :=
        (co.continuousAt (x := 0)).continuousWithinAt.tendsto.eventually_ne e0
      filter_upwards [nz] with s hs
      apply degree_eq_of_le_of_coeff_ne_zero (bound s)
      rw [coeff_add,coeff_C_mul]; exact hs
    exact Eventually.of_forall bound
  obtain ⟨s,hs,imp⟩ := (perturb.and (improveUniformly (Q := Q) p.le c z l
    (fun x hx ex => t x ⟨hx,ex⟩))).exists
  obtain ⟨x,hx,eq⟩ := exercise_4_2_9 p.le h (P+C s*Q).continuous.continuousOn
  have j' := ((bestIff p.le v).mp m).2 _ hs
  exact ((imp x hx).not_ge (by
    change d ≤ PolynomialError _ _ _ _ at j'
    have k : PolynomialError a b f (P+C s*Q) = _ := eq
    rw [k,eval_add,eval_mul,eval_C,← sub_sub] at j'
    exact j')).elim

-- 191:13-14 counterexample DiscontinuousBest | The jump has limiting errors ±1 but never attains either.
theorem exercise_4_2_13_c :
    let F := fun x : ℝ => 1 + Real.sign x - x
    boundedTarget (-1) 1 F ∧ ¬ ContinuousOn F (Icc (-1) 1) ∧
      BestApproximation (-1) 1 F (polyClass 0) 1 ∧
      BestApproximation (-1) 1 F (exactClass 0) 1 ∧ ¬ p191_l05 (-1) 1 F 0 1 := by
  intro F
  have p : (-1:ℝ) ≤ 1 := by norm_num
  have l (x : ℝ) (i : x ∈ Icc (-1:ℝ) 1) : |F x-1| < 1 := by
    unfold F
    rcases lt_trichotomy x 0 with j|j|j
    · rw [Real.sign_of_neg j,abs_lt]; constructor <;> linarith [i.1]
    · norm_num [j]
    rw [Real.sign_of_pos j,abs_lt]; constructor <;> linarith [i.2]
  have h : boundedTarget (-1) 1 F := by
    refine ⟨2,fun x i => abs_le.mpr ?_⟩
    have q := abs_lt.mp (l x i); constructor <;> linarith
  have k (Q : ℝ[X]) (q : Q ∈ polyClass 0) : 1 ≤ PolynomialError (-1) 1 F Q := by
    by_contra! t
    obtain ⟨s,u,v⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1) (sub_pos.mpr t))
    obtain ⟨w,y⟩ := lt_min_iff.mp v
    have r := pointError h Q (show s ∈ Icc (-1:ℝ) 1 from ⟨by linarith,w.le⟩)
    have m := pointError h Q (show -s ∈ Icc (-1:ℝ) 1 from ⟨by linarith,by linarith⟩)
    have eq : Q.eval s = Q.eval (-s) := by
      rw [eq_C_of_degree_le_zero (show Q.degree ≤ 0 by simpa [polyClass] using q),eval_C,eval_C]
    simp only [F,Real.sign_of_pos u,Real.sign_of_neg (neg_neg_of_pos u),eq,abs_le] at r m
    linarith
  have e : PolynomialError (-1) 1 F 1 = 1 :=
    le_antisymm (errorLe p fun x i => by simpa using (l x i).le) (k _ (by simp [polyClass]))
  refine ⟨h,?_,(bestIff p h).mpr ⟨by simp [polyClass],fun Q q => e.trans_le (k Q q)⟩,
    (bestIff p h).mpr ⟨by simp [exactClass],fun Q q => e.trans_le (k Q (le_of_eq q))⟩,?_⟩
  · intro t
    have s : ContinuousOn Real.sign (Icc (-1:ℝ) 1) := by
      convert (t.add continuousOn_id).sub (continuousOn_const (c := (1:ℝ))) using 1
      funext x; simp [F] <;> ring
    exact p175_l42.2.2.2.2 ((s 0 (by norm_num)).continuousAt (Icc_mem_nhds (by norm_num) one_pos))
  rintro ⟨x,c,g,u,v⟩
  apply (l _ (g.1 0 (by omega))).ne
  simpa [e,u] using congrArg abs (v 0 (by omega))

-- 191:15-16 exercise AbsoluteValueConstant | On the asymmetric interval the unique best constant is one.
theorem exercise_4_2_13_d_zero :
    PolynomialError (-1) 2 abs 1 = 1 ∧
    ∀ D : Set ℝ[X], (1:ℝ[X]) ∈ D → D ⊆ polyClass 0 →
      BestApproximation (-1) 2 abs D 1 ∧ ∀ Q, BestApproximation (-1) 2 abs D Q → Q = 1 := by
  have h : ContinuousOn (abs : ℝ → ℝ) (Icc (-1) 2) := continuous_id.abs.continuousOn
  have e : PolynomialError (-1) 2 abs 1 = 1 := by
    apply le_antisymm (errorLe (by norm_num) ?_)
    · simpa using pointError (boundedContinuous h) 1 (show (0:ℝ) ∈ Icc (-1) 2 by norm_num)
    intro x i
    rw [eval_one,abs_le]
    have : |x| ≤ 2 := abs_le.mpr ⟨by linarith [i.1],i.2⟩
    constructor <;> linarith [abs_nonneg x]
  refine ⟨e,fun D u v => exercise_4_2_13_a h v u ⟨fun i => 2*i,-1,⟨?_,?_⟩,by norm_num,?_⟩⟩
  · intro i hi; interval_cases i <;> norm_num
  · intro i j ij _; exact mul_lt_mul_of_pos_left (by exact_mod_cast ij) (by norm_num)
  intro i hi; interval_cases i <;> norm_num [e]

-- 191:15-16 exercise AbsoluteValueLine | The line through the shifted endpoint values equioscillates at −1, 0 and 2.
theorem exercise_4_2_13_d_one :
    let L := C (1/3:ℝ)*X + C (2/3)
    L.degree = 1 ∧ PolynomialError (-1) 2 abs L = 2/3 ∧
    ∀ D : Set ℝ[X], L ∈ D → D ⊆ polyClass 1 →
      BestApproximation (-1) 2 abs D L ∧ ∀ Q, BestApproximation (-1) 2 abs D Q → Q = L := by
  intro L
  have h : ContinuousOn (abs : ℝ → ℝ) (Icc (-1) 2) := continuous_id.abs.continuousOn
  have y (x : ℝ) : L.eval x = 1/3*x + 2/3 := by simp [L]
  have e : PolynomialError (-1) 2 abs L = 2/3 := by
    apply le_antisymm (errorLe (by norm_num) ?_)
    · simpa [y,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)] using pointError (boundedContinuous h) L (show (0:ℝ) ∈ Icc (-1) 2 by norm_num)
    intro x i
    rw [y,abs_le]
    rcases le_total x 0 with t|t
    · rw [abs_of_nonpos t]; constructor <;> linarith [i.1]
    rw [abs_of_nonneg t]; constructor <;> linarith [i.2]
  refine ⟨?_,e,fun D u v => exercise_4_2_13_a h v u
    ⟨fun i => if i = 0 then -1 else if i = 1 then 0 else 2,1,⟨?_,?_⟩,abs_one,?_⟩⟩
  · unfold L
    rw [degree_add_eq_left_of_degree_lt] <;>
      norm_num [degree_C_mul (by norm_num : (1/3:ℝ) ≠ 0),degree_C (by norm_num : (2/3:ℝ) ≠ 0)]
  · intro i hi; interval_cases i <;> norm_num
  · intro i j ij hj
    have hi : i ≤ 1 := by omega
    interval_cases i <;> interval_cases j <;> norm_num at *
  intro i hi; interval_cases i <;> norm_num [e,y]

abbrev SingletonAlternation := @exercise_4_2_13_b_obstruction
abbrev AlternationCriterion := @exercise_4_2_13_b_corrected
abbrev DiscontinuousBest := @exercise_4_2_13_c
abbrev AbsoluteValueConstant := @exercise_4_2_13_d_zero
abbrev AbsoluteValueLine := @exercise_4_2_13_d_one

end
end Zorich.MathematicalAnalysis1.Chapter04
