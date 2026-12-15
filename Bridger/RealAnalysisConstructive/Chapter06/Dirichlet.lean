import Bridger.RealAnalysisConstructive.Chapter06.Parameters

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Real Filter Topology Chapter04 Chapter05 MeasureTheory
variable {f g F G : ℝ → ℝ} {a b c d x y M : ℝ}

def p237_l62 (f G : ℝ → ℝ) (P : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, G (P (k+1))*(f (P (k+1))-f (P k))

theorem p238_l03 (f G : ℝ → ℝ) (P : ℕ → ℝ) (n : ℕ) :
    f (P n)*G (P n)-f (P 0)*G (P 0) =
      p237_l62 f G P n+∑ k ∈ Finset.range n, f (P k)*(G (P (k+1))-G (P k)) := by
  unfold p237_l62
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ]; linarith

lemma productInt (u : AntitoneOn f (Ici a)) (v : LocalUC g (Ici a)) (i : a ≤ x) (j : a ≤ y) :
    IntervalIntegrable (fun t => f t*g t) volume x y := by
  have m := ordConnected_Ici.uIcc_subset (show x ∈ Ici a from i) (show y ∈ Ici a from j)
  exact (u.mono m).intervalIntegrable.mul_continuousOn (ucCont (v (le_min i j) (i.trans (le_max_left _ _))))

theorem exercise_6_5_12_hint (u : AntitoneOn f (Ici a)) (v : LocalUC g (Ici a))
    (i : a ≤ x) (o : x ≤ y) (q : 0 < d) (A : 0 < M) (w : ∀ t ∈ Icc x y, |g t| ≤ M)
    {n : ℕ} {P : ℕ → ℝ} (m : Partition x y n P) (h : Short P n d) :
    |(∫ t in x..y, f t*g t) -
      (f y*area g a y-f x*area g a x-p237_l62 f (area g a) P n)| ≤ M*d*(f x-f y) := by
  let H := area g a
  have l {r} (k : r ≤ n) := i.trans (node m k).1
  have L (r) (k : r ≤ n) : |(∫ t in P 0..P r, f t*g t) -
      (f (P r)*H (P r)-f (P 0)*H (P 0)-p237_l62 f H P r)| ≤ M*d*(f (P 0)-f (P r)) := by
    induction r with
    | zero => simp [p237_l62]
    | succ r ih =>
      have R : r ≤ n := by omega
      have z := m.2.2 r k
      have T := sub_nonneg.mpr (u (l R) (l k) z)
      have D := ucCont (v (l R) (l k))
      have C : H (P (r+1))-H (P r) = ∫ t in P r..P (r+1), g t := by
        unfold H
        rw [← localCut ordConnected_Ici v (mem_Ici.mpr le_rfl) (l k) (l R),add_sub_cancel_left,areaEq z D]
      let J := fun t => f t*g t-f (P r)*g t
      have K : |∫ t in P r..P (r+1), J t| ≤ M*d*(f (P r)-f (P (r+1))) := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M*(f (P r)-f (P (r+1)))) ?_).trans ?_
        · intro t j
          rw [uIoc_of_le z] at j
          have n := (l R).trans j.1.le
          unfold J
          rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr (u (l R) n j.1.le)),mul_comm]
          exact mul_le_mul (w t (cell m k (Ioc_subset_Icc_self j)))
            (by linarith [u n (l k) j.2]) (by linarith [u (l R) n j.1.le]) A.le
        · rw [abs_of_nonneg (sub_nonneg.mpr z),mul_right_comm]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h r k).le A.le) T
      unfold J at K
      rw [intervalIntegral.integral_sub (productInt u v (l R) (l k))
        ((D.intervalIntegrable_of_Icc z).const_mul _),intervalIntegral.integral_const_mul,← C] at K
      rw [← intervalIntegral.integral_add_adjacent_intervals (productInt u v (l (Nat.zero_le _)) (l R))
        (productInt u v (l R) (l k)),show p237_l62 f H P (r+1) =
          p237_l62 f H P r+H (P (r+1))*(f (P (r+1))-f (P r)) by
            simp [p237_l62,Finset.sum_range_succ]]
      obtain ⟨U,V⟩ := abs_le.mp (ih R)
      obtain ⟨W,Z⟩ := abs_le.mp K
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  simpa only [m.1,m.2.1] using L n le_rfl

theorem p238_l10 (u : AntitoneOn f (Ici a)) (v : LocalUC g (Ici a)) (i : a ≤ x) (o : x ≤ y)
    (e : ℝ) (p : 0 < e) : ∃ d > 0, ∀ n P, Partition x y n P → Short P n d →
      |p237_l62 f (area g a) P n -
        (f y*area g a y-f x*area g a x-(∫ t in x..y, f t*g t))| ≤ e := by
  obtain ⟨M,q,w⟩ := p193_l33 (v i (i.trans o)) (Subset.refl _)
  have T := sub_nonneg.mpr (u i (i.trans o) o)
  have D : 0 < M*(f x-f y)+1 := by positivity
  refine ⟨_,(budget p (show 0 ≤ M*(f x-f y) by positivity)).1,fun n P m h => ?_⟩
  have k := exercise_6_5_12_hint u v i o (budget p (show 0 ≤ M*(f x-f y) by positivity)).1 q w m h
  have A := (budget p (show 0 ≤ M*(f x-f y) by positivity)).2
  rw [sub_zero] at k A
  exact abs_le.mpr ⟨by linarith [(abs_le.mp k).1],by linarith [(abs_le.mp k).2]⟩

theorem exercise_6_5_12 (u : AntitoneOn f (Ici a)) (n : ∀ t ≥ a, 0 ≤ f t)
    (w : Tendsto f atTop (𝓝 0)) (v : LocalUC g (Ici a)) (k : ∀ t ≥ a, |area g a t| < M) :
    Converges atTop (fun y => ∫ t in a..y, f t*g t) := by
  have Q := (abs_nonneg _).trans_lt (k a le_rfl)
  apply smallIff.mp
  intro e p
  obtain ⟨b,r⟩ := eventually_atTop.mp (w.eventually (gt_mem_nhds (show 0 < e/(4*M) by positivity)))
  have L (x y : ℝ) (i : max a b ≤ x) (o : x ≤ y) :
      |(∫ t in a..y, f t*g t)-(∫ t in a..x, f t*g t)| < e := by
    have j := (le_max_left a b).trans i
    have l := j.trans o
    obtain ⟨d,q,h⟩ := p238_l10 u v j o _ (half_pos p)
    obtain ⟨_,m,s⟩ := p184_l38 o q
    have B {N P} (m : Partition x y N P) : |p237_l62 f (area g a) P N| ≤ M*(f x-f y) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ t ∈ Finset.range N, M*(f (P t)-f (P (t+1))) := by
          refine Finset.sum_le_sum fun t i => ?_
          have z := Finset.mem_range.mp i
          have T := j.trans (node m z).1
          have A := u (j.trans (node m z.le).1) T (m.2.2 _ z)
          rw [abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr A)]
          exact mul_le_mul_of_nonneg_right (k _ T).le (sub_nonneg.mpr A)
        _ = _ := by
          rw [← Finset.mul_sum,Finset.sum_sub_distrib]
          have A := Finset.sum_range_sub (fun t => f (P t)) N
          rw [Finset.sum_sub_distrib,m.1,m.2.1] at A
          congr 1; linarith
    have A (t) (z : a ≤ t) : |f t*area g a t| ≤ f t*M := by
      rw [abs_mul,abs_of_nonneg (n _ z)]
      exact mul_le_mul_of_nonneg_left (k _ z).le (n _ z)
    have H := (lt_div_iff₀ (show 0 < 4*M by positivity)).mp (r x ((le_max_right _ _).trans i))
    rw [← intervalIntegral.integral_add_adjacent_intervals (productInt u v le_rfl j)
      (productInt u v j l),add_sub_cancel_left]
    obtain ⟨C,D⟩ := abs_le.mp (A x j)
    obtain ⟨E,F⟩ := abs_le.mp (A y l)
    obtain ⟨I,J⟩ := abs_le.mp (B m)
    obtain ⟨U,V⟩ := abs_le.mp (h _ _ m s)
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  refine ⟨Ici (max a b),Ici_mem_atTop _,fun x i y j => ?_⟩
  rcases le_total x y with o|o
  · rw [abs_sub_comm]; exact L x y i o
  · exact L y x j o

theorem exercise_6_5_11_hint (o : a ≤ b) (u : UD f F (Icc a b)) (v : UC g (Icc a b)) :
    area (fun t => f t*g t) a b = f b*area g a b-area (fun t => F t*area g a t) a b := by
  simpa [areaSelf] using proposition_6_5_3 o u (theorem_6_3_1 ordConnected_Icc v (left_mem_Icc.mpr o))

theorem proposition_6_5_19 (D : ∀ b ≥ a, UD f F (Icc a b)) (u : AntitoneOn f (Ici a))
    (n : ∀ t ≥ a, 0 ≤ f t) (w : Tendsto f atTop (𝓝 0)) (v : LocalUC g (Ici a))
    (k : ∀ t ≥ a, |area g a t| < M) : AtRight (fun t => f t*g t) a := by
  obtain ⟨L,t⟩ := exercise_6_5_12 u n w v k
  refine ⟨L,t.congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with y i
  exact (areaEq i ((continuousD (D _ i)).mul (ucCont (v (mem_Ici.mpr le_rfl) i)))).symm

theorem exercise_6_5_11 (D : ∀ b ≥ a, UD f F (Icc a b)) (u : AntitoneOn f (Ici a))
    (n : ∀ t ≥ a, 0 ≤ f t) (w : Tendsto f atTop (𝓝 0)) (v : LocalUC g (Ici a))
    (k : ∀ t ≥ a, |area g a t| < M) : AtRight (fun t => f t*g t) a := by
  have W (x) (i : a ≤ x) : F x ≤ 0 := by
    have q := (withinD (D (x+1) (by linarith)) (show x ∈ Icc a (x+1) from ⟨i,by linarith⟩))
    have N := q.mono_of_mem_nhdsWithin (s := Ici x) (by
      exact mem_of_superset (Ico_mem_nhdsGE (show x < x+1 by linarith))
        (fun y j => ⟨i.trans j.1,j.2.le⟩))
    have H : AccPt x (𝓟 (Ici x)) := by
      rw [accPt_principal_iff_nhdsWithin,show Ici x \ {x} = Ioi x by ext; simp <;> grind]
      infer_instance
    exact N.nonpos_of_antitoneOn H (u.mono (Ici_subset_Ici.mpr i))
  have U : LocalUC F (Ici a) := fun _ i _ j =>
    restrictUC (proposition_6_1_11 (D _ j)) (Icc_subset_Icc_left i)
  have H : LocalUC (area g a) (Ici a) := fun _ i _ j => restrictUC
    (contUC (continuousD (theorem_6_3_1 ordConnected_Icc (v (mem_Ici.mpr le_rfl) j) (left_mem_Icc.mpr j))))
    (Icc_subset_Icc_left i)
  have C : AtRight (fun t => -M*F t) a := by
    refine ⟨-M*(0-f a),((w.sub_const (f a)).const_mul (-M)).congr' ?_⟩
    filter_upwards [eventually_ge_atTop a] with b i
    rw [areaScale i (ucCont (U (mem_Ici.mpr le_rfl) i)),corollary_6_3_6 ordConnected_Icc (D b i)
      (left_mem_Icc.mpr i) (right_mem_Icc.mpr i)]
  obtain ⟨L,t⟩ := dominated ordConnected_Ici
    (f := fun t => F t*area g a t) (fun _ i _ j => contUC ((ucCont (U i j)).mul (ucCont (H i j))))
    (fun _ i _ j => contUC (continuousOn_const.mul (ucCont (U i j)))) (mem_Ici.mpr le_rfl) (Ici_mem_atTop a)
    (fun x i => by rw [abs_mul,abs_of_nonpos (W _ i)]; simp only [Pi.mul_apply]; nlinarith [mul_nonpos_of_nonpos_of_nonneg (W _ i) (sub_nonneg.mpr (k _ i).le)]) C
  have B : Tendsto (fun b => f b*area g a b) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ (by simpa using w.mul_const M)
    filter_upwards [eventually_ge_atTop a] with x i
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (n _ i)]
    exact mul_le_mul_of_nonneg_left (k _ i).le (n _ i)
  exact ⟨_,(B.sub t).congr' ((eventually_ge_atTop a).mono fun b i =>
    (exercise_6_5_11_hint i (D b i) (v (mem_Ici.mpr le_rfl) i)).symm)⟩

abbrev p234_l29 := @exercise_5_3_16_a
abbrev exercise_6_5_1_parts := @exercise_5_3_16_parts
abbrev exercise_6_5_1 := @exercise_5_3_16_a

theorem exercise_6_5_2 :
    UD (fun x => 1*x) (fun _ => 1) univ ∧ UD (fun _ => 1) (fun _ => 0) univ ∧
    Upper (fun t => 1*t*0) 0 0 ∧ Tendsto (area (fun _ => 1*1) 0) atTop atTop ∧
    Tendsto (fun t : ℝ => 1*t*1) atTop atTop := by
  refine ⟨exercise_6_1_1_b _,exercise_6_1_1_a _,?_,?_,?_⟩
  · change Tendsto (fun t : ℝ => area _ 0 t) atTop _
    simp [areaConst]
  · change Tendsto (fun t : ℝ => area _ 0 t) atTop atTop
    simpa [areaConst] using (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  · simpa only [one_mul,mul_one] using (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)

theorem exercise_6_5_2_hint : Tendsto (fun t => -cos t/t) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_inv_atTop_zero (𝕜 := ℝ))
  filter_upwards [eventually_gt_atTop 0] with x p
  rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos p,← one_div]
  exact div_le_div_of_nonneg_right (abs_cos_le_one _) p.le

def p234_l73 (n : ℕ) (F : ℝ → ℝ) (a x : ℝ) :=
  1/(n.factorial:ℝ)*area (fun t => (x-t)^n*F t) a x

theorem exercise_6_5_3 (n : ℕ) (o : a ≤ x) (u : UD f F (Icc a x)) :
    p234_l73 (n+1) F a x = p234_l73 n f a x-(x-a)^(n+1)*f a/((n+1).factorial:ℝ) := by
  have D : UD (fun t => (x-t)^(n+1)) (fun t => -((n:ℝ)+1)*(x-t)^n) (Icc a x) := by
    apply compactD _ (by fun_prop)
    intro t _
    apply (((hasDerivAt_id' t).const_sub x).pow (n+1)).congr_deriv
    push_cast; ring
  unfold p234_l73
  rw [proposition_6_5_3 o D u,show (fun t => -((n:ℝ)+1)*(x-t)^n*f t) =
    (fun t => -((n:ℝ)+1)*((x-t)^n*f t)) by ext; ring,
    areaScale (f := fun t => (x-t)^n*f t) o ((show ContinuousOn (fun t => (x-t)^n) (Icc a x) by fun_prop).mul (continuousD u)),
    sub_self,zero_pow (Nat.succ_ne_zero _),Nat.factorial_succ]
  push_cast
  have := Nat.factorial_pos n
  field_simp; ring

theorem p234_l78 (n : ℕ) (o : a ≤ x) (D : ℕ → ℝ → ℝ)
    (u : ∀ k ≤ n, UD (D k) (D (k+1)) (Icc a x)) :
    D 0 x = (∑ k ∈ Finset.range (n+1), (x-a)^k*D k a/(k.factorial:ℝ)) +
      p234_l73 n (D (n+1)) a x := by
  induction n with
  | zero =>
    simp only [Nat.zero_add,Finset.sum_range_one,pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,
      div_one,p234_l73,corollary_6_3_6 ordConnected_Icc (u 0 le_rfl) (left_mem_Icc.mpr o)
        (right_mem_Icc.mpr o)]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ,exercise_6_5_3 n o (u (n+1) le_rfl)]
    linarith [ih (fun k m => u k (Nat.le_succ_of_le m))]

abbrev RightStieltjesSum := @p237_l62
abbrev TaylorFromParts := @p234_l78
abbrev DiscreteParts := @p238_l03
abbrev StieltjesError := @exercise_6_5_12_hint
abbrev StieltjesParts := @p238_l10
abbrev MonotoneDirichlet := @exercise_6_5_12
abbrev PrimitivePartsHint := @exercise_6_5_11_hint
abbrev IntegralDirichletTest := @proposition_6_5_19
abbrev DirichletByParts := @exercise_6_5_11
abbrev ConvergentSincTail := @p234_l29
abbrev SincParts := @exercise_6_5_1_parts
abbrev SincConvergenceExercise := @exercise_6_5_1
abbrev InfiniteBoundaryCounterexample := @exercise_6_5_2
abbrev OscillatoryBoundaryHint := @exercise_6_5_2_hint
abbrev TaylorRemainder := @p234_l73
abbrev TaylorRecursion := @exercise_6_5_3

end
end Bridger.RealAnalysisConstructive.Chapter06
