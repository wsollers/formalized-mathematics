import Bridger.RealAnalysisConstructive.Chapter04.Mesh
import Mathlib.Analysis.MeanInequalitiesPow

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set Chapter02

variable {a b c d e u : ℝ} {n : ℕ}

theorem lemma_4_1_22 (p : 1 ≤ n) (i : u ∈ Icc (0:ℝ) 1) : (1-u)^n ≤ 1-u^n := by
  have a := pow_le_of_le_one i.1 i.2 (show n ≠ 0 by omega)
  have b := pow_le_of_le_one (sub_nonneg.mpr i.2) (sub_le_self 1 i.1) (show n ≠ 0 by omega)
  linarith

theorem p162_l05 (p : 1 ≤ d) (i : u ∈ Icc (0:ℝ) 1) : (1-u)^d ≤ 1-u^d := by
  linarith [Real.rpow_le_self_of_le_one i.1 i.2 p,
    Real.rpow_le_self_of_le_one (sub_nonneg.mpr i.2) (sub_le_self 1 i.1) p]

theorem corollary_4_1_23 (p : 0 < n) (h : 0 ≤ a) (o : a ≤ b) :
    root n b-root n a ≤ root n (b-a) := by
  have k : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from p)
  have t := Real.rpow_add_le_add_rpow h (sub_nonneg.mpr o)
    (inv_nonneg.mpr (Nat.cast_nonneg n : (0:ℝ) ≤ n)) (inv_le_one_of_one_le₀ k)
  rw [show a+(b-a) = b by ring] at t
  unfold root; linarith

theorem p162_l10 (p : 0 < n) (q : 0 < e) :
    Radius (root n) (Ici 0) e (e^n) := by
  have aux {x y : ℝ} (l : 0 ≤ x) (o : x ≤ y) (t : |y-x| < e^n) :
      |root n y-root n x| ≤ e := by
    have m : root n x ≤ root n y := Real.rpow_le_rpow l o (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr m)]
    apply (corollary_4_1_23 p l o).trans
    calc
      _ ≤ root n (e^n) := Real.rpow_le_rpow (sub_nonneg.mpr o)
        ((le_abs_self _).trans t.le) (by positivity)
      _ = e := (rootBridge p q.le rfl).symm
  refine ⟨pow_pos q _,fun x i y j t => ?_⟩
  rcases le_total y x with h|h
  · exact aux j h t
  · rw [abs_sub_comm]; rw [abs_sub_comm] at t; exact aux i h t

theorem p162_l11 (p : 0 < n) (q : 0 < e) (l : 0 ≤ a) (r : 0 ≤ b)
    (t : |a-b| < e^n) : |root n a-root n b| < e := by
  have aux {x y : ℝ} (i : 0 ≤ x) (o : x ≤ y) (k : |y-x| < e^n) :
      |root n y-root n x| < e := by
    have m : root n x ≤ root n y := Real.rpow_le_rpow i o (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr m)]
    apply (corollary_4_1_23 p i o).trans_lt
    calc
      _ < root n (e^n) := Real.rpow_lt_rpow (sub_nonneg.mpr o)
        ((le_abs_self _).trans_lt k) (by positivity)
      _ = e := (rootBridge p q.le rfl).symm
  rcases le_total b a with h|h
  · exact aux r h t
  · rw [abs_sub_comm]; rw [abs_sub_comm] at t; exact aux l h t

theorem exercise_4_1_15_hint (p : 0 < n) (x : ℝ) :
    (0 ≤ x → signedRoot n x = root n x) ∧
    (x ≤ 0 → signedRoot n x = -root n (-x)) ∧ signedRoot n (-x) = -signedRoot n x := by
  have z : root n 0 = 0 := (rootBridge p le_rfl (zero_pow p.ne' : (0:ℝ)^n = 0)).symm
  refine ⟨fun t => ?_,fun t => ?_,?_⟩
  · simp [signedRoot,max_eq_left t,max_eq_right (neg_nonpos.mpr t),z]
  · simp [signedRoot,max_eq_right t,max_eq_left (neg_nonneg.mpr t),z]
  · simp [signedRoot]

lemma clipDist (x y : ℝ) : |max x 0-max y 0| ≤ |x-y| := by
  rcases le_total x 0 with u|u <;> rcases le_total y 0 with v|v
  · rw [max_eq_right u,max_eq_right v,sub_self,abs_zero]; exact abs_nonneg _
  · rw [max_eq_right u,max_eq_left v,zero_sub,abs_neg,abs_of_nonneg v]; linarith [neg_le_abs (x-y)]
  · rw [max_eq_left u,max_eq_right v,sub_zero,abs_of_nonneg u]; linarith [le_abs_self (x-y)]
  · rw [max_eq_left u,max_eq_left v]

theorem exercise_4_1_15 (p : 0 < n) (o : Odd n) (q : 0 < e) :
    (∀ z, signedRoot n z ^ n = z ∧ signedRoot n (z^n) = z) ∧
    Radius (signedRoot n) univ e ((e/2)^n) := by
  have h := p162_l10 p (half_pos q)
  refine ⟨definition_2_2_9 p o, h.1,fun x _ y _ t => ?_⟩
  have u := h.2 _ (le_max_right x 0) _ (le_max_right y 0) ((clipDist x y).trans_lt t)
  have v := h.2 _ (le_max_right (-x) 0) _ (le_max_right (-y) 0)
    ((clipDist (-x) (-y)).trans_lt (by rw [neg_sub_neg,abs_sub_comm]; exact t))
  unfold signedRoot
  rw [show ∀ a b c d : ℝ, a-b-(c-d) = (a-c)-(b-d) by intros; ring]
  exact (abs_sub _ _).trans (by linarith)

theorem exercise_4_1_14 : UC (signedRoot 3) univ ∧
    ∀ x : ℝ, x ≤ 0 → signedRoot 3 (-x) = -signedRoot 3 x :=
  ⟨fun _ q => ⟨_,(exercise_4_1_15 (by decide : 0 < 3) (by decide) q).2⟩,
    fun x _ => (exercise_4_1_15_hint (by decide : 0 < 3) x).2.2⟩

theorem p158_l17_counterexample (f : ℝ → ℝ) : Lip f {0} 1 := by
  intro x i y j
  simp only [mem_singleton_iff] at i j
  simp [i,j]

lemma rootWitness (p : 1 < n) (q : 0 < c) {K : ℝ} (k : 0 < K) :
    ∃ t : ℝ, 0 < t ∧ t^n ≤ c ∧ K*t^n < t := by
  let t := min (min c 1) (1/(2*K))
  have h : 0 < t := by unfold t; positivity
  have u : t ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have v : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have w : t*(2*K) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2*K)).mp (min_le_right _ _)
  refine ⟨t,h,(pow_le_of_le_one h.le v (by omega : n ≠ 0)).trans u,?_⟩
  have a := pow_le_of_le_one h.le v (by omega : n-1 ≠ 0)
  have b : K*t^(n-1) < 1 := by nlinarith
  have l := mul_lt_mul_of_pos_right b h
  rwa [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n),one_mul] at l

theorem p158_l17_corrected (p : 1 < n) (q : 0 < c) {K : ℝ} (k : 0 < K) :
    ¬ Lip (root n) (Icc 0 c) K := by
  obtain ⟨t,h,u,v⟩ := rootWitness p q k
  have r : 0 < n := by omega
  intro H
  have w := H (t^n) ⟨pow_nonneg h.le _,u⟩ 0 ⟨le_rfl,q.le⟩
  rw [← rootBridge r h.le rfl,← rootBridge r le_rfl (zero_pow r.ne' : (0:ℝ)^n = 0),
    sub_zero,sub_zero,abs_of_pos h,abs_of_pos (pow_pos h n)] at w
  exact v.not_ge w

theorem exercise_4_1_14_corrected (p : 1 < n) (o : Odd n) (i : (0:ℝ) ∈ Icc a b)
    (s : a < b) {K : ℝ} (k : 0 < K) : ¬ Lip (signedRoot n) (Icc a b) K := by
  have r : 0 < n := by omega
  intro H
  have z := (exercise_4_1_15_hint r 0).1 le_rfl
  rw [← rootBridge r le_rfl (zero_pow r.ne' : (0:ℝ)^n = 0)] at z
  rcases lt_or_ge 0 b with q|q
  · obtain ⟨t,h,u,v⟩ := rootWitness p q k
    have w := H (t^n) ⟨i.1.trans (pow_nonneg h.le _),u⟩ 0 i
    rw [(definition_2_2_9 r o _).2,z,sub_zero,sub_zero,abs_of_pos h,abs_of_pos (pow_pos h _)] at w
    exact v.not_ge w
  · obtain ⟨t,h,u,v⟩ := rootWitness p (show 0 < -a by linarith) k
    have w := H ((-t)^n) (by rw [o.neg_pow]; exact ⟨by linarith,
      (neg_nonpos.mpr (pow_nonneg h.le n)).trans i.2⟩) 0 i
    rw [(definition_2_2_9 r o _).2,z,sub_zero,sub_zero,o.neg_pow,abs_neg,abs_neg,
      abs_of_pos h,abs_of_pos (pow_pos h _)] at w
    exact v.not_ge w

theorem p156_l25 : UC (signedRoot 3) univ ∧ ∀ K > 0, ¬ Lip (signedRoot 3) univ K := by
  refine ⟨exercise_4_1_14.1,fun K k h => ?_⟩
  apply exercise_4_1_14_corrected (by decide : 1 < 3) (by decide)
    (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) zero_lt_one k
  exact fun x _ y _ => h x trivial y trivial

theorem p158_l21 (h : 0 < a) (k : 0 < b) :
    |Real.sqrt b-Real.sqrt a| = |(b-a)/(Real.sqrt b+Real.sqrt a)| := by
  congr 1; rw [eq_div_iff (by positivity)]
  nlinarith [Real.sq_sqrt h.le,Real.sq_sqrt k.le]

theorem p158_l35 (m : ℕ) (h : 0 < a) (k : 0 < b)
    (u : a < 1/2^(2*m+2)) (v : b < 1/2^(2*m+2)) :
    (2:ℝ)^m < 1/(Real.sqrt b+Real.sqrt a) := by
  have aux {x : ℝ} (l : 0 < x) (t : x < 1/2^(2*m+2)) : Real.sqrt x*2^m < 1/2 := by
    rw [lt_div_iff₀ (by positivity),pow_add,mul_comm (2:ℕ) m,pow_mul] at t
    have z : (Real.sqrt x*2^m)^2 < (1/2:ℝ)^2 := by
      rw [mul_pow,Real.sq_sqrt l.le]; nlinarith
    nlinarith
  rw [lt_div_iff₀ (by positivity)]
  linarith [aux h u,aux k v]

theorem p158_l19 (q : 0 < c) {K : ℝ} (k : 0 < K) : ¬ Lip Real.sqrt (Ioc 0 c) K := by
  obtain ⟨m,w⟩ := pow_unbounded_of_one_lt K (by norm_num : (1:ℝ) < 2)
  let y := min c (1/2^(2*m+2))/2
  have t : 0 < y := by unfold y; positivity
  have u : y < min c (1/2^(2*m+2)) := half_lt_self (by positivity)
  obtain ⟨a,b⟩ := lt_min_iff.mp u
  intro H
  have v := H y ⟨t,a.le⟩ (y/2) ⟨half_pos t,(half_lt_self t).le.trans a.le⟩
  rw [p158_l21 (half_pos t) t,abs_div,abs_of_pos (by positivity :
    0 < Real.sqrt y+Real.sqrt (y/2)),div_eq_mul_one_div,mul_comm] at v
  exact (w.trans (p158_l35 m (half_pos t) t ((half_lt_self t).trans b) b)).not_ge
    (le_of_mul_le_mul_right v (abs_pos.mpr (sub_ne_zero.mpr (half_lt_self t).ne')))

abbrev UnitPowerComplement := @lemma_4_1_22
abbrev RealPowerComplement := @p162_l05
abbrev RootIncrementBound := @corollary_4_1_23
abbrev NonnegativeRootRadius := @p162_l10
abbrev StrictRootOutput := @p162_l11
abbrev RootReflection := @exercise_4_1_15_hint
abbrev OddRootRadius := @exercise_4_1_15
abbrev SignedCubeRoot := @exercise_4_1_14
abbrev SingletonLipschitz := @p158_l17_counterexample
abbrev RootSlopeFailure := @p158_l17_corrected
abbrev OddRootSlopeFailure := @exercise_4_1_14_corrected
abbrev UniformWithoutSlope := @p156_l25
abbrev SquareRootSecant := @p158_l21
abbrev DyadicSlopeGrowth := @p158_l35
abbrev OpenEndRootFailure := @p158_l19
end
end Bridger.RealAnalysisConstructive.Chapter04
