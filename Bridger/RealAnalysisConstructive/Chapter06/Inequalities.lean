import Bridger.RealAnalysisConstructive.Chapter06.Tests

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Real Filter Chapter04 Chapter05
variable {f g F G : ℝ → ℝ} {a b c x y p q : ℝ}

theorem exercise_6_4_5_a (u : UD f F (Icc a b)) (v : UD F G (Icc a b))
    (k : ∀ z ∈ Icc a b, G z ≤ 0) (i : p ∈ Icc a b) (j : x ∈ Icc a b) :
    f x ≤ f p+F p*(x-p) :=
  exercise_6_4_5_a_hint ordConnected_Icc u ((corollary_6_3_9 ordConnected_Icc v k).2.1 le_rfl) i j

theorem exercise_6_4_5_b_hint (o : a < b) (u : UD f F (Icc a b)) (v : UD F G (Icc a b))
    (k : ∀ z ∈ Icc a b, G z ≤ 0) : F b ≤ dq f a b ∧ dq f a b ≤ F a := by
  have t := (corollary_6_3_9 ordConnected_Icc v k).2.1 le_rfl
  have i := left_mem_Icc.mpr o.le
  have j := right_mem_Icc.mpr o.le
  have A := areaMono o.le (continuousOn_const (c := F b)) (continuousD v) (fun _ l => t l j l.2)
  have B := areaMono o.le (continuousD v) (continuousOn_const (c := F a)) (fun _ l => t i l l.1)
  rw [areaConst,corollary_6_3_6 ordConnected_Icc u i j] at A B
  exact ⟨(le_div_iff₀ (sub_pos.mpr o)).mpr A,(div_le_iff₀ (sub_pos.mpr o)).mpr B⟩

theorem exercise_6_4_5_b_corrected (o : a < b) (u : UD f F (Icc a b)) (v : UD F G (Icc a b))
    (k : ∀ z ∈ Icc a b, G z ≤ 0) (j : x ∈ Icc a b) :
    0 ≤ f x-(f a+dq f a b*(x-a)) := by
  have t := (corollary_6_3_9 ordConnected_Icc v k).2.1 le_rfl
  have i := left_mem_Icc.mpr o.le
  have l := right_mem_Icc.mpr o.le
  have r : ContinuousOn (fun _ => dq f a b) (Icc a b) := continuousOn_const
  rcases le_total (dq f a b) (F x) with d|d
  · have m := ordConnected_Icc.out i j
    have A := areaMono j.1 (r.mono m) ((continuousD v).mono m) (fun _ h => d.trans (t (m h) j h.2))
    rw [areaConst,corollary_6_3_6 ordConnected_Icc u i j] at A
    linarith
  · have m := ordConnected_Icc.out j l
    have B := areaMono j.2 ((continuousD v).mono m) (r.mono m) (fun _ h => (t j (m h) h.1).trans d)
    rw [areaConst,corollary_6_3_6 ordConnected_Icc u j l] at B
    have A : dq f a b*(b-a) = f b-f a := div_mul_cancel₀ _ (sub_ne_zero.mpr o.ne')
    linarith

theorem exercise_6_4_5_b_counterexample :
    UD (fun x => -1*x^2) (fun x => -1*(2*x)) (Icc (-1) 1) ∧
    UD (fun x => -1*(2*x)) (fun _ => -1*2) (Icc (-1) 1) ∧ (-1:ℝ)*2 < 0 ∧
    ¬ (-1*0^2-(-1*(-1)^2+dq (fun x => -1*x^2) (-1) 1*(0- -1)) ≤ 0) :=
  ⟨restrictD (scaleD _ example_6_1_5) (subset_univ _),
    restrictD (scaleD _ (exercise_6_1_1_b 2)) (subset_univ _),by norm_num,
    by norm_num [dq,definition_6_1_1]⟩

theorem p226_l21 (u : UD f F (Icc a b)) (v : UD F G (Icc a b)) (h : c < 0)
    (k : ∀ z ∈ Icc a b, G z ≤ c) (j : x ∈ Ioo a b) : f a+dq f a b*(x-a) < f x := by
  have o := j.1.trans j.2
  have A := mul_lt_mul_of_pos_left (corollary_6_4_7_neg ordConnected_Icc u v k h
    (Ioo_subset_Icc_self j) (left_mem_Icc.mpr o.le) j.1.ne) (sub_pos.mpr j.2)
  have B := mul_lt_mul_of_pos_left (corollary_6_4_7_neg ordConnected_Icc u v k h
    (Ioo_subset_Icc_self j) (right_mem_Icc.mpr o.le) j.2.ne') (sub_pos.mpr j.1)
  have := sub_pos.mpr o
  unfold dq definition_6_1_1; field_simp; linarith

theorem p226_l22 (o : a < b) (u : UD f F (Icc a b)) (v : UD F G (Icc a b))
    (k : ∀ z ∈ Icc a b, 0 ≤ G z) (i : p ∈ Icc a b) (j : x ∈ Icc a b) :
    f p+F p*(x-p) ≤ f x ∧ f x ≤ f a+dq f a b*(x-a) := by
  have K (z) (l : z ∈ Icc a b) : -1*G z ≤ 0 := by linarith [k z l]
  have L := exercise_6_4_5_b_corrected o (scaleD (-1) u) (scaleD (-1) v) K j
  rw [show dq (fun x => -1*f x) a b = -dq f a b by unfold dq definition_6_1_1; ring] at L
  exact ⟨by linarith [exercise_6_4_5_a (scaleD (-1) u) (scaleD (-1) v) K i j],by linarith⟩

theorem p226_l22_strict (u : UD f F (Icc a b)) (v : UD F G (Icc a b)) (h : 0 < c)
    (k : ∀ z ∈ Icc a b, c ≤ G z) (j : x ∈ Ioo a b) : f x < f a+dq f a b*(x-a) := by
  have K (z) (l : z ∈ Icc a b) : -1*G z ≤ -c := by linarith [k z l]
  have H := p226_l21 (scaleD (-1) u) (scaleD (-1) v) (neg_lt_zero.mpr h) K j
  rw [show dq (fun x => -1*f x) a b = -dq f a b by unfold dq definition_6_1_1; ring] at H
  linarith

theorem corollary_6_4_9 (h : 0 < p) (l : p < 1) (i : 0 ≤ x) : x^p ≤ p*x+(1-p) := by
  rcases i.eq_or_lt with rfl|k
  · rw [zero_rpow h.ne']; linarith
  have A := lt_min one_pos k
  have u := corollary_6_2_7 (b := max 1 x) A p
  have v := scaleD p (corollary_6_2_7 (b := max 1 x) A (p-1))
  have K := proposition_6_4_6_1 ordConnected_Icc u v (c := 0) (fun z j =>
    mul_nonpos_of_nonneg_of_nonpos h.le (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (rpow_nonneg (A.le.trans j.1) _))) (p := 1) left_mem_uIcc (x := x) right_mem_uIcc
  simp only [one_rpow,mul_one] at K; linarith

abbrev exercise_6_4_6 := @corollary_6_4_9

def mass (f : ℝ → ℝ) (p a b : ℝ) := area (fun t => |f t|^p) a b
def lp (f : ℝ → ℝ) (p a b : ℝ) := mass f p a b ^ (1/p)

lemma massCont (u : ContinuousOn f (Icc a b)) (h : 0 ≤ p) :
    ContinuousOn (fun t => |f t|^p) (Icc a b) := u.abs.rpow_const (fun _ _ => .inr h)

lemma areaNonneg (o : a ≤ b) (u : ContinuousOn f (Icc a b)) (h : ∀ t ∈ Icc a b, 0 ≤ f t) :
    0 ≤ area f a b := by simpa [areaConst] using areaMono o continuousOn_const u h

lemma areaAdd (o : a ≤ b) (u : ContinuousOn f (Icc a b)) (v : ContinuousOn g (Icc a b)) :
    area (fun x => f x+g x) a b = area f a b+area g a b := by
  rw [← show lin 1 1 f g = fun x => f x+g x by funext; simp [lin]]
  simpa only [one_mul] using proposition_5_2_10 o u v 1 1

theorem exercise_6_4_7_a (o : a ≤ b) (u : ContinuousOn f (Icc a b)) (v : ContinuousOn g (Icc a b)) :
    |area (fun x => f x*g x) a b| ≤ area (fun x => |f x| * |g x|) a b := by
  simpa only [abs_mul] using areaAbs (f := fun x => f x*g x) o (u.mul v)

theorem exercise_6_4_7_b (o : a < b) (u : ContinuousOn f (Icc a b)) (h : 0 < p) (k : mass f p a b = 0) :
    EqOn f (fun _ => 0) (Icc a b) := by
  intro x i
  by_contra n
  exact (rpow_pos_of_pos (abs_pos.mpr n) p).ne' (corollary_5_2_5_corrected o (massCont u h.le)
    (fun _ _ => by positivity) k i)

theorem p226_l43_counterexample : UC (fun _ => 1) (Icc 0 0) ∧
    mass (fun _ => 1) 2 0 0 = 0 ∧ ¬ EqOn (fun _ => (1:ℝ)) (fun _ => 0) (Icc (0:ℝ) 0) :=
  ⟨contUC continuousOn_const,areaSelf _ _,fun h => one_ne_zero (h ⟨le_rfl,le_rfl⟩)⟩

abbrev p226_l43_corrected := @exercise_6_4_7_b

theorem exercise_6_4_7_c (o : a ≤ b) (u : ContinuousOn f (Icc a b)) (h : 0 < p)
    (k : 0 < mass f p a b) :
    area (fun x => (1/mass f p a b)*|f x|^p) a b = 1 := by
  rw [areaScale o (massCont u h.le)]
  change 1/mass f p a b * mass f p a b = 1
  exact one_div_mul_cancel k.ne'

theorem exercise_6_4_7_d (h : 0 < p) (l : p < 1) (i : 0 ≤ a) (j : 0 ≤ b) :
    a^p*b^(1-p) ≤ p*a+(1-p)*b := by
  rcases j.eq_or_lt with rfl|k
  · rw [zero_rpow (sub_pos.mpr l).ne']; nlinarith
  have t := mul_le_mul_of_nonneg_right (corollary_6_4_9 h l (div_nonneg i k.le)) k.le
  rw [div_rpow i k.le] at t
  rw [rpow_sub k, rpow_one]
  convert t using 1 <;> first | rfl | (field_simp <;> ring)

theorem exercise_6_4_7_e (o : a ≤ b) (u : ContinuousOn f (Icc a b)) (v : ContinuousOn g (Icc a b))
    (i : ∀ x ∈ Icc a b, 0 ≤ f x) (j : ∀ x ∈ Icc a b, 0 ≤ g x)
    (l : area f a b = 1) (r : area g a b = 1) (h : 0 < p) (k : p < 1) :
    area (fun t => f t^p*g t^(1-p)) a b ≤ 1 := by
  have C := (u.rpow_const (fun _ _ => .inr h.le)).mul
    (v.rpow_const (fun _ _ => .inr (sub_nonneg.mpr k.le)))
  have D : ContinuousOn (fun x => p*f x) (Icc a b) := continuousOn_const.mul u
  have E : ContinuousOn (fun x => (1-p)*g x) (Icc a b) := continuousOn_const.mul v
  have W := areaMono (f := fun t => f t^p*g t^(1-p)) (g := fun t => p*f t+(1-p)*g t) o C (D.add E) (fun t m => exercise_6_4_7_d h k (i t m) (j t m))
  rw [areaAdd o D E,areaScale o u,areaScale o v,l,r] at W
  linarith

theorem exercise_6_4_7 (o : a ≤ b) (U : UC f (Icc a b)) (V : UC g (Icc a b))
    (h : 1 < p) (k : 1 < q) (w : 1/p+1/q = 1) :
    |area (fun x => f x*g x) a b| ≤ lp f p a b*lp g q a b := by
  have u := ucCont U
  have v := ucCont V
  apply (exercise_6_4_7_a o u v).trans
  unfold lp mass
  rw [areaEq (f := fun x => |f x| * |g x|) o (u.abs.mul v.abs),areaEq o (massCont u (by linarith)),
    areaEq o (massCont v (by linarith)),intervalIntegral.integral_of_le o,
    intervalIntegral.integral_of_le o,intervalIntegral.integral_of_le o]
  have H : p.HolderConjugate q := holderConjugate_iff.mpr ⟨h,by simpa [one_div] using w⟩
  have bound {f : ℝ → ℝ} (u : ContinuousOn f (Icc a b)) (p : ℝ) :
      MeasureTheory.MemLp (fun x => |f x|) (ENNReal.ofReal p)
        (MeasureTheory.volume.restrict (Ioc a b)) := by
    obtain ⟨M,K⟩ := corollary_4_1_20 (contUC u)
    apply MeasureTheory.MemLp.of_bound
      ((u.abs.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) M
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x i
    simpa using K x (Ioc_subset_Icc_self i)
  exact MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg H
    (Eventually.of_forall (fun _ => abs_nonneg _)) (Eventually.of_forall (fun _ => abs_nonneg _))
    (bound u p) (bound v q)

theorem p226_l58_counterexample : ¬ (1:ℝ)<1/2 ∧ 1/(1/2:ℝ)+1/(1/2:ℝ) ≠ 1 := by norm_num
theorem p226_l58_corrected (o : a ≤ b) (u : UC f (Icc a b)) (v : UC g (Icc a b)) :
    |area (fun x => f x*g x) a b| ≤ lp f 2 a b*lp g 2 a b :=
  exercise_6_4_7 o u v (by norm_num) (by norm_num) (by norm_num)

theorem exercise_6_4_8_a (o : a ≤ b) (u : ContinuousOn f (Icc a b)) (v : ContinuousOn g (Icc a b)) :
    lp (fun x => f x+g x) 1 a b ≤ lp f 1 a b+lp g 1 a b := by
  simpa [lp,mass,areaAdd o u.abs v.abs] using
    areaMono (g := fun x => |f x|+|g x|) o (u.add v).abs (u.abs.add v.abs) (fun _ _ => abs_add_le _ _)

theorem exercise_6_4_8_b (h : 1 < p) (x y : ℝ) :
    |x+y|^p ≤ |x| * |x+y|^(p-1)+|y| * |x+y|^(p-1) ∧
    (|x+y|^(p-1))^(p/(p-1)) = |x+y|^p := by
  have H := sub_pos.mpr h
  constructor
  · rw [← add_mul,show |x+y|^p = |x+y| * |x+y|^(p-1) by
      have A := rpow_add_of_nonneg (abs_nonneg (x+y)) zero_le_one H.le
      rwa [rpow_one,show (1:ℝ)+(p-1) = p by ring] at A]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
  · rw [← rpow_mul (abs_nonneg _),mul_div_cancel₀ _ H.ne']

theorem exercise_6_4_8_c (h : 1 < p) (i : 0 ≤ x) (j : 0 ≤ y)
    (k : x ≤ y*x^(1/(p/(p-1)))) : x^(1/p) ≤ y := by
  have P : 0 < p := by linarith
  rcases i.eq_or_lt with rfl|l
  · rwa [zero_rpow (by positivity)]
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos l (1/(p/(p-1))))
  rwa [← rpow_add l,show 1/p+1/(p/(p-1)) = 1 by have := sub_pos.mpr h; field_simp; ring,rpow_one]

theorem exercise_6_4_8 (o : a ≤ b) (u : UC f (Icc a b)) (v : UC g (Icc a b)) (h : 1 ≤ p) :
    lp (fun x => f x+g x) p a b ≤ lp f p a b+lp g p a b := by
  rcases h.eq_or_lt with rfl|H
  · exact exercise_6_4_8_a o (ucCont u) (ucCont v)
  have K := sub_pos.mpr H
  have P : 0 < p := by linarith
  let W := fun x => |f x+g x|^(p-1)
  have C := (ucCont u).add (ucCont v)
  have D : ContinuousOn W (Icc a b) := C.abs.rpow_const (fun _ _ => .inr K.le)
  have M {f} (r : UC f (Icc a b)) :
      area (fun x => |f x| * W x) a b ≤ lp f p a b*lp W (p/(p-1)) a b := by
    have l := exercise_6_4_7 o (contUC (ucCont r).abs) (contUC D) H
      (show 1 < p/(p-1) by rw [lt_div_iff₀ K]; linarith) (by field_simp; ring)
    simpa only [lp,mass,abs_abs] using (le_abs_self _).trans l
  have L {f} (r : ContinuousOn f (Icc a b)) : 0 ≤ mass f p a b :=
    areaNonneg o (massCont r P.le) (fun _ _ => by positivity)
  apply exercise_6_4_8_c H (L C) (add_nonneg (rpow_nonneg (L (ucCont u)) _) (rpow_nonneg (L (ucCont v)) _))
  have Z : mass W (p/(p-1)) a b = mass (fun x => f x+g x) p a b := by
    unfold mass
    congr 1; funext t
    rw [abs_of_nonneg (show 0 ≤ W t by unfold W; positivity)]
    exact (exercise_6_4_8_b H _ _).2
  rw [add_mul]
  have A : ContinuousOn (fun x => |f x| * W x) (Icc a b) := (ucCont u).abs.mul D
  have B : ContinuousOn (fun x => |g x| * W x) (Icc a b) := (ucCont v).abs.mul D
  exact (areaMono (g := fun x => |f x| * W x + |g x| * W x) o (massCont C P.le) (A.add B)
    (fun t _ => (exercise_6_4_8_b H _ _).1)).trans (by
      rw [areaAdd o A B]; simpa only [lp,Z,show f+g = (fun x => f x+g x) from rfl] using add_le_add (M u) (M v))

abbrev ConcaveTangent := @exercise_6_4_5_a
abbrev ConcaveEndSlopes := @exercise_6_4_5_b_hint
abbrev ConcaveChord := @exercise_6_4_5_b_corrected
abbrev WrongChordSign := @exercise_6_4_5_b_counterexample
abbrev StrictChordGap := @p226_l21
abbrev ConvexTangentChord := @p226_l22
abbrev StrictConvexChord := @p226_l22_strict
abbrev FractionalTangent := @corollary_6_4_9
abbrev FractionalTangentExercise := @exercise_6_4_6
abbrev AbsoluteProducts := @exercise_6_4_7_a
abbrev VanishingMass := @exercise_6_4_7_b
abbrev UnitMass := @exercise_6_4_7_c
abbrev WeightedYoung := @exercise_6_4_7_d
abbrev IntegratedYoung := @exercise_6_4_7_e
abbrev HolderIntegral := @exercise_6_4_7
abbrev HalfExponentsFailure := @p226_l58_counterexample
abbrev IntegralCauchySchwarz := @p226_l58_corrected
abbrev LpEndpointTriangle := @exercise_6_4_8_a
abbrev MinkowskiFactor := @exercise_6_4_8_b
abbrev CancelMinkowskiFactor := @exercise_6_4_8_c
abbrev MinkowskiIntegral := @exercise_6_4_8

abbrev ZeroLengthMass := @p226_l43_counterexample
abbrev PositiveLengthRigidity := @p226_l43_corrected

end
end Bridger.RealAnalysisConstructive.Chapter06
