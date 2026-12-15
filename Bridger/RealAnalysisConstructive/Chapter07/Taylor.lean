import Bridger.RealAnalysisConstructive.Chapter07.Endpoints
import Mathlib.Analysis.Calculus.Taylor

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Filter Set Topology Real Chapter03 Chapter04 Chapter05 Chapter06
variable {f g : ℝ → ℝ} {s : SeqR} {a b c R x y m M : ℝ} {n : ℕ} {S : Set ℝ}

def p270_l88 (s : SeqR) (c : ℝ) (n : ℕ) (x : ℝ) := term s n (x-c)
abbrev centered := p270_l88
def centeredRep (s : SeqR) (f : ℝ → ℝ) (c : ℝ) (S : Set ℝ) :=
  ∀ x ∈ S, SumTo (terms s (x-c)) (f x)

theorem corollary_7_4_1 (h : Conv (terms s (c+R-c))) (p : 0 ≤ a) (q : a < R) :
    US (centered s c) (Icc (c-a) (c+R)) := by
  rw [add_sub_cancel_left] at h
  obtain ⟨F,u⟩ := corollary_7_3_36 h p q
  refine ⟨fun x => F (x-c),fun e t => ?_⟩
  obtain ⟨N,l⟩ := u e t
  exact ⟨N,fun n j x i => l n j _ ⟨by linarith [i.1],by linarith [i.2]⟩⟩

abbrev p271_l45_counterexample := p257_l25
abbrev p271_l45_corrected := @diskU

theorem p271_l50 (f : ℝ → ℝ) (c : ℝ) (n : ℕ) :
    iteratedDeriv n (fun y => f (c+y)) 0 = iteratedDeriv n f c := by
  rw [iteratedDeriv_comp_const_add]; simp

theorem theorem_7_4_2 (p : 0 < R) (h : centeredRep s f c (Ioo (c-R) (c+R))) (k : ℕ) :
    s k = iteratedDeriv k f c/k.factorial := by
  rw [← p271_l50 f c]
  apply theorem_7_3_28 p
  intro y i
  simpa [definition_7_3_5] using h (c+y) ⟨by linarith [i.1],by linarith [i.2]⟩

lemma shiftIntegral (f : ℝ → ℝ) (c : ℝ) (h : ContinuousOn f (uIcc x y)) :
    area (fun t => f (t+c)) (x-c) (y-c) = area f x y := by
  have w : ContinuousOn (fun t => f (t+c)) (uIcc (x-c) (y-c)) := by
    apply h.comp (show ContinuousOn (fun t => t+c) _ by fun_prop)
    intro t i
    simp only [mem_uIcc] at i ⊢; rcases i with i|i
    · left; constructor <;> linarith [i.1,i.2]
    right; constructor <;> linarith [i.1,i.2]
  rw [areaEqUnordered w,areaEqUnordered h,intervalIntegral.integral_comp_add_right]; simp

theorem corollary_7_4_3 (h : centeredRep s f c (Icc a b)) (i : x ∈ Icc a b) (j : y ∈ Icc a b) :
    SumTo (fun k => area (centered s c k) x y) (area f x y) ∧
    SumTo (fun k => s k/(k+1:ℝ)*((y-c)^(k+1)-(x-c)^(k+1))) (area f x y) := by
  have H : Rep s (fun t => f (t+c)) (Icc (a-c) (b-c)) := fun t l => by
    simpa [definition_7_3_5] using h (t+c) ⟨by linarith [l.1],by linarith [l.2]⟩
  have o := i.1.trans i.2
  have U := identify (joinRays ⟨_,H _ (left_mem_Icc.mpr (sub_le_sub_right o c))⟩
    ⟨_,H _ (right_mem_Icc.mpr (sub_le_sub_right o c))⟩) H
  have W := ucCont (theorem_7_1_13 U (fun n => compactUC (by unfold sums pref term; fun_prop)))
  have C : ContinuousOn f (uIcc x y) := by
    have A := ordConnected_Icc.uIcc_subset i j
    simpa only [show ((fun t => f (t+c)) ∘ fun t => t-c) = f by funext t; simp] using W.comp (show ContinuousOn (fun t => t-c) (uIcc x y) by fun_prop)
      (fun t l => ⟨sub_le_sub_right (A l).1 _,sub_le_sub_right (A l).2 _⟩)
  have t := corollary_7_3_31 H (x := x-c) (y := y-c)
    ⟨by linarith [i.1],by linarith [i.2]⟩ ⟨by linarith [j.1],by linarith [j.2]⟩
  have E (k) : area (term s k) (x-c) (y-c) = area (centered s c k) x y := by
    simpa [centered,p270_l88] using shiftIntegral (x := x) (y := y) (centered s c k) c
      (by unfold centered p270_l88 term; fun_prop)
  simpa only [E,shiftIntegral f c C] using t

def jet (f : ℝ → ℝ) (c : ℝ) (k : ℕ) := iteratedDeriv k f c/k.factorial
def polyAt (s : SeqR) (n : ℕ) (c x : ℝ) := pref (terms s (x-c)) (n+1)
def definition_7_4_4 (f : ℝ → ℝ) (n : ℕ) (c x : ℝ) := polyAt (jet f c) n c x
abbrev Tpol := definition_7_4_4
def remT (f : ℝ → ℝ) (n : ℕ) (c x : ℝ) := f x-Tpol f n c x

theorem p272_l77 (f : ℝ → ℝ) (c x : ℝ) (n : ℕ) :
    Tpol f 0 c x = f c ∧ Tpol f (n+1) c x = Tpol f n c x+jet f c (n+1)*(x-c)^(n+1) :=
  ⟨by simp [Tpol,definition_7_4_4,polyAt,pref,terms,term,jet],step _ _⟩

theorem p273_l08_counterexample : Tpol id 0 0 1 ≠ iteratedDeriv 0 (id : ℝ → ℝ) 1 := by
  rw [(p272_l77 _ _ _ 0).1]; simp
theorem p273_l08_corrected (f : ℝ → ℝ) (n : ℕ) (c x : ℝ) :
    Tpol f n c x = ∑ k ∈ Finset.range (n+1), jet f c k*(x-c)^k := rfl

lemma polyJet (s : SeqR) (c : ℝ) (n k : ℕ) (p : k ≤ n) :
    jet (polyAt s n c) c k = s k := by
  let a := fun j => if j ≤ n then s j else 0
  have w : centeredRep a (polyAt s n c) c (Ioo (c-1) (c+1)) := by
    intro x _
    apply ofSum
    have z : HasSum (terms a (x-c)) (∑ i ∈ Finset.range (n+1), terms a (x-c) i) := hasSum_sum_of_ne_finset_zero (f := terms a (x-c)) (s := Finset.range (n+1))
      (fun j h => by simp [terms,term,a,show ¬j ≤ n by simp at h; omega])
    convert z using 1
    unfold polyAt pref
    apply Finset.sum_congr rfl; intro j i
    simp [a,terms,term,Nat.le_of_lt_succ (Finset.mem_range.mp i)]
  exact (theorem_7_4_2 one_pos w k).symm.trans (if_pos p)

theorem proposition_7_4_5_counterexample : jet (fun _ => 1) 0 1 = 0 := by simp [jet]
theorem proposition_7_4_5_corrected (f : ℝ → ℝ) (n : ℕ) (c : ℝ) :
    (∀ k ≤ n, jet (Tpol f n c) c k = jet f c k) ∧
    ∀ s, (∀ k ≤ n, jet (polyAt s n c) c k = jet f c k) → polyAt s n c = Tpol f n c := by
  refine ⟨fun k l => polyJet _ _ _ _ l,fun s h => ?_⟩
  ext x; unfold Tpol definition_7_4_4 polyAt pref; apply Finset.sum_congr rfl; intro k i
  have p := Nat.le_of_lt_succ (Finset.mem_range.mp i)
  unfold terms term; rw [← polyJet s c n k p,h k p]

theorem corollary_7_4_6 (h : ContDiffAt ℝ n f c) (k : ℕ) (p : k ≤ n) :
    iteratedDeriv k (fun x => remT f n c x) c = 0 := by
  have w := (proposition_7_4_5_corrected f n c).1 k p
  unfold jet at w
  have E := (div_left_inj' (by positivity : (k.factorial:ℝ) ≠ 0)).mp w
  have t : ContDiffAt ℝ k (Tpol f n c) c := by
    unfold Tpol definition_7_4_4 polyAt pref terms term; fun_prop
  rw [show (fun x => remT f n c x) = f-Tpol f n c by rfl,
    iteratedDeriv_sub (h.of_le (by exact_mod_cast p)) t,E,sub_self]

theorem lemma_7_4_7 (h : Noncrossing f g S) (w : OrdConnected S) (i : c ∈ S) (j : x ∈ S) (K : ℝ) :
    Noncrossing (fun t => K*f t*(t-c)) (fun t => K*g t*(t-c)) (uIcc c x) := by
  have A := w.uIcc_subset i j
  have Z : (∀ t ∈ uIcc c x, 0 ≤ K*(t-c)) ∨ (∀ t ∈ uIcc c x, K*(t-c) ≤ 0) := by
    rcases le_total c x with o|o <;> rcases le_total 0 K with p|p
    · left; intro t l; rw [uIcc_of_le o] at l; exact mul_nonneg p (sub_nonneg.mpr l.1)
    · right; intro t l; rw [uIcc_of_le o] at l; exact mul_nonpos_of_nonpos_of_nonneg p (sub_nonneg.mpr l.1)
    · right; intro t l; rw [uIcc_of_ge o] at l; exact mul_nonpos_of_nonneg_of_nonpos p (sub_nonpos.mpr l.2)
    left; intro t l; rw [uIcc_of_ge o] at l; exact mul_nonneg_of_nonpos_of_nonpos p (sub_nonpos.mpr l.2)
  rcases h with h|h <;> rcases Z with z|z
  · left; intro t l; nlinarith [mul_le_mul_of_nonneg_right (h t (A l)) (z t l)]
  · right; intro t l; nlinarith [mul_le_mul_of_nonpos_right (h t (A l)) (z t l)]
  · right; intro t l; nlinarith [mul_le_mul_of_nonneg_right (h t (A l)) (z t l)]
  left; intro t l; nlinarith [mul_le_mul_of_nonpos_right (h t (A l)) (z t l)]

def definition_7_4_9 (f F : ℝ → ℝ) (c R : ℝ) :=
  0 < R ∧ centeredRep (jet f c) F c (Ioo (c-R) (c+R))

lemma taylorSelf (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : Tpol f n x x = f x := by
  induction n with
  | zero => exact (p272_l77 f x x 0).1
  | succ n ih => rw [(p272_l77 f x x n).2,ih]; simp

theorem p273_l75_counterexample : Lim (fun n => Tpol (fun _ => 1) n 0 0) 1 ∧
    ¬Conv (fun n => Tpol (fun _ => 1) n 0 0) := by
  have k : Lim (fun n => Tpol (fun _ => 1) n 0 0) 1 := by simpa [taylorSelf] using
    (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))
  exact ⟨k,corollary_3_3_14 fun t => one_ne_zero (tendsto_nhds_unique k t)⟩
theorem p273_l75_corrected (f : ℝ → ℝ) (c x y : ℝ) :
    Lim (fun n => Tpol f n c x) y ↔ SumTo (terms (jet f c) (x-c)) y := ordered

-- At a closed endpoint only agreement with the relative derivative is required.
def JetD (f : ℝ → ℝ) (n : ℕ) (S : Set ℝ) :=
  ∀ k < n, ∀ t ∈ S, HasDerivWithinAt (iteratedDeriv k f) (iteratedDeriv (k+1) f t) S t
def kernel (f : ℝ → ℝ) (n : ℕ) (x t : ℝ) :=
  iteratedDeriv (n+1) f t/n.factorial*(x-t)^n

theorem p276_l14 (d : JetD f (n+1) S) (i : c ∈ S) (x : ℝ) :
    HasDerivWithinAt (fun t => Tpol f n t x) (kernel f n x c) S c := by
  induction n with
  | zero =>
    simpa [kernel,funext (fun t => (p272_l77 f t x 0).1)] using d 0 (by decide) c i
  | succ n ih =>
    have H := ih (fun k j => d k (by omega))
    have t := H.add (((d (n+1) (by omega) c i).div_const ((n+1).factorial:ℝ)).mul
      (((hasDerivAt_id' c).const_sub x).pow (n+1)).hasDerivWithinAt)
    rw [show (fun u => Tpol f (n+1) u x) = (fun u => Tpol f n u x) + (fun u => iteratedDeriv (n+1) f u / ((n+1).factorial:ℝ)) * (fun u => (x-u)^(n+1)) by funext t; exact (p272_l77 f t x n).2]
    apply t.congr_deriv
    unfold kernel; rw [Nat.factorial_succ]; push_cast; simp; field_simp; ring

theorem p276_l16_counterexample :
    HasDerivAt (fun _ : ℝ => id (1:ℝ)-id (1:ℝ)) 0 0 ∧
    HasDerivAt (fun t => remT id 0 t 1) (-1) 0 ∧ (-1:ℝ) ≠ 0 := by
  refine ⟨hasDerivAt_const _ _,?_,by norm_num⟩
  rw [show (fun t => remT id 0 t 1) = (fun t => 1-t) by funext t; rw [remT,(p272_l77 id t 1 0).1]; rfl]
  simpa using ((hasDerivAt_id' (0:ℝ)).const_sub 1)
theorem p276_l16_corrected (d : JetD f (n+1) S) (i : c ∈ S) (x : ℝ) :
    HasDerivWithinAt (fun t => remT f n t x) (-kernel f n x c) S c :=
  (p276_l14 d i x).const_sub (f x)

theorem theorem_7_4_13 (d : ∀ k ≤ n,
    UD (iteratedDeriv k f) (iteratedDeriv (k+1) f) (uIcc c x)) :
    remT f n c x = area (kernel f n x) c x := by
  have u := proposition_6_1_11 (d n le_rfl)
  have k : UC (kernel f n x) (uIcc c x) := by
    apply compactUC
    exact ((ucCont u).div_const _).mul (by fun_prop)
  have J : JetD f (n+1) (uIcc c x) := fun k j _ i => withinD (d k (by omega)) i
  have D := fromWithin ordConnected_Icc (fun t i => p276_l14 J i x) k
  rw [corollary_6_3_6 ordConnected_Icc D left_mem_uIcc right_mem_uIcc,taylorSelf]; rfl

theorem theorem_7_4_8 (d : JetD f (n+1) S) (w : OrdConnected S) (i : c ∈ S) (j : x ∈ S)
    (h : ∀ t ∈ S, iteratedDeriv (n+1) f t ∈ Icc m M) :
    let D := (x-c)^(n+1)/((n+1).factorial:ℝ)
    remT f n c x ∈ uIcc (m*D) (M*D) := by
  intro D
  by_cases z : c = x
  · subst x; simp [D,remT,taylorSelf]
  have P : D ≠ 0 := div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm z))) (by positivity)
  let B := remT f n c x/D
  let g := fun t => Tpol f n t x+B*((x-t)^(n+1)/((n+1).factorial:ℝ))
  have H (t) (l : t ∈ uIcc c x) :
      HasDerivWithinAt g ((iteratedDeriv (n+1) f t-B)*(x-t)^n/n.factorial) S t := by
    apply ((p276_l14 d (w.uIcc_subset i j l) x).add
      (((((hasDerivAt_id' t).const_sub x).pow (n+1)).div_const ((n+1).factorial:ℝ)).const_mul B).hasDerivWithinAt).congr_deriv
    unfold kernel; rw [Nat.factorial_succ]; push_cast; simp; field_simp; ring
  have E : g c = g x := by
    have T : B*D = remT f n c x := div_mul_cancel₀ _ P
    change Tpol f n c x+B*D = _
    rw [T]; simp [g,remT,taylorSelf]
  have A : g (min c x) = g (max c x) := by
    rcases le_total c x with l|l <;> simp [min_eq_left,min_eq_right,max_eq_left,max_eq_right,l,E]
  obtain ⟨t,l,F⟩ := exists_hasDerivAt_eq_zero (min_lt_max.mpr z)
    (show ContinuousOn g (uIcc c x) from fun t u =>
      (H t u).continuousWithinAt.mono (w.uIcc_subset i j))
    A (fun t u => (H t (Ioo_subset_Icc_self u)).hasDerivAt
      (mem_of_superset (Icc_mem_nhds u.1 u.2) (w.uIcc_subset i j)))
  have Z : x ≠ t := by
    rcases le_total c x with o|o
    · exact (by simpa [max_eq_right o] using l.2 : t < x).ne'
    exact (by simpa [min_eq_right o] using l.1 : x < t).ne
  have J : iteratedDeriv (n+1) f t = B := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp F).resolve_right (by positivity))).resolve_right
      (pow_ne_zero _ (sub_ne_zero.mpr Z)))
  have U := h t (w.uIcc_subset i j (Ioo_subset_Icc_self l)); rw [J] at U
  rw [← div_mul_cancel₀ (remT f n c x) P,mem_uIcc]
  rcases le_total 0 D with q|q
  · exact .inl ⟨mul_le_mul_of_nonneg_right U.1 q,mul_le_mul_of_nonneg_right U.2 q⟩
  exact .inr ⟨mul_le_mul_of_nonpos_right U.2 q,mul_le_mul_of_nonpos_right U.1 q⟩

theorem p274_l36_counterexample : (∀ x : ℝ, HasDerivAt id 1 x) ∧ |remT id 0 0 1| > (1-1)*1 :=
  ⟨hasDerivAt_id,by rw [remT,(p272_l77 _ _ _ 0).1]; norm_num⟩
theorem p274_l36_corrected (d : JetD f (n+1) S) (w : OrdConnected S) (i : c ∈ S) (j : x ∈ S)
    (h : ∀ t ∈ S, iteratedDeriv (n+1) f t ∈ Icc m M) :
    |remT f n c x| ≤ max |m| |M| * |x-c|^(n+1)/((n+1).factorial:ℝ) := by
  have H := theorem_7_4_8 d w i j h
  let D := (x-c)^(n+1)/((n+1).factorial:ℝ)
  have t : |remT f n c x| ≤ max |m*D| |M*D| := by
    rcases le_total (m*D) (M*D) with k|k
    · exact unitBound ((uIcc_of_le k) ▸ H)
    rw [max_comm]; exact unitBound ((uIcc_of_ge k) ▸ H)
  rw [abs_mul,abs_mul,← max_mul_of_nonneg _ _ (abs_nonneg D)] at t
  simpa only [D,abs_div,abs_pow,abs_of_pos (by positivity : 0 < ((n+1).factorial:ℝ)),mul_div_assoc] using t

abbrev TranslatedPower := @p270_l88
abbrev TranslatedAbel := @corollary_7_4_1
abbrev TranslatedObstruction := @p271_l45_counterexample
abbrev TranslatedCompact := @p271_l45_corrected
abbrev TranslatedJet := @p271_l50
abbrev CenteredUniqueness := @theorem_7_4_2
abbrev CenteredIntegration := @corollary_7_4_3
abbrev TaylorPolynomial := @definition_7_4_4
abbrev CenteredTaylorRecursion := @p272_l77
abbrev WrongTaylorInput := @p273_l08_counterexample
abbrev CenteredTaylorSum := @p273_l08_corrected
abbrev VanishingLeadingJet := @proposition_7_4_5_counterexample
abbrev TaylorInterpolation := @proposition_7_4_5_corrected
abbrev TaylorRemainderJets := @corollary_7_4_6
abbrev NoncrossingFactor := @lemma_7_4_7
abbrev TaylorSeries := @definition_7_4_9
abbrev RepeatedTaylorFailure := @p273_l75_counterexample
abbrev TaylorSequenceLimit := @p273_l75_corrected
abbrev MovingCenterDerivative := @p276_l14
abbrev FrozenCenterFailure := @p276_l16_counterexample
abbrev MovingRemainderSlope := @p276_l16_corrected
abbrev IntegralRemainder := @theorem_7_4_13
abbrev OrientedTaylorBounds := @theorem_7_4_8
abbrev WidthObstruction := @p274_l36_counterexample
abbrev MagnitudeRemainder := @p274_l36_corrected

end
end Bridger.RealAnalysisConstructive.Chapter07
