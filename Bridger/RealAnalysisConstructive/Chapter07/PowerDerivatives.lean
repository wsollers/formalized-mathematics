import Bridger.RealAnalysisConstructive.Chapter07.Disks
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Filter Set Topology Real Chapter03 Chapter04 Chapter05 Chapter06
variable {s t : SeqR} {f g : ℝ → ℝ} {a b R x : ℝ} {S : Set ℝ}

lemma interior (h : Rep s f (Ioo (-R) R)) : Inside s R :=
  fun _ i => ⟨_,h _ (abs_lt.mp i)⟩

lemma diskU (h : Rep s f (Ioo (-R) R)) (l : -R < a) (r : b < R) :
    U (sums (term s)) f (Icc a b) := by
  by_cases o : a ≤ b
  · let m := max |a| |b|
    have k : m < R := max_lt (abs_lt.mpr ⟨l,o.trans_lt r⟩) (abs_lt.mpr ⟨l.trans_le o,r⟩)
    obtain ⟨y,w,d⟩ := exists_between k
    have p : 0 ≤ m := le_max_of_le_left (abs_nonneg _)
    obtain ⟨g,t⟩ := (theorem_7_3_7_1 (interior h y (by rwa [abs_of_pos (p.trans_lt w)])) p
      (w.trans_le (le_abs_self _))).1
    exact identify ⟨g,restrictU t (fun _ i => abs_le.mp (unitBound i))⟩
      fun _ i => h _ (abs_lt.mp ((unitBound i).trans_lt k))
  exact fun _ _ => ⟨0,fun _ _ _ i => (o (i.1.trans i.2)).elim⟩

lemma makeRep (h : Inside s R) : ∃ f, Rep s f (Ioo (-R) R) := by
  have w : ∀ x ∈ Ioo (-R) R, ∃ z, SumTo (terms s x) z := fun _ i => h _ (abs_lt.mpr i)
  choose! f t using w
  exact ⟨f,t⟩

lemma lowerPower (s : SeqR) (n : ℕ) (a b : ℝ) :
    UD (sums (term s) (n+1)) (sums (term (ds s)) n) (Icc a b) := by
  induction n with
  | zero =>
    rw [show sums (term s) (0+1) = fun _ => s 0 by funext; simp [sums,pref,term], show sums (term (ds s)) 0 = fun _ => 0 by funext; simp [sums,pref]]
    exact smoothD ordConnected_Icc (fun _ _ => hasDerivAt_const _ _) (constantUC _ _)
  | succ n ih =>
    have h : UD (term s (n+1)) (term (ds s) n) (Icc a b) := by
      apply smoothD ordConnected_Icc _ (compactUC (by unfold term; fun_prop))
      intro x _
      apply (((hasDerivAt_id' x).pow (n+1)).const_mul (s (n+1))).congr_deriv
      unfold term ds; push_cast; simp; ring
    change UD (fun x => pref (fun i => term s i x) (n+1+1)) (fun x => pref (fun i => term (ds s) i x) (n+1)) _
    simpa only [sums,step] using theorem_6_2_3_sum ih h

theorem corollary_7_3_13 (p : 0 < R) (h : Rep s f (Ioo (-R) R)) :
    Rep (ds s) (deriv f) (Ioo (-R) R) ∧
    ∀ a b, -R < a → b < R → UD f (deriv f) (Icc a b) := by
  obtain ⟨g,k⟩ := makeRep ((theorem_7_3_8 (ds s) p).1.mp (p259_l29 p (interior h)))
  have D (a b) (l : -R < a) (r : b < R) : UD f g (Icc a b) :=
    corollary_7_2_6 ordConnected_Icc Subset.rfl (fun n => lowerPower _ n a b)
      ((shifted _ _ _ 1).mpr (diskU h l r)) (diskU k l r)
  have E (x) (i : x ∈ Ioo (-R) R) : g x = deriv f x := by
    obtain ⟨u,j,l⟩ := exists_between i.1
    obtain ⟨v,r,w⟩ := exists_between i.2
    exact ((withinD (D _ _ j w) ⟨l.le,r.le⟩).hasDerivAt (Icc_mem_nhds l r)).deriv.symm
  exact ⟨fun x i => by rw [← E x i]; exact k x i,fun a b l r =>
    replaceD (D a b l r) (fun _ _ => rfl) fun _ i => E _ ⟨l.trans_le i.1,i.2.trans_lt r⟩⟩

theorem corollary_7_3_14 (p : 0 < R) (h : Rep s f (Ioo (-R) R)) (w : OrdConnected S)
    (k : S ⊆ Ioo (-R) R) (B : ℝ) (d : ∀ x ∈ S, |deriv f x| ≤ B) : UC f S := by
  intro e q
  refine ⟨e/(|B|+1),by positivity,fun x i y j t => ?_⟩
  have sub := w.uIcc_subset i j
  have r := k (sub (left_mem_uIcc (a := x) (b := y)))
  have z := k (sub (right_mem_uIcc (a := x) (b := y)))
  have D := (corollary_7_3_13 p h).2 _ _ (lt_min r.1 z.1) (max_lt r.2 z.2)
  apply (remark_6_3_13 ordConnected_Icc D (fun _ m => d _ (sub m)) x left_mem_uIcc y right_mem_uIcc).trans
  rw [lt_div_iff₀ (by positivity)] at t
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) (abs_nonneg (x-y)),abs_nonneg (x-y)]

theorem p260_l24 (h : Rep s f (Ioo (-R) R)) (l : -R < a) (r : b < R) : UC f (Icc a b) :=
  theorem_7_1_13 (diskU h l r) (fun n => compactUC (by unfold sums pref term; fun_prop))

lemma poleNo (v : ℝ → ℝ) (w : ∀ x ∈ Ioo (-1:ℝ) 1, ∃ y ∈ Ioo (-1:ℝ) 1, v y = pole x) :
    ¬UC v (Ioo (-1) 1) := by
  intro h
  obtain ⟨F,t,k,_⟩ := theorem_4_2_11 h (example_4_2_10_open (by norm_num))
  obtain ⟨B,l⟩ := corollary_4_1_20 t
  let x := 1-1/(|B|+2)
  have i : x ∈ Ioo (-1:ℝ) 1 := ⟨by unfold x; linarith [show 1/(|B|+2) < 1 from
    (div_lt_one (by positivity)).mpr (by linarith [abs_nonneg B])],sub_lt_self _ (by positivity)⟩
  obtain ⟨y,j,r⟩ := w x i
  have H := l y (Ioo_subset_Icc_self j)
  rw [k j,r,show pole x = |B|+2 by simp [pole,x]] at H
  linarith [le_abs_self B,le_abs_self (|B|+2)]

theorem example_7_3_15 : Rep (fun _ => 1) pole (Ioo (-1) 1) ∧
    Rep (fun n => (-1)^n) (fun x => pole (-x)) (Ioo (-1) 1) ∧
    ¬UC pole (Ioo (-1) 1) ∧ ¬UC (fun x => pole (-x)) (Ioo (-1) 1) := by
  refine ⟨fun x i => ?_,fun x i => ?_,poleNo _ (fun x i => ⟨x,i,rfl⟩),
    poleNo _ (fun x i => ⟨-x,⟨by linarith [i.2],by linarith [i.1]⟩,by simp⟩)⟩
  · change SumTo (fun n : ℕ => 1*x^n) _
    simpa [terms,term,pole,one_div] using ofSum (hasSum_geometric_of_abs_lt_one (abs_lt.mpr i))
  change SumTo (fun n : ℕ => (-1)^n*x^n) _
  simp_rw [← mul_pow,neg_one_mul]; simpa only [pole,one_div] using ofSum (hasSum_geometric_of_abs_lt_one
    (show |-x| < 1 by rw [abs_neg]; exact abs_lt.mpr i))

theorem p260_l31 (w : f = pole ∨ f = fun x => pole (-x)) :
    (¬∃ g, UD f g (Ioo (-1) 1)) ∧
    ¬∃ F, ContinuousOn F (Icc (-1) 1) ∧ EqOn F f (Ioo (-1) 1) := by
  have h : ¬UC f (Ioo (-1) 1) := by
    rcases w with rfl|rfl
    · exact example_7_3_15.2.2.1
    exact example_7_3_15.2.2.2
  constructor
  · rintro ⟨g,d⟩
    obtain ⟨G,t,k,_⟩ := theorem_4_2_11 (proposition_6_1_11 d) (example_4_2_10_open (by norm_num))
    obtain ⟨M,b⟩ := corollary_4_1_20 t
    exact h (proposition_6_1_13 d (M := M) (fun _ i => by rw [← k i]; exact b _ (Ioo_subset_Icc_self i)))
  rintro ⟨F,t,k⟩
  apply h
  intro e p
  obtain ⟨δ,q,r⟩ := compactUC t e p
  refine ⟨δ,q,fun x i y j l => ?_⟩
  rw [← k i,← k j]
  exact r x (Ioo_subset_Icc_self i) y (Ioo_subset_Icc_self j) l

def integrated (s : SeqR) (k : ℕ) (x : ℝ) := s k/(k+1:ℝ)*x^(k+1)
lemma integralTerm (s : SeqR) (k : ℕ) (a b : ℝ) :
    UD (integrated s k) (term s k) (Icc a b) := by
  apply smoothD ordConnected_Icc _ (compactUC (by unfold term; fun_prop))
  intro x _
  apply (((hasDerivAt_id' x).pow (k+1)).const_mul (s k/(k+1:ℝ))).congr_deriv
  unfold term; simp; field_simp

theorem corollary_7_3_16 (p : 0 < R) (h : Rep s f (Ioo (-R) R)) (l : -R < a) (r : b < R) :
    U (sums (integrated s)) (area f 0) (Icc a b) ∧ UD (area f 0) f (Icc a b) := by
  have A := lt_min l (neg_lt_zero.mpr p)
  have B := max_lt r p
  have t := theorem_7_2_5 ordConnected_Icc Subset.rfl
    (fun n => prefixUD (fun k => integralTerm s k _ _) n) (diskU h A B)
    (show (0:ℝ) ∈ Icc (min a 0) (max b 0) from ⟨min_le_right _ _,le_max_right _ _⟩)
    (show Lim (fun n => sums (integrated s) n 0) 0 by simp [sums,pref,integrated,Lim])
  have W := Icc_subset_Icc (min_le_left a (0:ℝ)) (le_max_left b (0:ℝ))
  simpa using And.intro (restrictU t.1 W) (restrictD t.2 W)

abbrev p262_l46 := @iteratedDeriv_pow

theorem p262_l48 (p : 0 < R) (h : Rep s f (Ioo (-R) R)) (n : ℕ) :
    Rep (ds^[n] s) (iteratedDeriv n f) (Ioo (-R) R) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply',iteratedDeriv_succ]; exact (corollary_7_3_13 p ih).1

lemma atZero (s : SeqR) : SumTo (terms s 0) (s 0) := by
  apply ofSum
  simpa [terms,term] using hasSum_single (f := terms s 0) 0 (fun i j => by simp [terms,term,j])

lemma constantJet (s : SeqR) (n : ℕ) : ds^[n] s 0 = n.factorial*s n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,ds,Nat.factorial_succ]; push_cast; ring

theorem theorem_7_3_28 (p : 0 < R) (h : Rep s f (Ioo (-R) R)) (k : ℕ) :
    s k = iteratedDeriv k f 0/k.factorial := by
  have A := tendsto_nhds_unique (p262_l48 p h k 0 ⟨neg_lt_zero.mpr p,p⟩) (atZero _)
  rw [A,constantJet]; have := k.factorial_pos; field_simp

theorem corollary_7_3_29 (p : 0 < R) (h : Rep s f (Ioo (-R) R))
    (k : ∀ n : ℕ, 0 < n → iteratedDeriv n f 0 = 0) : EqOn f (fun _ => f 0) (Ioo (-R) R) := by
  intro x i
  have w (j : ℕ) (t : j ≠ 0) : terms s x j = 0 := by
    rw [terms,term,theorem_7_3_28 p h,k j (Nat.pos_of_ne_zero t),zero_div,zero_mul]
  simpa [terms,term,theorem_7_3_28 p h 0] using
    tendsto_nhds_unique (h x i) (ofSum (hasSum_single 0 w))

theorem exercise_7_3_2 {u v : FS} (d : ∀ n, UD (u n) (v n) (Icc a b))
    (i : x ∈ Icc a b) (k : Conv (fun n => u n x)) (l : U (sums v) g (Icc a b)) :
    ∃ f, U (sums u) f (Icc a b) ∧ UD f g (Icc a b) := by
  obtain ⟨z,t⟩ := k
  exact ⟨_,theorem_7_2_5 ordConnected_Icc Subset.rfl (prefixUD d) l i t⟩

abbrev DifferentiatePower := @corollary_7_3_13
abbrev BoundedDerivativePower := @corollary_7_3_14
abbrev CompactPowerContinuity := @p260_l24
abbrev GeometricPoles := @example_7_3_15
abbrev NoPoleExtension := @p260_l31
abbrev IntegratedPower := @corollary_7_3_16
abbrev MonomialJet := @p262_l46
abbrev IteratedCoefficients := @p262_l48
abbrev UniqueCoefficients := @theorem_7_3_28
abbrev VanishingJets := @corollary_7_3_29
abbrev SeriesDerivativeAnchor := @exercise_7_3_2

end
end Bridger.RealAnalysisConstructive.Chapter07
