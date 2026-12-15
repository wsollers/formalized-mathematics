import Bridger.RealAnalysisConstructive.Chapter06.RuleExercises
import Bridger.RealAnalysisConstructive.Chapter04.Amalgamation

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Chapter04 Chapter05
variable {S : Set ℝ} {f g F G : ℝ → ℝ} {a b c x y z d e A B : ℝ}

theorem p214_l09 (f : ℝ → ℝ) (a b x : ℝ) :
    area (fun _ => f x) a b = f x*(b-a) := areaConst _ _ _

theorem p214_l22 (s : OrdConnected S) (u : UC f S) (p : a ∈ S) (i : x ∈ S) (j : y ∈ S) :
    area f a y-area f a x-f x*(y-x) = area (fun t => f t-f x) x y := by
  rw [corollary_5_2_3 s u p i j]
  have k := (p156_l04.mp u).continuousOn
  rcases le_total x y with o|o
  · rw [areaSub o (k.mono (s.out i j)) continuousOn_const,areaConst]
  · rw [areaFlip f y x,areaFlip _ y x,areaSub o (k.mono (s.out j i)) continuousOn_const,areaConst]
    ring

lemma areaBound (o : a ≤ b) (u : ContinuousOn f (Icc a b)) (k : ∀ x ∈ Icc a b, |f x| ≤ B) :
    |area f a b| ≤ B*(b-a) :=
  (areaAbs o u).trans (by simpa [areaConst] using areaMono o u.abs continuousOn_const k)

theorem p214_l45 (s : OrdConnected S) (u : UC f S) (p : a ∈ S) (r : Radius f S e d) :
    DR (area f a) f S e d := by
  apply ofRem r.1
  intro x i y j t
  rw [p214_l22 s u p i j]
  have h := ((p156_l04.mp u).continuousOn.sub (continuousOn_const (c := f x))).mono
    (s.uIcc_subset i j)
  have l (z) (k : z ∈ uIcc x y) : |f z-f x| ≤ e := by
    apply r.2 z (s.uIcc_subset i j k) x i
    rcases mem_uIcc.mp k with k|k <;> exact abs_lt.mpr
      ⟨by linarith [k.1,k.2,(abs_lt.mp t).1,r.1],by linarith [k.1,k.2,(abs_lt.mp t).2,r.1]⟩
  rcases le_total x y with o|o
  · rw [uIcc_of_le o] at h l
    rw [abs_of_nonneg (sub_nonneg.mpr o)]; exact areaBound o h l
  · rw [uIcc_of_ge o] at h l
    rw [areaFlip _ y x,abs_neg,abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr o)]
    exact areaBound o h l

theorem theorem_6_3_1 (s : OrdConnected S) (u : UC f S) (p : a ∈ S) :
    UD (area f a) f S := fun e q => (u e q).imp fun _ h => p214_l45 s u p h

theorem p215_l03 (u : UD f F (Icc a b)) : ∃ δ, Chapter00.UniformRemainder f F a b δ := by
  choose! δ h using u
  refine ⟨δ,fun e p => ⟨(h e p).1,fun x i y j o t => ?_⟩⟩
  simpa [abs_of_nonneg (sub_nonneg.mpr o)] using
    remBound (h e p) i j (by rwa [abs_of_nonneg (sub_nonneg.mpr o)])

theorem p215_l20 (s : OrdConnected S) (u : UD f F S) (i : x ∈ S) (j : y ∈ S) (n : y ≠ x)
    (w : ∀ t ∈ S, F t ∈ Icc A B) : dq f x y ∈ Icc A B :=
  meshSlope s u i j n (fun t k => w t (s.uIcc_subset i j k))

theorem theorem_6_3_2_1 (s : OrdConnected S) (u : UD f F S) (h : ∀ t ∈ S, F t ≤ B)
    (i : x ∈ S) (j : y ∈ S) (o : x ≤ y) : f y-f x ≤ B*(y-x) := by
  rcases o.eq_or_lt with rfl|l
  · simp
  obtain ⟨M,k⟩ := corollary_6_1_12 (restrictD u (s.out i j))
  exact (div_le_iff₀ (sub_pos.mpr l)).mp (meshSlope (a := -M) s u i j l.ne'
    (b := B) (fun t m => ⟨(abs_le.mp (k t (by rwa [uIcc_of_le l.le] at m))).1,
      h t (s.uIcc_subset i j m)⟩)).2

theorem theorem_6_3_2_2 (s : OrdConnected S) (u : UD f F S) (h : ∀ t ∈ S, A ≤ F t)
    (i : x ∈ S) (j : y ∈ S) (o : x ≤ y) : A*(y-x) ≤ f y-f x := by
  linarith [theorem_6_3_2_1 s (scaleD (-1) u) (B := -A) (fun t k => by linarith [h t k]) i j o]

theorem corollary_6_3_3 (s : OrdConnected S) (u : UD f F S) (h : ∀ t ∈ S, F t = 0)
    (i : x ∈ S) (j : y ∈ S) : f x = f y := by
  by_cases n : y = x
  · rw [n]
  have k := p215_l20 (A := 0) (B := 0) s u i j n (fun t it => by simp [h t it])
  have z : (f y-f x)/(y-x) = 0 := le_antisymm k.2 k.1
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp z).resolve_right (sub_ne_zero.mpr n))).symm

abbrev definition_6_3_4 (f F : ℝ → ℝ) (S : Set ℝ) := UD F f S

theorem corollary_6_3_5 (s : OrdConnected S) (u : UD F f S) (v : UD G f S)
    (i : x ∈ S) (j : y ∈ S) : F x-G x = F y-G y :=
  corollary_6_3_3 s (subD u v) (fun _ _ => sub_self _) i j

theorem corollary_6_3_6 (s : OrdConnected S) (u : UD F f S) (i : a ∈ S) (j : b ∈ S) :
    area f a b = F b-F a := by
  have h := corollary_6_3_5 s (theorem_6_3_1 s (proposition_6_1_11 u) i) u i j
  rw [areaSelf] at h; linarith

abbrev definition_6_3_7_1 (f : ℝ → ℝ) (S : Set ℝ) := StrictMonoOn f S
abbrev definition_6_3_7_2 (f : ℝ → ℝ) (S : Set ℝ) := StrictAntiOn f S
abbrev definition_6_3_7_3 (f : ℝ → ℝ) (S : Set ℝ) := MonotoneOn f S
abbrev definition_6_3_7_4 (f : ℝ → ℝ) (S : Set ℝ) := AntitoneOn f S

theorem corollary_6_3_8 (s : OrdConnected S) (u : UD f F S) (h : ∀ t ∈ S, A ≤ F t) :
    (0 < A → StrictMonoOn f S) ∧ (0 ≤ A → MonotoneOn f S) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≤ y → f x+A*(y-x) ≤ f y :=
  ⟨fun p _ i _ j o => sub_pos.mp ((mul_pos p (sub_pos.mpr o)).trans_le
    (theorem_6_3_2_2 s u h i j o.le)),fun p _ i _ j o => sub_nonneg.mp
    ((mul_nonneg p (sub_nonneg.mpr o)).trans (theorem_6_3_2_2 s u h i j o)),
    fun _ i _ j o => by linarith [theorem_6_3_2_2 s u h i j o]⟩

theorem corollary_6_3_9 (s : OrdConnected S) (u : UD f F S) (h : ∀ t ∈ S, F t ≤ B) :
    (B < 0 → StrictAntiOn f S) ∧ (B ≤ 0 → AntitoneOn f S) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≤ y → f y ≤ f x+B*(y-x) :=
  ⟨fun p _ i _ j o => sub_neg.mp ((theorem_6_3_2_1 s u h i j o.le).trans_lt
    (mul_neg_of_neg_of_pos p (sub_pos.mpr o))),fun p _ i _ j o => sub_nonpos.mp
    ((theorem_6_3_2_1 s u h i j o).trans (mul_nonpos_of_nonpos_of_nonneg p (sub_nonneg.mpr o))),
    fun _ i _ j o => by linarith [theorem_6_3_2_1 s u h i j o]⟩

theorem exercise_6_3_3_hint (s : OrdConnected S) (u : UD f F S) (i : x ∈ S) (j : y ∈ S)
    (o : x < y) (p : 0 < F x) : ∃ z ∈ Ioo x y, f x < f z := by
  obtain ⟨d,q,r⟩ := u _ (half_pos p)
  obtain ⟨z,l,m⟩ := exists_between (lt_min o (show x < x+d by linarith))
  have k := (lt_min_iff.mp m).1
  have h := r x i z (s.out i j ⟨l.le,k.le⟩) l.ne'
    (by rw [abs_of_pos (sub_pos.mpr l)]; linarith [(lt_min_iff.mp m).2])
  have H : 0 < dq f x z := by linarith [(abs_le.mp h).1]
  exact ⟨z,⟨l,k⟩,sub_pos.mp (by simpa using (lt_div_iff₀ (sub_pos.mpr l)).mp H)⟩

theorem corollary_6_3_10_pos (s : OrdConnected S) (u : UD f F S) (h : ∀ t ∈ S, 0 < F t) :
    StrictMonoOn f S := by
  intro x i y j o
  obtain ⟨z,k,l⟩ := exercise_6_3_3_hint s u i j o (h x i)
  exact l.trans_le ((corollary_6_3_8 s u (fun t m => (h t m).le)).2.1 le_rfl
    (s.out i j (Ioo_subset_Icc_self k)) j k.2.le)

theorem corollary_6_3_10_neg (s : OrdConnected S) (u : UD f F S) (h : ∀ t ∈ S, F t < 0) :
    StrictAntiOn f S := by
  intro x i y j o
  linarith [corollary_6_3_10_pos s (scaleD (-1) u) (fun t m => by linarith [h t m]) i j o]

theorem corollary_6_3_11 (s : OrdConnected S) (u : UD f F S) (v : UD g G S)
    (l : ∀ t ∈ S, A*G t ≤ F t) (r : ∀ t ∈ S, F t ≤ B*G t)
    (i : x ∈ S) (j : y ∈ S) (o : x ≤ y) :
    A*(g y-g x) ≤ f y-f x ∧ f y-f x ≤ B*(g y-g x) := by
  constructor
  · linarith [theorem_6_3_2_2 s (subD u (scaleD A v)) (fun t k => sub_nonneg.mpr (l t k)) i j o]
  · linarith [theorem_6_3_2_2 s (subD (scaleD B v) u) (fun t k => sub_nonneg.mpr (r t k)) i j o]

abbrev corollary_6_3_12 := @proposition_6_1_13

theorem remark_6_3_13 (s : OrdConnected S) (u : UD f F S) (k : ∀ x ∈ S, |F x| ≤ B) :
    Lip f S B := by
  intro y j x i
  by_cases n : y = x
  · simp [n]
  have r := abs_le.mpr (p215_l20 s u i j n (fun t l => abs_le.mp (k t l)))
  unfold dq definition_6_1_1 at r
  rwa [abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr n))] at r

theorem corollary_6_3_14_corrected (u : UD f F (Icc a b)) :
    UC f (Icc a b) ∧ ∀ K > 0, (∀ t ∈ Icc a b, |F t| ≤ K) → ∀ e > 0, Radius f (Icc a b) e (e/K) := by
  refine ⟨contUC (continuousD u),fun K p h e q => ⟨div_pos q p,fun x i y j t => ?_⟩⟩
  apply (remark_6_3_13 ordConnected_Icc u h x i y j).trans
  rw [mul_comm]; exact ((lt_div_iff₀ p).mp t).le

theorem corollary_6_3_14_counterexample : UD (fun _ => 0) (fun _ => 0) (Icc 0 1) ∧
    (∀ _ : ℝ, |(0:ℝ)| ≤ 0) ∧ ¬ 0 < (1:ℝ)/0 :=
  ⟨restrictD (exercise_6_1_1_a 0) (subset_univ _),by simp,by simp⟩

theorem corollary_6_3_15 (o : a ≤ b) (u : UD f F (Icc a b)) (p : 0 < A)
    (h : ∀ t ∈ Icc a b, A ≤ F t) :
    ∃ g, Chapter02.Mutual f g a b ∧ UC g (Icc (f a) (f b)) ∧
      UD g (fun x => 1/F (g x)) (Icc (f a) (f b)) := by
  obtain ⟨M,k⟩ := corollary_6_1_12 u
  have r (x) (i : x ∈ Icc a b) := (le_abs_self _).trans (k x i)
  have L : Chapter02.Bi f a b A M :=
    ⟨p,(h a ⟨le_rfl,o⟩).trans (r a ⟨le_rfl,o⟩),
      fun _ _ i l j => theorem_6_3_2_2 ordConnected_Icc u h ⟨i,l.trans j⟩ ⟨i.trans l,j⟩ l,
      fun _ _ i l j => theorem_6_3_2_1 ordConnected_Icc u r ⟨i,l.trans j⟩ ⟨i.trans l,j⟩ l⟩
  obtain ⟨g,v,w⟩ := Chapter02.theorem_2_2_1 o L
  have V := exercise_4_1_4 (inv_pos.mpr p) (show Lip g (Icc (f a) (f b)) A⁻¹ by
    have t := p157_l10 (f := g) (S := Icc (f a) (f b)) (L := M⁻¹) (K := A⁻¹)
      (fun x i y j l => ⟨w.lo i.1 l j.2,w.hi i.1 l j.2⟩)
    rwa [abs_of_pos w.pos,abs_of_pos (inv_pos.mpr p),max_eq_right w.ord] at t)
  exact ⟨g,Chapter02.corollary_2_2_3 L v,V,proposition_6_2_9 u V v.1 (fun _ j => v.2 j)
    ⟨_,half_pos p,fun t i => (half_lt_self p).trans_le ((h t i).trans (le_abs_self _))⟩⟩

theorem corollary_6_3_16 (s : OrdConnected S) (u : UD f F S) (h : ∀ t ∈ S, F t ∈ Icc A B)
    (i : x ∈ S) (j : y ∈ S) (n : y ≠ x) (k : z ∈ S) : |dq f x y-F z| ≤ B-A := by
  obtain ⟨l,r⟩ := p215_l20 s u i j n h
  exact abs_le.mpr ⟨by linarith [(h z k).2],by linarith [(h z k).1]⟩

theorem corollary_6_3_17 (s : OrdConnected S) (p : 0 < d) (v : UC F S)
    (h : ∀ a b, Icc a b ⊆ S → b-a ≤ d → UD f F (Icc a b)) : UD f F S := by
  intro e q
  obtain ⟨r,w,k⟩ := v e q
  refine ⟨_,lt_min p w,fun x i y j n t => ?_⟩
  have m := s.uIcc_subset i j
  have U : UD f F (uIcc x y) := h _ _ m (by
    rcases le_total x y with o|o
    · rw [max_eq_right o,min_eq_left o]; exact (le_abs_self _).trans (lt_min_iff.mp t).1.le
    · rw [max_eq_left o,min_eq_right o]; linarith [neg_le_abs (y-x),(lt_min_iff.mp t).1])
  exact (exercise_6_1_10 ordConnected_Icc U
    ⟨w,fun x i y j => k x (m i) y (m j)⟩).2 x left_mem_uIcc y right_mem_uIcc n (lt_min_iff.mp t).2

theorem corollary_6_3_18_corrected (s : OrdConnected S) (u : UD f F S) (i : a ∈ S) (j : x ∈ S) :
    f x = area F a x+f a := by rw [corollary_6_3_6 s u i j]; ring

theorem corollary_6_3_18_counterexample : UD id (fun _ => 0) {0,1} ∧
    id (1:ℝ) ≠ area (fun _ => 0) 0 1+id 0 := by
  refine ⟨fun e p => ⟨1,one_pos,?_⟩,by simp [areaConst]⟩
  simp only [mem_insert_iff,mem_singleton_iff]
  rintro x (rfl|rfl) y (rfl|rfl) <;> norm_num

theorem exercise_6_3_1 (u : UD f F (Icc a b)) : ∃ K, Lip f (Icc a b) K :=
  (corollary_6_1_12 u).imp (fun _ => remark_6_3_13 ordConnected_Icc u)
abbrev exercise_6_3_2 := @corollary_6_3_8
abbrev exercise_6_3_3_pos := @corollary_6_3_10_pos
abbrev exercise_6_3_3_neg := @corollary_6_3_10_neg

abbrev FrozenIntegrand := @p214_l09
abbrev IntegratedResidual := @p214_l22
abbrev PrimitiveRadius := @p214_l45
abbrev DifferentiateArea := @theorem_6_3_1
abbrev MeshChange := @p215_l03
abbrev SecantBounds := @p215_l20
abbrev UpperBoundedChange := @theorem_6_3_2_1
abbrev LowerBoundedChange := @theorem_6_3_2_2
abbrev ZeroSlopeRigidity := @corollary_6_3_3
abbrev Antiderivative := @definition_6_3_4
abbrev PrimitiveDifferenceConstant := @corollary_6_3_5
abbrev EvaluateArea := @corollary_6_3_6
abbrev IncreasingStrict := @definition_6_3_7_1
abbrev DecreasingStrict := @definition_6_3_7_2
abbrev IncreasingWeak := @definition_6_3_7_3
abbrev DecreasingWeak := @definition_6_3_7_4
abbrev PositiveSlopeOrder := @corollary_6_3_8
abbrev NegativeSlopeOrder := @corollary_6_3_9
abbrev PositiveFirstStep := @exercise_6_3_3_hint
abbrev PositiveEverywhere := @corollary_6_3_10_pos
abbrev NegativeEverywhere := @corollary_6_3_10_neg
abbrev ComparedChanges := @corollary_6_3_11
abbrev IntervalBoundedDerivative := @corollary_6_3_12
abbrev ExactLipschitzBound := @remark_6_3_13
abbrev CompactDerivativeRadius := @corollary_6_3_14_corrected
abbrev ZeroSlopeRadiusFailure := @corollary_6_3_14_counterexample
abbrev ConstructInverseDerivative := @corollary_6_3_15
abbrev DerivativeOscillation := @corollary_6_3_16
abbrev PatchShortIntervals := @corollary_6_3_17
abbrev RecoverFromDerivative := @corollary_6_3_18_corrected
abbrev DisconnectedRecoveryFailure := @corollary_6_3_18_counterexample
abbrev FiniteSegmentLipschitz := @exercise_6_3_1
abbrev LowerSlopeExercise := @exercise_6_3_2
abbrev PositiveSlopeExercise := @exercise_6_3_3_pos
abbrev NegativeSlopeExercise := @exercise_6_3_3_neg

end
end Bridger.RealAnalysisConstructive.Chapter06
