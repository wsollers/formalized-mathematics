import Trench.IntroductionToRealAnalysis.Chapter06.Inverse
import Trench.IntroductionToRealAnalysis.Chapter05.CompactDistance

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Filter Metric Matrix Function WithLp
open scoped Topology
open Chapter05 (E)
variable {n : ℕ}

theorem theorem_6_3_1 (A : Mat n n) :
    (Injective (act A) ↔ IsUnit A) ∧ (IsUnit A →
    Surjective (act A) ∧ LeftInverse (act A⁻¹) (act A) ∧ RightInverse (act A⁻¹) (act A)) := by
  have t (h : IsUnit A) (y : E n) : act A (act A⁻¹ y) = y := by
    rw [← ContinuousLinearMap.comp_apply,← theorem_6_1_7_c,
      A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp h),act_one]; rfl
  refine ⟨⟨fun i => ?_,fun h => (show LeftInverse _ _ from undo h).injective⟩,
    fun h => ⟨fun y => ⟨_,t h y⟩,undo h,t h⟩⟩
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y e
  exact congrArg ofLp (i (a₁ := toLp 2 x) (a₂ := toLp 2 y)
    (by ext k; exact congrFun e k))

abbrev exercise_6_3_2 := @theorem_6_3_1

theorem exercise_6_3_3_counterexample : (0 : Mat 1 1).det = 0 ∧
    IsOpen (∅ : Set (E 1)) ∧ InjOn (act (0 : Mat 1 1)) ∅ := by simp

theorem exercise_6_3_3_corrected (A : Mat n n) (d : A.det = 0) {S : Set (E n)}
    (o : IsOpen S) (h : S.Nonempty) : ¬ InjOn (act A) S := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨v,hv,e⟩ := (theorem_6_1_15 A).mpr d
  let w : E n := toLp 2 v
  have z : w ≠ 0 := fun k => hv (congrArg ofLp k)
  have b : act A w = 0 := by ext i; exact congrFun e i
  have c : Continuous (fun t : ℝ => a + t • w) := by fun_prop
  have m : ∀ᶠ t : ℝ in 𝓝[≠] 0, a + t • w ∈ S :=
    c.continuousAt.continuousWithinAt.eventually (o.mem_nhds (by simpa))
  obtain ⟨t,ht,p⟩ := (m.and self_mem_nhdsWithin).exists
  intro i
  exact smul_ne_zero (show t ≠ 0 from p) z
    (add_left_cancel ((i ht ha (by simp [b])).trans (add_zero a).symm))

def solvesBoth (A B : Mat n n) := LeftInverse (act B) (act A) ∧
  RightInverse (act B) (act A) ∧ ∀ y, D (act B) y = B

lemma solveBoth {A B : Mat n n} (e : A*B = 1) : solvesBoth A B := by
  have h := (p380_l57 A).mpr ⟨B,e,mul_eq_one_comm.mp e⟩
  rw [← Matrix.inv_eq_right_inv e]
  exact ⟨((theorem_6_3_1 A).2 h).2.1,((theorem_6_3_1 A).2 h).2.2,example_6_2_3 _⟩

theorem example_6_3_2 : solvesBoth !![1,-1;1,1] ((1/2 : ℝ) • !![1,1;-1,1]) := by
  apply solveBoth; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_succ,one_apply]

theorem example_6_3_3 (v : E 2) : let L := act !![1,1;2,2]
    (∀ x : E 2, L x = v ↔ x 0+x 1 = v 0 ∧ v 1 = 2*v 0) ∧ ¬Injective L := by
  intro L
  constructor
  · intro x
    constructor
    · rintro rfl; simp [L,theorem_6_1_7_a,Fin.sum_univ_two]; ring
    · rintro ⟨a,b⟩
      ext i; fin_cases i <;> simp [L,theorem_6_1_7_a,Fin.sum_univ_two] <;> linarith
  · rw [(theorem_6_3_1 _).1,unit_det]; norm_num [det_fin_two]

theorem p414_l24 (A : Mat n n) (h : IsUnit A) (y : E n) :
    D (act A⁻¹) y = (D (act A) (act A⁻¹ y))⁻¹ := by rw [example_6_2_3,example_6_2_3]

theorem exercise_6_3_10_a : solvesBoth !![4,2;-3,1] ((1/10 : ℝ) • !![1,-2;3,4]) := by
  apply solveBoth; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_succ,one_apply]

theorem exercise_6_3_10_b : solvesBoth !![-1,1,2;3,1,-4;-1,-1,2]
    ((1/2 : ℝ) • !![1,2,3;1,0,-1;1,1,2]) := by
  apply solveBoth; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_succ,one_apply]

theorem exercise_6_3_9 {S : Set (E n)} {F G : E n → E n} (k : IsCompact S)
    (c : ContinuousOn F S) (l : LeftInvOn G F S) : ContinuousOn G (F '' S) := by
  rintro _ ⟨a,ha,rfl⟩
  rw [Metric.continuousWithinAt_iff]
  by_contra! h
  obtain ⟨ε,e,b⟩ := h
  have p (j : ℕ) := b (1/((j:ℝ)+1)) (by positivity)
  choose u m d z using p
  choose v mv ev using m
  obtain ⟨x,φ,t,w⟩ := Chapter05.exercise_5_1_32
    (k.isBounded.subset (show range v ⊆ S by rintro _ ⟨j,rfl⟩; exact mv j))
  have hx := k.isClosed.mem_of_tendsto w (Eventually.of_forall fun j => mv (φ j))
  have q : Tendsto u atTop (𝓝 (F a)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => (d i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have y : F x = F a := tendsto_nhds_unique ((c x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨w,Eventually.of_forall fun j => mv (φ j)⟩))
    (by simpa [Function.comp_def,ev] using q.comp t.tendsto_atTop)
  have r := l.injOn hx ha y
  subst x
  obtain ⟨j,hj⟩ := (w.eventually (ball_mem_nhds a e)).exists
  exact (not_lt.mpr (z (φ j))) (by rw [← ev,l (mv _),l ha]; exact hj)

private lemma noPeak {f : ℝ → ℝ} {a b : ℝ} (p : a < b) (c : ContinuousOn f (Icc a b))
    (l : ∀ x ∈ Icc a b, ∃ U ∈ 𝓝 x, InjOn f U) (e : f a = f b) :
    ∀ x ∈ Icc a b, f x ≤ f a := by
  obtain ⟨x,hx,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr p.le) c
  suffices k : f x ≤ f a from fun _ hy => (m hy).trans k
  by_contra! k
  have ax := hx.1.lt_of_ne (by intro h; rw [h] at k; exact lt_irrefl _ k)
  have xb := hx.2.lt_of_ne (by intro h; rw [h,e] at k; exact lt_irrefl _ k)
  obtain ⟨U,u,i⟩ := l x hx
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp (inter_mem u (Ioo_mem_nhds ax xb))
  let y := x-r/2
  let z := x+r/2
  have q : Icc y z ⊆ U ∩ Ioo a b := by
    intro w hw; apply s
    rw [mem_ball,Real.dist_eq,abs_lt]; dsimp [y,z] at hw; constructor <;> linarith [hw.1,hw.2]
  have yx : y < x := by dsimp [y]; linarith
  have xz : x < z := by dsimp [z]; linarith
  have w : Icc y z ⊆ Icc a b := q.trans (inter_subset_right.trans Ioo_subset_Icc_self)
  have i' := i.mono (q.trans inter_subset_left)
  have hy := left_mem_Icc.mpr (yx.trans xz).le
  have hz := right_mem_Icc.mpr (yx.trans xz).le
  have hj : x ∈ Icc y z := ⟨yx.le,xz.le⟩
  have yl := (m (w hy)).lt_of_ne (fun v => yx.ne (i' hy hj v))
  have zl := (m (w hz)).lt_of_ne (fun v => xz.ne' (i' hz hj v))
  obtain ⟨v,hv,vt⟩ := exists_between (max_lt yl zl)
  obtain ⟨u,hu,fu⟩ := intermediate_value_Ioo yx.le
    (c.mono ((Icc_subset_Icc le_rfl xz.le).trans w)) (show v ∈ Ioo (f y) (f x) from
      ⟨(le_max_left ..).trans_lt hv,vt⟩)
  obtain ⟨u',hu',fu'⟩ := intermediate_value_Ioo' xz.le
    (c.mono ((Icc_subset_Icc yx.le le_rfl).trans w)) (show v ∈ Ioo (f z) (f x) from
      ⟨(le_max_right ..).trans_lt hv,vt⟩)
  exact (hu.2.trans hu'.1).ne (i' ⟨hu.1.le,(hu.2.trans xz).le⟩
    ⟨(yx.trans hu'.1).le,hu'.2.le⟩ (fu.trans fu'.symm))

theorem exercise_6_3_6_a {f : ℝ → ℝ} {a b : ℝ} (c : ContinuousOn f (Ioo a b))
    (l : ∀ x ∈ Ioo a b, ∃ U ∈ 𝓝 x, InjOn f U) : InjOn f (Ioo a b) := by
  have t (x) (hx : x ∈ Ioo a b) (y) (hy : y ∈ Ioo a b) (p : x < y) (e : f x = f y) : False := by
    have s : Icc x y ⊆ Ioo a b := fun _ h => ⟨hx.1.trans_le h.1,h.2.trans_lt hy.2⟩
    have u := noPeak p (c.mono s) (fun _ h => l _ (s h)) e
    have v := noPeak p (c.mono s).neg (fun z h => by
      obtain ⟨U,m,i⟩ := l z (s h)
      exact ⟨U,m,fun _ a _ b eq => i a b (neg_injective eq)⟩) (congrArg Neg.neg e)
    obtain ⟨U,m,i⟩ := l x hx
    obtain ⟨z,hz,hU⟩ := (show ∀ᶠ z in 𝓝[>] x, z ∈ Ioo x y ∧ z ∈ U from
      inter_mem (Ioo_mem_nhdsGT p) (mem_nhdsWithin_of_mem_nhds m)).exists
    have h := Ioo_subset_Icc_self hz
    exact hz.1.ne' (i hU (mem_of_mem_nhds m) ((u z h).antisymm (neg_le_neg_iff.mp (v z h))))
  intro x hx y hy e
  exact le_antisymm (not_lt.mp fun p => t y hy x hx p e.symm)
    (not_lt.mp fun p => t x hx y hy p e)

theorem exercise_6_3_6_b :
    let f := fun x : ℝ => if x ≤ 1/2 then x else x-1/2
    (∀ x, ∃ U ∈ 𝓝 x, InjOn f U) ∧ ¬InjOn f (Ioo 0 1) ∧ ¬ContinuousOn f (Ioo 0 1) := by
  intro f
  have l (x : ℝ) : ∃ U ∈ 𝓝 x, InjOn f U := by
    refine ⟨Ioo (x-1/4) (x+1/4),Ioo_mem_nhds (by linarith) (by linarith),?_⟩
    intro y hy z hz e; unfold f at e; split_ifs at e <;> linarith [hy.1,hy.2,hz.1,hz.2]
  have b : ¬InjOn f (Ioo 0 1) := fun i => by
    have := i (show (1/4 : ℝ) ∈ Ioo 0 1 by norm_num)
      (show (3/4 : ℝ) ∈ Ioo 0 1 by norm_num) (by norm_num [f]); norm_num at this
  exact ⟨l,b,fun c => b (exercise_6_3_6_a c (fun x _ => l x))⟩

theorem answer_6_3_6_b :
    let f := fun x : ℝ => if x ≤ 1/2 then x else x-1/2
    (∀ x ∈ Icc (0:ℝ) 1, ∃ U ∈ 𝓝 x, InjOn f (U ∩ Icc 0 1)) ∧ ¬InjOn f (Icc 0 1) := by
  intro f
  refine ⟨fun x _ => ?_,fun i => exercise_6_3_6_b.2.1 (i.mono Ioo_subset_Icc_self)⟩
  obtain ⟨U,h,i⟩ := exercise_6_3_6_b.1 x
  exact ⟨U,h,i.mono inter_subset_left⟩

abbrev NonsingularLinearInverse := @theorem_6_3_1 -- 407:68-72
abbrev LinearInvertibilityCriterion := @exercise_6_3_2 -- 424:9-10
abbrev EmptyOpenRestriction := @exercise_6_3_3_counterexample -- 424:11-13
abbrev MoveAlongTheKernel := @exercise_6_3_3_corrected -- 424:11-13
abbrev DifferenceAndSumInverse := @example_6_3_2 -- 406:23-51
abbrev CollapsedParallelLines := @example_6_3_3 -- 406:52-407:65
abbrev LinearDerivativeOfInverse := @p414_l24 -- 414:24-62
abbrev LinearInverseTwoCoordinates := @exercise_6_3_10_a -- 425:16-26
abbrev LinearInverseThreeCoordinates := @exercise_6_3_10_b -- 425:27-41
abbrev NoSeparatedSequenceForCompactInverse := @exercise_6_3_9 -- 425:3-15
abbrev ContinuousLocalInjectionOnInterval := @exercise_6_3_6_a -- 424:31-34
abbrev FoldByTranslation := @exercise_6_3_6_b -- 424:35-36
abbrev TranslationFoldOnTheClosedInterval := @answer_6_3_6_b -- 572:24-28

end Trench.IntroductionToRealAnalysis.Chapter06
