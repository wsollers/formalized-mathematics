import Lebl.BasicAnalysis1.Chapter03.PolynomialValues
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter03
open Set Filter Real
open scoped Topology
variable {a b c y : ℝ} {f : ℝ → ℝ}

theorem waveRight (b0 : 0 < b) (m : y ∈ Icc (-1) 1) : ∃ x ∈ Ioo 0 b, wave x = y := by
  obtain ⟨t,rfl⟩ := (show y ∈ range sin from range_sin.symm ▸ m)
  obtain ⟨n,l,r⟩ := (((angleTop t).eventually (eventually_gt_atTop 0)).and
    ((sampleZero t).eventually (gt_mem_nhds b0))).exists
  exact ⟨sample t n,⟨inv_pos.mpr l,r⟩,phase t n⟩
def HasIntermediateValues (f : ℝ → ℝ) := ∀ ⦃a b y⦄, a < b →
  BetweenValues (f a) (f b) y → ∃ x ∈ Ioo a b, f x = y
theorem example_3_3_12 : wave 0 = 0 ∧ ¬ContinuousAt wave 0 ∧ HasIntermediateValues wave := by
  refine ⟨exercise_3_2_4.1,fun h => (exercise_3_2_4.2.2 _).mp h rfl,?_⟩
  intro a b y e h
  have k (x) : -1 ≤ wave x ∧ wave x ≤ 1 := abs_le.mp (abs_sin_le_one _)
  have m : y ∈ Icc (-1) 1 := by
    rcases h with h|h <;> constructor <;> linarith [(k a).1,(k a).2,(k b).1,(k b).2,h.1,h.2]
  by_cases z : 0 ∈ Icc a b
  · rcases z.2.eq_or_lt with w|w
    · subst b
      obtain ⟨x,⟨l,r⟩,v⟩ := waveRight (neg_pos.mpr e) (y := -y)
        ⟨by linarith [m.2],by linarith [m.1]⟩
      exact ⟨-x,⟨by linarith,by linarith⟩,by simpa [wave] using congrArg Neg.neg v⟩
    obtain ⟨x,⟨l,r⟩,v⟩ := waveRight w m
    exact ⟨x,⟨z.1.trans_lt l,r⟩,v⟩
  exact theorem_3_3_8 e (fun x hx => (waveAt (by rintro rfl; contradiction)).continuousWithinAt) h
abbrev DiscontinuousDarbouxExample := example_3_3_12
theorem corollary_3_3_13 (e : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    ∃ x y, MinimumAt f (Icc a b) x ∧ MaximumAt f (Icc a b) y ∧
      f '' Icc a b = Icc (f x) (f y) ∧ (f x < f y ∨ f '' Icc a b = {f x}) := by
  obtain ⟨⟨x,m,u⟩,⟨y,n,v⟩⟩ := theorem_3_3_2 e h
  have lo := isMinOn_iff.mp u
  have hi := isMaxOn_iff.mp v
  have d : f '' Icc a b = Icc (f x) (f y) := by
    refine Subset.antisymm ?_ (isPreconnected_Icc.intermediate_value m n h)
    rintro _ ⟨z,k,rfl⟩; exact ⟨lo z k,hi z k⟩
  exact ⟨x,y,⟨m,u⟩,⟨n,v⟩,d,(lo y n).lt_or_eq.imp_right fun q => by rw [d,← q,Icc_self]⟩
abbrev ImageBetweenExtrema := @corollary_3_3_13
abbrev p135_l60 := @corollary_3_3_13
abbrev ImageEndpointHint := @p135_l60
theorem exercise_3_3_1 : ¬ContinuousOn spike (Icc 0 1) ∧
    BetweenValues (spike 0) (spike 1) (1/2) ∧ 1/2 ∉ spike '' Ioo 0 1 := by
  refine ⟨exercise_3_2_19_b.2,by norm_num [BetweenValues,spike],?_⟩
  rintro ⟨x,_,h⟩
  unfold spike at h; split at h <;> norm_num at h
abbrev OmittedMidValue := exercise_3_3_1

def foldEnds (x : ℝ) := if x ∈ Ioo (0:ℝ) 1 then x else 1/2
theorem exercise_3_3_2 : BoundedOn foldEnds (Icc 0 1) ∧ ¬ContinuousOn foldEnds (Icc 0 1) ∧
    (¬∃ x, MinimumAt foldEnds (Icc 0 1) x) ∧ ¬∃ x, MaximumAt foldEnds (Icc 0 1) x := by
  have m (x) : foldEnds x ∈ Ioo (0:ℝ) 1 := by unfold foldEnds; split; assumption; norm_num
  have n : ¬∃ x, MinimumAt foldEnds (Icc 0 1) x := by
    rintro ⟨x,_,k⟩
    obtain ⟨y,l,r⟩ := exists_between (m x).1
    have h : y ∈ Ioo 0 1 := ⟨l,r.trans (m x).2⟩
    exact r.not_ge (by simpa [show foldEnds y = y from if_pos h] using isMinOn_iff.mp k y (Ioo_subset_Icc_self h))
  refine ⟨⟨1,fun x _ => by rw [abs_of_pos (m x).1]; exact (m x).2.le⟩,
    fun h => n (theorem_3_3_2 zero_le_one h).1,n,?_⟩
  rintro ⟨x,_,k⟩
  obtain ⟨y,l,r⟩ := exists_between (m x).2
  have h : y ∈ Ioo 0 1 := ⟨(m x).1.trans l,r⟩
  exact l.not_ge (by simpa [show foldEnds y = y from if_pos h] using isMaxOn_iff.mp k y (Ioo_subset_Icc_self h))
abbrev MissingBothExtrema := exercise_3_3_2

theorem extendInterval (ab : a < b) (h : ContinuousOn f (Ioo a b))
    (l : Limit (Ioo a b) f a (f a)) (r : Limit (Ioo a b) f b (f b)) :
    ContinuousOn f (Icc a b) := by
  intro x hx
  rcases hx.1.eq_or_lt with e|e
  · subst x
    apply punctContinuous.mpr
    unfold Limit punct
    rw [nhdsWithin_restrict' _ (Iio_mem_nhds ab)]
    exact l.mono_left (nhdsWithin_mono _ fun y m =>
      ⟨⟨m.1.1.1.lt_of_ne (Ne.symm m.1.2),m.2⟩,m.1.2⟩)
  rcases hx.2.eq_or_lt with w|w
  · subst x
    apply punctContinuous.mpr
    unfold Limit punct
    rw [nhdsWithin_restrict' _ (Ioi_mem_nhds ab)]
    exact r.mono_left (nhdsWithin_mono _ fun y m => ⟨⟨m.2,m.1.1.2.lt_of_ne m.1.2⟩,m.1.2⟩)
  exact ((h x ⟨e,w⟩).continuousAt (Ioo_mem_nhds e w)).continuousWithinAt

theorem exercise_3_3_3 (h : ContinuousOn f (Ioo 0 1)) (l : Limit (Ioo 0 1) f 0 0)
    (r : Limit (Ioo 0 1) f 1 0) :
    (∃ x, MinimumAt f (Ioo 0 1) x) ∨ ∃ x, MaximumAt f (Ioo 0 1) x := by
  let g := fun x => if x ∈ Ioo (0:ℝ) 1 then f x else 0
  have q : EqOn g f (Ioo 0 1) := fun _ m => if_pos m
  have a : g 0 = 0 := by simp [g]
  have b : g 1 = 0 := by simp [g]
  have u := extendInterval zero_lt_one (h.congr q)
    (by rw [a]; exact (p114_l15 (q.mono diff_subset)).mpr l)
    (by rw [b]; exact (p114_l15 (q.mono diff_subset)).mpr r)
  obtain ⟨⟨x,m,s⟩,⟨y,n,t⟩⟩ := theorem_3_3_2 zero_le_one u
  rw [isMinOn_iff] at s
  rw [isMaxOn_iff] at t
  have flat (z : ℝ) (k : z ∈ Icc 0 1) (w : z ∉ Ioo 0 1) : g z = 0 := if_neg w
  by_cases v : x ∈ Ioo (0:ℝ) 1
  · exact Or.inl ⟨x,v,isMinOn_iff.mpr fun z k => by
      rw [← q v,← q k]; exact s z (Ioo_subset_Icc_self k)⟩
  by_cases w : y ∈ Ioo (0:ℝ) 1
  · exact Or.inr ⟨y,w,isMaxOn_iff.mpr fun z k => by
      rw [← q w,← q k]; exact t z (Ioo_subset_Icc_self k)⟩
  have j : (1/2:ℝ) ∈ Ioo 0 1 := by norm_num
  refine Or.inl ⟨_,j,isMinOn_iff.mpr fun z k => ?_⟩
  rw [← q j,← q k]
  exact (t _ (Ioo_subset_Icc_self j)).trans
    (((flat y n w).trans (flat x m v).symm).trans_le (s z (Ioo_subset_Icc_self k)))
abbrev CommonBoundaryValueExtremum := @exercise_3_3_3
theorem p136_l17 : ContinuousOn (fun x : ℝ => x*(1-x)) (Ioo 0 1) ∧
    Limit (Ioo 0 1) (fun x => x*(1-x)) 0 0 ∧ Limit (Ioo 0 1) (fun x => x*(1-x)) 1 0 ∧
    ¬∃ x, MinimumAt (fun x => x*(1-x)) (Ioo 0 1) x := by
  have u : Continuous (fun x : ℝ => x*(1-x)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  have l := punctContinuous.mp (u.continuousWithinAt (s := Ioo 0 1) (x := 0))
  refine ⟨u.continuousOn,by simpa using l,by simpa using punctContinuous.mp (u.continuousWithinAt (s := Ioo 0 1) (x := 1)),?_⟩
  rintro ⟨x,m,k⟩
  have z := corollary_3_1_9 (p113_l20.mpr ⟨le_rfl,zero_le_one⟩)
    tendsto_const_nhds l (fun y hy => isMinOn_iff.mp k y hy.1)
  simpa using (mul_pos m.1 (sub_pos.mpr m.2)).not_ge (by simpa using z)
abbrev MissingInteriorMinimum := p136_l17
theorem exercise_3_3_4 : HasIntermediateValues wave := example_3_3_12.2.2
abbrev IntermediateOscillations := exercise_3_3_4
abbrev exercise_3_3_7 := @corollary_3_3_13
abbrev ContinuousIntervalRange := @exercise_3_3_7
theorem exercise_3_3_8 (u : Continuous f) (e : 0 < a) (h : Function.Periodic f a) :
    ∃ x y, ∀ z, f x ≤ f z ∧ f z ≤ f y := by
  obtain ⟨⟨x,_,l⟩,⟨y,_,r⟩⟩ := theorem_3_3_2 e.le u.continuousOn
  refine ⟨x,y,fun z => ?_⟩
  obtain ⟨w,m,t⟩ := h.exists_mem_Ico₀ e z
  rw [t]
  exact ⟨isMinOn_iff.mp l w (Ico_subset_Icc_self m),isMaxOn_iff.mp r w (Ico_subset_Icc_self m)⟩
abbrev PeriodicExtrema := @exercise_3_3_8
theorem exercise_3_3_10 (h : ContinuousOn f (Icc 0 1)) (m : MapsTo f (Icc 0 1) (Icc 0 1)) :
    ∃ x ∈ Icc (0:ℝ) 1, f x = x := by
  obtain ⟨x,k,e⟩ := intermediate_value_Icc' zero_le_one (h.sub continuousOn_id)
    (show (0:ℝ) ∈ Icc (f 1-1) (f 0-0) from
      ⟨sub_nonpos.mpr (m (by norm_num : (1:ℝ) ∈ Icc 0 1)).2,
       sub_nonneg.mpr (m (by norm_num : (0:ℝ) ∈ Icc 0 1)).1⟩)
  exact ⟨x,k,sub_eq_zero.mp e⟩
abbrev UnitFixedPoint := @exercise_3_3_10
theorem exercise_3_3_11 : Continuous arctan ∧ BoundedOn arctan univ ∧
    ∀ x, ¬MinimumAt arctan univ x ∧ ¬MaximumAt arctan univ x :=
  ⟨continuous_arctan,⟨π/2,fun x _ => abs_le.mpr
    ⟨(neg_pi_div_two_lt_arctan x).le,(arctan_lt_pi_div_two x).le⟩⟩,fun x =>
    ⟨fun h => (arctan_strictMono (sub_lt_self x zero_lt_one)).not_ge (isMinOn_iff.mp h.2 _ trivial),
     fun h => (arctan_strictMono (lt_add_of_pos_right x zero_lt_one)).not_ge
       (isMaxOn_iff.mp h.2 _ trivial)⟩⟩
abbrev BoundedStrictlyIncreasing := exercise_3_3_11
theorem exercise_3_3_12 (h : Continuous f) (k : ∀ x, x ≤ f x ∧ f x ≤ x+1) : range f = univ := by
  exact eq_univ_of_forall fun y => intermediate_value_univ (y-1) y h
    ⟨by linarith [(k (y-1)).2],(k y).1⟩
abbrev OntoInDiagonalStrip := @exercise_3_3_12
theorem exercise_3_3_13 : ∃ f : ℝ → ℝ, Continuous f ∧ BoundedOn f (range ((↑) : ℤ → ℝ)) ∧
    ¬BoundedOn f univ := by
  refine ⟨fun x => x * sin (x*π),continuous_id.mul
    (continuous_sin.comp (continuous_id.mul continuous_const)),⟨0,?_⟩,?_⟩
  · rintro _ ⟨n,rfl⟩; simp [sin_int_mul_pi]
  · rintro ⟨B,h⟩
    obtain ⟨n,l⟩ := exists_nat_gt |B|
    have w := h (1/2+(n:ℝ)*2) trivial
    dsimp only at w
    rw [show (1/2+(n:ℝ)*2)*π = π/2+n*(2*π) by ring,sin_add_nat_mul_two_pi,sin_pi_div_two,
      mul_one] at w
    linarith [le_abs_self B,le_abs_self (1/2+(n:ℝ)*2),abs_nonneg B]
abbrev UnboundedBetweenIntegers := exercise_3_3_13
theorem exercise_3_3_14 (m : BijOn f (Icc 0 1) (Ioo 0 1)) : ¬ContinuousOn f (Icc 0 1) := by
  intro h
  have cl := (isCompact_Icc.image_of_continuousOn h).isClosed
  rw [m.image_eq] at cl
  exact example_3_3_5.2.1 cl
abbrev BijectionCannotBeContinuous := @exercise_3_3_14
theorem exercise_3_3_15_a (h : Continuous f) (k : f c * f (-c) < 0) : ∃ d, f d = 0 := by
  rcases mul_neg_iff.mp k with ⟨p,n⟩|⟨n,p⟩
  · exact intermediate_value_univ (-c) c h ⟨n.le,p.le⟩
  · exact intermediate_value_univ c (-c) h ⟨n.le,p.le⟩
abbrev OppositeSignsRoot := @exercise_3_3_15_a
theorem exercise_3_3_15_b : ∃ f : ℝ → ℝ, Continuous f ∧ range f = univ ∧
    ∀ x, 0 ≤ f x * f (-x) := by
  let g := fun x : ℝ => x*sin x
  have h : Continuous g := continuous_id.mul continuous_sin
  refine ⟨g,h,eq_univ_of_forall fun y => ?_,fun x => by simp [g,mul_self_nonneg]⟩
  obtain ⟨n,k⟩ := ((angleTop (π/2)).eventually (eventually_gt_atTop (|y|+π))).exists
  let x := π/2 + n*(2*π)
  have v : g x = x := by simp [g,x,sin_add_nat_mul_two_pi]
  have w : g (x+π) = -(x+π) := by simp [g,sin_add_pi,show sin x = 1 by
    simp [x,sin_add_nat_mul_two_pi]]
  change |y|+π < x at k
  apply intermediate_value_univ (x+π) x h
  rw [v,w]; constructor <;> linarith [pi_pos,le_abs_self y,neg_le_abs y]
abbrev EvenSurjectiveOscillator := exercise_3_3_15_b

end Lebl.BasicAnalysis1.Chapter03
