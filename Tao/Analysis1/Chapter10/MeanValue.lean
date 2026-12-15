import Tao.Analysis1.Chapter10.Extrema
import Tao.Analysis1.Chapter09.Uniform
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section
namespace Tao.Analysis1.Chapter10
open Set Chapter09
open scoped NNReal

variable {a b x y M : ℝ} {X Y : Set ℝ} {f : ℝ → ℝ}

theorem restrictD (h : DomainDifferentiable X f) (s : Y ⊆ X) : DomainDifferentiable Y f := by
  intro t m c
  have u : Cluster X t := (AdherenceBridge _ _).mpr
    (closure_mono (show Y \ {t} ⊆ X \ {t} from fun _ k => ⟨s k.1,k.2⟩)
      ((AdherenceBridge _ _).mp c))
  obtain ⟨L,k⟩ := h t (s m) u
  exact ⟨L,exercise_10_1_1 k s m c⟩

-- 277:8-12. If neither selected extremizer lies inside, both values
-- equal the common endpoint value, and any interior member maximizes.
theorem exercise_10_2_4_hint (p : a < b) (c : ContinuousOn f (Icc a b)) (e : f a = f b) :
    ∃ x ∈ Ioo a b, Maximizes (Icc a b) f x ∨ Minimizes (Icc a b) f x := by
  obtain ⟨⟨u,h⟩,⟨v,k⟩⟩ := proposition_9_6_7 p c
  have endpoint (z : ℝ) (m : z ∈ Icc a b) (n : z ∉ Ioo a b) : f z = f a := by
    rcases m.1.eq_or_lt with r|l
    · rw [r]
    rcases m.2.eq_or_lt with r|q
    · exact (congrArg f r).trans e.symm
    exact (n ⟨l,q⟩).elim
  by_cases hu : u ∈ Ioo a b
  · exact ⟨u,hu,.inl h⟩
  by_cases hv : v ∈ Ioo a b
  · exact ⟨v,hv,.inr k⟩
  obtain ⟨x,l,r⟩ := exists_between p
  have m : x ∈ Icc a b := ⟨l.le,r.le⟩
  refine ⟨x,⟨l,r⟩,.inl ⟨m,isMaxOn_iff.mpr fun t n => ?_⟩⟩
  exact (isMaxOn_iff.mp h.2 t n).trans
    (((endpoint u h.1 hu).trans (endpoint v k.1 hv).symm).le.trans (isMinOn_iff.mp k.2 x m))
abbrev InteriorExtremizerAtEqualEnds := @exercise_10_2_4_hint

theorem theorem_10_2_7 (p : a < b) (c : ContinuousOn f (Icc a b))
    (h : DomainDifferentiable (Ioo a b) f) (e : f a = f b) :
    ∃ x ∈ Ioo a b, HasSlope (Ioo a b) f x 0 := by
  obtain ⟨x,m,k⟩ := exercise_10_2_4_hint p c e
  obtain ⟨L,d⟩ := h x m (openCluster m)
  have r := remark_10_2_5 (f := f) Ioo_subset_Icc_self m
  have z := proposition_10_2_6 p m d (k.imp (fun u => r.1 (remark_10_2_2.1 u))
    (fun u => r.2 (remark_10_2_2.2 u)))
  exact ⟨x,m,z ▸ d⟩
abbrev RolleInterior := @theorem_10_2_7
abbrev exercise_10_2_4 := @theorem_10_2_7
abbrev RolleProof := @exercise_10_2_4

theorem remark_10_2_8 (p : a < b) (h : DomainDifferentiable (Icc a b) f) (e : f a = f b) :
    ∃ x ∈ Ioo a b, HasSlope (Ioo a b) f x 0 :=
  theorem_10_2_7 p (corollary_10_1_12 h) (restrictD h Ioo_subset_Icc_self) e
abbrev RolleClosedSegment := @remark_10_2_8

theorem exercise_10_2_5_hint (p : a < b) (f : ℝ → ℝ) :
    let c := (f b-f a)/(b-a)
    f a-c*a = f b-c*b ∧
    ∀ x L, HasSlope (Ioo a b) f x L →
      HasSlope (Ioo a b) (fun t => f t-c*t) x (L-c) := by
  intro c
  constructor
  · have hc : c*(b-a) = f b-f a := div_mul_cancel₀ _ (sub_ne_zero.mpr p.ne')
    linarith
  · intro x L h
    have k := theorem_10_1_13_b (f := fun t => t) h.1 h.2.1 fun _ _ => rfl
    simpa only [mul_one] using theorem_10_1_13_f h (theorem_10_1_13_e k c)
abbrev RemoveChordSlope := @exercise_10_2_5_hint

theorem corollary_10_2_9 (p : a < b) (c : ContinuousOn f (Icc a b))
    (h : DomainDifferentiable (Ioo a b) f) :
    ∃ x ∈ Ioo a b, HasSlope (Ioo a b) f x ((f b-f a)/(b-a)) := by
  let r := (f b-f a)/(b-a)
  have k := exercise_10_2_5_hint p f
  have d : DomainDifferentiable (Ioo a b) (fun t => f t-r*t) := by
    intro t m u
    obtain ⟨L,v⟩ := h t m u
    exact ⟨_,k.2 t L v⟩
  obtain ⟨x,m,z⟩ := theorem_10_2_7 p (c.sub (continuous_const.mul continuous_id).continuousOn) d k.1
  obtain ⟨L,v⟩ := h x m (openCluster m)
  have e := sub_eq_zero.mp (corollary_9_3_13 (k.2 x L v).2 z.2)
  exact ⟨x,m,e ▸ v⟩
abbrev ChordSlopeAttained := @corollary_10_2_9
abbrev exercise_10_2_5 := @corollary_10_2_9
abbrev MeanValueFromRolle := @exercise_10_2_5

theorem exercise_10_2_6_hint (c : ContinuousOn f (Icc a b))
    (h : DomainDifferentiable (Ioo a b) f) (u : x ∈ Icc a b) (v : y ∈ Icc a b) (p : x < y) :
    ∃ z ∈ Ioo x y, z ∈ Ioo a b ∧ HasSlope (Ioo a b) f z ((f y-f x)/(y-x)) := by
  have s : Ioo x y ⊆ Ioo a b := fun _ t => ⟨u.1.trans_lt t.1,t.2.trans_le v.2⟩
  obtain ⟨z,m,k⟩ := corollary_10_2_9 p (c.mono (Icc_subset_Icc u.1 v.2)) (restrictD h s)
  obtain ⟨L,d⟩ := h z (s m) (openCluster (s m))
  have e := corollary_9_3_13 (exercise_10_1_1 d s m (openCluster m)).2 k.2
  exact ⟨z,m,s m,e ▸ d⟩
abbrev SubsegmentMeanSlope := @exercise_10_2_6_hint

theorem exercise_10_2_6 (_p : 0 < M) (c : ContinuousOn f (Icc a b))
    (h : DomainDifferentiable (Ioo a b) f)
    (r : ∀ z ∈ Ioo a b, ∀ L, HasSlope (Ioo a b) f z L → |L| ≤ M) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x-f y| ≤ M*|x-y| := by
  have ordered (x y : ℝ) (u : x ∈ Icc a b) (v : y ∈ Icc a b) (p : x < y) :
      |f y-f x| ≤ M*|y-x| := by
    obtain ⟨z,_,m,d⟩ := exercise_10_2_6_hint c h u v p
    have w := r z m _ d
    rwa [abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr p.ne'))] at w
  intro x u y v
  rcases lt_trichotomy x y with l|e|l
  · rw [abs_sub_comm,abs_sub_comm x]
    exact ordered x y u v l
  · simp [e]
  · exact ordered y x v u l
abbrev SegmentDerivativeBound := @exercise_10_2_6

theorem p277_l20 (p : 0 < M) :
    (∀ x ∈ X, ∀ y ∈ X, |f x-f y| ≤ M*|x-y|) ↔ LipschitzOnWith ⟨M,p.le⟩ f X := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  simp only [Real.dist_eq]
  rfl
abbrev LipschitzDistanceBridge := @p277_l20

theorem exercise_10_2_7_hint (h : DomainDifferentiable univ f) (p : 0 < M)
    (r : ∀ z L, HasSlope univ f z L → |L| ≤ M) : LipschitzWith ⟨M,p.le⟩ f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let a := min x y
  let b := max x y
  have s := restrictD h (subset_univ (Ioo a b))
  have c := (corollary_10_1_12 h).mono (subset_univ (Icc a b))
  have k : ∀ z ∈ Ioo a b, ∀ L, HasSlope (Ioo a b) f z L → |L| ≤ M :=
    fun z m _ d => r z _ (wholeD.mpr ((withinD d).hasDerivAt (isOpen_Ioo.mem_nhds m)))
  change |f x-f y| ≤ M * |x-y|
  exact exercise_10_2_6 p c s k x ⟨min_le_left _ _,le_max_left _ _⟩
    y ⟨min_le_right _ _,le_max_right _ _⟩
abbrev WholeLineDerivativeBound := @exercise_10_2_7_hint

theorem exercise_10_2_7 (h : DomainDifferentiable univ f)
    (bnd : ∃ M, ∀ z L, HasSlope univ f z L → |L| ≤ M) : CommonRadius univ f := by
  obtain ⟨M,k⟩ := bnd
  have p : 0 < |M|+1 := by positivity
  exact definition_9_9_2_iff.mpr (exercise_10_2_7_hint h p
    (fun z L d => (k z L d).trans (by linarith [le_abs_self M]))).uniformContinuous.uniformContinuousOn
abbrev UniformFromBoundedDerivative := @exercise_10_2_7

end Tao.Analysis1.Chapter10
