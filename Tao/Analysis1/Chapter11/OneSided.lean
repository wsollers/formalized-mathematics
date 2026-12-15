import Tao.Analysis1.Chapter11.Fundamental
import Tao.Analysis1.Chapter11.Oscillation

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set Chapter09 Chapter10
variable {f : ℝ → ℝ} {a b x t ε : ℝ}

theorem rightControl (h : RI (Icc a b) f t) (k : MonotoneOn f (Icc a b))
    (u : a ≤ x) (v : x < b) (e : 0 < ε) :
    ∃ y ∈ Ioc x b, ∀ z ∈ Ioc x y,
      lowCell f (Ioc x b) ≤ f z ∧ f z < lowCell f (Ioc x b) + ε := by
  have s : Ioc x b ⊆ Icc a b := fun _ m => ⟨u.trans m.1.le,m.2⟩
  obtain ⟨_,⟨y,m,rfl⟩,l⟩ := exists_lt_of_csInf_lt ((nonempty_Ioc.mpr v).image f)
    (lt_add_of_pos_right _ e)
  refine ⟨y,m,fun z n => ?_⟩
  have w : z ∈ Ioc x b := ⟨n.1,n.2.trans m.2⟩
  exact ⟨csInf_le (h.bound.sub s).lo (mem_image_of_mem _ w),(k (s w) (s m) n.2).trans_lt l⟩

theorem leftControl (h : RI (Icc a b) f t) (k : MonotoneOn f (Icc a b))
    (u : a < x) (v : x ≤ b) (e : 0 < ε) :
    ∃ y ∈ Ico a x, ∀ z ∈ Ico y x,
      highCell f (Ico a x) - ε < f z ∧ f z ≤ highCell f (Ico a x) := by
  have s : Ico a x ⊆ Icc a b := fun _ m => ⟨m.1,m.2.le.trans v⟩
  obtain ⟨_,⟨y,m,rfl⟩,l⟩ := exists_lt_of_lt_csSup ((nonempty_Ico.mpr u).image f)
    (sub_lt_self _ e)
  refine ⟨y,m,fun z n => ?_⟩
  have w : z ∈ Ico a x := ⟨m.1.trans n.1,n.2⟩
  exact ⟨l.trans_le (k (s m) (s w) n.1),le_csSup (h.bound.sub s).hi (mem_image_of_mem _ w)⟩

theorem rightAverage (h : RI (Icc a b) f t) (k : MonotoneOn f (Icc a b))
    (u : a ≤ x) (v : x < b) :
    HasSlope (Icc x b) (primitive a f) x (lowCell f (Ioc x b)) := by
  have m := left_mem_Icc.mpr v.le
  apply (proposition_10_1_7 m (closedCluster v m)).mpr
  intro ε e
  obtain ⟨y,p,w⟩ := rightControl h k u v e
  refine ⟨y-x,sub_pos.mpr p.1,fun z n l => ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr n.1)] at l ⊢
  have r := RI.dropLeft (p313_l18 h ⟨u,v.le⟩ ⟨u.trans n.1,n.2⟩ n.1)
  have s : Ioc x z ⊆ Ioc x y := fun _ a => ⟨a.1,a.2.trans (by linarith)⟩
  have A := (RI.dropLeft (RIcc n.1 (lowCell f (Ioc x b)))).mono r (fun _ j => (w _ (s j)).1)
  have B := r.mono (RI.dropLeft (RIcc n.1 (lowCell f (Ioc x b)+ε))) (fun _ j => (w _ (s j)).2.le)
  rw [abs_le]; constructor <;> linarith [mul_nonneg e.le (sub_nonneg.mpr n.1)]

theorem leftAverage (h : RI (Icc a b) f t) (k : MonotoneOn f (Icc a b))
    (u : a < x) (v : x ≤ b) :
    HasSlope (Icc a x) (primitive a f) x (highCell f (Ico a x)) := by
  have m := right_mem_Icc.mpr u.le
  apply (proposition_10_1_7 m (closedCluster u m)).mpr
  intro ε e
  obtain ⟨y,p,w⟩ := leftControl h k u v e
  refine ⟨x-y,sub_pos.mpr p.2,fun z n l => ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr n.2)] at l ⊢
  have r := RI.dropRight (p313_l18 h ⟨n.1,n.2.trans v⟩ ⟨u.le,v⟩ n.2)
  have s : Ico z x ⊆ Ico y x := fun _ a => ⟨le_trans (by linarith) a.1,a.2⟩
  have A := (RI.dropRight (RIcc n.2 (highCell f (Ico a x)-ε))).mono r (fun _ j => (w _ (s j)).1.le)
  have B := r.mono (RI.dropRight (RIcc n.2 (highCell f (Ico a x)))) (fun _ j => (w _ (s j)).2)
  rw [abs_le]; constructor <;> linarith [mul_nonneg e.le (sub_nonneg.mpr n.2)]

theorem exercise_11_9_3_hint (k : MonotoneOn f (Icc a b)) (m : x ∈ Ioo a b)
    (d : DifferentiableHere (Icc a b) (primitive a f) x) :
    highCell f (Ico a x) = f x ∧ f x = lowCell f (Ioc x b) := by
  obtain ⟨_,h⟩ := proposition_11_6_1 (.inl k)
  obtain ⟨L,s⟩ := d
  have A := leftAverage h k m.1 m.2.le
  have B := rightAverage h k m.1.le m.2
  have l := corollary_9_3_13 A.2 (exercise_10_1_1 s (Icc_subset_Icc le_rfl m.2.le)
    A.1 (closedCluster m.1 A.1)).2
  have r := corollary_9_3_13 B.2 (exercise_10_1_1 s (Icc_subset_Icc m.1.le le_rfl)
    B.1 (closedCluster m.2 B.1)).2
  have u : highCell f (Ico a x) ≤ f x := by
    apply csSup_le ((nonempty_Ico.mpr m.1).image f)
    rintro _ ⟨z,n,rfl⟩
    exact k ⟨n.1,n.2.le.trans m.2.le⟩ s.1 n.2.le
  have v : f x ≤ lowCell f (Ioc x b) := by
    apply le_csInf ((nonempty_Ioc.mpr m.2).image f)
    rintro _ ⟨z,n,rfl⟩
    exact k s.1 ⟨m.1.le.trans n.1.le,n.2⟩ n.1.le
  exact ⟨le_antisymm u (v.trans_eq (r.trans l.symm)),
    le_antisymm v ((r.trans l.symm).trans_le u)⟩
abbrev SlopesForceMatchingSideLimits := @exercise_11_9_3_hint

theorem exercise_11_9_3_corrected (k : MonotoneOn f (Icc a b)) (m : x ∈ Ioo a b) :
    DifferentiableHere (Icc a b) (primitive a f) x ↔ ContinuousWithinAt f (Icc a b) x := by
  obtain ⟨_,h⟩ := proposition_11_6_1 (.inl k)
  refine ⟨fun d => ?_,fun c => ⟨_,(theorem_11_9_1 (m.1.trans m.2) h).2 x (Ioo_subset_Icc_self m) c⟩⟩
  obtain ⟨l,r⟩ := exercise_11_9_3_hint k m d
  apply (proposition_9_4_7_c (Ioo_subset_Icc_self m)).mpr
  intro ε e
  obtain ⟨y,p,u⟩ := leftControl h k m.1 m.2.le e
  obtain ⟨z,q,v⟩ := rightControl h k m.1.le m.2 e
  refine ⟨min (x-y) (z-x),lt_min (sub_pos.mpr p.2) (sub_pos.mpr q.1),fun w _ a => ?_⟩
  rw [lt_min_iff,abs_lt,abs_lt] at a
  rw [abs_lt]
  rcases lt_trichotomy w x with t|rfl|t
  · obtain ⟨A,B⟩ := u w ⟨by linarith [a.1.1],t⟩
    constructor <;> linarith
  · constructor <;> linarith
  obtain ⟨A,B⟩ := v w ⟨t,by linarith [a.2.2]⟩
  constructor <;> linarith
abbrev InteriorMonotonePrimitiveCriterion := @exercise_11_9_3_corrected

theorem exercise_11_9_3_counterexample :
    MonotoneOn jump (Icc 0 1) ∧ DifferentiableHere (Icc 0 1) (primitive 0 jump) 0 ∧
    ¬ ContinuousWithinAt jump (Icc 0 1) 0 := by
  have k := jumpMono.monotoneOn (Icc 0 1)
  obtain ⟨_,h⟩ := proposition_11_6_1 (.inl k)
  refine ⟨k,⟨_,rightAverage h k le_rfl zero_lt_one⟩,fun c => ?_⟩
  obtain ⟨d,p,v⟩ := (proposition_9_4_7_c (left_mem_Icc.mpr zero_le_one)).mp c 1 one_pos
  let y := min (d/2) 1
  have t : 0 < y := lt_min (half_pos p) one_pos
  have u := v y ⟨t.le,min_le_right _ _⟩ (by
    rw [sub_zero,abs_of_pos t]; exact (min_le_left _ _).trans_lt (half_lt_self p))
  norm_num [jump,t] at u
abbrev EndpointValueInvisible := exercise_11_9_3_counterexample

theorem example_11_9_2 (q : ℕ ≃ ℚ) :
    RiemannIntegrable (Icc 0 1) (Staircase q) ∧
    ContinuousOn (primitive 0 (Staircase q)) (Icc 0 1) ∧
    ∀ x ∈ Icc 0 1, Irrational x → HasSlope (Icc 0 1) (primitive 0 (Staircase q)) x (Staircase q x) := by
  obtain ⟨_,h⟩ := proposition_11_6_1 (.inl ((exercise_9_8_5_a q).monotone.monotoneOn (Icc 0 1)))
  have a := theorem_11_9_1 zero_lt_one h
  exact ⟨⟨_,h⟩,a.1,fun x m k => a.2 x m (exercise_9_8_5_c q k).continuousWithinAt⟩
abbrev StaircasePrimitive := example_11_9_2

theorem exercise_11_9_1_counterexample (q : ℕ ≃ ℚ) :
    DifferentiableHere (Icc 0 1) (primitive 0 (Staircase q)) 0 ∧
    DifferentiableHere (Icc 0 1) (primitive 0 (Staircase q)) 1 := by
  obtain ⟨_,h⟩ := (example_11_9_2 q).1
  have k := (exercise_9_8_5_a q).monotone.monotoneOn (Icc 0 1)
  exact ⟨⟨_,rightAverage h k le_rfl zero_lt_one⟩,⟨_,leftAverage h k zero_lt_one le_rfl⟩⟩
abbrev RationalEndpointsHaveSlopes := exercise_11_9_1_counterexample

theorem exercise_11_9_1_corrected (q : ℕ ≃ ℚ) (r : ℚ) (m : (r:ℝ) ∈ Ioo 0 1) :
    ¬ DifferentiableHere (Icc 0 1) (primitive 0 (Staircase q)) r := by
  intro d
  have k := (exercise_9_8_5_a q).monotone.monotoneOn (Icc 0 1)
  exact exercise_9_8_5_b q r (((exercise_11_9_3_corrected k m).mp d).continuousAt
    (Icc_mem_nhds m.1 m.2))
abbrev RationalInteriorHasNoSlope := exercise_11_9_1_corrected

end Tao.Analysis1.Chapter11
