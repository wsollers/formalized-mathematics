import Lebl.BasicAnalysis2.Chapter10.Support
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Logic.Denumerable

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set MeasureTheory MeasureTheory.Measure Metric Filter Module
open scoped Topology ENNReal NNReal Classical

variable {ι : Type} [Fintype ι] {s t : Set (X ι)}
def Rectangle (u : Set (X ι)) := ∃ a b, (∀ i, a i < b i) ∧ u = OpenBox a b
def definition_10_3_1 (s : Set (X ι)) : ℝ≥0∞ :=
  ⨅ (B : ℕ → Set (X ι)) (_ : ∀ n, Rectangle (B n)) (_ : s ⊆ ⋃ n, B n),
    ∑' n, volume (B n)
abbrev Outer := @definition_10_3_1 -- 108:10-20 Infimize extended sums of open-rectangle volumes over sequence covers.
def p108_l20 (s : Set (X ι)) := Outer s = 0
abbrev Null := @p108_l20 -- 108:20-21 Nullity means vanishing outer volume.

theorem p108_l22 (B : ℕ → Set (X ι)) (r : ∀ n, Rectangle (B n)) (k : s ⊆ ⋃ n, B n) :
    Outer s ≤ ∑' n, volume (B n) :=
  iInf_le_of_le B (iInf_le_of_le r (iInf_le_of_le k le_rfl))
abbrev CoverBound := @p108_l22 -- 108:22-27 Each covering cost bounds outer volume from above.

theorem p108_l32 (s : Set (X ι)) : Null s ↔ ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ B : ℕ → Set (X ι), (∀ n, Rectangle (B n)) ∧ s ⊆ ⋃ n, B n ∧
      (∑' n, volume (B n)) < ε := by
  constructor
  · intro n ε h
    have k : Outer s < ε := n.symm ▸ h
    simpa [Outer,definition_10_3_1,iInf_lt_iff, and_left_comm] using k
  intro h
  by_contra v
  obtain ⟨B,r,k,l⟩ := h _ (pos_iff_ne_zero.mpr v)
  exact l.not_ge (p108_l22 B r k)
abbrev ArbitrarilySmallCovers := @p108_l32 -- 108:32-46 Null sets have and are characterized by covers of arbitrarily small positive cost.

section Balls
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [IsAddHaarMeasure μ]
  {δ : ℝ} {ε : ℝ≥0∞}

theorem p109_l19 (x : E) {r : ℝ} (h : 0 ≤ r) :
    μ (ball x r) = ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball 0 1) :=
  μ.addHaar_ball x h
abbrev BallScaling := @p109_l19 -- 109:18-20 Ball volume is a fixed positive constant times the radius to the dimension.

lemma enlarge (d : 0 < δ) (x : E) {r : ℝ} (hr : r ∈ Ico 0 δ) (e : 0 < ε) :
    ∃ R ∈ Ioo r δ, μ (ball x R) ≤ μ (closedBall x r) + ε := by
  have h : Continuous (fun u : ℝ => ENNReal.ofReal (u ^ finrank ℝ E) * μ (ball (0:E) 1)) :=
    (ENNReal.continuous_mul_const (measure_ball_lt_top (μ := μ) (x := (0:E)) (r := 1)).ne).comp (ENNReal.continuous_ofReal.comp (continuous_id.pow _))
  have k := ENNReal.lt_add_right (measure_closedBall_lt_top (μ := μ) (x := x) (r := r)).ne e.ne'
  rw [μ.addHaar_closedBall_eq_addHaar_ball,p109_l19 μ x hr.1] at k
  obtain ⟨u,v,w⟩ := Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsGT hr.2)
    (mem_nhdsWithin_of_mem_nhds (h.continuousAt (gt_mem_nhds k))))
  refine ⟨u,v,?_⟩
  rw [μ.addHaar_closedBall_eq_addHaar_ball,p109_l19 μ x hr.1,
      p109_l19 μ x (hr.1.trans v.1.le)]
  exact le_of_lt w

lemma ballCover (s : Set E) (d : 0 < δ) (e : 0 < ε) :
    ∃ (c : ℕ → E) (r : ℕ → ℝ), (∀ n, r n ∈ Ioo 0 δ) ∧ s ⊆ ⋃ n, ball (c n) (r n) ∧
      (∑' n, μ (ball (c n) (r n))) ≤ μ s + ε := by
  obtain ⟨t,u,ct,_,hu,cov,cost⟩ := Besicovitch.exists_closedBall_covering_tsum_measure_le
    μ (ENNReal.half_pos e.ne').ne' (fun _ => Ioo 0 δ) s (by
      intro x _ v hv
      obtain ⟨r,l,k⟩ := exists_between (lt_min d hv)
      exact ⟨r,⟨l,(lt_min_iff.mp k).1⟩,l,(lt_min_iff.mp k).2⟩)
  letI : Countable t := ct.to_subtype
  let A := ↥t ⊕ ℕ
  let c : A → E := Sum.elim Subtype.val (fun _ => 0)
  let r : A → ℝ := Sum.elim (fun x => u x) (fun _ => 0)
  have hr (i : A) : r i ∈ Ico 0 δ := by
    cases i with
    | inl x => exact ⟨(hu x x.property).1.le,(hu x x.property).2⟩
    | inr n => exact ⟨le_rfl,d⟩
  obtain ⟨η,hη,budget⟩ := ENNReal.exists_pos_sum_of_countable'
    (ENNReal.half_pos e.ne').ne' A
  choose R hR m using fun i => enlarge μ d (c i) (hr i) (hη i)
  obtain ⟨σ⟩ : Nonempty (ℕ ≃ A) := nonempty_equiv_of_countable
  refine ⟨c ∘ σ,R ∘ σ,fun n => ⟨(hr _).1.trans_lt (hR _).1,(hR _).2⟩,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,z⟩ := mem_iUnion₂.mp (cov hx)
    let i : A := Sum.inl ⟨y,hy⟩
    refine mem_iUnion.mpr ⟨σ.symm i,?_⟩
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
      (show x ∈ ball (c i) (R i) from closedBall_subset_ball (hR i).1 z)
  have low : (∑' i : A, μ (closedBall (c i) (r i))) ≤ μ s + ε/2 := by
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    simpa [c,r,closedBall_zero] using cost
  rw [show (∑' n, μ (ball ((c ∘ σ) n) ((R ∘ σ) n))) =
      ∑' i, μ (ball (c i) (R i)) from σ.tsum_eq (fun i => μ (ball (c i) (R i)))]
  apply (ENNReal.tsum_le_tsum m).trans
  rw [ENNReal.tsum_add]
  exact (add_le_add low budget.le).trans (by rw [add_assoc,ENNReal.add_halves])

theorem p110_l44 (s : Set E) (d : 0 < δ) :
    (⨅ (c : ℕ → E) (r : ℕ → ℝ) (_ : ∀ n, r n ∈ Ioo 0 δ)
      (_ : s ⊆ ⋃ n, ball (c n) (r n)), ∑' n, μ (ball (c n) (r n))) = μ s := by
  apply le_antisymm
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε e _
    obtain ⟨c,r,h,k,b⟩ := ballCover μ s d (ENNReal.coe_pos.mpr e)
    exact iInf_le_of_le c (iInf_le_of_le r (iInf_le_of_le h (iInf_le_of_le k b)))
  exact le_iInf fun c => le_iInf fun r => le_iInf fun _ => le_iInf fun k =>
    (measure_mono k).trans (measure_iUnion_le _)
abbrev BallOuterVolume := @p110_l44 -- 110:43-46 Open balls with any positive radius cap give the full outer volume using their actual volumes.

theorem proposition_10_3_2 (s : Set E) (d : 0 < δ) : μ s = 0 ↔
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ (c : ℕ → E) (r : ℕ → ℝ), (∀ n, r n ∈ Ioo 0 δ) ∧
      s ⊆ ⋃ n, ball (c n) (r n) ∧ (∑' n, ENNReal.ofReal (r n ^ finrank ℝ E)) < ε := by
  let C := μ (ball (0:E) 1)
  have h : C ≠ 0 := (measure_ball_pos μ 0 zero_lt_one).ne'
  have l : C ≠ ∞ := (measure_ball_lt_top (μ := μ) (x := (0:E)) (r := 1)).ne
  have eq (c : ℕ → E) (r : ℕ → ℝ) (k : ∀ n, r n ∈ Ioo 0 δ) :
      (∑' n, μ (ball (c n) (r n))) = (∑' n, ENNReal.ofReal (r n ^ finrank ℝ E))*C := by
    simp_rw [p109_l19 μ _ (k _).1.le,ENNReal.tsum_mul_right]; rfl
  constructor
  · intro z ε e
    have h' := (p110_l44 μ s d).trans z
    have q := h'.trans_lt (pos_iff_ne_zero.mpr (mul_ne_zero e.ne' h))
    simp only [iInf_lt_iff] at q
    obtain ⟨c,r,k,u,w⟩ := q
    rw [eq c r k] at w
    exact ⟨c,r,k,u,lt_of_not_ge fun v => w.not_ge (by gcongr)⟩
  intro k
  by_contra z
  obtain ⟨c,r,m,u,b⟩ := k (μ s / C) (ENNReal.div_pos z l)
  have n := (measure_mono u).trans (measure_iUnion_le (fun i => ball (c i) (r i)) (μ := μ))
  rw [eq c r m] at n
  exact ((ENNReal.lt_div_iff_mul_lt (Or.inl h) (Or.inl l)).mp b).not_ge n
abbrev SmallBallCriterion := @proposition_10_3_2 -- 109:5-110:42 Arbitrarily small sums of radius powers characterize nullity with strict control of each radius.

theorem exercise_10_3_1 {s : Set E} (k : IsCompact s) (n : μ s = 0)
    (d : 0 < δ) (e : 0 < ε) : ∃ (c : ℕ → E) (r : ℕ → ℝ) (F : Finset ℕ),
    (∀ i, r i ∈ Ioo 0 δ) ∧ s ⊆ ⋃ i ∈ F, ball (c i) (r i) ∧
      ∑ i ∈ F, ENNReal.ofReal (r i ^ finrank ℝ E) < ε := by
  obtain ⟨c,r,h,b,u⟩ := (proposition_10_3_2 μ s d).mp n ε e
  obtain ⟨F,w⟩ := k.elim_finite_subcover _ (fun _ => isOpen_ball) b
  exact ⟨c,r,F,h,w,(ENNReal.sum_le_tsum _).trans_lt u⟩
abbrev FiniteBallCover := @exercise_10_3_1 -- 115:24-25 Compactness reduces the radius-controlled cover to finitely many balls.

end Balls

variable [Nonempty ι]
lemma ballBox (x : X ι) {r : ℝ} (h : 0 < r) : Rectangle (ball x r) := by
  refine ⟨fun i => x i-r, fun i => x i+r,fun i => by linarith,?_⟩
  ext y
  simp only [mem_ball,dist_pi_lt_iff h,OpenBox,p091_l16,Set.mem_pi,mem_univ,true_implies,
    mem_Ioo,Real.dist_eq,abs_lt]
  exact forall_congr' fun i => by constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith

theorem outerVolume (s : Set (X ι)) : Outer s = volume s := by
  apply le_antisymm
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε e _
    obtain ⟨c,r,h,k,b⟩ := ballCover volume s zero_lt_one (ENNReal.coe_pos.mpr e)
    exact (p108_l22 _ (fun i => ballBox (c i) (h i).1) k).trans b
  exact le_iInf fun B => le_iInf fun _ => le_iInf fun k =>
    (measure_mono k).trans (measure_iUnion_le B)

theorem exercise_10_3_2 (k : s ⊆ t) : Outer s ≤ Outer t := by
  rw [outerVolume,outerVolume]; exact measure_mono k
abbrev OuterMonotone := @exercise_10_3_2 -- 115:26-26 Enlarging a set cannot decrease its outer volume.
theorem p108_l47 (k : s ⊆ t) (h : Null t) : Null s :=
  nonpos_iff_eq_zero.mp ((exercise_10_3_2 k).trans h.le)
abbrev NullSubset := @p108_l47 -- 108:47-48 Subsets inherit nullity.
theorem exercise_10_3_3 (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ t, s ⊆ t ∧ Outer t ≤ ε) : Null s := by
  by_contra z
  obtain ⟨e,p,l⟩ := exists_between (pos_iff_ne_zero.mpr (show Outer s ≠ 0 from z))
  obtain ⟨_,b,m⟩ := h e p
  exact l.not_ge ((exercise_10_3_2 b).trans m)
abbrev SmallSupersets := @exercise_10_3_3 -- 115:27-28 Arbitrarily small supersets suffice.

theorem exercise_10_3_4 {a b : X ι} (h : a ≤ b) :
    Outer (Icc a b) = ENNReal.ofReal (BoxVolume a b) := by
  rw [outerVolume,← (volumes h).1,measureReal_def,ENNReal.ofReal_toReal isCompact_Icc.measure_lt_top.ne]
abbrev OuterBoxVolume := @exercise_10_3_4 -- 115:29-29 The outer volume of the closed box equals the side product.

theorem example_10_3_3 : Null (range fun x : ι → ℚ => fun i => (x i : ℝ)) := by
  unfold Null p108_l20; rw [outerVolume]; exact (countable_range _).measure_zero _
abbrev RationalTuplesNull := @example_10_3_3 -- 110:49-66 Rational coordinate tuples form a countable null set.
theorem proposition_10_3_4 (T : ℕ → Set (X ι)) (h : ∀ n, Null (T n)) : Null (⋃ n, T n) := by
  simp only [Null,p108_l20,outerVolume] at *
  exact measure_iUnion_null h
abbrev CountableNullUnion := @proposition_10_3_4 -- 110:67-111:17 Null sets form a countably union-closed family.
theorem example_10_3_5 (i : ι) (c : ℝ) : Null {x : X ι | x i = c} := by
  unfold Null p108_l20; rw [outerVolume]; exact Measure.pi_hyperplane (α := fun _ : ι => ℝ) (fun _ => volume) i c
abbrev HyperplaneNull := @example_10_3_5 -- 111:18-42 Fixing a coordinate gives a null hyperplane.
theorem example_10_3_6 {a b : ℝ} (h : a < b) :
    Outer (Icc (fun _ : Fin 1 => a) (fun _ => b)) = ENNReal.ofReal (b-a) := by
  rw [outerVolume,Real.volume_Icc_pi]; simp
abbrev OuterInterval := @example_10_3_6 -- 111:43-112:27 A one-dimensional closed interval has outer volume its length.
theorem proposition_10_3_7 (hs : IsCompact s) (z : Null s) {ε : ℝ≥0∞} (e : 0 < ε) :
    ∃ (B : ℕ → Set (X ι)) (F : Finset ℕ), (∀ n, Rectangle (B n)) ∧
      s ⊆ ⋃ i ∈ F, B i ∧ ∑ i ∈ F, volume (B i) < ε := by
  obtain ⟨B,r,b,c⟩ := (p108_l32 s).mp z _ e
  have o (i) : IsOpen (B i) := by
    obtain ⟨a,b,_,h⟩ := r i; rw [h]; exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  obtain ⟨F,h⟩ := hs.elim_finite_subcover B o b
  exact ⟨B,F,r,h,(ENNReal.sum_le_tsum _).trans_lt c⟩
abbrev FiniteRectangleCover := @proposition_10_3_7 -- 112:28-67 Finite open box cover of a compact null set; the companion ball assertion is 10.3.1.

theorem exercise_10_3_5 : ∃ s : Set (X ι), Null s ∧ closure s = univ := by
  obtain ⟨s,h,d⟩ := TopologicalSpace.exists_countable_dense (X ι)
  exact ⟨s,by rw [Null,p108_l20,outerVolume]; exact h.measure_zero _,d.closure_eq⟩
abbrev DenseNullSet := @exercise_10_3_5 -- 115:30-31 The closure of a countable dense set is the entire space.

theorem proposition_10_3_10 {f : X ι → X ι} (d : DifferentiableOn ℝ f t)
    (h : s ⊆ t) (n : Null s) : Null (f '' s) := by
  simp only [Null,p108_l20,outerVolume] at *
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (d.mono h) n
abbrev NullImage := @proposition_10_3_10 -- 114:40-115:22 Differentiability in equal dimensions suffices for preservation of nullity.

theorem exercise_10_3_13 (s : Set (X ι)) :
    IsGLB {v | ∃ (I : Type) (_ : Countable I) (B : I → Set (X ι)),
      (∀ i, Rectangle (B i)) ∧ s ⊆ ⋃ i, B i ∧ v = ∑' i, volume (B i)} (Outer s) := by
  constructor
  · rintro _ ⟨I,_,B,_,k,rfl⟩
    rw [outerVolume]; exact (measure_mono k).trans (measure_iUnion_le B)
  intro v hv
  exact le_iInf fun B => le_iInf fun r => le_iInf fun k =>
    hv ⟨ℕ,inferInstance,B,r,k,rfl⟩
abbrev CountableBoxCovers := @exercise_10_3_13 -- 116:39-43 Allow arbitrary countable index types, finite ones included, with the same infimum.
theorem exercise_10_3_14 (s t : Set (X ι)) : Outer (s ∪ t) ≤ Outer s + Outer t := by
  simp only [outerVolume]; exact measure_union_le _ _
abbrev OuterUnionBound := @exercise_10_3_14 -- 116:44-44 Finite subadditivity.
theorem exercise_10_3_15 (s : Set (X ι)) (h : Null t) : Outer (s ∪ t) = Outer s := by
  apply le_antisymm _ (exercise_10_3_2 subset_union_left)
  exact (exercise_10_3_14 s t).trans (by rw [show Outer t = 0 from h,add_zero])
abbrev NullEnlargement := @exercise_10_3_15 -- 116:45-45 Adjoining a null set does not affect outer volume.
theorem exercise_10_3_16 {k : ℕ} (B : Fin k → Set (X ι)) (r : ∀ i, Rectangle (B i))
    (h : Pairwise (fun i j => Disjoint (B i) (B j))) : Outer (⋃ i, B i) = ∑ i, Outer (B i) := by
  simp only [outerVolume]
  rw [measure_iUnion h,tsum_fintype]
  intro i
  obtain ⟨a,b,_,e⟩ := r i
  rw [e]; exact (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).measurableSet
abbrev DisjointOpenBoxes := @exercise_10_3_16 -- 116:46-48 Finite disjoint open boxes have additive outer volume.

end Lebl.BasicAnalysis2.Chapter10
