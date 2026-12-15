import Bartle.RealAnalysis.Chapter10.Rays

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Filter Topology MeasureTheory
open scoped Classical

/-- A nontrivial closed interval, with finite ends fixed and infinite ends independent. -/
structure Region where
  dom : Set ℝ
  ord : OrdConnected dom
  measurable : MeasurableSet dom
  ends : Filter (ℝ × ℝ)
  ne : ends.NeBot
  count : ends.IsCountablyGenerated
  inside : ∀ᶠ z in ends, z.1 < z.2 ∧ Icc z.1 z.2 ⊆ dom
  covers : ∀ t ∈ dom, ∀ᶠ z in ends, t ∈ Icc z.1 z.2
  u : ℕ → ℝ
  v : ℕ → ℝ
  segments : ∀ n, u n < v n ∧ u n ∈ dom ∧ v n ∈ dom
  exhaust : ∀ t ∈ dom, ∃ n, t ∈ Icc (u n) (v n) ∧ Icc (u n) (v n) ∈ 𝓝[dom] t
attribute [instance] Region.ne Region.count

def closed (a b : ℝ) (p : a < b) : Region :=
  ⟨Icc a b,ordConnected_Icc,measurableSet_Icc,pure (a,b),inferInstance,inferInstance,
    eventually_pure.mpr ⟨p,Subset.rfl⟩,fun _ i => eventually_pure.mpr i,fun _ => a,fun _ => b,
    fun _ => ⟨p,left_mem_Icc.mpr p.le,right_mem_Icc.mpr p.le⟩,fun _ i => ⟨0,i,self_mem_nhdsWithin⟩⟩

def upperRay (a : ℝ) : Region :=
  ⟨Ici a,ordConnected_Ici,measurableSet_Ici,map (fun t => (a,t)) atTop,inferInstance,inferInstance,
    eventually_map.mpr ((eventually_gt_atTop a).mono fun t i => ⟨i,Icc_subset_Ici_self⟩),
    fun t i => eventually_map.mpr ((eventually_ge_atTop t).mono fun _ j => ⟨i,j⟩),
    fun _ => a,fun n => a+n+1,fun n => ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],le_refl a,by change a ≤ a+n+1; linarith [Nat.cast_nonneg (α := ℝ) n]⟩,by
      intro t i; obtain ⟨n,h⟩ := exists_nat_gt (t-a); have z : t < a+n+1 := by linarith
      exact ⟨n,⟨i,z.le⟩,by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds z)] with _ j k using ⟨j,k.le⟩⟩⟩

def lowerRay (b : ℝ) : Region :=
  ⟨Iic b,ordConnected_Iic,measurableSet_Iic,map (fun t => (t,b)) atBot,inferInstance,inferInstance,
    eventually_map.mpr ((eventually_lt_atBot b).mono fun t i => ⟨i,Icc_subset_Iic_self⟩),
    fun t i => eventually_map.mpr ((eventually_le_atBot t).mono fun _ j => ⟨j,i⟩),
    fun n => b-n-1,fun _ => b,fun n => ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],by change b-n-1 ≤ b; linarith [Nat.cast_nonneg (α := ℝ) n],le_refl b⟩,by
      intro t i; obtain ⟨n,h⟩ := exists_nat_gt (b-t); have z : b-n-1 < t := by linarith
      exact ⟨n,⟨z.le,i⟩,by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds z)] with _ j k using ⟨k.le,j⟩⟩⟩

def fullLine : Region :=
  ⟨univ,ordConnected_univ,MeasurableSet.univ,farEnds,inferInstance,inferInstance,
    ((eventually_lt_atBot (0:ℝ)).prod_mk (eventually_gt_atTop (0:ℝ))).mono fun z i => ⟨i.1.trans i.2,subset_univ _⟩,
    fun t _ => (eventually_le_atBot t).prod_mk (eventually_ge_atTop t),fun n => -(n:ℝ)-1,fun n => n+1,
    fun n => ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],trivial,trivial⟩,by
      intro t _; obtain ⟨n,h⟩ := exists_nat_gt |t|; have p : -(n:ℝ)-1 < t := by linarith [abs_lt.mp h]
      have q : t < n+1 := by linarith [abs_lt.mp h]
      exact ⟨n,⟨p.le,q.le⟩,mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds p q)⟩⟩

abbrev vol (I : Region) := volume.restrict I.dom
abbrev Value (I : Region) (f : ℝ → ℝ) (A : ℝ) := AtEnds I.dom I.ends f A
abbrev ExistsG (I : Region) (f : ℝ → ℝ) := ∃ A, Value I f A
abbrev Absolute (I : Region) (f : ℝ → ℝ) := ExistsG I f ∧ ExistsG I (fun x => |f x|)
variable {I : Region} {f g : ℝ → ℝ} {a b A B : ℝ}

theorem valueIff : Value I f A ↔ LocalG f I.dom ∧ Tendsto (fun z : ℝ × ℝ => GI f z.1 z.2) I.ends (𝓝 A) :=
  endsHake (fun x i y j _ => ((I.covers x i).and (I.covers y j)).mono fun _ k => ⟨k.1.1,k.2.2⟩)
    I.inside I.ord I.u I.v (fun n => (I.segments n).1) (fun n => (I.segments n).2) I.exhaust

theorem finiteValue (p : a < b) : Value (closed a b p) f A ↔ HasG f a b A := by
  rw [valueIff]; constructor
  · rintro ⟨h,t⟩; have V := (h a (left_mem_Icc.mpr p.le) b (right_mem_Icc.mpr p.le) p).val p.le
    rw [← tendsto_nhds_unique (tendsto_pure_nhds (fun z : ℝ × ℝ => GI f z.1 z.2) (a,b)) t]; exact V
  intro h; refine ⟨fun x i y j k => G.subinterval ⟨_,h⟩ i.1 k.le j.2,?_⟩
  rw [← h.val p.le]; exact tendsto_pure_nhds _ _

theorem positiveValue : Value (upperRay a) f A ↔ HasRay f a A := by
  rw [valueIff,theorem_10_3_2]; simp only [upperRay,tendsto_map'_iff,Function.comp_def]
  exact and_congr_left' ⟨fun h y i => h _ (le_refl a) _ i.le i,fun h x i y _ j => (h _ (lt_of_le_of_lt i j)).subinterval i j.le le_rfl⟩
theorem negativeValue : Value (lowerRay b) f A ↔ HasLeft f b A := by
  rw [valueIff,p310_l48]; simp only [lowerRay,tendsto_map'_iff,Function.comp_def]
  exact and_congr_left' ⟨fun h x i => h _ i.le _ (le_refl b) i,fun h x _ y i j => (h _ (j.trans_le i)).subinterval le_rfl j.le i⟩
theorem fullValue : Value fullLine f A ↔ HasLine f A := by rw [valueIff,theorem_10_3_6]; simp [LocalG,fullLine]

theorem Value.unique (h : Value I f A) (k : Value I f B) : A = B :=
  tendsto_nhds_unique (valueIff.mp h).2 (valueIff.mp k).2

theorem Value.add (h : Value I f A) (k : Value I g B) : Value I (fun x => f x+g x) (A+B) := by
  obtain ⟨H,T⟩ := valueIff.mp h; obtain ⟨K,U⟩ := valueIff.mp k
  apply valueIff.mpr; refine ⟨fun x i y j p => (H x i y j p).add (K x i y j p),(T.add U).congr' ?_⟩
  filter_upwards [I.inside] with z m
  have i := m.2 (left_mem_Icc.mpr m.1.le); have j := m.2 (right_mem_Icc.mpr m.1.le)
  exact ((((H _ i _ j m.1).val m.1.le).add ((K _ i _ j m.1).val m.1.le)).val m.1.le).symm

theorem Value.scale (h : Value I f A) (c : ℝ) : Value I (fun x => c*f x) (c*A) := by
  obtain ⟨H,T⟩ := valueIff.mp h; apply valueIff.mpr; refine ⟨fun x i y j p => (H x i y j p).scale c,(T.const_mul c).congr' ?_⟩
  filter_upwards [I.inside] with z m
  exact ((((H _ (m.2 (left_mem_Icc.mpr m.1.le)) _ (m.2 (right_mem_Icc.mpr m.1.le)) m.1).val m.1.le).scale c).val m.1.le).symm

theorem Value.sub (h : Value I f A) (k : Value I g B) : Value I (fun x => f x-g x) (A-B) := by
  simpa [sub_eq_add_neg] using h.add (k.scale (-1))

def core (I : Region) (z : ℝ × ℝ) := if z.1 < z.2 ∧ Icc z.1 z.2 ⊆ I.dom then Icc z.1 z.2 else ∅
theorem covered (I : Region) : AECover (vol I) I.ends (core I) := by
  refine ⟨(ae_restrict_mem I.measurable).mono (fun x i => ?_),fun z => ?_⟩
  · filter_upwards [I.inside,I.covers x i] with z j k; simpa [core,j] using k
  unfold core; split <;> measurability

theorem coreVol {x y : ℝ} (s : Icc x y ⊆ I.dom) : (vol I).restrict (Icc x y) = localVol x y := by
  rw [vol,Measure.restrict_restrict measurableSet_Icc,inter_eq_self_of_subset_left s]

theorem Value.meas (h : Value I f A) : AEStronglyMeasurable f (vol I) := by
  apply (covered I).aestronglyMeasurable; intro z; unfold core; split
  · next m => rw [coreVol m.2]; exact ((valueIff.mp h).1 _ (m.2 (left_mem_Icc.mpr m.1.le)) _
      (m.2 (right_mem_Icc.mpr m.1.le)) m.1).meas m.1
  simp

theorem regionInt (h : Integrable f (vol I)) : Value I f (∫ x, f x ∂vol I) := by
  have H {x y} (p : x < y) (s : Icc x y ⊆ I.dom) := fromBochner p (show Integrable f (localVol x y) by
    rw [← coreVol s]; exact h.integrableOn)
  apply valueIff.mpr; refine ⟨fun x i y j p => ⟨_,H p (I.ord.out i j)⟩,
    ((covered I).integral_tendsto_of_countably_generated h).congr' ?_⟩
  filter_upwards [I.inside] with z m; rw [core,if_pos m,coreVol m.2]; exact ((H m.1 m.2).val m.1.le).symm

theorem Value.positive (h : Value I f A) (p : 0 ≤ᵐ[vol I] f) : Integrable f (vol I) := by
  have H {x y} (i : x < y) (s : Icc x y ⊆ I.dom) : Integrable f (localVol x y) := by
    have k := (valueIff.mp h).1 _ (s (left_mem_Icc.mpr i.le)) _ (s (right_mem_Icc.mpr i.le)) i
    have P : 0 ≤ᵐ[localVol x y] f := by rw [← coreVol s]; exact p.filter_mono (ae_mono Measure.restrict_le_self)
    have Z : (fun t => |f t|-f t) =ᵐ[localVol x y] 0 := P.mono fun t w => sub_eq_zero.mpr (abs_of_nonneg w)
    have Y := fromBochner i ((integrable_zero ..).congr Z.symm)
    exact (k.add ⟨_,Y⟩).nonnegInt i (by intro t _; simp) |>.congr (P.mono fun t w => by simp [abs_of_nonneg w])
  apply (covered I).integrable_of_integral_norm_tendsto A
  · intro z; unfold core; split
    · next m => rw [IntegrableOn,coreVol m.2]; exact H m.1 m.2
    simp
  apply (valueIff.mp h).2.congr'; filter_upwards [I.inside] with z i
  rw [core,if_pos i,coreVol i.2,(fromBochner i.1 (H i.1 i.2)).val i.1.le]
  exact integral_congr_ae (by rw [← coreVol i.2]; filter_upwards [p.filter_mono (ae_mono Measure.restrict_le_self)] with x m; simp [abs_of_nonneg m])

theorem absoluteIff : Absolute I f ↔ Integrable f (vol I) := by
  refine ⟨?_,fun h => ⟨⟨_,regionInt h⟩,⟨_,regionInt h.abs⟩⟩⟩
  rintro ⟨⟨_,h⟩,⟨_,k⟩⟩; exact (k.positive (Eventually.of_forall fun _ => abs_nonneg _)).mono' h.meas (by simp)

abbrev ClosedRegionEndpointCriterion := @valueIff
abbrev ClosedRegionAbsoluteCriterion := @absoluteIff

end
end Bartle.RealAnalysis.Chapter10
