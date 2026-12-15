import Bartle.RealAnalysis.Chapter10.Hake
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
import Mathlib.MeasureTheory.Function.LpSpace.Complete

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Filter Topology MeasureTheory
open scoped Classical
variable {a b c e : ℝ} {f g w : ℝ → ℝ}

def Leb (f : ℝ → ℝ) (a b : ℝ) := G f a b ∧ G (fun t => |f t|) a b
abbrev definition_10_2_3 := Leb
abbrev mass (f : ℝ → ℝ) (a b : ℝ) := GI (fun x => |f x|) a b
abbrev gap (f g : ℝ → ℝ) (a b : ℝ) := mass (fun x => f x-g x) a b
abbrev localVol (a b : ℝ) := volume.restrict (Icc a b)

theorem upperSums (l : a < b) (h : Integrable f (localVol a b)) (he : 0 < e) :
    ∀ᶠ P in fineFilter a b, S f P < (∫ x, f x ∂localVol a b) + e := by
  obtain ⟨g,u,C,H,z,k⟩ := exists_lt_lowerSemicontinuous_integral_lt f h he
  let w x := (g x).toReal
  obtain ⟨δ,d,D⟩ := localGauge (a := a) (b := b) (W := fun t x => (f t : EReal) < g x)
    (fun t _ => (C t _ (u t)).filter_mono nhdsWithin_le_nhds)
  refine ⟨δ,d,fun P p i => ?_⟩
  have q : Chain a b P := p.resolve_right fun m => l.ne m.1
  have W {x y} (r : x ≤ y) (s : Icc x y ⊆ Icc a b) : IntervalIntegrable w volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le r).mpr (IntegrableOn.mono_set H s)
  have A {x y Q} (p : Chain x y Q) (j : Fine δ Q) (s : Icc x y ⊆ Icc a b) : S f Q ≤ J w x y := by
    induction p with
    | @single x y t r m =>
      rw [sOne]; change f t*(y-x) ≤ _
      have Y := intervalIntegral.integral_mono_ae_restrict r.le (intervalIntegrable_const (c := f t)) (W r.le s)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc,z.filter_mono (ae_mono (Measure.restrict_mono s le_rfl))]
            with v hv zv
          simpa [w] using EReal.toReal_le_toReal (D t (s m) v (s hv) (inWindow.mp (oneFine.mp j hv))).le
            (by simp) zv.ne)
      simpa [J,smul_eq_mul,mul_comm] using Y
    | @join x y t P Q p q i k =>
      have m := (Icc_subset_Icc_right (chainLt q).le).trans s
      have n := (Icc_subset_Icc_left (chainLt p).le).trans s
      rw [sAppend,show J w x y = J w x t + J w t y from
        (intervalIntegral.integral_add_adjacent_intervals (W (chainLt p).le m) (W (chainLt q).le n)).symm]
      exact add_le_add (i (fineAppend.mp j).1 m) (k (fineAppend.mp j).2 n)
  apply lt_of_le_of_lt (A q i Subset.rfl)
  simpa [J,intervalIntegral.integral_of_le l.le,localVol,integral_Icc_eq_integral_Ioc,w] using k

theorem fromBochner (l : a < b) (h : Integrable f (localVol a b)) : HasG f a b (∫ x, f x ∂localVol a b) := by
  apply asLimit.mpr; apply Metric.tendsto_nhds.mpr; intro e he
  filter_upwards [upperSums l h he,upperSums l (h.const_mul (-1)) he] with P i j
  rw [sScale,integral_const_mul] at j; rw [Real.dist_eq,abs_lt]; constructor <;> linarith

theorem G.ae (l : a < b) (h : G f a b) : f =ᵐ[localVol a b] deriv (GI f a) := by
  change ∀ᵐ x ∂volume.restrict (Icc a b), f x = deriv (GI f a) x
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [theorem_10_1_11_b l h,Measure.ae_ne volume a,Measure.ae_ne volume b] with t i j k ht
  exact ((i ht).hasDerivAt (Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm j)) (lt_of_le_of_ne ht.2 k))).deriv.symm

theorem G.meas (l : a < b) (h : G f a b) : AEStronglyMeasurable f (localVol a b) :=
  (measurable_deriv _).aestronglyMeasurable.congr (h.ae l).symm

theorem G.nonnegInt (l : a < b) (h : G f a b) (p : ∀ x ∈ Icc a b, 0 ≤ f x) : Integrable f (localVol a b) := by
  have m : MonotoneOn (GI f a) (uIcc a b) := by rw [uIcc_of_le l.le]; exact h.inc p
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le l.le).mp m.intervalIntegrable_deriv).congr (h.ae l).symm

theorem p302_l35 (l : a < b) : Leb f a b ↔ Integrable f (localVol a b) := by
  refine ⟨fun h => ?_,fun h => ⟨⟨_,fromBochner l h⟩,⟨_,fromBochner l h.abs⟩⟩⟩
  exact (h.2.nonnegInt l (fun _ _ => abs_nonneg _)).mono' (h.1.meas l) (by simp)

theorem Leb.val (l : a < b) (h : Leb f a b) : GI f a b = ∫ x, f x ∂localVol a b :=
  (fromBochner l ((p302_l35 l).mp h)).val l.le

theorem p302_l40 (h : G f a b) (p : ∀ x ∈ Icc a b, 0 ≤ f x) : Leb f a b :=
  ⟨h,h.congr fun x i => (abs_of_nonneg (p x i)).symm⟩

theorem theorem_10_2_4 (l : a < b) (h : G f a b) (k : G w a b) (u : ∀ t ∈ Icc a b, |f t| ≤ w t) :
    Leb f a b ∧ |GI f a b| ≤ mass f a b ∧ mass f a b ≤ GI w a b := by
  have A := (p302_l35 l).mpr ((k.nonnegInt l fun t i => (abs_nonneg _).trans (u t i)).mono'
    (h.meas l) ((ae_restrict_mem measurableSet_Icc).mono fun x i => by simpa using u x i))
  exact ⟨A,absBound l.le h A.2 (fun _ _ => le_rfl),A.2.mono k l.le u⟩

theorem Leb.scale (h : Leb f a b) (c : ℝ) : Leb (fun x => c*f x) a b :=
  ⟨h.1.scale c,(h.2.scale |c|).congr fun _ _ => (abs_mul ..).symm⟩

theorem theorem_10_2_5 (l : a < b) (h : Leb f a b) (k : Leb g a b) (c : ℝ) :
    Leb (fun x => c*f x) a b ∧ GI (fun x => c*f x) a b = c*GI f a b ∧
    Leb (fun x => f x+g x) a b ∧ mass (fun x => f x+g x) a b ≤ mass f a b+mass g a b := by
  obtain ⟨A,_,B⟩ := theorem_10_2_4 l (h.1.add k.1) (h.2.add k.2) (fun x _ => abs_add_le ..)
  exact ⟨h.scale c,((h.1.val l.le).scale c).val l.le,A,B.trans_eq (((h.2.val l.le).add (k.2.val l.le)).val l.le)⟩

theorem Leb.sub (h : Leb f a b) (k : Leb g a b) (l : a < b) : Leb (fun x => f x-g x) a b :=
  (p302_l35 l).mpr (((p302_l35 l).mp h).sub ((p302_l35 l).mp k))

theorem theorem_10_2_6_b (l : a < b) (h : G f a b) : Leb f a b ↔ ∃ w, Leb w a b ∧ ∀ x ∈ Icc a b, f x ≤ w x := by
  refine ⟨fun k => ⟨_,k,fun _ _ => le_rfl⟩,?_⟩
  rintro ⟨w,k,u⟩; simpa using k.sub (p302_l40 (k.1.sub h) fun x i => sub_nonneg.mpr (u x i)) l

theorem theorem_10_2_6_c (l : a < b) (h : G f a b) : Leb f a b ↔ ∃ w, Leb w a b ∧ ∀ x ∈ Icc a b, w x ≤ f x := by
  refine ⟨fun k => ⟨_,k,fun _ _ => le_rfl⟩,?_⟩
  rintro ⟨w,k,u⟩; simpa using (theorem_10_2_5 l (p302_l40 (h.sub k.1) fun x i => sub_nonneg.mpr (u x i)) k 1).2.2.1

theorem theorem_10_2_7 (l : a < b) (h : Leb f a b) (k : Leb g a b) :
    Leb (fun t => max (f t) (g t)) a b ∧ Leb (fun t => min (f t) (g t)) a b := by
  simp only [p302_l35 l] at h k ⊢; exact ⟨h.sup k,h.inf k⟩

theorem theorem_10_2_8 (l : a < b) (h : G f a b) (k : G g a b) (m : G w a b)
    (z : (∀ t ∈ Icc a b, f t ≤ w t ∧ g t ≤ w t) ∨ (∀ t ∈ Icc a b, w t ≤ f t ∧ w t ≤ g t)) :
    G (fun t => max (f t) (g t)) a b ∧ G (fun t => min (f t) (g t)) a b := by
  have A : G (fun t => |f t-g t|) a b := by
    rcases z with z|z
    · exact (theorem_10_2_4 l (h.sub k) (((m.scale 2).sub h).sub k) fun t i =>
        abs_le.mpr (by constructor <;> linarith [z t i])).1.2
    exact (theorem_10_2_4 l (h.sub k) ((h.add k).sub (m.scale 2)) fun t i =>
      abs_le.mpr (by constructor <;> linarith [z t i])).1.2
  constructor
  · apply (((h.add k).add A).scale (1/2)).congr; intro x _
    rcases le_total (f x) (g x) with i|i <;> simp [max_def,abs_of_nonpos,abs_of_nonneg,sub_nonpos,sub_nonneg,i] <;> (try split_ifs) <;> linarith
  apply (((h.add k).sub A).scale (1/2)).congr; intro x _
  rcases le_total (f x) (g x) with i|i <;> simp [min_def,abs_of_nonpos,abs_of_nonneg,sub_nonpos,sub_nonneg,i] <;> (try split_ifs) <;> linarith

theorem exercise_10_2_12 (l : a < b) (h : G f a b) (k : G g a b) (m : G w a b)
    (z : ∀ t ∈ Icc a b, w t ≤ f t ∧ w t ≤ g t) : G (fun t => min (f t) (g t)) a b :=
  (theorem_10_2_8 l h k m (.inr z)).2

theorem exercise_10_2_8 (l : a < b) (h : R f a b) : Leb f a b :=
  ⟨⟨_,ofR l h⟩,⟨_,ofR l (theorem_7_3_15 l h).1⟩⟩

theorem exercise_10_2_10 (l : a < b) (h : Leb f a b) (_ : Leb g a b) (m : p161_l32 g (Icc a b))
    (u : ∀ x ∈ Icc a b, |g x| ≤ c) : Leb (fun x => f x*g x) a b ∧ mass (fun x => f x*g x) a b ≤ c*mass f a b := by
  obtain ⟨A,_,B⟩ := theorem_10_2_4 l (theorem_10_1_14 l h.1 m) (h.2.scale c) (fun t i => by
    rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right (u t i) (abs_nonneg _))
  exact ⟨A,B.trans_eq (((h.2.val l.le).scale c).val l.le)⟩

abbrev AbsoluteGaugeClass := @definition_10_2_3
abbrev AbsoluteGaugeBochnerBridge := @p302_l35
abbrev NonnegativeGaugeIsAbsolute := @p302_l40
abbrev GaugeAbsoluteComparison := @theorem_10_2_4
abbrev AbsoluteLinearRules := @theorem_10_2_5
abbrev AbsoluteUpperCriterion := @theorem_10_2_6_b
abbrev AbsoluteLowerCriterion := @theorem_10_2_6_c
abbrev AbsoluteLattice := @theorem_10_2_7
abbrev CommonGaugeBoundLattice := @theorem_10_2_8
abbrev OrdinaryImpliesAbsolute := @exercise_10_2_8
abbrev MonotoneMultiplierMass := @exercise_10_2_10
abbrev CommonLowerMinimum := @exercise_10_2_12

end
end Bartle.RealAnalysis.Chapter10
