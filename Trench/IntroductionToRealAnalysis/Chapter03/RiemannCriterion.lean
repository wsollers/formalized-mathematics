import Trench.IntroductionToRealAnalysis.Chapter03.DarbouxSums
import Mathlib.Analysis.Oscillation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRightLim

/-!
Lebesgue's criterion: a bounded function is integrable exactly when it is
continuous almost everywhere, and the value is then the Lebesgue integral.
The algebra of the integral follows from the criterion.
-/

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03.Darboux
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
variable {a b c d x y z m M v ε : ℝ} {f g : ℝ → ℝ}

def Good (f : ℝ → ℝ) (a b : ℝ) := ∀ᵐ t, t ∈ Ioo a b → ContinuousAt f t

theorem Bd.iff : Bd f a b ↔ Bornology.IsBounded (f '' Icc a b) := by
  rw [isBounded_iff_bddBelow_bddAbove]
  constructor
  · rintro ⟨m,M,h⟩
    exact ⟨⟨m,forall_mem_image.mpr fun x k => (h x k).1⟩,
      ⟨M,forall_mem_image.mpr fun x k => (h x k).2⟩⟩
  · rintro ⟨⟨m,h⟩,⟨M,k⟩⟩
    exact ⟨m,M,fun x i => ⟨h (mem_image_of_mem f i),k (mem_image_of_mem f i)⟩⟩

theorem absoluteBound (h : Bd f a b) : ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc a b, |f x| ≤ K := by
  obtain ⟨m,M,h⟩ := h
  refine ⟨|m|+|M|+1,by positivity,fun x k => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [(h x k).1,neg_abs_le m,abs_nonneg M]
  · linarith [(h x k).2,le_abs_self M,abs_nonneg m]

theorem gapBound (e : a ≤ b) (_ : Bd f a b) (w : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
    f x - f y ≤ d) : hi f a b - lo f a b ≤ d := by
  have n := (nonempty_Icc.mpr e).image f
  rw [sub_le_iff_le_add]
  refine csSup_le n (forall_mem_image.mpr fun x k => ?_)
  rw [← sub_le_iff_le_add']
  exact le_csInf n (forall_mem_image.mpr fun y j => by linarith [w x k y j])

private theorem cellDiameter (h : Bd f x y) :
    ediam (f '' Icc x y) = ENNReal.ofReal (hi f x y - lo f x y) := Real.ediam_eq (Bd.iff.mp h)

/-! ### Integrable functions are continuous almost everywhere -/

private theorem roughMass (p : Part a b) (h : Bd f a b) (ε : ℝ≥0∞) :
    ε * volume {t ∈ Ioo a b | ε ≤ oscillation f t} ≤ ENNReal.ofReal (p.U f-p.L f) := by
  induction p with
  | point => simp
  | @cell x y e =>
    rcases eq_empty_or_nonempty {t ∈ Ioo x y | ε ≤ oscillation f t} with k|⟨t,i,j⟩
    · rw [k]; simp
    have D : ε ≤ ENNReal.ofReal (hi f x y-lo f x y) := by
      rw [← cellDiameter h]
      exact j.trans ((iInf₂_le (f '' Ioo x y) (image_mem_map (Ioo_mem_nhds i.1 i.2))).trans
        (ediam_mono (image_mono Ioo_subset_Icc_self)))
    change _ ≤ ENNReal.ofReal (hi f x y*(y-x)-lo f x y*(y-x))
    rw [← sub_mul,ENNReal.ofReal_mul (sub_nonneg.mpr (h.gap e.le)),← Real.volume_Ioo (a := x) (b := y)]
    exact mul_le_mul' D (measure_mono fun _ k => k.1)
  | @join x y z p q i j =>
    have P := h.sub le_rfl q.le
    have Q := h.sub p.le le_rfl
    have A := crossOrder p p P
    have B := crossOrder q q Q
    rw [Part.joinU,Part.joinL,add_sub_add_comm,ENNReal.ofReal_add (sub_nonneg.mpr A)
      (sub_nonneg.mpr B)]
    refine le_trans ?_ (add_le_add (i P) (j Q))
    rw [← mul_add]
    gcongr
    calc _ ≤ volume ({y} ∪ ({t ∈ Ioo x y | ε ≤ oscillation f t} ∪
          {t ∈ Ioo y z | ε ≤ oscillation f t})) := measure_mono fun t k => by
            rcases lt_trichotomy t y with n|n|n
            · exact .inr (.inl ⟨⟨k.1.1,n⟩,k.2⟩)
            · exact .inl n
            · exact .inr (.inr ⟨⟨n,k.1.2⟩,k.2⟩)
      _ ≤ _ := (measure_union_le _ _).trans (by
          rw [Real.volume_singleton,zero_add]; exact measure_union_le _ _)

theorem RI.good (h : RI f a b) : Good f a b := by
  have Z (n : ℕ) : volume {t ∈ Ioo a b | ((n:ℝ≥0∞)+1)⁻¹ ≤ oscillation f t} = 0 := by
    have pos : ((n:ℝ≥0∞)+1)⁻¹ ≠ 0 := by simp
    refine (mul_eq_zero.mp (le_antisymm ?_ zero_le)).resolve_left pos
    refine le_of_forall_pos_le_add fun ε k => ?_
    by_cases T : ε = ∞
    · simp [T]
    obtain ⟨p,i⟩ := (smallGapIff h.2.1).mp h _ (ENNReal.toReal_pos k.ne' T)
    rw [zero_add]
    exact (roughMass p h.2.1 _).trans (ENNReal.ofReal_le_of_le_toReal i.le)
  have W : ∀ᵐ t, ∀ n : ℕ, ¬ (t ∈ Ioo a b ∧ ((n:ℝ≥0∞)+1)⁻¹ ≤ oscillation f t) :=
    ae_all_iff.mpr fun n => measure_eq_zero_iff_ae_notMem.mp (Z n)
  filter_upwards [W] with t w k
  rw [← Oscillation.eq_zero_iff_continuousAt]
  by_contra ne
  obtain ⟨n,i⟩ := ENNReal.exists_inv_nat_lt ne
  exact w n ⟨k,(ENNReal.inv_le_inv.mpr (by simp)).trans i.le⟩

/-! ### Almost everywhere continuous functions are integrable -/

private def spread (f : ℝ → ℝ) (a b δ t : ℝ) := ediam (f '' (Icc a b ∩ ball t δ))

private theorem spreadMeasurable (f : ℝ → ℝ) (a b δ : ℝ) : Measurable (spread f a b δ) := by
  refine measurable_of_Ioi fun c => IsOpen.measurableSet ?_
  have e : spread f a b δ ⁻¹' Ioi c = ⋃ u ∈ Icc a b, ⋃ v ∈ Icc a b, ⋃ _ : c < edist (f u) (f v),
      ball u δ ∩ ball v δ := by
    ext t
    rw [mem_preimage,mem_Ioi,spread,← not_le,ediam_image_le_iff]
    push Not
    simp only [mem_iUnion,mem_inter_iff,mem_ball,dist_comm t]
    constructor
    · rintro ⟨u,⟨i,j⟩,v,⟨k,l⟩,w⟩; exact ⟨u,i,v,k,w,j,l⟩
    · rintro ⟨u,i,v,k,w,j,l⟩; exact ⟨u,⟨i,j⟩,v,⟨k,l⟩,w⟩
  rw [e]
  exact isOpen_biUnion fun _ _ => isOpen_biUnion fun _ _ => isOpen_iUnion fun _ =>
    isOpen_ball.inter isOpen_ball

private theorem spreadDominates {δ : ℝ} (p : Part x y) (h : Bd f a b) (l : a ≤ x) (r : y ≤ b)
    (t : p.fine δ) : ENNReal.ofReal (p.U f-p.L f) ≤ ∫⁻ t in Ioo x y, spread f a b δ t := by
  induction p with
  | point => simp [Part.U,Part.L,Part.sum]
  | @cell x y e =>
    have B := h.sub l r
    change ENNReal.ofReal (hi f x y*(y-x)-lo f x y*(y-x)) ≤ _
    rw [← sub_mul,ENNReal.ofReal_mul (sub_nonneg.mpr (B.gap e.le)),← Real.volume_Ioo (a := x) (b := y),
      ← cellDiameter B,← setLIntegral_const]
    refine setLIntegral_mono (spreadMeasurable ..) fun s k => ediam_mono (image_mono fun u i => ?_)
    refine ⟨⟨l.trans i.1,i.2.trans r⟩,?_⟩
    have : y-x < δ := t
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [i.1,i.2,k.1,k.2]
  | @join x y z p q i j =>
    have A := crossOrder p p (h.sub l (q.le.trans r))
    have B := crossOrder q q (h.sub (l.trans p.le) r)
    rw [Part.joinU,Part.joinL,add_sub_add_comm,ENNReal.ofReal_add (sub_nonneg.mpr A)
      (sub_nonneg.mpr B)]
    refine (add_le_add (i l (q.le.trans r) t.1) (j (l.trans p.le) r t.2)).trans ?_
    rw [← lintegral_union measurableSet_Ioo
      (disjoint_left.mpr fun t u v => (u.2.trans v.1).false)]
    exact lintegral_mono_set (union_subset (Ioo_subset_Ioo_right q.le) (Ioo_subset_Ioo_left p.le))

theorem RI.of_good (e : a ≤ b) (h : Bd f a b) (w : Good f a b) : RI f a b := by
  let δ (n : ℕ) : ℝ := 1/(n+1)
  have T : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have L : Tendsto (fun n => ∫⁻ t in Ioo a b, spread f a b (δ n) t) atTop (𝓝 0) := by
    have D := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Ioo a b))
      (F := fun n => spread f a b (δ n)) (f := fun _ => 0) (fun _ => ediam (f '' Icc a b))
      (fun n => spreadMeasurable ..)
      (fun n => .of_forall fun t => ediam_mono (image_mono inter_subset_left))
      (by
        rw [setLIntegral_const,Real.volume_Ioo]
        exact ENNReal.mul_ne_top (Bd.iff.mp h).ediam_ne_top ENNReal.ofReal_ne_top)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (w.mono fun t k i => by
        rw [ENNReal.tendsto_atTop_zero]
        intro ε pos
        obtain ⟨η,hη,H⟩ := Metric.mem_nhds_iff.mp
          ((k i).preimage_mem_nhds (eball_mem_nhds (f t) (ENNReal.half_pos pos.ne')))
        obtain ⟨N,hN⟩ := eventually_atTop.mp (T.eventually (gt_mem_nhds hη))
        refine ⟨N,fun n j => ediam_image_le_iff.mpr fun u hu v hv => ?_⟩
        have U : edist (f u) (f t) < ε/2 := H (ball_subset_ball (hN n j).le hu.2)
        have V : edist (f v) (f t) < ε/2 := H (ball_subset_ball (hN n j).le hv.2)
        exact (edist_triangle_right _ _ (f t)).trans
          ((add_le_add U.le V.le).trans (ENNReal.add_halves ε).le)))
    simpa using D
  refine integrableOfSmallGaps h fun ε k => ?_
  obtain ⟨n,i⟩ := (L.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr k))).exists
  obtain ⟨p,t⟩ := smallGrid e (show 0 < δ n by positivity)
  exact ⟨p,(ENNReal.ofReal_lt_ofReal_iff k).mp
    ((spreadDominates p h le_rfl le_rfl t).trans_lt i)⟩

theorem riemannIff (e : a ≤ b) : RI f a b ↔ Bd f a b ∧ Good f a b :=
  ⟨fun h => ⟨h.2.1,h.good⟩,fun h => .of_good e h.1 h.2⟩

/-! ### The value is the Lebesgue integral -/

theorem RI.integrable (h : RI f a b) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.1]
  obtain ⟨K,_,w⟩ := absoluteBound h.2.1
  have Q : MeasurableSet (Ioo a b ∩ {t | ContinuousAt f t}) :=
    measurableSet_Ioo.inter (IsGδ.setOf_continuousAt f).measurableSet
  have E : (Ioo a b ∩ {t | ContinuousAt f t} : Set ℝ) =ᵐ[volume] Ioo a b := by
    filter_upwards [h.good] with t k
    exact propext ⟨fun i => i.1,fun i => ⟨i,k i⟩⟩
  refine Integrable.of_bound (C := K) ?_ ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t k => w t (Ioo_subset_Icc_self k)))
  rw [← Measure.restrict_congr_set E]
  exact ContinuousOn.aestronglyMeasurable (fun t k => k.2.continuousWithinAt) Q

private theorem integralBetween (p : Part a b) (h : Bd f a b) (i : IntervalIntegrable f volume a b) :
    p.L f ≤ ∫ t in a..b, f t ∧ ∫ t in a..b, f t ≤ p.U f := by
  induction p with
  | point => simp [Part.L,Part.U,Part.sum]
  | @cell x y e =>
    have B := h.localBounds
    constructor
    · simpa [Part.L,Part.sum,mul_comm] using intervalIntegral.integral_mono_on e.le
        intervalIntegrable_const i fun t k => (B t k).1
    · simpa [Part.U,Part.sum,mul_comm] using intervalIntegral.integral_mono_on e.le
        i intervalIntegrable_const fun t k => (B t k).2
  | @join x y z p q r s =>
    have l := i.mono_set (c := x) (d := y) (by
      rw [uIcc_of_le p.le,uIcc_of_le (p.le.trans q.le)]; exact Icc_subset_Icc_right q.le)
    have u := i.mono_set (c := y) (d := z) (by
      rw [uIcc_of_le q.le,uIcc_of_le (p.le.trans q.le)]; exact Icc_subset_Icc_left p.le)
    have A := r (h.sub le_rfl q.le) l
    have B := s (h.sub p.le le_rfl) u
    rw [← intervalIntegral.integral_add_adjacent_intervals l u,Part.joinL,Part.joinU]
    exact ⟨add_le_add A.1 B.1,add_le_add A.2 B.2⟩

theorem RI.integral (h : RI f a b) : area f a b = ∫ t in a..b, f t :=
  h.determine fun p => integralBetween p h.2.1 h.integrable

theorem reversal (f : ℝ → ℝ) (a b : ℝ) :
    area f a b = -area f b a ∧ area f a a = 0 := by
  have z (x : ℝ) : area f x x = 0 := by
    have B : Bounds f x x (f x) (f x) := fun t k => by
      rw [le_antisymm k.2 k.1]; exact ⟨le_rfl,le_rfl⟩
    have := boundsOrder B le_rfl
    simp only [sub_self,mul_zero] at this
    rw [area_of_le le_rfl]
    exact le_antisymm (this.2.1.trans this.2.2) this.1
  refine ⟨?_,z a⟩
  rcases lt_trichotomy a b with h|rfl|h
  · simp [area,h.le,h.not_ge]
  · rw [z,neg_zero]
  · simp [area,h.le,h.not_ge]

end Trench.IntroductionToRealAnalysis.Chapter03.Darboux
