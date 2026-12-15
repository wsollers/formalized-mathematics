import Zorich.MathematicalAnalysis1.Chapter03.Bases
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set
open scoped ENNReal
variable {X Y : Type*} {B : FilterBasis X} {C : FilterBasis Y}

abbrev osc {Z : Type*} [PseudoEMetricSpace Z] (f : X → Z) (E : Set X) := Metric.ediam (f '' E)

-- 151:17-24 definition Oscillation | Use the extended supremum, so unbounded images have infinite oscillation.
theorem definition_3_2_16 (f : X → ℝ) (E : Set X) :
    osc f E = ⨆ x ∈ E, ⨆ y ∈ E, ENNReal.ofReal |f x-f y| := by
  simp only [osc,Metric.ediam,iSup_image,edist_dist,Real.dist_eq]

lemma attainedWidth {f : X → ℝ} {E : Set X} {a b : ℝ} (h : MapsTo f E (Icc a b))
    (p : a ∈ f '' E) (q : b ∈ f '' E) : osc f E = ENNReal.ofReal (b-a) := by
  apply le_antisymm
  · exact (Metric.ediam_mono h.image_subset).trans_eq (Real.ediam_Icc a b)
  exact (ENNReal.ofReal_le_ofReal (le_abs_self (b-a))).trans
    (by simpa [edist_dist,Real.dist_eq] using Metric.edist_le_ediam_of_mem q p)

-- 151:25-25 example SquareOscillation | Zero and four are both attained.
theorem example_3_2_11 : osc (fun x : ℝ => x^2) (Icc (-1) 2) = 4 := by
  have h : MapsTo (fun x : ℝ => x^2) (Icc (-1) 2) (Icc 0 4) := by
    rintro x ⟨u,v⟩; exact ⟨sq_nonneg _,by nlinarith⟩
  rw [attainedWidth h ⟨0,by norm_num,by norm_num⟩ ⟨2,by norm_num,by norm_num⟩]
  norm_num

-- 151:26-26 example ClosedOscillation | Diameter on the closed interval.
theorem example_3_2_12 : osc (id : ℝ → ℝ) (Icc (-1) 2) = 3 := by
  norm_num [osc,Real.ediam_Icc]

-- 151:27-27 example OpenOscillation | The same supremum need not be attained.
theorem example_3_2_13 : osc (id : ℝ → ℝ) (Ioo (-1) 2) = 3 ∧
    ∀ x ∈ Ioo (-1:ℝ) 2, ∀ y ∈ Ioo (-1:ℝ) 2, |x-y| < 3 := by
  refine ⟨by norm_num [osc,Real.ediam_Ioo],?_⟩
  rintro x ⟨a,b⟩ y ⟨c,d⟩; rw [abs_lt]; constructor <;> linarith

-- 151:28-28 example SignOscillation | The interval crosses the jump.
theorem example_3_2_14 : osc Real.sign (Icc (-1) 2) = 2 := by
  have h : MapsTo Real.sign (Icc (-1) 2) (Icc (-1) 1) := by
    intro x _; rcases Real.sign_apply_eq x with t|t|t <;> norm_num [t]
  rw [attainedWidth h ⟨-1,by norm_num,Real.sign_of_neg (by norm_num)⟩ ⟨1,by norm_num,Real.sign_one⟩]
  norm_num

-- 151:29-29 example HalfSignOscillation | Only the values zero and one remain.
theorem example_3_2_15 : osc Real.sign (Icc 0 2) = 1 := by
  have h : MapsTo Real.sign (Icc 0 2) (Icc 0 1) := by
    rintro x ⟨t,_⟩; rcases t.eq_or_lt with e|p
    · simp [← e]
    simp [Real.sign_of_pos p]
  rw [attainedWidth h ⟨0,by norm_num,Real.sign_zero⟩ ⟨1,by norm_num,Real.sign_one⟩]
  norm_num

-- 151:30-30 example PositiveSignOscillation | Deleting the left endpoint leaves a constant.
theorem example_3_2_16 : osc Real.sign (Ioc 0 2) = 0 := by
  apply Metric.ediam_subsingleton
  rintro _ ⟨x,h,rfl⟩ _ ⟨y,k,rfl⟩
  rw [Real.sign_of_pos h.1,Real.sign_of_pos k.1]

-- 152:29-32 remark CompleteSpaceOscillation | Completeness alone gives the diameter criterion in a metric target.
theorem p152_l29 [MetricSpace Y] [CompleteSpace Y] [B.filter.NeBot] (f : X → Y) :
    (∃ y, Tendsto f B.filter (𝓝 y)) ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ U ∈ B, osc f U < ε := by
  change (∃ y, map f B.filter ≤ 𝓝 y) ↔ _
  rw [← cauchy_iff_exists_le_nhds,EMetric.cauchy_iff]
  constructor
  · rintro ⟨_,r⟩ ε p
    obtain ⟨δ,i,j⟩ := exists_between p
    obtain ⟨S,s,h⟩ := r δ i
    obtain ⟨U,u,v⟩ := B.mem_filter_iff.mp (mem_map.mp s)
    exact ⟨U,u,(Metric.ediam_image_le_iff.mpr
      fun x hx y hy => (h _ (v hx) _ (v hy)).le).trans_lt j⟩
  refine fun r => ⟨NeBot.ne inferInstance,fun ε p => ?_⟩
  obtain ⟨U,u,v⟩ := r ε p
  exact ⟨f '' U,mem_map.mpr (B.mem_filter_iff.mpr ⟨U,u,subset_preimage_image _ _⟩),
    fun x hx y hy => (Metric.edist_le_ediam_of_mem hx hy).trans_lt v⟩

-- 151:31-152:28 theorem CauchyOscillation | Restriction to positive real tolerances is cofinal at zero.
theorem theorem_3_2_4 [B.filter.NeBot] (f : X → ℝ) :
    (∃ A, Tendsto f B.filter (𝓝 A)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ U ∈ B, osc f U < ENNReal.ofReal ε := by
  rw [p152_l29]
  constructor
  · exact fun h ε p => h _ (ENNReal.ofReal_pos.mpr p)
  intro h ε p
  obtain ⟨δ,k,t⟩ := exists_between p
  obtain ⟨U,u,v⟩ := h δ.toReal (ENNReal.toReal_pos k.ne' (ne_top_of_lt t))
  rw [ENNReal.ofReal_toReal (ne_top_of_lt t)] at v
  exact ⟨U,u,v.trans t⟩

-- 152:33-39 claim RangeOscillation | The alternative separation proof uses bounded images only; two members intersect.
theorem p152_l33 [B.filter.NeBot] {U V : Set X} (u : U ∈ B) (v : V ∈ B)
    {f : X → ℝ} (p : Bornology.IsBounded (f '' U)) (q : Bornology.IsBounded (f '' V)) :
    sInf (f '' U) ≤ sSup (f '' V) ∧ osc f U = ENNReal.ofReal (sSup (f '' U)-sInf (f '' U)) := by
  obtain ⟨x,i,j⟩ := Filter.nonempty_of_mem
    (inter_mem (B.mem_filter_of_mem u) (B.mem_filter_of_mem v))
  exact ⟨(csInf_le p.bddBelow (mem_image_of_mem f i)).trans
    (le_csSup q.bddAbove (mem_image_of_mem f j)),Real.ediam_eq p⟩

-- 152:40-50 example SequenceBaseCriterion | Strict integer tails reproduce the sequence criterion.
theorem example_3_2_17 (f : ℕ → ℝ) : CauchySeq f ↔
    ∀ ε : ℝ, 0 < ε → ∃ N, osc f (Ioi N) < ENNReal.ofReal ε := by
  let C := (atTop_basis_Ioi (α := ℕ)).isBasis.filterBasis
  have k : C.filter = atTop := atTop_basis_Ioi.filter_eq
  haveI : C.filter.NeBot := k.symm ▸ inferInstanceAs (atTop : Filter ℕ).NeBot
  have h := theorem_3_2_4 (B := C) f
  rw [k] at h
  rw [← theorem_3_1_4]
  simpa [C,Filter.IsBasis.mem_filterBasis_iff] using h

-- 153:5-17 theorem BaseComposition | Pull back each base member before composing.
theorem theorem_3_2_5 {g : Y → ℝ} {f : X → Y} {A : ℝ}
    (s : Tendsto g C.filter (𝓝 A)) (r : ∀ V ∈ C, ∃ U ∈ B, f '' U ⊆ V) :
    Tendsto (g ∘ f) B.filter (𝓝 A) := by
  apply s.comp
  rw [B.hasBasis.tendsto_iff C.hasBasis]
  simpa [image_subset_iff,subset_def] using r

-- 153:18-53 example ScaledSineRatio | Nonzero scaling preserves the deleted input and divides both interval endpoints by seven.
theorem example_3_2_18 : Tendsto (fun x : ℝ => Real.sin (7*x)/(7*x)) (𝓝[≠] 0) (𝓝 1) ∧
    ∀ a b x : ℝ, (x ∈ Ioo (a/7) (b/7) ∧ x ≠ 0) ↔ (7*x ∈ Ioo a b ∧ 7*x ≠ 0) := by
  refine ⟨example_3_2_9_d.comp (f := fun x : ℝ => 7*x) ?_,?_⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0)).const_mul 7)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num : (7:ℝ) ≠ 0) hx
  intro a b x
  simp only [mem_Ioo,mul_ne_zero_iff]; constructor <;> rintro ⟨⟨i,j⟩,k⟩ <;>
    refine ⟨⟨by linarith,by linarith⟩,?_⟩
  · exact ⟨by norm_num,k⟩
  exact k.2

def pulse (x : ℝ) := x*wave x

-- 153:54-154:8 example FailedComposition | The inner function hits the omitted point along a whole sequence.
theorem example_3_2_19 : Tendsto pulse (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun x => |Real.sign x|) (𝓝[≠] 0) (𝓝 1) ∧
    ¬Tendsto pulse (𝓝[≠] 0) (𝓝[≠] 0) ∧
    ¬∃ A, Tendsto (fun x => |Real.sign (pulse x)|) (𝓝[≠] 0) (𝓝 A) := by
  have z (n : ℕ) : pulse (probe 0 n) = 0 := by
    simp [pulse,waveValue (show -Real.pi ≤ 0 by linarith [Real.pi_pos])]
  have k (n : ℕ) : pulse (probe (Real.pi/2) n) ≠ 0 := by
    have p := rank_pos n
    rw [pulse,waveValue (by linarith [Real.pi_pos]),Real.sin_pi_div_two,mul_one]
    unfold probe; positivity
  refine ⟨example_3_2_1.1,example_3_2_3.1,?_,?_⟩
  · intro t
    obtain ⟨n,e⟩ := (tendsto_nhdsWithin_iff.mp (t.comp (probeLimit 0))).2.exists
    exact e (z n)
  rintro ⟨A,t⟩
  have a : A = 0 := tendsto_nhds_unique (t.comp (probeLimit 0))
    (tendsto_const_nhds.congr fun n => by simp [z])
  have b : A = 1 := tendsto_nhds_unique (t.comp (probeLimit (Real.pi/2)))
    (tendsto_const_nhds.congr fun n => by
      rcases Real.sign_apply_eq_of_ne_zero _ (k n) with h|h <;> simp [h])
  linarith

abbrev Oscillation := @definition_3_2_16
abbrev SquareOscillation := @example_3_2_11
abbrev ClosedOscillation := @example_3_2_12
abbrev OpenOscillation := @example_3_2_13
abbrev SignOscillation := @example_3_2_14
abbrev HalfSignOscillation := @example_3_2_15
abbrev PositiveSignOscillation := @example_3_2_16
abbrev CompleteSpaceOscillation := @p152_l29
abbrev CauchyOscillation := @theorem_3_2_4
abbrev RangeOscillation := @p152_l33
abbrev SequenceBaseCriterion := @example_3_2_17
abbrev BaseComposition := @theorem_3_2_5
abbrev ScaledSineRatio := @example_3_2_18
abbrev FailedComposition := @example_3_2_19

end
end Zorich.MathematicalAnalysis1.Chapter03
