import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped Classical

abbrev X (ι : Type) := ι → ℝ
variable {ι : Type} [Fintype ι] {s t : Set (X ι)} {f g : X ι → ℝ}
  {x a b : X ι} {m M : ℝ}

def definition_10_1_1 (s : Set (X ι)) : Prop := ∃ a b, a ≤ b ∧ s = Icc a b
abbrev ClosedRectangle := @definition_10_1_1 -- 91:13-15 Coordinate intervals may collapse.
def p091_l16 (a b : X ι) := pi univ fun i => Ioo (a i) (b i)
abbrev OpenBox := @p091_l16 -- 91:15-16 Product of strict intervals, with endpoints ordered strictly for a nonempty open rectangle.
def p091_l17 (a b : X ι) := ∏ i, (b i - a i)
abbrev BoxVolume := @p091_l17 -- 91:17-19 Multiply the coordinate lengths for either endpoint convention.

theorem volumes (h : a ≤ b) :
    volume.real (Icc a b) = BoxVolume a b ∧ volume.real (OpenBox a b) = BoxVolume a b :=
  ⟨Real.volume_Icc_pi_toReal h, Real.volume_pi_Ioo_toReal h⟩

-- Endpoints are implicit. A cut outside an interval adds only empty cells.
abbrev p091_l20 (ι : Type) := Finset (ι × ℝ)
abbrev Grid := p091_l20 -- 91:20-24 A finite family of axis cuts encodes all the interval partitions.
abbrev Code (P : Grid ι) := ↥P → Bool
def left (x : X ι) (w : ι × ℝ) := decide (x w.1 ≤ w.2)
def code (P : Grid ι) (x : X ι) : Code P := fun w => left x w
def half (w : ι × ℝ) (d : Bool) (y : X ι) : Prop :=
  if d then y w.1 ≤ w.2 else w.2 ≤ y w.1
def p091_l25 (s : Set (X ι)) (P : Grid ι) (d : Code P) :=
  {y ∈ s | ∀ w : ↥P, half w (d w) y}
abbrev Block := @p091_l25 -- 91:25-30 Choose one closed side of every cut, retaining shared faces on both sides.
def cell (s : Set (X ι)) (P : Grid ι) (x : X ι) := Block s P (code P x)

variable {P Q : Grid ι}

lemma inCell (P : Grid ι) (h : x ∈ s) : x ∈ cell s P x := by
  refine ⟨h, fun w => ?_⟩
  simp only [code, left, half, decide_eq_true_eq]; split <;> grind

lemma subCell (h : P ⊆ Q) : cell s Q x ⊆ cell s P x :=
  fun _ hy => ⟨hy.1, fun w => hy.2 ⟨w, h w.property⟩⟩

lemma blockClosed (hs : IsClosed s) (P : Grid ι) (d : Code P) : IsClosed (Block s P d) := by
  change IsClosed (s ∩ {x | ∀ w : ↥P, half w (d w) x})
  rw [setOf_forall]
  refine hs.inter (isClosed_iInter fun w => ?_)
  unfold half
  split <;> exact isClosed_le (by fun_prop) (by fun_prop)

theorem p092_l45 (a b : X ι) (P : Grid ι) (d : Code P) :
    ∃ u v, Block (Icc a b) P d = Icc u v ∧
      (u ≤ v → volume.real (Block (Icc a b) P d) = BoxVolume u v) := by
  have step (T : Finset (↥P)) : ∃ u v : X ι,
      {x ∈ Icc a b | ∀ w ∈ T, half w (d w) x} = Icc u v := by
    induction T using Finset.induction_on with
    | empty => exact ⟨a,b,by ext; simp⟩
    | @insert w T _ ih =>
      obtain ⟨u,v,eq⟩ := ih
      have decomp : {x ∈ Icc a b | ∀ r ∈ insert w T, half r (d r) x} =
          Icc u v ∩ {x | half w (d w) x} := by
        rw [← eq]; ext; simp; tauto
      rw [decomp]
      cases h : d w
      · refine ⟨Function.update u w.val.1 (max (u w.val.1) w.val.2),v,?_⟩
        ext x
        simp only [mem_inter_iff,mem_setOf_eq,half,h,Bool.false_eq_true,if_false,mem_Icc,Pi.le_def]
        constructor
        · rintro ⟨⟨l,r⟩,z⟩
          exact ⟨fun i => by by_cases e : i = w.val.1 <;> simp [e,l,z],r⟩
        rintro ⟨l,r⟩
        have k := l w.val.1
        simp at k
        refine ⟨⟨fun i => ?_,r⟩,k.2⟩
        by_cases e : i = w.val.1
        · simpa [e] using k.1
        simpa [e] using l i
      · refine ⟨u,Function.update v w.val.1 (min (v w.val.1) w.val.2),?_⟩
        ext x
        simp only [mem_inter_iff,mem_setOf_eq,half,h,if_true,mem_Icc,Pi.le_def]
        constructor
        · rintro ⟨⟨l,r⟩,z⟩
          exact ⟨l,fun i => by by_cases e : i = w.val.1 <;> simp [e,r,z]⟩
        rintro ⟨l,r⟩
        have k := r w.val.1
        simp at k
        refine ⟨⟨l,fun i => ?_⟩,k.2⟩
        by_cases e : i = w.val.1
        · simpa [e] using k.1
        simpa [e] using r i
  obtain ⟨u,v,h⟩ := step Finset.univ
  have e : Block (Icc a b) P d = Icc u v := by simpa [Block,p091_l25] using h
  exact ⟨u,v,e,fun huv => e.symm ▸ (volumes huv).1⟩
abbrev CellVolumeProduct := @p092_l45 -- 92:45-49 A nonempty block has the product of its side increments as volume.

def p092_l22 (s : Set (X ι)) (P : Grid ι) (f : X ι → ℝ) (A : Set ℝ → ℝ) :=
  ∑ d : Code P, A (f '' Block s P d) * volume.real (Block s P d)
abbrev DarbouxSum := @p092_l22 -- 92:22-44 Weight closed-cell infima or suprema by the corresponding volumes.
def step (s : Set (X ι)) (P : Grid ι) (f : X ι → ℝ) (A : Set ℝ → ℝ) (x : X ι) :=
  A (f '' cell s P x)
abbrev L (s : Set (X ι)) (f : X ι → ℝ) (P : Grid ι) := DarbouxSum s P f sInf
abbrev U (s : Set (X ι)) (f : X ι → ℝ) (P : Grid ι) := DarbouxSum s P f sSup

lemma walls (P : Grid ι) : ∀ᵐ x : X ι, ∀ w : ↥P, x w.val.1 ≠ w.val.2 :=
  ae_all_iff.mpr fun w => Measure.ae_eval_ne (α := fun _ : ι => ℝ) (fun _ => volume) w.val.1 w.val.2

lemma offWalls (P : Grid ι) :
    ∀ᵐ x : X ι, ∀ᶠ y in 𝓝 x, code P y = code P x := by
  filter_upwards [walls P] with x h
  simp only [funext_iff,eventually_all]
  intro w
  rcases (h w).lt_or_gt with l|r
  · filter_upwards [(continuous_apply w.val.1).continuousAt.eventually
      (gt_mem_nhds l)] with y hy
    simp [code,left,l.le,show y w.val.1 ≤ w.val.2 from le_of_lt hy]
  filter_upwards [(continuous_apply w.val.1).continuousAt.eventually
      (lt_mem_nhds r)] with y hy
  simp [code,left,r.not_ge,not_le.mpr (show w.val.2 < y w.val.1 from hy)]

lemma sumStep (hs : IsCompact s) (P : Grid ι) (f : X ι → ℝ) (A : Set ℝ → ℝ) :
    IntegrableOn (step s P f A) s ∧
    (∫ x in s, step s P f A x) = DarbouxSum s P f A := by
  let F (d : Code P) := (Block s P d).indicator (fun _ => A (f '' Block s P d))
  have hi (d) : Integrable (F d) := by
    unfold F
    rw [integrable_indicator_iff (blockClosed hs.isClosed P d).measurableSet]
    exact integrableOn_const (measure_ne_top_of_subset (fun _ h => h.1) hs.measure_lt_top.ne)
  have eq : s.indicator (step s P f A) =ᵐ[volume] fun x => ∑ d, F d x := by
    filter_upwards [walls P] with x h
    by_cases z : x ∈ s
    · rw [Finset.sum_eq_single (code P x),indicator_of_mem z]
      · exact (indicator_of_mem (inCell P z) _).symm
      · intro d _ e
        apply indicator_of_notMem
        intro k
        apply e
        funext w
        have l := k.2 w
        have ne := h w
        cases hw : d w <;> simp [code,half,hw,left] at l ⊢ <;> grind
      simp
    rw [indicator_of_notMem z,Finset.sum_eq_zero]
    intro d _
    exact indicator_of_notMem (fun h => z h.1) _
  refine ⟨(integrable_indicator_iff hs.measurableSet).mp
    ((integrable_finsetSum _ fun d _ => hi d).congr eq.symm),?_⟩
  rw [← integral_indicator hs.measurableSet,integral_congr_ae eq,
    integral_finsetSum _ (fun d _ => hi d)]
  exact Finset.sum_congr rfl fun d _ => by
    unfold F
    rw [integral_indicator_const _ (blockClosed hs.isClosed P d).measurableSet,smul_eq_mul,mul_comm]

theorem p092_l50 (hs : IsCompact s) (P : Grid ι) :
    (⋃ d, Block s P d) = s ∧ ∑ d, volume.real (Block s P d) = volume.real s := by
  refine ⟨Subset.antisymm (iUnion_subset fun _ _ h => h.1)
    (fun x h => mem_iUnion.mpr ⟨code P x,inCell P h⟩),?_⟩
  simpa [step,DarbouxSum,p092_l22] using
    (sumStep hs P (fun _ => 0) (fun _ => 1)).2.symm
abbrev GridCoversAndAdds := @p092_l50 -- 92:50-62 The blocks cover the rectangle, without double counting volume.

def Limited {α : Type} (s : Set α) (f : α → ℝ) :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ s, |f x| ≤ M
lemma Limited.mono {α : Type} {s t : Set α} {f : α → ℝ} (h : Limited s f) (k : t ⊆ s) :
    Limited t f := by
  obtain ⟨C,u,v⟩ := h; exact ⟨C,u,fun x hx => v x (k hx)⟩
lemma boundedRange {α : Type} {s : Set α} {f : α → ℝ}
    (h : ∀ x ∈ s, m ≤ f x ∧ f x ≤ M) : Limited s f :=
  ⟨|m| + |M|,by positivity,fun x hx => abs_le.mpr (by
    have := h x hx; constructor <;> linarith [neg_le_abs m,le_abs_self M,abs_nonneg m,abs_nonneg M])⟩
lemma bounds (h : Limited s f) (k : t ⊆ s) : BddBelow (f '' t) ∧ BddAbove (f '' t) := by
  obtain ⟨C,_,l⟩ := h
  exact ⟨⟨-C,by rintro _ ⟨x,hx,rfl⟩; exact (abs_le.mp (l x (k hx))).1⟩,
    ⟨C,by rintro _ ⟨x,hx,rfl⟩; exact (abs_le.mp (l x (k hx))).2⟩⟩
lemma sandwich (h : Limited s f) (k : x ∈ s) (P : Grid ι) :
    step s P f sInf x ≤ f x ∧ f x ≤ step s P f sSup x := by
  have B := bounds h (show cell s P x ⊆ s from fun _ hy => hy.1)
  exact ⟨csInf_le B.1 (mem_image_of_mem _ (inCell P k)),
    le_csSup B.2 (mem_image_of_mem _ (inCell P k))⟩

theorem p095_l03 (hs : IsCompact s) (h : Limited s f) (P Q : Grid ι) : L s f P ≤ U s f Q := by
  obtain ⟨a,e⟩ := sumStep hs P f sInf
  obtain ⟨b,d⟩ := sumStep hs Q f sSup
  rw [← show _ = L s f P from e,← show _ = U s f Q from d]
  exact setIntegral_mono_on a b hs.measurableSet fun _ k =>
    (sandwich h k P).1.trans (sandwich h k Q).2
abbrev CrossGridOrder := @p095_l03 -- 95:3-19 A lower sum is dominated by every upper sum.

theorem proposition_10_1_2 (hs : IsCompact s) (h : ∀ x ∈ s, m ≤ f x ∧ f x ≤ M)
    (P : Grid ι) : m * volume.real s ≤ L s f P ∧ L s f P ≤ U s f P ∧
    U s f P ≤ M * volume.real s := by
  have b (d : Code P) : 0 ≤ volume.real (Block s P d) := measureReal_nonneg
  refine ⟨?_,p095_l03 hs (boundedRange h) P P,?_⟩
  · rw [← (p092_l50 hs P).2,Finset.mul_sum]
    apply Finset.sum_le_sum; intro d _
    rcases (Block s P d).eq_empty_or_nonempty with z|z
    · simp [z]
    apply mul_le_mul_of_nonneg_right _ (b d)
    exact le_csInf (z.image _) (by rintro _ ⟨x,k,rfl⟩; exact (h x k.1).1)
  rw [← (p092_l50 hs P).2,Finset.mul_sum]
  apply Finset.sum_le_sum; intro d _
  rcases (Block s P d).eq_empty_or_nonempty with z|z
  · simp [z]
  apply mul_le_mul_of_nonneg_right _ (b d)
  exact csSup_le (z.image _) (by rintro _ ⟨x,k,rfl⟩; exact (h x k.1).2)
abbrev GridBounds := @proposition_10_1_2 -- 92:65-93:36 Global lower and upper bounds enclose the two sums after volume scaling.

def definition_10_1_3 (s : Set (X ι)) (f : X ι → ℝ) :=
  (sSup (range (L s f)),sInf (range (U s f)))
abbrev DarbouxPair := @definition_10_1_3 -- 93:43-63 Take the supremum of lower sums and infimum of upper sums.
abbrev lower (s : Set (X ι)) (f : X ι → ℝ) := (DarbouxPair s f).1
abbrev upper (s : Set (X ι)) (f : X ι → ℝ) := (DarbouxPair s f).2
def definition_10_1_4 (P Q : Grid ι) := P ⊆ Q
abbrev Refines := @definition_10_1_4 -- 93:65-67 All previous cuts remain present.

theorem p093_l68 (hs : IsCompact s) (P Q : Grid ι) (d : Code P) :
    (⋃ b, Block (Block s P d) Q b) = Block s P d ∧
    ∑ b, volume.real (Block (Block s P d) Q b) = volume.real (Block s P d) :=
  p092_l50 (hs.of_isClosed_subset (blockClosed hs.isClosed P d) (fun _ h => h.1)) Q
abbrev SubdivisionOfBlock := @p093_l68 -- 93:68-91 Extra cuts subdivide each parent and preserve its total volume.

theorem proposition_10_1_5 (hs : IsCompact s) (h : Limited s f) (k : Refines P Q) :
    L s f P ≤ L s f Q ∧ U s f Q ≤ U s f P := by
  unfold L U
  simp_rw [← (sumStep hs _ f _).2]
  constructor
  · apply setIntegral_mono_on (sumStep hs _ _ _).1 (sumStep hs _ _ _).1 hs.measurableSet
    intro x hx
    exact csInf_le_csInf (bounds h (show cell s P x ⊆ s from fun _ u => u.1)).1
      ((show (cell s Q x).Nonempty from ⟨x,inCell Q hx⟩).image _) (image_mono (subCell k))
  apply setIntegral_mono_on (sumStep hs _ _ _).1 (sumStep hs _ _ _).1 hs.measurableSet
  intro x hx
  exact csSup_le_csSup (bounds h (show cell s P x ⊆ s from fun _ u => u.1)).2
    ((show (cell s Q x).Nonempty from ⟨x,inCell Q hx⟩).image _) (image_mono (subCell k))
abbrev RefinementInequalities := @proposition_10_1_5 -- 93:72-94:74 Inserting cuts increases the lower sum and decreases the upper sum weakly.

theorem p097_l08 (c : IsCompact s) (b : Limited s f) (d : IsCompact t)
    (k : t ⊆ s) (P : Grid ι) : U t f P - L t f P ≤ U s f P - L s f P := by
  let D := fun v x => step v P f sSup x - step v P f sInf x
  have data (v : Set (X ι)) (h : IsCompact v) :
      IntegrableOn (D v) v ∧ (∫ x in v, D v x) = U v f P - L v f P := by
    obtain ⟨i,e⟩ := sumStep h P f sSup
    obtain ⟨j,u⟩ := sumStep h P f sInf
    exact ⟨i.sub j,by unfold D U L; rw [integral_sub i j,e,u]⟩
  obtain ⟨i,e⟩ := data s c
  obtain ⟨j,u⟩ := data t d
  rw [← e,← u]
  have pos : 0 ≤ᵐ[volume.restrict s] D s := by
    filter_upwards [ae_restrict_mem c.measurableSet] with x hx
    exact sub_nonneg.mpr ((sandwich b hx P).1.trans (sandwich b hx P).2)
  apply le_trans _ (setIntegral_mono_set i pos (Eventually.of_forall k))
  apply setIntegral_mono_on j (i.mono_set k) d.measurableSet
  intro x hx
  have l := bounds b (show cell s P x ⊆ s from fun _ h => h.1)
  have m := (show (cell t P x).Nonempty from ⟨x,inCell P hx⟩).image f
  have w := image_mono (f := f) (show cell t P x ⊆ cell s P x from fun _ h => ⟨k h.1,h.2⟩)
  exact sub_le_sub (csSup_le_csSup l.2 m w) (csInf_le_csInf l.1 m w)
abbrev RestrictionGap := @p097_l08 -- 97:5-26 Restricting the cuts to a smaller box can only reduce the total Darboux gap. Cell intersection also handles unaligned sides.

lemma boundedSums (hs : IsCompact s) (h : Limited s f) :
    BddAbove (range (L s f)) ∧ BddBelow (range (U s f)) :=
  ⟨⟨U s f ∅,forall_mem_range.mpr fun P => p095_l03 hs h P ∅⟩,
   ⟨L s f ∅,forall_mem_range.mpr fun P => p095_l03 hs h ∅ P⟩⟩
lemma bracket (hs : IsCompact s) (h : Limited s f) (P : Grid ι) :
    L s f P ≤ lower s f ∧ lower s f ≤ upper s f ∧ upper s f ≤ U s f P :=
  ⟨le_csSup (boundedSums hs h).1 (mem_range_self _),
    csSup_le (range_nonempty _) (forall_mem_range.mpr fun Q =>
      le_csInf (range_nonempty _) (forall_mem_range.mpr (p095_l03 hs h Q))),
    csInf_le (boundedSums hs h).2 (mem_range_self _)⟩

theorem proposition_10_1_6 (hs : IsCompact s) (h : ∀ x ∈ s, m ≤ f x ∧ f x ≤ M) :
    m * volume.real s ≤ lower s f ∧ lower s f ≤ upper s f ∧ upper s f ≤ M * volume.real s := by
  obtain ⟨l,_,r⟩ := proposition_10_1_2 hs h ∅
  obtain ⟨u,v,w⟩ := bracket hs (boundedRange h) ∅
  exact ⟨l.trans u,v,w.trans r⟩
abbrev DarbouxBounds := @proposition_10_1_6 -- 94:77-95:19 Lower and upper integrals are ordered and satisfy the same global bounds.

def definition_10_1_7 (s : Set (X ι)) (f : X ι → ℝ) :=
  IsCompact s ∧ Limited s f ∧ lower s f = upper s f
abbrev Riemann := @definition_10_1_7 -- 95:25-44 Boundedness and agreement of Darboux integrals on a compact box.
abbrev p095_l45 := @lower
abbrev RInt := @p095_l45 -- 95:45-59 Select the common value using the lower integral.

theorem proposition_10_1_8 (h : Riemann s f) (k : ∀ x ∈ s, m ≤ f x ∧ f x ≤ M) :
    m * volume.real s ≤ RInt s f ∧ RInt s f ≤ M * volume.real s := by
  obtain ⟨u,v,w⟩ := proposition_10_1_6 h.1 k; exact ⟨u,v.trans w⟩
abbrev IntegralBounds := @proposition_10_1_8 -- 95:61-66 Bound the integral between products with global extrema.

theorem example_10_1_9 (hs : IsCompact s) (c : ℝ) :
    Riemann s (fun _ => c) ∧ RInt s (fun _ => c) = c * volume.real s := by
  have h : ∀ _x ∈ s, c ≤ c ∧ c ≤ c := fun _ _ => ⟨le_rfl,le_rfl⟩
  obtain ⟨a,b,d⟩ := proposition_10_1_6 (f := fun _ => c) hs h
  exact ⟨⟨hs,boundedRange h,b.antisymm (d.trans a)⟩,(b.trans d).antisymm a⟩
abbrev ConstantRiemann := @example_10_1_9 -- 95:67-78 A constant integrates to itself times volume.

theorem proposition_10_1_12 (hs : IsCompact s) (h : Limited s f) :
    Riemann s f ↔ ∀ ε : ℝ, 0 < ε → ∃ P, U s f P - L s f P < ε := by
  constructor
  · intro r ε e
    obtain ⟨_,⟨P,rfl⟩,l⟩ := exists_lt_of_lt_csSup (s := range (L s f))
      (range_nonempty _) (show lower s f - ε/2 < lower s f by linarith)
    obtain ⟨_,⟨Q,rfl⟩,u⟩ := exists_lt_of_csInf_lt (s := range (U s f))
      (range_nonempty _) (show upper s f < upper s f + ε/2 by linarith)
    refine ⟨P ∪ Q,?_⟩
    have a := (proposition_10_1_5 hs h (show Refines P (P ∪ Q) from Finset.subset_union_left)).1
    have b := (proposition_10_1_5 hs h (show Refines Q (P ∪ Q) from Finset.subset_union_right)).2
    linarith [r.2.2]
  intro k
  refine ⟨hs,h,((bracket hs h ∅).2.1).antisymm (le_of_not_gt fun z => ?_)⟩
  obtain ⟨P,p⟩ := k _ (sub_pos.mpr z)
  obtain ⟨a,_,b⟩ := bracket hs h P
  linarith
abbrev DarbouxCriterion := @proposition_10_1_12 -- 96:34-59 Arbitrarily small gaps on a single grid characterize integrability.

end Lebl.BasicAnalysis2.Chapter10
