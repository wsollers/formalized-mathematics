import Lebl.BasicAnalysis2.Chapter10.Jordan

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Set Filter
open scoped Topology ENNReal Classical

variable {ι : Type} [Fintype ι] {s : Set (X ι)} {f : X ι → ℝ} {a b : X ι}
  {P : Grid ι} {δ I : ℝ}

abbrev p445_l23 (A : ι → Set ℝ) := pi univ A
abbrev definition_7_1_1 := @ClosedRectangle
abbrev p447_l06 := @BoxVolume
def p447_l08 (a b : X ι) := ∃ r, ∀ i, b i - a i = r
def p447_l09 (a b : X ι) := ∃ i, a i = b i
abbrev p447_l14 := @Grid
abbrev p447_l20 := @Block

-- In the maximum metric this is precisely the strict mesh test. Empty
-- codes are harmless; no sample on such a code has positive weight.
def p447_l26 (s : Set (X ι)) (P : Grid ι) (δ : ℝ) :=
  ∀ d : Code P, ∀ x ∈ Block s P d, ∀ y ∈ Block s P d, dist x y < δ
abbrev Fine := @p447_l26
abbrev p448_l10 := @Refines
def p448_l13 (s : Set (X ι)) (P : Grid ι) (t : Code P → X ι) :=
  ∀ d, (Block s P d).Nonempty → t d ∈ Block s P d
abbrev Tags := @p448_l13
def p448_l16 (s : Set (X ι)) (P : Grid ι) (f : X ι → ℝ) (t : Code P → X ι) :=
  ∑ d, f (t d) * volume.real (Block s P d)
abbrev sample := @p448_l16
def definition_7_1_2 (s : Set (X ι)) (f : X ι → ℝ) (I : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ P, Fine s P δ → ∀ t, Tags s P t → |sample s P f t - I| < ε
abbrev Tagged := @definition_7_1_2
abbrev definition_7_1_4 := @DarbouxPair
abbrev p452_l32 := @U
abbrev p452_l41 := @L

lemma tagsExist (s : Set (X ι)) (P : Grid ι) : ∃ t, Tags s P t := by
  refine ⟨fun d => if h : (Block s P d).Nonempty then h.choose else 0,fun d h => ?_⟩
  simp only [dif_pos h]; exact h.choose_spec

lemma fineGrid (c : IsCompact s) (p : 0 < δ) : ∃ P, Fine s P δ := by
  obtain ⟨C,hC⟩ := c.elim_finite_subcover (fun x : X ι => Metric.ball x (δ/4))
    (fun _ => Metric.isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,Metric.mem_ball_self (by positivity)⟩)
  let P := C.biUnion fun z => Finset.univ.biUnion fun i : ι =>
    ({(i,z i-δ/3),(i,z i+δ/3)} : Grid ι)
  refine ⟨P,fun d x hx y hy => (dist_pi_lt_iff p).mpr fun i => ?_⟩
  obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (hC hx.1)
  have l := (dist_pi_lt_iff (show 0 < δ/4 by positivity)).mp h i
  rw [Real.dist_eq,abs_lt] at l
  have side (u : ℝ) (k : (i,u) ∈ P) : x i ≤ u ∧ y i ≤ u ∨ u ≤ x i ∧ u ≤ y i := by
    have m := hx.2 ⟨(i,u),k⟩
    have n := hy.2 ⟨(i,u),k⟩
    cases e : d ⟨(i,u),k⟩ <;> simp [half,e] at m n <;> tauto
  have lo := side (z i-δ/3) (Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,by simp⟩⟩)
  have hi := side (z i+δ/3) (Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,by simp⟩⟩)
  rw [Real.dist_eq,abs_lt]
  rcases lo with lo|lo <;> rcases hi with hi|hi <;> constructor <;> linarith

theorem p448_l27 {J : ℝ} (c : IsCompact s) (p : Tagged s f I) (q : Tagged s f J) : I = J := by
  by_contra h
  have e := half_pos (dist_pos.mpr h)
  obtain ⟨u,hu,m⟩ := p _ e
  obtain ⟨v,hv,n⟩ := q _ e
  obtain ⟨P,k⟩ := fineGrid c (lt_min hu hv)
  obtain ⟨t,ht⟩ := tagsExist s P
  have a := m P (fun d x l y r => (lt_min_iff.mp (k d x l y r)).1) t ht
  have b := n P (fun d x l y r => (lt_min_iff.mp (k d x l y r)).2) t ht
  rw [← Real.dist_eq,dist_comm] at a
  rw [← Real.dist_eq] at b
  linarith [dist_triangle I (sample s P f t) J]

theorem exercise_7_1_1 (h : p447_l09 a b) (f : X ι → ℝ) : Tagged (Icc a b) f 0 := by
  obtain ⟨i,e⟩ := h
  have z : volume (Icc a b) = 0 := by
    apply measure_mono_null _ (Measure.pi_hyperplane (fun _ => volume) i (b i))
    intro x hx
    exact (hx.2 i).antisymm (e.ge.trans (hx.1 i))
  refine fun ε he => ⟨1,one_pos,fun P _ t _ => ?_⟩
  have u (d : Code P) : volume.real (Block (Icc a b) P d) = 0 := by
    simp [measureReal_def,measure_mono_null (show Block (Icc a b) P d ⊆ Icc a b from fun _ h => h.1) z]
  simpa [sample,p448_l16,u] using he

def sums (s : Set (X ι)) (f : X ι → ℝ) (P : Grid ι) :=
  sample s P f '' {t | Tags s P t}

theorem p448_l24_counterexample (s : Set (X ι)) (P : Grid ι) (k : ℝ) :
    sums s (fun _ => k) P = {k * ∑ d, volume.real (Block s P d)} := by
  have e (t : Code P → X ι) : sample s P (fun _ => k) t =
      k * ∑ d, volume.real (Block s P d) := (Finset.mul_sum _ _ _).symm
  ext z
  constructor
  · rintro ⟨t,_,rfl⟩; exact e t
  intro hz
  obtain ⟨t,ht⟩ := tagsExist s P
  exact ⟨t,ht,(e t).trans (mem_singleton_iff.mp hz).symm⟩

lemma bracketsTag (h : Limited s f) {t} (k : Tags s P t) :
    L s f P ≤ sample s P f t ∧ sample s P f t ≤ U s f P := by
  constructor <;> apply Finset.sum_le_sum <;> intro d _ <;>
    rcases (Block s P d).eq_empty_or_nonempty with z|z
  · simp [z]
  · exact mul_le_mul_of_nonneg_right
      (csInf_le (bounds h (show Block s P d ⊆ s from fun _ w => w.1)).1
        (mem_image_of_mem _ (k d z))) measureReal_nonneg
  · simp [z]
  · exact mul_le_mul_of_nonneg_right
      (le_csSup (bounds h (show Block s P d ⊆ s from fun _ w => w.1)).2
        (mem_image_of_mem _ (k d z))) measureReal_nonneg

lemma approxEnds (c : IsCompact s) (h : Limited s f) (P : Grid ι) {e : ℝ} (p : 0 < e) :
    ∃ u ∈ sums s f P, ∃ v ∈ sums s f P, u < L s f P + e ∧ U s f P - e < v := by
  have v : 0 ≤ volume.real s := measureReal_nonneg
  let r := e/(volume.real s + 1)
  have pr : 0 < r := by unfold r; positivity
  have er : r * volume.real s < e := by
    have w : r * (volume.real s+1) = e := div_mul_cancel₀ _ (by positivity)
    linarith
  have pick (d : Code P) : ∃ x y, (Block s P d).Nonempty →
      x ∈ Block s P d ∧ y ∈ Block s P d ∧
      f x ≤ sInf (f '' Block s P d) + r ∧ sSup (f '' Block s P d) - r ≤ f y := by
    by_cases z : (Block s P d).Nonempty
    · obtain ⟨_,⟨x,hx,rfl⟩,l⟩ := exists_lt_of_csInf_lt (z.image f) (lt_add_of_pos_right _ pr)
      obtain ⟨_,⟨y,hy,rfl⟩,u⟩ := exists_lt_of_lt_csSup (z.image f) (sub_lt_self _ pr)
      exact ⟨x,y,fun _ => ⟨hx,hy,l.le,u.le⟩⟩
    exact ⟨0,0,fun k => False.elim (z k)⟩
  choose x y t using pick
  refine ⟨_,⟨x,show Tags s P x from fun d z => (t d z).1,rfl⟩,
    _,⟨y,show Tags s P y from fun d z => (t d z).2.1,rfl⟩,?_,?_⟩
  · apply lt_of_le_of_lt _ (add_lt_add_right er (L s f P))
    unfold L DarbouxSum p092_l22
    rw [← (p092_l50 c P).2,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro d _
    rw [← add_mul]
    rcases (Block s P d).eq_empty_or_nonempty with z|z
    · simp [z]
    exact mul_le_mul_of_nonneg_right (t d z).2.2.1 measureReal_nonneg
  apply lt_of_lt_of_le (sub_lt_sub_left er (U s f P))
  unfold U DarbouxSum p092_l22
  rw [← (p092_l50 c P).2,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro d _
  rw [← sub_mul]
  rcases (Block s P d).eq_empty_or_nonempty with z|z
  · simp [z]
  exact mul_le_mul_of_nonneg_right (t d z).2.2.2 measureReal_nonneg

theorem theorem_7_1_5_a (c : IsCompact s) (h : Limited s f) (P : Grid ι) :
    IsLUB (sums s f P) (U s f P) := by
  refine ⟨by rintro _ ⟨t,ht,rfl⟩; exact (bracketsTag h ht).2,fun z hz => le_of_not_gt fun e => ?_⟩
  obtain ⟨_,_,v,hv,_,k⟩ := approxEnds c h P (sub_pos.mpr e)
  linarith [show v ≤ z from hz hv]

theorem theorem_7_1_5_b (c : IsCompact s) (h : Limited s f) (P : Grid ι) :
    IsGLB (sums s f P) (L s f P) := by
  refine ⟨by rintro _ ⟨t,ht,rfl⟩; exact (bracketsTag h ht).1,fun z hz => le_of_not_gt fun e => ?_⟩
  obtain ⟨u,hu,_,_,k,_⟩ := approxEnds c h P (sub_pos.mpr e)
  linarith [show z ≤ u from hz hu]

theorem exercise_7_1_5 (c : IsCompact s) (h : Limited s f) (P : Grid ι) :
    IsLUB (sums s f P) (U s f P) ∧ IsGLB (sums s f P) (L s f P) :=
  ⟨theorem_7_1_5_a c h P,theorem_7_1_5_b c h P⟩

abbrev CartesianCoordinates := @p445_l23 -- 445:23-446:18
abbrev ClosedCoordinateRectangle := @definition_7_1_1 -- 447:3-5
abbrev ProductOfEdgeLengths := @p447_l06 -- 447:6-7
abbrev EqualEdgeCube := @p447_l08 -- 447:8-9
abbrev CollapsedEdge := @p447_l09 -- 447:9-10
abbrev CoordinateCuts := @p447_l14 -- 447:14-25
abbrev ClosedGridCell := @p447_l20 -- 447:20-25
abbrev StrictMeshBound := @p447_l26 -- 447:26-35
abbrev RefineEveryAxis := @p448_l10 -- 448:10-16
abbrev IndependentSamples := @p448_l13 -- 448:17-18
abbrev WeightedTaggedSum := @p448_l16 -- 448:17-24
abbrev ConstantSumsAreSingletons := @p448_l24_counterexample -- 448:24-25
abbrev UniformLimitOverTags := @definition_7_1_2 -- 448:27-35
abbrev UniquenessOfTheTaggedLimit := @p448_l27 -- 448:27-35
abbrev FlatTaggedIntegral := @exercise_7_1_1 -- 469:14-17
abbrev MultipleDarbouxValues := @definition_7_1_4 -- 452:24-52
abbrev UpperGridSum := @p452_l32 -- 452:32-37
abbrev LowerGridSum := @p452_l41 -- 452:42-47
abbrev UpperSampleExtremum := @theorem_7_1_5_a -- 453:3-7
abbrev LowerSampleExtremum := @theorem_7_1_5_b -- 453:8-12
abbrev BothSampleExtrema := @exercise_7_1_5 -- 470:30-31

end Trench.IntroductionToRealAnalysis.Chapter07
