import Lebl.BasicAnalysis1.Chapter05.Fundamental
import Lebl.BasicAnalysis1.Chapter05.Grids
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter
open scoped Topology
variable {a b c d m M u v ε : ℝ} {f g : ℝ → ℝ}

abbrev p123_l07 := Lebl.BasicAnalysis1.Chapter05.Part
abbrev IntervalPartition := p123_l07 -- 123:7-17

def p123_l17 : {a b : ℝ} → Part a b → ℝ
  | _, _, .point _ => 0
  | x, y, .cell _ => y - x
  | _, _, .join p q => max (p123_l17 p) (p123_l17 q)
abbrev MeshWidth := @p123_l17 -- 123:17-20

theorem width_nonneg (p : Part a b) : 0 ≤ p123_l17 p := by
  induction p with
  | point => exact le_rfl
  | cell e => exact sub_nonneg.mpr e.le
  | join p q i _ => exact i.trans (le_max_left _ _)

theorem width_lt (p : Part a b) (hd : 0 < d) : p123_l17 p < d ↔ p.fine d := by
  induction p with
  | point => exact iff_of_true hd trivial
  | cell => rfl
  | join p q i j => exact max_lt_iff.trans (and_congr i j)

abbrev p123_l21 := @Refines
abbrev InclusionOfKnots := @p123_l21 -- 123:21-23
abbrev p123_l23 := @Part.tag
abbrev ClosedCellSampleSum := @p123_l23 -- 123:23-33
abbrev definition_3_1_1 := TaggedLimit
abbrev AllFineSumsConverge := definition_3_1_1 -- 123:36-44

theorem p124_l03 (e : a ≤ b) : (∃ v, TaggedLimit f a b v) ↔ RI f a b :=
  ⟨by rintro ⟨v,h⟩; exact ((exercise_5_1_13 e v).mpr h).1,
    fun h => ⟨_,remark_5_1_15 h⟩⟩
abbrev ExistenceAndDarbouxIntegrability := @p124_l03 -- 124:3-10

theorem unit_tag (p : Part a b) (h : p.tag (fun _ => 1) v) : v = b-a := by
  induction p generalizing v with
  | point => simpa [Part.tag] using h
  | cell => obtain ⟨_,_,rfl⟩ := h; rw [one_mul]
  | join p q i j =>
    obtain ⟨r,s,hr,hs,rfl⟩ := h
    rw [i hr,j hs]; ring

theorem example_3_1_1 (a b : ℝ) :
    (∀ p : Part a b, ∀ v, p.tag (fun _ => 1) v → v = b-a) ∧
    TaggedLimit (fun _ => 1) a b (b-a) := by
  refine ⟨fun p _ => unit_tag p, fun ε h => ⟨1,one_pos,fun p _ _ hv => ?_⟩⟩
  simpa [unit_tag p hv] using h
abbrev ConstantOneTelescopes := example_3_1_1 -- 124:11-34

theorem p123_l33_counterexample (p : Part a b) :
    {v | p.tag (fun _ => 1) v} = {b-a} := by
  ext v
  constructor
  · exact unit_tag p
  · intro h
    have k := p.sample (fun _ => 1)
    rw [unit_tag p k] at k
    exact (show v = b-a from h).symm ▸ k
abbrev DistinctTagsNeedNotGiveDistinctValues := @p123_l33_counterexample -- 123:33-35

theorem p123_l33_corrected (h : a < b) :
    (Icc a b).Infinite ∧ {v | (Part.cell h).tag id v}.Infinite := by
  refine ⟨Icc_infinite h,?_⟩
  have w : {v | (Part.cell h).tag id v} = (fun x => x*(b-a)) '' Icc a b := by
    ext v; simp [Part.tag,eq_comm]
  rw [w]
  exact (Icc_infinite h).image (fun _ _ _ _ e => mul_right_cancel₀ (sub_pos.mpr h).ne' e)
abbrev InfinitelyManyTagsAndDistinctLinearValues := @p123_l33_corrected -- 123:23-35

theorem p123_l34_counterexample (e : a < b) :
    Icc b a = ∅ ∧ a ∈ Icc a b := ⟨Icc_eq_empty_of_lt e,left_mem_Icc.mpr e.le⟩
abbrev BackwardClosedCellHasNoTags := @p123_l34_counterexample -- 123:33-35

theorem p124_l50 (p : Part a b) (h : p.tag id v) :
    |v - (b^2-a^2)/2| ≤ p123_l17 p / 2 * (b-a) := by
  induction p generalizing v with
  | point => simp [show v = 0 from h]
  | @cell x y e =>
    obtain ⟨t,ht,rfl⟩ := h
    rw [show id t * (y-x) - (y^2-x^2)/2 = (t-(x+y)/2)*(y-x) by simp; ring,
      abs_mul,abs_of_pos (sub_pos.mpr e)]
    exact mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨by simp only [p123_l17]; linarith [ht.1],
        by simp only [p123_l17]; linarith [ht.2]⟩) (sub_nonneg.mpr e.le)
  | @join x y z p q i j =>
    obtain ⟨r,s,hr,hs,rfl⟩ := h
    rw [show r+s-(z^2-x^2)/2 = (r-(y^2-x^2)/2)+(s-(z^2-y^2)/2) by ring]
    apply (abs_add_le _ _).trans
    simp only [p123_l17]
    nlinarith [i hr,j hs,mul_le_mul_of_nonneg_right (le_max_left (p123_l17 p)
      (p123_l17 q)) (sub_nonneg.mpr p.le), mul_le_mul_of_nonneg_right
      (le_max_right (p123_l17 p) (p123_l17 q)) (sub_nonneg.mpr q.le)]
abbrev MidpointDisplacementError := @p124_l50 -- 124:50-125:41

theorem example_3_1_2 (e : a < b) : TaggedLimit id a b ((b^2-a^2)/2) := by
  intro ε h
  have k := sub_pos.mpr e
  have hd : 0 < 2*ε/(b-a) := by positivity
  refine ⟨_,hd,fun p hp v hv => (p124_l50 p hv).trans_lt ?_⟩
  linarith [(lt_div_iff₀ k).mp ((width_lt p hd).mpr hp)]
abbrev IdentityByMidpointError := @example_3_1_2 -- 124:35-125:49

def p126_l03 (f : ℝ → ℝ) (a b A : ℝ) :=
  (∀ x ∈ Icc a b, 0 ≤ f x) ∧ TaggedLimit f a b A
abbrev AreaByTaggedRectangles := p126_l03 -- 125:50-126:35

theorem example_3_1_3 : p126_l03 id 1 2 (1 + 1/2) := by
  refine ⟨fun x hx => zero_le_one.trans hx.1, ?_⟩
  convert example_3_1_2 (show (1:ℝ) < 2 by norm_num) using 1; norm_num
abbrev SquareAndTriangleArea := example_3_1_3 -- 126:36-44

theorem exercise_3_1_3 (h : TaggedLimit f a b v)
    (k : ∀ ε : ℝ, 0 < ε → ∀ d : ℝ, 0 < d →
      ∃ p : Part a b, p.fine d ∧ ∃ s, p.tag f s ∧ |s-u| < ε) : v = u := by
  by_contra ne
  have t := half_pos (abs_pos.mpr (sub_ne_zero.mpr ne))
  obtain ⟨δ,hδ,H⟩ := h _ t
  obtain ⟨p,hp,s,hs,w⟩ := k _ t δ hδ
  rcases abs_lt.mp (H p hp s hs) with ⟨l,r⟩
  rcases abs_lt.mp w with ⟨i,j⟩
  rcases le_total v u with z|z
  · rw [abs_of_nonpos (sub_nonpos.mpr z)] at i r; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr z)] at l j; linarith
abbrev CofinalSamplesIdentifyLimit := @exercise_3_1_3 -- 135:7-12

theorem exercise_3_1_1 (e : a ≤ b) (h : TaggedLimit f a b v)
    (k : TaggedLimit f a b u) : v = u := by
  apply exercise_3_1_3 h
  intro ε hε δ hd
  obtain ⟨d,t,H⟩ := k ε hε
  obtain ⟨p,hp⟩ := smallGrid e (lt_min hd t)
  exact ⟨p,p.imp hp fun _ _ _ _ _ w => (lt_min_iff.mp w).1,_,p.sample f,
    H p (p.imp hp fun _ _ _ _ _ w => (lt_min_iff.mp w).2) _ (p.sample f)⟩
abbrev TaggedValueUnique := @exercise_3_1_1 -- 134:47-48

theorem exercise_3_1_2_a (h : TaggedLimit f a b v) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ p q : Part a b, p.fine d → q.fine d →
      ∀ r s, p.tag f r → q.tag f s → |r-s| < ε := by
  obtain ⟨d,hd,H⟩ := h _ (half_pos he)
  refine ⟨d,hd,fun p q hp hq r s hr hs => ?_⟩
  obtain ⟨i,j⟩ := abs_lt.mp (H p hp r hr)
  obtain ⟨k,l⟩ := abs_lt.mp (H q hq s hs)
  rw [abs_lt]; constructor <;> linarith
abbrev UniformCauchyAcrossPartitions := @exercise_3_1_2_a -- 134:49-54

theorem exercise_3_1_2_b (t : 0 < M)
    (k : ∀ d : ℝ, 0 < d → ∃ p : Part a b, p.fine d ∧
      ∃ r s, p.tag f r ∧ p.tag f s ∧ M ≤ |r-s|) : ¬ ∃ v, TaggedLimit f a b v := by
  rintro ⟨v,h⟩
  obtain ⟨d,hd,H⟩ := exercise_3_1_2_a h t
  obtain ⟨p,hp,r,s,hr,hs,z⟩ := k d hd
  exact z.not_gt (H p p hp hp r s hr hs)
abbrev PersistentSampleGap := @exercise_3_1_2_b -- 135:3-6

theorem p128_l04 (p : Part a b) (h : ¬ Bd f a b) (M : ℝ) :
    ∃ r s, p.tag f r ∧ p.tag f s ∧ M ≤ |r-s| := by
  by_contra! k
  have w := p.sample f
  let s := p.sum fun _ y => f y
  apply h
  apply p.bounded_of_tags (m := s-M) (M := s+M)
  intro r hr
  obtain ⟨l,u⟩ := abs_lt.mp (k r s hr w)
  constructor <;> linarith
abbrev UnboundedVariationOfTagsOnEveryPartition := @p128_l04 -- 128:4-129:5

theorem theorem_3_1_2 (e : a ≤ b) (h : ¬ Bd f a b) : ¬ ∃ v, TaggedLimit f a b v := by
  apply exercise_3_1_2_b one_pos
  intro d hd
  obtain ⟨p,w⟩ := smallGrid e hd
  exact ⟨p,w,p128_l04 p h 1⟩
abbrev UnboundedFunctionsFailMeshTest := @theorem_3_1_2 -- 128:3-129:5

def definition_3_1_3 (f : ℝ → ℝ) (p : Part a b) :=
  ((lo f,hi f),(p.L f,p.U f),(lower f a b,upper f a b))
abbrev CellExtremaSumsAndIntegrals := @definition_3_1_3 -- 129:21-51
abbrev p130_l03 := @proposition_5_1_2
abbrev BoundsForAllSums := @p130_l03 -- 130:3-6
abbrev p130_l07 := @proposition_5_1_8
abbrev BoundsForBothEnvelopes := @p130_l07 -- 130:7-19

theorem p129_l18 (e : a ≤ b) (h : Bd f a b) :
    IsLUB (range fun p : Part a b => p.L f) (lower f a b) ∧
    IsGLB (range fun p : Part a b => p.U f) (upper f a b) :=
  ⟨isLUB_csSup ⟨_,single e,rfl⟩ (p182_l58 h).1,
    isGLB_csInf ⟨_,single e,rfl⟩ (p182_l58 h).2.1⟩
abbrev BothRealEnvelopesExist := @p129_l18 -- 129:16-20

theorem theorem_3_1_4_a (h : Bd f a b) (p : Part a b) :
    IsLUB {s | p.tag f s} (p.U f) := by
  refine ⟨fun _ hs => (p.sandwich h hs).2,fun t ht => ?_⟩
  by_contra! w
  obtain ⟨r,s,_,hs,_,i⟩ := p.extremeTags h (sub_pos.mpr w)
  linarith [show s ≤ t from ht hs]
abbrev SupremumOverAllTaggings := @theorem_3_1_4_a -- 130:20-65

theorem theorem_3_1_4_b (h : Bd f a b) (p : Part a b) :
    IsGLB {s | p.tag f s} (p.L f) := by
  refine ⟨fun _ hs => (p.sandwich h hs).1,fun t ht => ?_⟩
  by_contra! w
  obtain ⟨r,s,hr,_,i,_⟩ := p.extremeTags h (sub_pos.mpr w)
  linarith [show t ≤ r from ht hr]
abbrev InfimumOverAllTaggings := @theorem_3_1_4_b -- 130:20-66
abbrev exercise_3_1_7 := @theorem_3_1_4_b
abbrev LowerSumAsGreatestLowerBound := @exercise_3_1_7 -- 135:49-51

theorem p132_l35 (e : a ≤ b) (h : Bd f a b) (hp : ∀ x ∈ Icc a b, 0 ≤ f x) :
    p126_l03 f a b v ↔ lower f a b = upper f a b ∧
      ∀ p : Part a b, p.L f ≤ v ∧ v ≤ p.U f := by
  constructor
  · intro k
    obtain ⟨i,rfl⟩ := (exercise_5_1_13 e _).mpr k.2
    exact ⟨i.2.2,i.bounds⟩
  · rintro ⟨k,w⟩
    have i : RI f a b := ⟨e,h,k⟩
    exact ⟨hp,(exercise_5_1_13 e _).mp ⟨i,i.determine w⟩⟩
abbrev AreaByDarbouxEnclosure := @p132_l35 -- 132:35-133:6

end Trench.IntroductionToRealAnalysis.Chapter03
