import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Integration

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff

/-!
On pp. 219 and 221 Lebl requires the sum of the patch integrals
to exist. Here both sums have finite support, but integrating the
absolute value of the coefficient on the entire manifold diverges.
The example concerns the sufficiency of the conditions in p221_l41.
-/

namespace Pairing

/-- Disjoint unit intervals in the one-dimensional parameter space.
The gap between consecutive intervals makes the sign locally constant. -/
def center (i : ℕ) : R 1 := fun _ => 3 * i
def cell (i : ℕ) := ball (center i) 1
def domain := ⋃ i, cell i

lemma uniqueCell {x : R 1} {i j : ℕ} (hi : x ∈ cell i) (hj : x ∈ cell j) : i = j := by
  have close : dist (center i) (center j) < 2 := by
    linarith [dist_triangle (center i) x (center j),dist_comm (center i) x,
      mem_ball.mp hi,mem_ball.mp hj]
  have h := (dist_le_pi_dist (center i) (center j) 0).trans_lt close
  rw [Real.dist_eq,abs_lt] at h
  simp only [center] at h
  rcases lt_trichotomy i j with less|eq|more
  · have le : (i : ℝ) + 1 ≤ j := by exact_mod_cast less
    linarith
  · exact eq
  · have le : (j : ℝ) + 1 ≤ i := by exact_mod_cast more
    linarith

/-- Offset zero pairs the cells starting at zero. Offset one leaves
the first cell by itself and pairs the rest starting at one. -/
def block (b j : ℕ) : Set (R 1) := {x | ∃ i, x ∈ cell i ∧ (i + b) / 2 = j}

lemma blockOpen (b j) : IsOpen (block b j) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨i,hi,eq⟩
  exact mem_of_superset (isOpen_ball.mem_nhds hi) (fun _ hy => ⟨i,hy,eq⟩)

lemma subsetDomain {b j} : block b j ⊆ domain := by
  rintro _ ⟨i,hi,_⟩
  exact mem_iUnion.mpr ⟨i,hi⟩

lemma uniqueBlock {x} {b j k} (hj : x ∈ block b j) (hk : x ∈ block b k) : j = k := by
  obtain ⟨i,hi,rfl⟩ := hj
  obtain ⟨l,hl,rfl⟩ := hk
  rw [uniqueCell hi hl]

lemma covered (b) {x} (hx : x ∈ domain) : ∃ j, x ∈ block b j := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact ⟨_,i,hi,rfl⟩

def chart (b j : ℕ) : Patch domain 1 where
  model := .full 1
  V := block b j
  W := block b j
  openV := blockOpen b j
  openW := blockOpen b j
  φ := id
  back := id
  into := fun _ h => ⟨subsetDomain h.1,h.1⟩
  onto := fun _ h => ⟨h.2,mem_univ _⟩
  left := fun _ _ => rfl
  right := fun _ _ => rfl
  smooth := fun _ _ => contDiffAt_id
  rank := by intro x _; simp [fderiv_id, Function.injective_id]
  backCont := continuousOn_id

/-- Both partitions use the same covering family. All transitions
are the identity and the whole support needs more than one patch. -/
def orientation : Orientation domain 1 where
  pos := by decide
  atlas := {c | ∃ b ≤ 1, ∃ j, c = chart b j}
  covers := by
    intro x hx
    obtain ⟨j,hj⟩ := covered 0 hx
    exact ⟨chart 0 j,⟨0,by decide,j,rfl⟩,hj⟩
  compatible := by
    rintro _ ⟨b,_,i,rfl⟩ _ ⟨d,_,j,rfl⟩ x hx
    have h : Overlap (chart b i) (chart d j) ∈ 𝓝 x := by
      filter_upwards [(blockOpen b i).mem_nhds hx.1.1,(blockOpen d j).mem_nhds hx.2.2]
        with y hy h'y
      exact ⟨⟨hy,mem_univ _⟩,subsetDomain hy,h'y⟩
    rw [fderivWithin_of_mem_nhds h]
    change 0 < LinearMap.det (fderiv ℝ id x).toLinearMap
    simp [fderiv_id]

open Classical in
def coefficient (x : R 1) : ℂ :=
  if h : ∃ i, x ∈ cell i then (-1 : ℂ) ^ h.choose else 0

lemma onCell {x} {i} (hx : x ∈ cell i) : coefficient x = (-1 : ℂ) ^ i := by
  have h : ∃ i, x ∈ cell i := ⟨i,hx⟩
  rw [coefficient,dif_pos h,uniqueCell h.choose_spec hx]

def field : Index 1 1 → R 1 → ℂ := fun _ => coefficient

lemma smoothField (S) : SmoothFunction domain 1 (field S) := by
  intro c x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (c.into hx).1
  have sm : ContDiffAt ℝ ∞ coefficient (c.φ x) := by
    apply (contDiffAt_const (c := (-1 : ℂ)^i)).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hi] with y hy using onCell hy
  exact (sm.comp x (c.smooth x hx)).contDiffWithinAt

def weight (b j : ℕ) := (block b j).indicator (fun _ => (1 : ℝ))

lemma outside {b j x} (hx : x ∉ block b j) : weight b j x = 0 :=
  indicator_of_notMem hx _

lemma inside {b j x} (hx : x ∈ block b j) : weight b j x = 1 :=
  indicator_of_mem hx _

lemma smoothWeight (b j : ℕ) (c : Patch domain 1) :
    ContDiffOn ℝ ∞ (weight b j ∘ c.φ) (source c) := by
  intro x hx
  obtain ⟨i,hi⟩ := covered b (c.into hx).1
  have sm : ContDiffAt ℝ ∞ (weight b j) (c.φ x) := by
    by_cases e : i = j
    · subst i
      apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(blockOpen b j).mem_nhds hi] with y hy using inside hy
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(blockOpen b i).mem_nhds hi] with y hy
    exact outside (fun h => e (uniqueBlock hy h))
  exact (sm.comp x (c.smooth x hx)).contDiffWithinAt

lemma contained (b j) :
    tsupport (fun p : domain => weight b j p) ⊆ {p | p.val ∈ block b j} := by
  intro p hp
  obtain ⟨i,hi⟩ := covered b p.2
  obtain ⟨q,hq,nonzero⟩ := (_root_.mem_closure_iff.mp hp) (Subtype.val ⁻¹' block b i)
    ((blockOpen b i).preimage continuous_subtype_val) hi
  have active : q.val ∈ block b j := by
    by_contra out
    exact nonzero (outside out)
  rwa [← uniqueBlock (show q.val ∈ block b i from hq) active]

/-- Each block is relatively closed as well as open in the union.
Its indicator therefore gives a smooth subordinate weight. -/
def partition (b : ℕ) (hb : b ≤ 1) : Division orientation field ℕ where
  chart := chart b
  oriented := fun j => ⟨b,hb,j,rfl⟩
  w := weight b
  nonneg := by
    intro i p _
    by_cases h : p ∈ block b i
    · rw [inside h]; exact zero_le_one
    rw [outside h]
  smooth := smoothWeight b
  subordinate := contained b
  finiteOn := by
    intro K sub compact
    obtain ⟨s,cover⟩ := compact.elim_finite_subcover (block b) (blockOpen b)
      (fun x hx => mem_iUnion.mpr (covered b (sub hx)))
    apply s.finite_toSet.subset
    rintro j ⟨x,nonzero,hx⟩
    obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (cover hx)
    have hxj : x ∈ block b j := by
      by_contra out
      exact nonzero (outside out)
    rwa [← uniqueBlock mem hxj]
  total := by
    intro _ p hp _
    obtain ⟨i,hi⟩ := covered b hp
    exact (finsum_eq_single (fun j => weight b j p) i
      (fun _ h => outside (fun hx => h (uniqueBlock hx hi)))).trans (inside hi)

lemma pair {b j i : ℕ} (eq : i + b = 2*j) :
    block b j = cell i ∪ cell (i+1) := by
  ext x
  constructor
  · rintro ⟨l,hl,h⟩
    have : l = i ∨ l = i+1 := by omega
    rcases this with rfl|rfl
    · exact Or.inl hl
    · exact Or.inr hl
  rintro (hx|hx)
  · exact ⟨i,hx,by omega⟩
  · exact ⟨i+1,hx,by omega⟩

lemma first : block 1 0 = cell 0 := by
  ext x
  constructor
  · rintro ⟨i,hi,h⟩
    have : i = 0 := by omega
    rwa [← this]
  exact fun hx => ⟨0,hx,rfl⟩

lemma onCellIntegrable (i : ℕ) : IntegrableOn coefficient (cell i) := by
  have eq : EqOn coefficient (fun _ => (-1 : ℂ)^i) (cell i) := fun _ h => onCell h
  exact (integrableOn_congr_fun eq isOpen_ball.measurableSet).mpr
    (integrableOn_const measure_ball_lt_top.ne)

def length : ℝ := volume.real (ball (0 : R 1) 1)

lemma lengthPositive : 0 < length :=
  ENNReal.toReal_pos (measure_ball_pos volume (0 : R 1) zero_lt_one).ne'
    measure_ball_lt_top.ne

lemma cellIntegral (i : ℕ) :
    ∫ x in cell i, coefficient x = length • ((-1 : ℂ)^i) := by
  have eq : EqOn coefficient (fun _ => (-1 : ℂ)^i) (cell i) := fun _ h => onCell h
  rw [setIntegral_congr_fun (show MeasurableSet (cell i) from isOpen_ball.measurableSet) eq,setIntegral_const]
  unfold cell length Measure.real
  rw [Measure.addHaar_ball_center volume (center i)]

lemma pairIntegral (i : ℕ) :
    ∫ x in cell i ∪ cell (i+1), coefficient x = 0 := by
  have disjoint : Disjoint (cell i) (cell (i+1)) := disjoint_left.mpr
    fun _ hi hj => (Nat.ne_of_lt (Nat.lt_succ_self i)) (uniqueCell hi hj)
  rw [setIntegral_union disjoint isOpen_ball.measurableSet (onCellIntegrable i)
    (onCellIntegrable (i+1)),cellIntegral,cellIntegral,pow_succ]
  simp

lemma blockIntegrable (b j : ℕ) (hb : b ≤ 1) :
    IntegrableOn coefficient (block b j) := by
  by_cases small : 2*j < b
  · have : j = 0 := by omega
    have : b = 1 := by omega
    subst b j
    rw [first]
    exact onCellIntegrable 0
  rw [pair (i := 2*j-b) (by omega)]
  exact (onCellIntegrable _).union (onCellIntegrable _)

lemma chartSource (b j) : source (chart b j) = block b j :=
  inter_univ _

lemma localizedValue (b j : ℕ) (hb : b ≤ 1) :
    localValue (partition b hb) j = ∫ x in block b j, coefficient x := by
  let f (x : R 1) : ℂ := (weight b j x : ℂ) * coefficient x
  change ParametricIntegral id (source (chart b j)) (fun _ => f) = _
  rw [chartSource,example_C_4]
  apply setIntegral_congr_fun (blockOpen b j).measurableSet
  intro x hx
  simp [f,inside hx]

lemma allIntegrable (b : ℕ) (hb : b ≤ 1) (j : ℕ) (S : Index 1 1) :
    IntegrableOn (density ((partition b hb).chart j).φ
      (localized (partition b hb) j) S) (source ((partition b hb).chart j)) := by
  change IntegrableOn (density id (localized (partition b hb) j) S) (source (chart b j))
  rw [chartSource]
  have eq : EqOn (density id (localized (partition b hb) j) S) coefficient (block b j) := by
    intro x hx
    have minor : Minor id (ordered S) x = 1 := by
      have ord : ordered S 0 = 0 := Subsingleton.elim _ _
      simp [Minor,p221_l36,fderiv_id,ord]
    change (weight b j x : ℂ) * coefficient x * (Minor id (ordered S) x : ℂ) = _
    simp [inside hx,minor]
  exact (integrableOn_congr_fun eq (blockOpen b j).measurableSet).mpr
    (blockIntegrable b j hb)

/-- In the first division every positive interval is paired with
the following negative interval. -/
lemma zeroValue : HasAtlasIntegral (partition 0 (by decide)) 0 := by
  refine ⟨smoothField,allIntegrable 0 _,?_⟩
  have zero : localValue (partition 0 (by decide)) = 0 := by
    funext j
    rw [localizedValue,pair (i := 2*j) (by omega),pairIntegral]
    rfl
  rw [zero]
  exact hasSum_zero

/-- In the second division all pairs cancel, leaving the
initial positive interval. -/
lemma positiveValue : HasAtlasIntegral (partition 1 le_rfl) (length : ℂ) := by
  refine ⟨smoothField,allIntegrable 1 _,?_⟩
  have vanishes : ∀ j ∉ ({0} : Finset ℕ), localValue (partition 1 le_rfl) j = 0 := by
    intro j hj
    have : j ≠ 0 := by simpa using hj
    rw [localizedValue,pair (i := 2*j-1) (by omega),pairIntegral]
  have total : HasSum (localValue (partition 1 le_rfl))
      (∑ j ∈ ({0} : Finset ℕ), localValue (partition 1 le_rfl) j) :=
    hasSum_sum_of_ne_finset_zero vanishes
  simpa [localizedValue,first,cellIntegral,Complex.real_smul] using total

/-- The original density is not absolutely integrable. Otherwise the
individual cell integrals would form a summable sequence, although
all have the same strictly positive norm. -/
lemma notIntegrable : ¬ IntegrableOn coefficient domain := by
  intro h
  have total := hasSum_integral_iUnion (s := cell) (fun _ => isOpen_ball.measurableSet)
    (fun _ _ ne => disjoint_left.mpr (fun _ hi hj => ne (uniqueCell hi hj))) h
  obtain ⟨i,hi⟩ := (total.summable.tendsto_atTop_zero.eventually
    (ball_mem_nhds (0 : ℂ) lengthPositive)).exists
  change dist (∫ x in cell i, coefficient x) 0 < length at hi
  rw [dist_zero_right,cellIntegral,norm_smul,Real.norm_eq_abs,
    abs_of_pos lengthPositive] at hi
  simp at hi

lemma noncompact : ¬ IsCompact domain := by
  intro compact
  apply notIntegrable
  have cont : ContinuousOn coefficient domain := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (-1 : ℂ)^i)).congr
    filter_upwards [isOpen_ball.mem_nhds hi] with y hy using (onCell hy).symm
  exact cont.integrableOn_compact compact

lemma noSingleChart (c) (hc : c ∈ orientation.atlas) :
    ∃ x ∈ domain, x ∉ c.W ∧ coefficient x ≠ 0 := by
  obtain ⟨b,_,j,rfl⟩ := hc
  let i := 2*j+2
  have insideCell : center i ∈ cell i := mem_ball_self zero_lt_one
  refine ⟨_,mem_iUnion.mpr ⟨i,insideCell⟩,?_,?_⟩
  · rintro ⟨l,hl,eq⟩
    have same := uniqueCell insideCell hl
    unfold i at same
    omega
  rw [onCell insideCell]
  exact pow_ne_zero _ (by norm_num)

end Pairing

open Pairing in
/-- The summability of the patch integrals alone in p221_l41 cannot
guarantee independence of the division. The example does not have
an absolutely integrable global coefficient. -/
theorem p218_l37_noncompact :
    ∃ (M : Set (R 1)) (a : Orientation M 1) (f : R 1 → ℂ)
      (r s : Division a (fun _ => f) ℕ) (l : ℝ),
      IsOpen M ∧ ¬ IsCompact M ∧ (∀ c ∈ a.atlas, ∃ x ∈ M, x ∉ c.W ∧ f x ≠ 0) ∧
      ¬ IntegrableOn f M ∧ 0 < l ∧ HasAtlasIntegral r 0 ∧ HasAtlasIntegral s (l : ℂ) :=
  ⟨domain,orientation,coefficient,partition 0 (by decide),partition 1 le_rfl,length,
    isOpen_iUnion (fun _ => isOpen_ball),noncompact,noSingleChart,notIntegrable,lengthPositive,zeroValue,positiveValue⟩

abbrev PatchSumObstruction := p218_l37_noncompact

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
