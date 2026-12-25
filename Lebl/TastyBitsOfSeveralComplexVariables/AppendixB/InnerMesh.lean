import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Green

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Filter Metric Complex MeasureTheory Chapter00 Chapter04
open scoped Topology Interval

namespace InnerMesh
/-- The node indexes the lower left corner. The half-open cells
partition the plane and the closed boxes test inclusion in U. -/
abbrev Node := ℤ × ℤ
def lo (r : ℝ) (i : ℤ) := (i:ℝ) * r
def hi (r : ℝ) (i : ℤ) := lo r (i+1)
def base (r : ℝ) (i : Node) : ℂ := ⟨lo r i.1,lo r i.2⟩
def box (r : ℝ) (i : Node) : Set ℂ :=
  Icc (lo r i.1) (hi r i.1) ×ℂ Icc (lo r i.2) (hi r i.2)
def cell (r : ℝ) (i : Node) : Set ℂ :=
  Ioc (lo r i.1) (hi r i.1) ×ℂ Ioc (lo r i.2) (hi r i.2)

variable {U : Set ℂ} {r : ℝ} {i j : Node} {z : ℂ}

lemma length (r : ℝ) (i : ℤ) : hi r i = lo r i + r := by simp [hi,lo,add_mul]
lemma order (hr : 0 < r) (i : ℤ) : lo r i < hi r i := by rw [length]; linarith

lemma disjoint (hr : 0 < r) : Pairwise (fun i j => Disjoint (cell r i) (cell r j)) := by
  have unique {x : ℝ} {i j : ℤ} (a : x ∈ Ioc (lo r i) (hi r i))
      (b : x ∈ Ioc (lo r j) (hi r j)) : i = j := by
    have lt {i j : ℤ} (h : i < j) : hi r i ≤ lo r j :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show i+1 ≤ j by omega)) hr.le
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((not_lt.mpr (lt h)) (b.1.trans_le a.2))
    · exact h
    exact False.elim ((not_lt.mpr (lt h)) (a.1.trans_le b.2))
  exact fun _ _ ne => Set.disjoint_left.mpr fun _ a b =>
    ne (Prod.ext (unique a.1 b.1) (unique a.2 b.2))

lemma cellSubset (r : ℝ) (i : Node) : cell r i ⊆ box r i :=
  fun _ h => ⟨Ioc_subset_Icc_self h.1,Ioc_subset_Icc_self h.2⟩

lemma close (m : z ∈ box r i) : dist z (base r i) ≤ 2*r := by
  have x : z.re ∈ Icc (lo r i.1) (lo r i.1+r) := by rw [← length];exact m.1
  have y : z.im ∈ Icc (lo r i.2) (lo r i.2+r) := by rw [← length];exact m.2
  rw [dist_eq_norm_sub]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [sub_re,sub_im,base,abs_of_nonneg (sub_nonneg.mpr x.1),
    abs_of_nonneg (sub_nonneg.mpr y.1)]
  linarith [x.2,y.2]

lemma covers (hr : 0 < r) (z : ℂ) : ∃ i, z ∈ cell r i := by
  have coord (x : ℝ) : x ∈ Ioc (lo r (⌈x/r⌉-1)) (hi r (⌈x/r⌉-1)) := by
    unfold hi lo
    simp only [sub_add_cancel,Int.cast_sub,Int.cast_one,mem_Ioc]
    exact ⟨(lt_div_iff₀ hr).mp (by linarith [Int.ceil_lt_add_one (x/r)]),
      (div_le_iff₀ hr).mp (Int.le_ceil _)⟩
  exact ⟨(⌈z.re/r⌉-1,⌈z.im/r⌉-1),coord z.re,coord z.im⟩

def nodes (U : Set ℂ) (r : ℝ) := {i : Node | box r i ⊆ U}

lemma origin (hr : 0 < r) (i : Node) : base r i ∈ box r i :=
  ⟨⟨le_rfl,(order hr _).le⟩,⟨le_rfl,(order hr _).le⟩⟩

lemma finite (h : Bornology.IsBounded U) (hr : 0 < r) : (nodes U r).Finite := by
  obtain ⟨R,sub⟩ := h.subset_ball 0
  let K := Icc ⌊-R/r⌋ ⌈R/r⌉
  have coord (i : ℤ) (m : |lo r i| < R) : i ∈ K := by
    rw [abs_lt,lo] at m
    refine ⟨?_,?_⟩
    · exact_mod_cast (Int.floor_le (-R/r)).trans ((div_lt_iff₀ hr).mpr m.1).le
    exact_mod_cast ((lt_div_iff₀ hr).mpr m.2).le.trans (Int.le_ceil _)
  have fin : K.Finite := finite_Icc _ _
  apply (fin.prod fin).subset
  intro i j
  have m := mem_ball_zero_iff.mp (sub (j (origin hr i)))
  exact ⟨coord _ ((abs_re_le_norm _).trans_lt m),coord _ ((abs_im_le_norm _).trans_lt m)⟩

variable (U r)
def selected : Finset Node := by
  classical
  exact if h : (nodes U r).Finite then h.toFinset else ∅

/-- Regain the internal sides by taking the interior of the union
of closed boxes. Integrate over the disjoint half-open tiles. -/
def filled := ⋃ i ∈ selected U r, box r i
def region := interior (filled U r)
def tiles := ⋃ i ∈ selected U r, cell r i
variable {U r}

lemma selected_iff (h : Bornology.IsBounded U) (hr : 0 < r) :
    i ∈ selected U r ↔ box r i ⊆ U := by
  rw [selected,dif_pos (finite h hr),Set.Finite.mem_toFinset]
  rfl

lemma compactInside (h : Bornology.IsBounded U) (hr : 0 < r) :
    IsCompact (closure (region U r)) ∧ closure (region U r) ⊆ U := by
  have closed : IsClosed (filled U r) :=
    (selected U r).finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc.reProdIm isClosed_Icc
  have sub : closure (region U r) ⊆ U :=
    (closure_minimal interior_subset closed).trans (iUnion₂_subset fun _ j =>
      (selected_iff h hr).mp j)
  exact ⟨(h.subset sub).isCompact_closure.of_isClosed_subset isClosed_closure subset_closure,sub⟩

lemma tilesSubset (h : Bornology.IsBounded U) (hr : 0 < r) : tiles U r ⊆ U :=
  iUnion₂_subset fun i j => (cellSubset r i).trans ((selected_iff h hr).mp j)

lemma includes (h : Bornology.IsBounded U) (hr : 0 < r)
    (fit : ball z (5*r) ⊆ U) : z ∈ tiles U r ∧ z ∈ region U r := by
  have cover (w) (j : w ∈ ball z r) : w ∈ tiles U r := by
    obtain ⟨i,m⟩ := covers hr w
    refine mem_iUnion₂.mpr ⟨i,(selected_iff h hr).mpr ?_,m⟩
    intro v e
    apply fit
    rw [mem_ball] at j ⊢
    linarith [dist_triangle v (base r i) w,dist_triangle v w z,
      close e,close (cellSubset _ _ m),dist_comm w (base r i)]
  refine ⟨cover z (mem_ball_self hr),mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [ball_mem_nhds z hr] with w j
  obtain ⟨i,l,t⟩ := mem_iUnion₂.mp (cover w j)
  exact mem_iUnion₂.mpr ⟨i,l,cellSubset _ _ t⟩

lemma exhaust (o : IsOpen U) (h : Bornology.IsBounded U)
    {K : Set ℂ} (k : IsCompact K) (sub : K ⊆ U) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), K ⊆ tiles U r ∧ K ⊆ region U r := by
  obtain ⟨δ,pos,within⟩ := k.exists_cthickening_subset_open o sub
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ/5 by positivity)] with r j
  have hit (x) (m : x ∈ K) := includes (z := x) h j.1 (r := r)
    (fun y e => within (mem_cthickening_of_dist_le y x δ K m (by linarith [mem_ball.mp e,j.2])))
  exact ⟨fun _ m => (hit _ m).1,fun _ m => (hit _ m).2⟩

def horizontal (r : ℝ) (f : ℂ → ℂ) (i : Node) :=
  ∫ x : ℝ in lo r i.1..hi r i.1, f (x + lo r i.2 * I)
def vertical (r : ℝ) (f : ℂ → ℂ) (i : Node) :=
  I * ∫ y : ℝ in lo r i.2..hi r i.2, f (lo r i.1 + y * I)

def east : Node := (1,0)
def north : Node := (0,1)
def around (r : ℝ) (f : ℂ → ℂ) (i : Node) :=
  horizontal r f i - horizontal r f (i+north) +
  vertical r f (i+east) - vertical r f i

/-- Add the positively oriented square integrals. Shared sides have
opposite orientations and cancel. -/
def boundary (U : Set ℂ) (r : ℝ) (f : ℂ → ℂ) :=
  ∑ i ∈ selected U r, around r f i

lemma measurable (r : ℝ) (i : Node) : MeasurableSet (cell r i) :=
  (measurableSet_Ioc.prod measurableSet_Ioc).preimage measurableEquivRealProd.measurable

lemma cellIntegral (hr : 0 < r) (i : Node) (g : ℂ → ℂ) (finite : IntegrableOn g (cell r i)) :
    (∫ z in cell r i, g z) =
    ∫ x : ℝ in lo r i.1..hi r i.1, ∫ y : ℝ in lo r i.2..hi r i.2, g (x + y*I) := by
  let E := measurableEquivRealProd.symm
  have h := volume_preserving_equiv_real_prod.symm measurableEquivRealProd
  have c := h.setIntegral_preimage_emb E.measurableEmbedding g (cell r i)
  rw [← c]
  have d := (h.integrableOn_comp_preimage E.measurableEmbedding).mpr finite
  rw [intervalIntegral.integral_of_le (order hr _).le]
  simp only [intervalIntegral.integral_of_le (order hr i.2).le]
  have e (x y : ℝ) : (x:ℂ) + y*I = E (x,y) := (mk_eq_add_mul_I x y).symm
  simp only [e]
  exact setIntegral_prod (g ∘ E)
    (s := Ioc (lo r i.1) (hi r i.1)) (t := Ioc (lo r i.2) (hi r i.2)) d

lemma greenCell (hr : 0 < r) {f : ℂ → ℂ}
    (d : DifferentiableOn ℝ f (box r i))
    (finite : IntegrableOn (fun z => 2*I * Dbar f z) (box r i)) :
    around r f i = ∫ z in cell r i, 2*I * Dbar f z := by
  let b : ℂ := ⟨hi r i.1,hi r i.2⟩
  have eq : [[(base r i).re,b.re]] ×ℂ [[(base r i).im,b.im]] = box r i := by
    exact congrArg₂ reProdIm (uIcc_of_le (order hr _).le) (uIcc_of_le (order hr _).le)
  have split : (fun z => I • fderiv ℝ f z 1 - fderiv ℝ f z I) =
      fun z => 2*I * Dbar f z := by
    funext z
    rw [← Pompeiu.exteriorDensity_eq,Pompeiu.exteriorDensity,smul_eq_mul,mul_comm I]
  have result := integral_boundary_rect_of_differentiableOn_real f (base r i) b
    (by rwa [eq]) (by rw [eq,split];exact finite)
  rw [cellIntegral hr _ _ (finite.mono_set (cellSubset r i))]
  have replace (z) : I * fderiv ℝ f z 1 - fderiv ℝ f z I = 2*I * Dbar f z := congrFun split z
  simp only [smul_eq_mul,replace] at result
  simpa only [around,horizontal,vertical,north,east,Prod.fst_add,Prod.snd_add,add_zero,base,b,hi] using result

lemma measurableTiles (r : ℝ) : MeasurableSet (tiles U r) :=
  (selected U r).measurableSet_biUnion fun i _ => measurable r i

lemma green (h : Bornology.IsBounded U) (hr : 0 < r)
    {f : ℂ → ℂ} (smooth : ContDiffOn ℝ 1 f U) (o : IsOpen U) :
    boundary U r f = ∫ z in tiles U r, 2*I * Dbar f z := by
  have c := (Pompeiu.continuousBar o smooth).const_mul (2*I)
  have finite (i) (j : i ∈ selected U r) :
      IntegrableOn (fun z => 2*I * Dbar f z) (box r i) :=
    (c.mono ((selected_iff h hr).mp j)).integrableOn_compact
      (isCompact_Icc.reProdIm isCompact_Icc)
  unfold tiles boundary
  rw [integral_biUnion_finset _ (fun i _ => measurable r i)
    (fun _ _ _ _ ne => disjoint hr ne) (fun i j => (finite i j).mono_set (cellSubset r i))]
  exact Finset.sum_congr rfl fun i j => greenCell hr
    ((smooth.differentiableOn one_ne_zero).mono ((selected_iff h hr).mp j)) (finite i j)

lemma areaLimit (h : Bornology.IsBounded U) (o : IsOpen U) {f : ℂ → ℂ}
    (d : IntegrableOn f U) :
    Tendsto (fun r => ∫ z in tiles U r, f z) (𝓝[>] 0) (𝓝 (∫ z in U, f z)) := by
  have member : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  simp only [← integral_indicator (measurableTiles _),← integral_indicator o.measurableSet]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖U.indicator f z‖)
    ?_ ?_ (d.integrable_indicator o.measurableSet).norm ?_
  · exact member.mono fun r j =>
      ((d.mono_set (tilesSubset h j)).integrable_indicator (measurableTiles _)).aestronglyMeasurable
  · filter_upwards [member] with r j
    refine .of_forall fun z => ?_
    by_cases m : z ∈ tiles U r
    · simp [m,tilesSubset h j m]
    simp [m]
  refine .of_forall fun z => tendsto_const_nhds.congr' ?_
  by_cases m : z ∈ U
  · filter_upwards [exhaust o h (isCompact_singleton (x := z)) (singleton_subset_iff.mpr m)]
      with r hit
    simp [m,hit.1 (mem_singleton z)]
  filter_upwards [member] with r j
  simp [m,show z ∉ tiles U r from fun e => m (tilesSubset h j e)]

end InnerMesh
end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
