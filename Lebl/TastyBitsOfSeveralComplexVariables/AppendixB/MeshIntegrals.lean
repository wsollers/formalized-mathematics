import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.InnerMesh
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Filter Metric Complex MeasureTheory Chapter00 Chapter04
open scoped Topology Interval
namespace InnerMesh

variable {U : Set ℂ} {r : ℝ} {i j : Node} {z : ℂ}

/-- A disc of radius four mesh lengths meets only a fixed number of grid nodes. -/
def nearby (r : ℝ) (z : ℂ) :=
  Finset.Icc (⌊z.re/r⌋ - 5) (⌊z.re/r⌋ + 5) ×ˢ
  Finset.Icc (⌊z.im/r⌋ - 5) (⌊z.im/r⌋ + 5)

lemma size (r : ℝ) (z : ℂ) : (nearby r z).card = 121 := by
  rw [nearby,Finset.card_product,Int.card_Icc,Int.card_Icc]
  have count (i : ℤ) : (i + 5 + 1 - (i-5)).toNat = 11 := by omega
  rw [count,count]

lemma near (hr : 0 < r) (e : dist (base r i) z ≤ 4*r) : i ∈ nearby r z := by
  have coord (l : ℤ) (x : ℝ) (h : |lo r l - x| ≤ 4*r) :
      l ∈ Finset.Icc (⌊x/r⌋-5) (⌊x/r⌋+5) := by
    rw [lo,abs_le] at h
    have left : (l:ℝ)-4 ≤ x/r := (le_div_iff₀ hr).mpr (by linarith)
    have right : x/r ≤ (l:ℝ)+4 := (div_le_iff₀ hr).mpr (by linarith)
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast (show (⌊x/r⌋:ℝ)-5 ≤ l by linarith [Int.floor_le (x/r)])
    exact_mod_cast (show (l:ℝ) ≤ (⌊x/r⌋:ℝ)+5 by linarith [Int.lt_floor_add_one (x/r)])
  rw [dist_eq_norm_sub] at e
  exact Finset.mem_product.mpr ⟨coord _ _ ((abs_re_le_norm _).trans e),
    coord _ _ ((abs_im_le_norm _).trans e)⟩

def exposed (U : Set ℂ) (r : ℝ) (d : Node) :=
  (selected U r).filter fun i => i+d ∉ selected U r

/-- A missing neighbor provides a point outside U at distance at
most three mesh lengths. The boundary cover therefore controls the
number of sides left after cancellation. -/
lemma exposedCost (h : Bornology.IsBounded U) (hr : 0 < r)
    (centers : List ℂ) (cover : ∀ w ∈ frontier U, ∃ z ∈ centers, w ∈ ball z r)
    (d : Node) (step : ∀ i, dist (base r (i+d)) (base r i) ≤ r) :
    (exposed U r d).card ≤ centers.length * 121 := by
  classical
  have bounded : exposed U r d ⊆ centers.toFinset.biUnion (nearby r) := by
    intro i j
    obtain ⟨inside,missing⟩ := Finset.mem_filter.mp j
    have hit := ((selected_iff h hr).mp inside) (origin hr i)
    have escape := mt (selected_iff h hr).mpr missing
    obtain ⟨y,member,outside⟩ := not_subset.mp escape
    obtain ⟨w,b,nearest⟩ := exists_mem_frontier_infDist_compl_eq_dist hit
      (fun eq => outside (eq.symm ▸ mem_univ y))
    have short : dist (base r i) w ≤ dist (base r i) y := by
      rw [← nearest]
      exact infDist_le_dist_of_mem (show y ∈ Uᶜ from outside)
    obtain ⟨z,m,within⟩ := cover w b
    refine Finset.mem_biUnion.mpr ⟨z,List.mem_toFinset.mpr m,near hr ?_⟩
    linarith [mem_ball.mp within,dist_triangle (base r i) w z,
      dist_triangle y (base r (i+d)) (base r i),dist_comm (base r i) y,close member,step i]
  apply (Finset.card_le_card bounded).trans
  apply Finset.card_biUnion_le.trans
  simp only [size,Finset.sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ centers.toFinset_card_le

lemma stepEast (hr : 0 < r) (i) : dist (base r (i+east)) (base r i) ≤ r := by
  rw [dist_eq_norm_sub]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp [base,east,lo,add_mul,abs_of_pos hr]
lemma stepNorth (hr : 0 < r) (i) : dist (base r (i+north)) (base r i) ≤ r := by
  rw [dist_eq_norm_sub]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp [base,north,lo,add_mul,abs_of_pos hr]

lemma cancel (U : Set ℂ) (r : ℝ) (d : Node) (F : Node → ℂ) :
    (∑ i ∈ selected U r, F i) - (∑ i ∈ selected U r, F (i+d)) =
      (∑ i ∈ exposed U r (-d), F i) - (∑ i ∈ exposed U r d, F (i+d)) := by
  let S := selected U r
  have same : (∑ i ∈ S with i + (-d) ∈ S, F i) =
      ∑ i ∈ S with i+d ∈ S, F (i+d) := by
    refine Finset.sum_bij' (fun i _ => i + (-d)) (fun i _ => i+d) ?_ ?_ ?_ ?_ ?_
    · intro i j
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp j).2,by simpa using (Finset.mem_filter.mp j).1⟩
    · intro i j
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp j).2,by simpa using (Finset.mem_filter.mp j).1⟩
    all_goals intros; simp
  unfold exposed
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => i + (-d) ∈ S) F,
    ← Finset.sum_filter_add_sum_filter_not S (fun i => i+d ∈ S) (fun i => F (i+d)),same]
  exact add_sub_add_left_eq_sub _ _ _

def edgeSum (U : Set ℂ) (r : ℝ) (d : Node) (F : Node → ℂ) :=
  (∑ i ∈ exposed U r (-d), F i) - (∑ i ∈ exposed U r d, F (i+d))

lemma boundaryEdges (U : Set ℂ) (r : ℝ) (f : ℂ → ℂ) :
    boundary U r f = edgeSum U r north (horizontal r f) -
      edgeSum U r east (vertical r f) := by
  unfold edgeSum
  rw [← cancel,← cancel]
  simp only [boundary,around,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  abel

lemma edgeBound (h : Bornology.IsBounded U) (hr : 0 < r)
    (centers : List ℂ) (cover : ∀ w ∈ frontier U, ∃ z ∈ centers, w ∈ ball z r)
    {C ε : ℝ} (cost : centers.length * r ≤ C) (pos : 0 ≤ ε)
    (d : Node) (step : ∀ i, dist (base r (i+d)) (base r i) ≤ r)
    (F G : Node → ℂ)
    (low : ∀ i ∈ selected U r, ‖F i - G i‖ ≤ ε*r)
    (high : ∀ i ∈ selected U r, ‖F (i+d) - G (i+d)‖ ≤ ε*r) :
    ‖edgeSum U r d F - edgeSum U r d G‖ ≤ 242*C*ε := by
  have bound (v : Node) (walk : ∀ i, dist (base r (i+v)) (base r i) ≤ r)
      (H : Node → ℂ) (short : ∀ i ∈ selected U r, ‖H i‖ ≤ ε*r) :
      ‖∑ i ∈ exposed U r v, H i‖ ≤ 121*C*ε := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (ε*r)
      (fun i m => short i (Finset.mem_filter.mp m).1)).trans ?_)
    rw [nsmul_eq_mul]
    have card : ((exposed U r v).card : ℝ) ≤ centers.length * (121:ℝ) := by
      exact_mod_cast exposedCost h hr centers cover v walk
    refine (mul_le_mul_of_nonneg_right card (show 0 ≤ ε*r by positivity)).trans ?_
    linarith [mul_le_mul_of_nonneg_right cost pos]
  have reverse (i) : dist (base r (i+ -d)) (base r i) ≤ r := by
    rw [dist_comm]
    simpa using step (i + -d)
  unfold edgeSum
  rw [sub_sub_sub_comm,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact (norm_sub_le _ _).trans ((add_le_add (bound _ reverse _ low)
    (bound _ step _ high)).trans (by linarith))

variable {f g : ℂ → ℂ} {ε : ℝ}
lemma along (hr : 0 < r) (cf : ContinuousOn f U) (cg : ContinuousOn g U)
    (bound : ∀ z ∈ U, ‖f z - g z‖ ≤ ε) (i : ℤ) (line : ℝ → ℂ)
    (c : Continuous line) (sub : MapsTo line (Icc (lo r i) (hi r i)) U) :
    ‖(∫ x in lo r i..hi r i, f (line x)) - ∫ x in lo r i..hi r i, g (line x)‖ ≤ ε*r := by
  have sub' : MapsTo line [[lo r i,hi r i]] U := by rwa [uIcc_of_le (order hr _).le]
  have integrable (q : ℂ → ℂ) (d : ContinuousOn q U) :
      IntervalIntegrable (fun x => q (line x)) volume (lo r i) (hi r i) :=
    (d.comp c.continuousOn sub').intervalIntegrable
  rw [← intervalIntegral.integral_sub (integrable f cf) (integrable g cg)]
  have cost : |hi r i - lo r i| = r := by simp [length,abs_of_pos hr]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε)
    (fun x j => bound _ (sub' (uIoc_subset_uIcc j)))).trans (by rw [cost])

lemma uniformBound (h : Bornology.IsBounded U) (hr : 0 < r)
    (centers : List ℂ) (cover : ∀ w ∈ frontier U, ∃ z ∈ centers, w ∈ ball z r)
    {C : ℝ} (cost : centers.length * r ≤ C) (pos : 0 ≤ ε)
    (cf : ContinuousOn f U) (cg : ContinuousOn g U)
    (bound : ∀ z ∈ U, ‖f z - g z‖ ≤ ε) :
    ‖boundary U r f - boundary U r g‖ ≤ 484*C*ε := by
  have x (i) (j : i ∈ selected U r) (y : ℝ) (k : y ∈ Icc (lo r i.2) (hi r i.2)) :=
    along hr cf cg bound i.1 (fun x => x+y*I) (by fun_prop)
      (fun _ t => (selected_iff h hr).mp j (by simpa [box,mem_reProdIm] using And.intro t k))
  have y (i) (j : i ∈ selected U r) (x : ℝ) (k : x ∈ Icc (lo r i.1) (hi r i.1)) :=
    along hr cf cg bound i.2 (fun y => x+y*I) (by fun_prop)
      (fun _ t => (selected_iff h hr).mp j (by simpa [box,mem_reProdIm] using And.intro k t))
  rw [boundaryEdges,boundaryEdges,sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add
    (edgeBound h hr centers cover cost pos north (stepNorth hr) _ _ ?_ ?_)
    (edgeBound h hr centers cover cost pos east (stepEast hr) _ _ ?_ ?_)).trans (by linarith))
  · exact fun i j => x i j _ ⟨le_rfl,(order hr _).le⟩
  · intro i j
    simpa [horizontal,north,hi] using x i j _ ⟨(order hr _).le,le_rfl⟩
  · intro i j
    simpa [vertical,← mul_sub,norm_mul] using y i j _ ⟨le_rfl,(order hr _).le⟩
  intro i j
  simpa [vertical,east,hi,← mul_sub,norm_mul] using y i j _ ⟨(order hr _).le,le_rfl⟩

lemma continuousExtension {K : Set ℂ} (closed : IsClosed K) (cf : ContinuousOn f K) :
    ∃ H : ℂ → ℂ, Continuous H ∧ EqOn H f K := by
  let F : C(K,ℂ) := ⟨_,continuousOn_iff_continuous_restrict.mp cf⟩
  obtain ⟨X,hX⟩ := ContinuousMap.exists_restrict_eq closed
    (⟨fun x => (F x).re,continuous_re.comp F.continuous⟩ : C(K,ℝ))
  obtain ⟨Y,hY⟩ := ContinuousMap.exists_restrict_eq closed
    (⟨fun x => (F x).im,continuous_im.comp F.continuous⟩ : C(K,ℝ))
  let H (z) : ℂ := ⟨X z,Y z⟩
  have equal (z) (m : z ∈ K) : H z = f z :=
    Complex.ext (DFunLike.congr_fun hX ⟨z,m⟩) (DFunLike.congr_fun hY ⟨z,m⟩)
  have c : Continuous H := by
    simp only [H,mk_eq_add_mul_I]
    fun_prop
  exact ⟨H,c,fun _ => equal _⟩

lemma approximate (h : Bornology.IsBounded U) (cf : ContinuousOn f (closure U))
    (pos : 0 < ε) :
    ∃ g : ℂ → ℂ, ContDiff ℝ 1 g ∧ ∀ z ∈ closure U, ‖f z - g z‖ ≤ ε := by
  obtain ⟨H,c,equal⟩ := continuousExtension isClosed_closure cf
  have compact := h.isCompact_closure.cthickening (r := 1)
  obtain ⟨δ,p,small⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous c.continuousOn) ε pos
  obtain ⟨g,d,estimate⟩ := c.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
    (lt_min p one_pos)
  refine ⟨g,d.of_le (by simp),?_⟩
  intro z m
  rw [← equal m,← dist_eq_norm_sub,dist_comm]
  apply estimate
  intro x j
  have q := lt_min_iff.mp (mem_ball.mp j)
  exact (small x (mem_cthickening_of_dist_le _ _ _ _ m q.2.le) z
    (mem_cthickening_of_dist_le _ z _ _ m (by simp)) q.1).le

variable {Γ : Cycle}
lemma partials {K : Set ℂ} (k : IsCompact K)
    (smooth : ContinuousOn (fderiv ℝ f) K) :
    ∃ B, ∀ z ∈ K, ‖fderiv ℝ f z 1‖ ≤ B ∧ ‖fderiv ℝ f z I‖ ≤ B := by
  obtain ⟨M,left⟩ := k.exists_bound_of_continuousOn
    (smooth.clm_apply (continuousOn_const (c := (1:ℂ))))
  obtain ⟨N,right⟩ := k.exists_bound_of_continuousOn
    (smooth.clm_apply (continuousOn_const (c := I)))
  exact ⟨max M N,fun z m => ⟨le_max_of_le_left (left z m),le_max_of_le_right (right z m)⟩⟩

lemma smoothLimit (h : Bornology.IsBounded U) (o : IsOpen U) (b : PositiveBoundary U Γ)
    (d : ContDiff ℝ 1 f) :
    Tendsto (fun r => boundary U r f) (𝓝[>] 0) (𝓝 ((Contour.ofCycle Γ).J f)) := by
  obtain ⟨B,estimate⟩ := partials h.isCompact_closure (d.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨finite,eq⟩ := Green.oneCoefficient o h b d.continuous.continuousOn d.contDiffOn
    (fun _ m => estimate _ (subset_closure m))
  rw [eq]
  apply (areaLimit h o finite).congr'
  filter_upwards [self_mem_nhdsWithin] with r j
  exact (green h j d.contDiffOn o).symm

/-- The uniform edge bound permits passing from smooth functions
to arbitrary continuous data on the closure of U. -/
lemma integralLimit (h : Bornology.IsBounded U) (o : IsOpen U) (b : PositiveBoundary U Γ)
    (cf : ContinuousOn f (closure U)) :
    Tendsto (fun r => boundary U r f) (𝓝[>] 0) (𝓝 ((Contour.ofCycle Γ).J f)) := by
  let A := Contour.ofCycle Γ
  obtain ⟨L,_,estimate⟩ := A.estimate
  have disks : JordanGreen.SmallCover (frontier U) := by rw [← b.trace];exact Pompeiu.cycleCover Γ
  obtain ⟨C,_,covers⟩ := disks
  have trace : A.K ⊆ closure U := b.trace.subset.trans frontier_subset_closure
  apply Metric.tendsto_nhds.mpr
  intro δ positive
  obtain ⟨ε,pos,small⟩ := exists_pos_mul_lt (half_pos positive) (484*C+L)
  obtain ⟨g,d,close⟩ := approximate h cf pos
  have error := estimate (fun z => f z - g z) ε pos.le fun z m => close z (trace m)
  rw [A.sub (cf.mono trace) d.continuous.continuousOn,← dist_eq_norm_sub] at error
  filter_upwards [Ioo_mem_nhdsGT one_pos,
    Metric.tendsto_nhds.mp (smoothLimit h o b d) _ (half_pos positive)] with r j good
  obtain ⟨centers,cost,_,cover⟩ := covers r j.1 j.2.le
  have edge := uniformBound h j.1 centers cover cost pos.le (cf.mono subset_closure)
    d.continuous.continuousOn (fun x m => close x (subset_closure m))
  rw [← dist_eq_norm_sub] at edge
  change dist (boundary U r g) (A.J g) < δ/2 at good
  change dist (boundary U r f) (A.J f) < δ
  linarith [dist_triangle (boundary U r f) (boundary U r g) (A.J f),
    dist_triangle (boundary U r g) (A.J g) (A.J f),dist_comm (A.J f) (A.J g)]

end InnerMesh
end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
