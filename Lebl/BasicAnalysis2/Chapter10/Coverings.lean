import Lebl.BasicAnalysis2.Chapter10.Change
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set Filter MeasureTheory Metric Bornology
open scoped Classical Topology
variable {ι : Type} [Fintype ι] {s u : Set (X ι)}

theorem p115_l40 (u : Set (X ι)) {m : ℝ} (h : 0 < m) :
    IsCompact {x ∈ u | ‖x‖ ≤ m ∧ ∀ y ∉ u, 1/m ≤ dist x y} := by
  have e : {x ∈ u | ‖x‖ ≤ m ∧ ∀ y ∉ u, 1/m ≤ dist x y} =
      closedBall 0 m ∩ ⋂ y ∈ uᶜ, {x | 1/m ≤ dist x y} := by
    ext x
    simp only [mem_inter_iff,mem_closedBall,dist_zero_right,mem_iInter,mem_compl_iff,mem_setOf]
    refine ⟨And.right,fun k => ⟨?_,k⟩⟩
    by_contra z
    exact (one_div_pos.mpr h).not_ge (by simpa using k.2 x z)
  rw [e]
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))
abbrev CompactInnerLayer := @p115_l40 -- 115:39-40 The bounded layer with a fixed positive distance to every exterior point is compact.

theorem p115_l35 (s u : Set (X ι)) (k : s ⊆ u) :
    IsCompact (u ∩ closure s) ↔ ∃ t, IsCompact t ∧ s ⊆ t ∧ t ⊆ u := by
  refine ⟨fun h => ⟨_,h,subset_inter k subset_closure,inter_subset_left⟩,?_⟩
  rintro ⟨t,c,p,q⟩
  have r := closure_minimal p c.isClosed
  rw [inter_eq_self_of_subset_right (r.trans q)]
  exact c.of_isClosed_subset isClosed_closure r
abbrev RelativeCompactness := @p115_l35 -- 115:34-36 Compactness of the relative closure is equivalent to containment in a compact subset of the domain.

theorem exercise_10_3_9 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {q : ℝ} (h : 0 < q) :
    ∃ F : Finset E, ∀ x : E, ∀ r : ℝ, 0 < r →
    ball x r ⊆ ⋃ y ∈ F, ball (x + r • y) (q*r) := by
  obtain ⟨F,_,k⟩ := (isCompact_closedBall (0:E) 1).elim_nhds_subcover
    (fun y => ball y q) (fun y _ => ball_mem_nhds y h)
  refine ⟨F,fun x r hr z hz => ?_⟩
  let w := r⁻¹ • (z-x)
  have d : w ∈ closedBall 0 1 := by
    unfold w
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one,← dist_eq_norm]
    exact (mem_ball.mp hz).le
  obtain ⟨y,hy,m⟩ := mem_iUnion₂.mp (k d)
  refine mem_iUnion₂.mpr ⟨y,hy,?_⟩
  rw [mem_ball,dist_eq_norm,show z-(x+r • y) = r • (w-y) by
    rw [smul_sub,show r • w = z-x by unfold w; rw [smul_inv_smul₀ hr.ne']]; abel,
    norm_smul,Real.norm_eq_abs,abs_of_pos hr,← dist_eq_norm,mul_comm q]
  exact mul_lt_mul_of_pos_left (mem_ball.mp m) hr
abbrev UniformBallCover := @exercise_10_3_9 -- 115:53-55 Normalize by the radius: one finite family of centers works at every scale for fixed delta over radius.

theorem exercise_10_3_8 (a b : X ι) (k : a ≤ b) {ε : ℝ} (h : 0 < ε) :
    ∃ (n : ι → ℕ) (s : ℝ) (l : (∀ i, Fin (n i)) → X ι), 0 < s ∧
      Icc a b ⊆ ⋃ j, OpenBox (l j) (fun i => l j i + s) ∧
      (∑ _j : ∀ i, Fin (n i), s^Fintype.card ι) ≤ BoxVolume a b + ε := by
  let B := fun t : ℝ => ∏ i, ((b i-a i+t)*(1+2*t))
  have z : B 0 < BoxVolume a b + ε := by simpa [B,BoxVolume,p091_l17]
  have c : Continuous B := by unfold B; fun_prop
  obtain ⟨t,d,w⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    ((c.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (gt_mem_nhds z))).exists
  change 0 < t at d
  let n := fun i => ⌊(b i-a i)/t⌋₊ + 1
  let l := fun (j : ∀ i, Fin (n i)) i => a i + (j i).val*t-t^2
  refine ⟨n,t+2*t^2,l,by positivity,?_,?_⟩
  · intro x hx
    let j : ∀ i, Fin (n i) := fun i =>
      ⟨⌊(x i-a i)/t⌋₊,Nat.lt_succ_of_le (Nat.floor_mono
        (div_le_div_of_nonneg_right (sub_le_sub_right (hx.2 i) _) d.le))⟩
    refine mem_iUnion.mpr ⟨j,fun i _ => ?_⟩
    have v := (le_div_iff₀ d).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (hx.1 i)) d.le))
    have u := (div_lt_iff₀ d).mp (Nat.lt_floor_add_one ((x i-a i)/t))
    change l j i < x i ∧ x i < l j i + (t+2*t^2)
    unfold l j
    constructor <;> nlinarith [sq_pos_of_pos d]
  have e : (∑ _j : ∀ i, Fin (n i), (t+2*t^2)^Fintype.card ι) =
      ∏ i, ((n i:ℝ)*(t+2*t^2)) := by
    simp [Finset.prod_mul_distrib,Fintype.card_pi]
  rw [e]
  apply le_trans _ (show B t < BoxVolume a b + ε from w).le
  apply Finset.prod_le_prod
  · intros; positivity
  intro i _
  have v := (le_div_iff₀ d).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (k i)) d.le))
  unfold n
  push_cast
  linarith [mul_le_mul_of_nonneg_right v (show 0 ≤ 1+2*t by positivity)]
abbrev AlmostExactOpenCubes := @exercise_10_3_8 -- 115:47-52 Add a quadratic margin to each equal mesh cube. The product cost converges to the box volume even for flat boxes.

lemma neighborhoodBoxes (c : IsCompact s) (o : IsOpen u) (k : s ⊆ u) :
    ∃ (F : Finset (X ι)) (r : ℝ), 0 < r ∧ s ⊆ ⋃ x ∈ F, ball x r ∧
      ∀ x ∈ F, closedBall x r ⊆ u := by
  obtain ⟨δ,h,b⟩ := c.exists_thickening_subset_open o k
  obtain ⟨F,q,w⟩ := c.elim_nhds_subcover (fun x => ball x (δ/2))
    (fun x _ => ball_mem_nhds x (half_pos h))
  refine ⟨F,δ/2,half_pos h,w,fun x hx y hy => b ?_⟩
  exact mem_thickening_iff.mpr ⟨x,q x hx,(mem_closedBall.mp hy).trans_lt (half_lt_self h)⟩

lemma finiteJordan {α : Type} (F : Finset α) (v : α → Set (X ι)) (h : ∀ i, Jordan (v i)) :
    Jordan (⋃ i ∈ F, v i) := by
  induction F using Finset.induction_on with
  | empty => simpa using (fromBoundary (ι := ι) isBounded_empty (by simp))
  | insert a F _ ih => simpa using joinJordan (h a) ih

theorem exercise_10_5_6 (c : IsCompact s) (o : IsOpen u) (k : s ⊆ u) :
    ∃ t, IsCompact t ∧ Jordan t ∧ s ⊆ interior t ∧ t ⊆ u := by
  obtain ⟨F,r,h,a,b⟩ := neighborhoodBoxes c o k
  refine ⟨⋃ x ∈ F, closedBall x r,F.isCompact_biUnion (fun _ _ => isCompact_closedBall _ _),
    finiteJordan F _ (fun x => exercise_10_5_2 isBounded_closedBall (convex_closedBall x r)),
    a.trans ?_,iUnion₂_subset b⟩
  exact iUnion₂_subset fun x hx => interior_maximal
    (fun _ hy => mem_iUnion₂.mpr ⟨x,hx,ball_subset_closedBall hy⟩) isOpen_ball
abbrev CompactJordanBuffer := @exercise_10_5_6 -- 127:49-50 A finite union of closed cubes gives a compact Jordan neighborhood inside the open set.

lemma separatedBlocks (a b : X ι) (P : Grid ι) {d e : Code P} (ne : d ≠ e) :
    Disjoint (interior (Block (Icc a b) P d)) (interior (Block (Icc a b) P e)) := by
  obtain ⟨w,h⟩ := Function.ne_iff.mp ne
  rw [disjoint_iff_inter_eq_empty]
  by_contra z
  apply (isOpen_interior.inter isOpen_interior).measure_ne_zero volume (nonempty_iff_ne_empty.mpr z)
  apply measure_mono_null _ (Measure.pi_hyperplane (fun _ : ι => volume) w.val.1 w.val.2)
  intro x hx
  have p := (interior_subset hx.1).2 w
  have q := (interior_subset hx.2).2 w
  change x w.val.1 = w.val.2
  cases hd : d w <;> cases he : e w <;> simp [half,hd,he] at h p q <;> linarith

theorem exercise_10_7_2 (c : IsCompact s) (o : IsOpen u) (k : s ⊆ u) :
    ∃ F : Finset (Set (X ι)), s ⊆ ⋃ t ∈ F, t ∧
      (∀ t ∈ F, ClosedRectangle t ∧ t ⊆ u) ∧
      ∀ t ∈ F, ∀ v ∈ F, t ≠ v → Disjoint (interior t) (interior v) := by
  obtain ⟨F,r,h,a,b⟩ := neighborhoodBoxes c o k
  obtain ⟨l,m,v⟩ := enclose c.isBounded
  let P : Grid ι := (F ×ˢ Finset.univ).biUnion fun p =>
    {(p.2,p.1 p.2-r),(p.2,p.1 p.2+r)}
  let B := Block (Icc l m) P
  let T := Finset.univ.filter fun d => (B d ∩ s).Nonempty
  refine ⟨T.image B,fun x hx => mem_iUnion₂.mpr
    ⟨B (code P x),Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,x,inCell P (v hx),hx⟩),inCell P (v hx)⟩,?_,?_⟩
  · intro t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨x,p,q⟩ := (Finset.mem_filter.mp hd).2
    obtain ⟨y,hy,w⟩ := mem_iUnion₂.mp (a q)
    obtain ⟨l',m',e,_⟩ := p092_l45 l m P d
    refine ⟨⟨l',m',le_trans (show l' ≤ x from (show x ∈ Icc l' m' by rwa [← e]).1)
      (show x ∈ Icc l' m' by rwa [← e]).2,e⟩,fun z hz => b y hy ?_⟩
    rw [mem_closedBall,dist_pi_le_iff h.le]
    intro i
    have k := (dist_pi_lt_iff h).mp (mem_ball.mp w) i
    rw [Real.dist_eq,abs_lt] at k
    let L : ↥P := ⟨(i,y i-r),Finset.mem_biUnion.mpr ⟨(y,i),by simp [hy],by simp⟩⟩
    let H : ↥P := ⟨(i,y i+r),Finset.mem_biUnion.mpr ⟨(y,i),by simp [hy],by simp⟩⟩
    have xl := p.2 L
    have xh := p.2 H
    have zl := hz.2 L
    have zh := hz.2 H
    rw [Real.dist_eq,abs_le]
    cases ld : d L <;> cases hd : d H <;>
      simp only [half,ld,hd,Bool.false_eq_true,if_true,if_false,L,H] at xl xh zl zh <;>
      constructor <;> linarith
  intro t ht z hz ne
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hz
  exact separatedBlocks l m P (fun h => ne (congrArg B h))
abbrev InteriorDisjointCover := @exercise_10_7_2 -- 137:135-139 Cut a containing box by all the faces of a finite neighborhood cover and retain the blocks meeting the compactum.

theorem exercise_10_7_4 {a b : X ι} {δ : ℝ} (p : 0 < δ) (d : ∀ i, δ ≤ b i - a i) :
    ∃ (n : ι → ℕ) (x : ι → ℕ → ℝ), ∀ i, 0 < n i ∧ x i 0 = a i ∧ x i (n i) = b i ∧
      ∀ j < n i, δ/2 ≤ x i (j+1)-x i j ∧ x i (j+1)-x i j ≤ δ := by
  let n := fun i => ⌈(b i-a i)/δ⌉₊
  refine ⟨n,fun i j => a i + j*((b i-a i)/n i),fun i => ?_⟩
  have e := p.trans_le (d i)
  have l : 0 < n i := Nat.ceil_pos.mpr (div_pos e p)
  have h : 0 < (n i : ℝ) := by exact_mod_cast l
  refine ⟨l,by simp,by field_simp; ring,fun j _ => ?_⟩
  push_cast
  rw [show a i + (j+1:ℝ)*((b i-a i)/n i) - (a i+j*((b i-a i)/n i)) =
    (b i-a i)/n i by ring]
  have u := (div_le_iff₀ p).mp (Nat.le_ceil ((b i-a i)/δ))
  have v : (n i : ℝ) < (b i-a i)/δ + 1 := Nat.ceil_lt_add_one (div_nonneg e.le p.le)
  have w := (lt_div_iff₀ p).mp (show (n i : ℝ)-1 < (b i-a i)/δ by linarith)
  rw [le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> nlinarith [d i,show b i-a i ≤ (n i:ℝ)*δ from u]
abbrev ComparableSidePartition := @exercise_10_7_4 -- 138:3-6 With delta no larger than any side, divide each axis into the ceiling of its length over delta equal parts.

theorem p135_l122 (a b : X ι) {ε δ : ℝ} (h : a ≤ b) (e : 0 ≤ ε) (d : 0 ≤ δ)
    (k : ∀ i, δ ≤ 2*Real.sqrt (Fintype.card ι)*(b i-a i)) :
    (∏ i, (b i-a i + 2*δ*ε)) ≤ BoxVolume a b *
      (1+4*Real.sqrt (Fintype.card ι)*ε)^Fintype.card ι := by
  have m : (1+4*Real.sqrt (Fintype.card ι)*ε)^Fintype.card ι =
      ∏ _i : ι, (1+4*Real.sqrt (Fintype.card ι)*ε) := by simp
  rw [BoxVolume,p091_l17,m,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _; exact add_nonneg (sub_nonneg.mpr (h i)) (by positivity)
  intro i _
  linarith [mul_le_mul_of_nonneg_right (k i) e]
abbrev ExpandedVolumeEstimate := @p135_l122 -- 135:122-146 Control the product of the padded lengths by the dimension-dependent expansion factor.

theorem exercise_10_7_5 {g : X ι → X ι} {f : X ι → ℝ} (r : Boxed f)
    (c : IsCompact s) (o : IsOpen u) (k : s ⊆ u) (d : ContDiffOn ℝ 1 g u)
    (i : InjOn g u) (h : g '' s = tsupport f) (z : ∀ x ∈ s, Jac g x ≠ 0) :
    let w := u.indicator (fun x => f (g x)*|Jac g x|)
    Boxed w ∧ Whole w = Whole f := by
  intro w
  have op : IsOpen {x ∈ u | Jac g x ≠ 0} :=
    (jacCont o d).isOpen_inter_preimage o isClosed_singleton.isOpen_compl
  obtain ⟨t,ct,j,a,b⟩ := exercise_10_5_6 c op (fun x hx => ⟨k hx,z x hx⟩)
  have tu : t ⊆ u := fun _ hx => (b hx).1
  have st := a.trans interior_subset
  have jt := (proposition_10_5_9 o tu ct j d (fun _ hx => (b hx).2)).2
  have supp : tsupport f ⊆ g '' t := by rw [← h]; exact image_mono st
  have eq : (g '' t).indicator f = f := by
    funext x
    by_cases p : x ∈ g '' t
    · exact indicator_of_mem p _
    exact (indicator_of_notMem p _).trans (image_eq_zero_of_notMem_tsupport
      (fun v => p (supp v))).symm
  obtain ⟨l,m,e,p⟩ := r
  obtain ⟨A,B,v⟩ := enclose (boundedJordan jt)
  have reg : OnRegion (g '' t) f := ⟨A,B,v,by rw [eq]; exact
    (exercise_10_1_9 p e isCompact_Icc (supp.trans v)).1⟩
  obtain ⟨_,⟨L,M,n,q⟩,value⟩ := theorem_10_7_2 o tu ct j d i (fun _ hx => (b hx).2) reg
  have ew : w = t.indicator (fun x => f (g x)*|Jac g x|) := by
    funext x
    by_cases hx : x ∈ t
    · simp [w,hx,tu hx]
    by_cases xu : x ∈ u
    · have l : g x ∉ tsupport f := by
        rw [← h]
        rintro ⟨y,hy,ey⟩
        exact hx ((i (k hy) xu ey) ▸ st hy)
      simp [w,hx,xu,image_eq_zero_of_notMem_tsupport l]
    simp [w,hx,xu]
  rw [ew]
  refine ⟨⟨L,M,supportBox n _,q⟩,?_⟩
  simpa only [RegionInt,p125_l03,eq] using value
abbrev CompactSupportSubstitution := @exercise_10_7_5 -- 138:7-20 Enclose the compact preimage in a nonsingular Jordan buffer; use the stipulated zero Jacobian off the injective neighborhood.

end Lebl.BasicAnalysis2.Chapter10
