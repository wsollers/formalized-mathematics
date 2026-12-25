import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.MeshIntegrals

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Filter Metric Complex MeasureTheory Chapter00 Chapter04
open scoped Topology Interval
namespace InnerMesh
variable {U : Set ℂ} {r : ℝ} {i j : Node} {z : ℂ}

lemma closureBox (hr : 0 < r) (i : Node) : closure (interior (box r i)) = box r i := by
  simp only [box,interior_reProdIm,interior_Icc,closure_reProdIm,
    closure_Ioo (order hr _).ne]

lemma filledClosure (hr : 0 < r) : closure (region U r) = filled U r := by
  have closed : IsClosed (filled U r) :=
    (selected U r).finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc.reProdIm isClosed_Icc
  apply Subset.antisymm (closure_minimal interior_subset closed)
  refine iUnion₂_subset fun i j => ?_
  rw [← closureBox hr i]
  exact closure_mono (interior_mono (subset_iUnion₂ (s := fun i _ => box r i) i j))

lemma sameArea (U : Set ℂ) (r : ℝ) : region U r =ᵐ[volume] tiles U r := by
  have good (i : Node) : ∀ᵐ z : ℂ, z ∈ box r i → z ∈ interior (box r i) := by
    have eq : interior (box r i) =ᵐ[volume] box r i := by
      rw [box,interior_reProdIm,interior_Icc,interior_Icc]
      apply volume_preserving_equiv_real_prod.quasiMeasurePreserving.preimage_ae_eq
        (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)
    exact eq.mono fun _ e => Eq.mpr e
  have inter (i) : interior (box r i) ⊆ cell r i := by
    rw [box,interior_reProdIm,interior_Icc,interior_Icc]
    exact fun _ j => ⟨Ioo_subset_Ioc_self j.1,Ioo_subset_Ioc_self j.2⟩
  filter_upwards [ae_all_iff.mpr good] with z m
  apply propext
  constructor
  · intro h
    obtain ⟨i,j,b⟩ := mem_iUnion₂.mp (show z ∈ filled U r from interior_subset h)
    exact mem_iUnion₂.mpr ⟨i,j,inter i (m i b)⟩
  intro h
  obtain ⟨i,j,b⟩ := mem_iUnion₂.mp h
  apply interior_mono _ (m i (cellSubset r i b))
  exact fun _ t => mem_iUnion₂.mpr ⟨i,j,t⟩

lemma adjacent (hr : 0 < r) {i j : ℤ} {x : ℝ}
    (u : x ∈ Icc (lo r i) (hi r i)) (v : x ∈ Icc (lo r j) (hi r j)) :
    i-1 ≤ j ∧ j ≤ i+1 := by
  have le {k l : ℤ} (m : lo r k ≤ hi r l) : k ≤ l+1 := by
    exact_mod_cast (le_of_mul_le_mul_right m hr : (k : ℝ) ≤ ((l+1:ℤ):ℝ))
  have one := le (u.1.trans v.2)
  exact ⟨by omega,le (v.1.trans u.2)⟩

lemma outsideBox (hr : 0 < r) (j : i ∉ selected U r) :
    box r i ⊆ closure (region U r)ᶜ := by
  have unique {k l : ℤ} {x : ℝ} (u : x ∈ Ioo (lo r k) (hi r k))
      (v : x ∈ Icc (lo r l) (hi r l)) : k = l := by
    have lt {k l : ℤ} (h : k < l) : hi r k ≤ lo r l :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show k+1 ≤ l by omega)) hr.le
    exact le_antisymm (le_of_not_gt fun h => (not_lt.mpr (lt h)) (u.1.trans_le v.2))
      (le_of_not_gt fun h => (not_lt.mpr (lt h)) (v.1.trans_lt u.2))
  rw [← closureBox hr i]
  apply closure_mono
  intro z m b
  rw [box,interior_reProdIm,interior_Icc,interior_Icc] at m
  obtain ⟨l,t,f⟩ := mem_iUnion₂.mp (show z ∈ filled U r from interior_subset b)
  have e : i = l := Prod.ext (unique m.1 f.1) (unique m.2 f.2)
  exact j (e.symm ▸ t)

lemma omitted (hr : 0 < r) (h : z ∈ frontier (region U r)) :
    ∃ j ∉ selected U r, z ∈ box r j := by
  let S := nodes (ball z (1+4*r)) r \ (selected U r : Set Node)
  have fin : S.Finite := (finite isBounded_ball hr).sdiff
  let W := ⋃ j ∈ S, box r j
  have closed : IsClosed W := fin.isClosed_biUnion fun _ _ => isClosed_Icc.reProdIm isClosed_Icc
  suffices z ∈ W by
    obtain ⟨j,t,f⟩ := mem_iUnion₂.mp this
    exact ⟨j,t.2,f⟩
  by_contra miss
  apply h.2
  rw [region,interior_interior,mem_interior_iff_mem_nhds]
  filter_upwards [closed.isOpen_compl.eventually_mem miss,ball_mem_nhds z one_pos] with w outside near
  obtain ⟨i,m⟩ := covers hr w
  have b := cellSubset _ _ m
  have fit : box r i ⊆ ball z (1+4*r) := by
    intro v u
    rw [mem_ball]
    linarith [close b,close u,dist_comm w (base r i),dist_triangle v (base r i) w,
      dist_triangle v w z,mem_ball.mp near]
  refine mem_iUnion₂.mpr ⟨i,?_,b⟩
  by_contra bad
  exact outside (mem_iUnion₂.mpr ⟨i,⟨fit,bad⟩,b⟩)

def direction (d : Node) := d = east ∨ d = -east ∨ d = north ∨ d = -north

/-- A point lies on the frontier precisely when it lies on an exposed
side. At a corner with only a diagonal missing, use either intermediate
square to find the change from selected to omitted. -/
lemma frontierEdges (hr : 0 < r) :
    frontier (region U r) =
      {z | ∃ d, direction d ∧ ∃ i ∈ exposed U r d, z ∈ box r i ∩ box r (i+d)} := by
  ext z
  constructor
  · intro h
    obtain ⟨j,miss,b⟩ := omitted hr h
    have zIn := h.1
    rw [filledClosure hr] at zIn
    obtain ⟨i,hit,a⟩ := mem_iUnion₂.mp zIn
    let l := (j.1,i.2)
    have between : z ∈ box r l := ⟨b.1,a.2⟩
    by_cases chosen : l ∈ selected U r
    · have ne : i.2 ≠ j.2 := fun e => miss ((show l = j by simp [l,e]) ▸ chosen)
      have le := adjacent hr a.2 b.2
      refine ⟨j-l,?_,l,Finset.mem_filter.mpr ⟨chosen,by simpa using miss⟩,between,by simpa using b⟩
      refine Or.inr (Or.inr ?_)
      rcases lt_or_gt_of_ne ne with lt|lt
      · left;ext <;> simp [north,l]; omega
      right;ext <;> simp [north,l]; omega
    have ne : i.1 ≠ j.1 := fun e => chosen ((show i = l by simp [l,← e]) ▸ hit)
    have le := adjacent hr a.1 b.1
    refine ⟨l-i,?_,i,Finset.mem_filter.mpr ⟨hit,by simpa using chosen⟩,a,by simpa using between⟩
    rcases lt_or_gt_of_ne ne with lt|lt
    · left;ext <;> simp [east,l]; omega
    right;left;ext <;> simp [east,l]; omega
  rintro ⟨d,_,i,m,a,b⟩
  obtain ⟨j,out⟩ := Finset.mem_filter.mp m
  rw [frontier_eq_closure_inter_closure,filledClosure hr]
  exact ⟨mem_iUnion₂.mpr ⟨i,j,a⟩,outsideBox hr out b⟩

lemma innerGreen (h : Bornology.IsBounded U) (hr : 0 < r)
    {f : ℂ → ℂ} (smooth : ContDiffOn ℝ 1 f U) (o : IsOpen U) :
    boundary U r f = ∫ z in region U r, 2*I * Dbar f z :=
  (green h hr smooth o).trans (setIntegral_congr_set (sameArea U r).symm)

lemma boundedPartials (h : Bornology.IsBounded U) (hr : 0 < r)
    {f : ℂ → ℂ} (smooth : ContDiffOn ℝ 1 f U) (o : IsOpen U) :
    ∃ B, ∀ z ∈ closure (region U r), ‖fderiv ℝ f z 1‖ ≤ B ∧ ‖fderiv ℝ f z I‖ ≤ B := by
  obtain ⟨k,sub⟩ := compactInside h hr
  exact partials k ((smooth.continuousOn_fderiv_of_isOpen o le_rfl).mono sub)

/-- The mesh integral depends only on the values on the frontier,
including when the data have a pole in the interior. -/
lemma traceOnly (hr : 0 < r) {f g : ℂ → ℂ} (eq : EqOn f g (frontier (region U r))) :
    boundary U r f = boundary U r g := by
  have shared (i d : Node) (side : direction d) (edge : i ∈ exposed U r d)
      {w : ℂ} (a : w ∈ box r i) (b : w ∈ box r (i+d)) : f w = g w :=
    eq ((frontierEdges hr).symm.subset ⟨d,side,i,edge,a,b⟩)
  have low (i : ℤ) : lo r i ∈ Icc (lo r i) (hi r i) := ⟨le_rfl,(order hr i).le⟩
  have high (i : ℤ) : hi r i ∈ Icc (lo r i) (hi r i) := ⟨(order hr i).le,le_rfl⟩
  have before (i : ℤ) : lo r i ∈ Icc (lo r (i + -1)) (hi r (i + -1)) := by
    simpa [hi] using high (i + -1)
  rw [boundaryEdges,boundaryEdges]
  have lower (i) (edge : i ∈ exposed U r (-north)) : horizontal r f i = horizontal r g i := by
    apply intervalIntegral.integral_congr
    intro x m
    rw [uIcc_of_le (order hr _).le] at m
    apply shared i (-north) (Or.inr (Or.inr (Or.inr rfl))) edge
    · simpa [box,mem_reProdIm] using And.intro m (low i.2)
    simpa [box,mem_reProdIm,north] using And.intro m (before i.2)
  have upper (i) (edge : i ∈ exposed U r north) :
      horizontal r f (i+north) = horizontal r g (i+north) := by
    apply intervalIntegral.integral_congr
    intro x m
    rw [uIcc_of_le (order hr _).le] at m
    apply shared i north (Or.inr (Or.inr (Or.inl rfl))) edge
    · simpa [box,mem_reProdIm,north,hi] using And.intro m (high i.2)
    simpa [box,mem_reProdIm] using And.intro m (low (i+north).2)
  have left (i) (edge : i ∈ exposed U r (-east)) : vertical r f i = vertical r g i := by
    unfold vertical
    apply congrArg (I * ·)
    apply intervalIntegral.integral_congr
    intro x m
    rw [uIcc_of_le (order hr _).le] at m
    apply shared i (-east) (Or.inr (Or.inl rfl)) edge
    · simpa [box,mem_reProdIm] using And.intro (low i.1) m
    simpa [box,mem_reProdIm,east] using And.intro (before i.1) m
  have right (i) (edge : i ∈ exposed U r east) :
      vertical r f (i+east) = vertical r g (i+east) := by
    unfold vertical
    apply congrArg (I * ·)
    apply intervalIntegral.integral_congr
    intro x m
    rw [uIcc_of_le (order hr _).le] at m
    apply shared i east (Or.inl rfl) edge
    · simpa [box,mem_reProdIm,east,hi] using And.intro (high i.1) m
    simpa [box,mem_reProdIm] using And.intro (low (i+east).1) m
  exact congrArg₂ (· - ·)
    (congrArg₂ (· - ·) (Finset.sum_congr rfl lower) (Finset.sum_congr rfl upper))
    (congrArg₂ (· - ·) (Finset.sum_congr rfl left) (Finset.sum_congr rfl right))

/-- The Cauchy kernel can have a pole at the evaluation point.
Extend continuously across a small interior disc after deleting it.
All sufficiently fine polygonal frontiers avoid that disc. -/
lemma kernelLimit (h : Bornology.IsBounded U) (o : IsOpen U)
    {Γ : Cycle} (b : PositiveBoundary U Γ) {f : ℂ → ℂ}
    (c : ContinuousOn f (closure U)) (m : z ∈ U) :
    Tendsto (fun r => boundary U r (fun w => f w / (w-z))) (𝓝[>] 0)
      (𝓝 ((Contour.ofCycle Γ).J (fun w => f w / (w-z)))) := by
  obtain ⟨δ,pos,inside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds m)
  let K := closure U \ ball z δ
  have closed : IsClosed K := isClosed_closure.sdiff isOpen_ball
  let q (w) := f w / (w-z)
  have cont : ContinuousOn q K :=
    (c.mono sdiff_subset).div (continuousOn_id.sub continuousOn_const)
      (fun w j => sub_ne_zero.mpr fun eq => j.2 (eq.symm ▸ mem_ball_self pos))
  obtain ⟨H,continuousH,equal⟩ := continuousExtension closed cont
  let A := Contour.ofCycle Γ
  have sub : A.K ⊆ K := by
    rw [show A.K = frontier U from b.trace]
    exact fun _ j => ⟨j.1,fun i => j.2 (o.interior_eq.symm ▸ inside (ball_subset_closedBall i))⟩
  have same : A.J H = A.J q := by
    obtain ⟨L,_,estimate⟩ := A.estimate
    have err := estimate (fun w => H w - q w) 0 le_rfl
      (fun w j => by simp [equal (sub j)])
    rw [A.sub continuousH.continuousOn (cont.mono sub),mul_zero] at err
    exact sub_eq_zero.mp (norm_le_zero_iff.mp err)
  change Tendsto (fun r => boundary U r q) _ (𝓝 (A.J q))
  rw [← same]
  apply (integralLimit h o b continuousH.continuousOn).congr'
  filter_upwards [self_mem_nhdsWithin,exhaust o h (isCompact_closedBall z δ) inside] with r j fit
  refine traceOnly j (equal.mono ?_)
  intro w edge
  refine ⟨subset_closure ((compactInside h j).2 edge.1),fun hit => edge.2 ?_⟩
  rw [region,interior_interior]
  exact fit.2 (ball_subset_closedBall hit)

/-- Apply Green on each inner polygon to a function holomorphic on U.
Its real first derivatives may grow without bound near the original
boundary. On the closed inner polygon they are bounded. -/
lemma vanishing (h : Bornology.IsBounded U) (o : IsOpen U)
    {Γ : Cycle} (b : PositiveBoundary U Γ) {f : ℂ → ℂ} (hol : DiffContOnCl ℂ f U) :
    (Contour.ofCycle Γ).J f = 0 := by
  have smooth : ContDiffOn ℝ 1 f U :=
    (hol.differentiableOn.contDiffOn (n := 1) o).restrict_scalars ℝ
  have zero : ∀ᶠ r : ℝ in 𝓝[>] 0, boundary U r f = 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [innerGreen h hr smooth o]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z member
    have inside := (compactInside h hr).2 (subset_closure member)
    rw [bar_zero (hol.differentiableOn.differentiableAt (o.mem_nhds inside)),mul_zero]
  exact tendsto_nhds_unique (integralLimit h o b hol.continuousOn)
    (tendsto_const_nhds.congr' (zero.mono fun _ e => e.symm))

end InnerMesh

open InnerMesh
variable {U : Set ℂ}

/-- Appendix B, pp. 205–206. Exhaust U from inside by finite unions
of mesh squares with internal sides filled in. The positively oriented
sides of the squares cancel in pairs along every shared side. The
remaining sides are the frontier, even at a vertex where two squares
meet diagonally. Green on the smaller sets and passage to the limit
on continuous traces give the Cauchy formula. -/
theorem p205_l59 (h : Bornology.IsBounded U) (o : IsOpen U)
    {Γ : Cycle} (b : PositiveBoundary U Γ) :
    (∀ r > 0, IsOpen (region U r) ∧ IsCompact (closure (region U r)) ∧
      closure (region U r) ⊆ U ∧
      frontier (region U r) =
        {z | ∃ d, direction d ∧ ∃ i ∈ exposed U r d, z ∈ box r i ∩ box r (i+d)}) ∧
    (∀ K ⊆ U, IsCompact K → ∀ᶠ r in 𝓝[>] (0:ℝ), K ⊆ region U r) ∧
    (∀ f : ℂ → ℂ, ContDiffOn ℝ 1 f U → ∀ r > 0,
      (∃ B, ∀ z ∈ closure (region U r), ‖fderiv ℝ f z 1‖ ≤ B ∧ ‖fderiv ℝ f z I‖ ≤ B) ∧
      boundary U r f = ∫ z in region U r, 2*I * Dbar f z) ∧
    (∀ f : ℂ → ℂ, ContinuousOn f (closure U) →
      Tendsto (fun r => boundary U r f) (𝓝[>] 0) (𝓝 ((Contour.ofCycle Γ).J f))) ∧
    (∀ f : ℂ → ℂ, ContinuousOn f (closure U) → ∀ z ∈ U,
      Tendsto (fun r => boundary U r (fun w => f w / (w-z))) (𝓝[>] 0)
        (𝓝 ((Contour.ofCycle Γ).J (fun w => f w / (w-z))))) ∧
    ∀ f : ℂ → ℂ, DiffContOnCl ℂ f U → ∀ z ∈ U,
      f z = period⁻¹ * (Contour.ofCycle Γ).J (fun w => f w / (w-z)) := by
  refine ⟨fun r hr => ⟨isOpen_interior,(compactInside h hr).1,(compactInside h hr).2,
    frontierEdges hr⟩,fun K sub k => (exhaust o h k sub).mono fun _ m => m.2,
    fun _ smooth _ hr => ⟨boundedPartials h hr smooth o,innerGreen h hr smooth o⟩,
    fun _ cf => integralLimit h o b cf,fun _ cf _ m => kernelLimit h o b cf m,?_⟩
  have index (z) (m : z ∈ U) : (Contour.ofCycle Γ).index z = 1 :=
    (Contour.index_cycle Γ z).trans (b.inside z m)
  exact (p206_l43 (Contour.ofCycle Γ) o b.trace.subset index).mp fun _ hol =>
    vanishing h o b hol

abbrev InnerPolygonApproximation := @p205_l59

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
