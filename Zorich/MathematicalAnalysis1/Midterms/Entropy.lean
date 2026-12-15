import Zorich.MathematicalAnalysis1.Chapter07.Distance
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace Zorich.MathematicalAnalysis1.Midterms
noncomputable section
open Metric MeasureTheory Set Filter Topology Real Chapter07

-- 569:10-12 If witnesses only have to lie in the ambient set, even the empty candidate passes.
theorem midterm_3_9_obstruction :
    (∀ x ∈ ({0} : Set ℝ), ∃ y ∈ ({0} : Set ℝ), dist x y < 1) ∧
    ¬ ({0} : Set ℝ) ⊆ ⋃ y ∈ (∅ : Finset ℝ), ball y 1 := by simp
abbrev EmptyCandidateGrid := @midterm_3_9_obstruction

-- 569:10-12 Strict internal nets. Take the least cardinality only when a finite net exists.
def midterm_3_9_grid {E : Type*} [MetricSpace E] (S : Set E) (ε : ℝ) (F : Finset E) :=
  (↑F : Set E) ⊆ S ∧ S ⊆ ⋃ x ∈ F, ball x ε
abbrev StrictInternalGrid := @midterm_3_9_grid

def netSize {E : Type*} [MetricSpace E] (S : Set E) (ε : ℝ) :=
  sInf {n : ℕ | ∃ F, midterm_3_9_grid S ε F ∧ F.card = n}

-- 569:11-13 For any finitely coverable set the infimum is attained and minimal.
theorem midterm_3_9_min {E : Type*} [MetricSpace E] {S : Set E} {ε : ℝ}
    (h : ∃ F, midterm_3_9_grid S ε F) :
    (∃ F, midterm_3_9_grid S ε F ∧ F.card = netSize S ε) ∧
    ∀ F, midterm_3_9_grid S ε F → netSize S ε ≤ F.card := by
  obtain ⟨F,k⟩ := h
  exact ⟨Nat.sInf_mem (s := {n : ℕ | ∃ G, midterm_3_9_grid S ε G ∧ G.card = n}) ⟨F.card,F,k,rfl⟩,fun G l => Nat.sInf_le ⟨G,l,rfl⟩⟩
abbrev LeastStrictGridSize := @midterm_3_9_min

def packing {E : Type*} [MetricSpace E] (S : Set E) (ε : ℝ) (F : Finset E) :=
  (↑F : Set E) ⊆ S ∧ (↑F : Set E).Pairwise (fun x y => ε ≤ dist x y)

private lemma boundedPacking {E : Type*} [MetricSpace E] {S : Set E} {ε B : ℝ}
    (pε : 0 < ε)
    (bound : ∀ F, packing S ε F → (F.card : ℝ) ≤ B) :
    (∃ F, midterm_3_9_grid S ε F ∧ F.card = netSize S ε) ∧ (netSize S ε:ℝ) ≤ B := by
  classical
  have p : ∃ F, packing S ε F ∧ midterm_3_9_grid S ε F := by
    by_contra! h
    have ex (n : ℕ) : ∃ F, packing S ε F ∧ F.card = n := by
      induction n with
      | zero => exact ⟨∅,by simp [packing],rfl⟩
      | succ n ih =>
        obtain ⟨F,k,e⟩ := ih
        have a : ¬ S ⊆ ⋃ x ∈ F, ball x ε := fun l => h F k ⟨k.1,l⟩
        obtain ⟨x,hx,q⟩ := not_subset.mp a
        have d (y) (hy : y ∈ F) : ε ≤ dist x y :=
          le_of_not_gt fun t => q (mem_iUnion₂.mpr ⟨y,hy,t⟩)
        by_cases j : x ∈ F
        · have l : ε ≤ 0 := by simpa using d x j
          exact (pε.not_ge l).elim
        refine ⟨insert x F,⟨by simpa using insert_subset hx k.1,?_⟩,by simp [j,e]⟩
        rw [Finset.coe_insert]
        intro u hu v hv ne
        rcases hu with rfl|hu <;> rcases hv with rfl|hv
        · exact (ne rfl).elim
        · exact d _ hv
        · rw [dist_comm]; exact d _ hu
        · exact k.2 hu hv ne
    obtain ⟨n,hn⟩ := exists_nat_gt B
    obtain ⟨F,hF,e⟩ := ex n
    exact hn.not_ge (e ▸ bound _ hF)
  obtain ⟨F,k,h⟩ := p
  obtain ⟨a,b⟩ := midterm_3_9_min ⟨F,h⟩
  exact ⟨a,(Nat.cast_le.mpr (b F h)).trans (bound F k)⟩

private lemma disjointPacking {E : Type*} [MetricSpace E] {S : Set E} {ε : ℝ}
    {F : Finset E} (p : packing S ε F) :
    (↑F : Set E).PairwiseDisjoint (fun x => ball x (ε/2)) := by
  intro x hx y hy h
  exact disjoint_left.mpr fun z a b => by
    have l := p.2 hx hy h
    rw [mem_ball,dist_comm] at a
    rw [mem_ball] at b
    linarith [dist_triangle x z y]

private lemma ballVolume {n : ℕ} (x : Point n) {r : ℝ} (p : 0 < r) :
    volume.real (ball x r) = r^n*volume.real (ball (0:Point n) 1) := by
  rw [Measure.real,Measure.addHaar_ball_of_pos _ _ p,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [Point,p429_l27,Measure.real]

-- 569:12-14 A region between balls has rⁿ ≤ N εⁿ ≤ (2R+1)ⁿ. No measurability of the region is required.
theorem midterm_3_9_region {n : ℕ} {S : Set (Point n)} {x y : Point n} {r R ε : ℝ}
    (hr : 0 < r) (hR : 0 < R) (l : ball x r ⊆ S) (u : S ⊆ ball y R)
    (p : 0 < ε) (q : ε < 1) :
    r^n ≤ (netSize S ε:ℝ)*ε^n ∧ (netSize S ε:ℝ)*ε^n ≤ (2*R+1)^n := by
  have v : 0 < volume.real (ball (0:Point n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_ne_top
  have h (F : Finset (Point n)) (k : packing S ε F) :
      (F.card:ℝ) ≤ (2*R+1)^n/ε^n := by
    have z : (⋃ a ∈ F, ball a (ε/2)) ⊆ ball y ((2*R+1)/2) := by
      intro w hw
      obtain ⟨a,ha,t⟩ := mem_iUnion₂.mp hw
      have t' := u (k.1 ha)
      rw [mem_ball] at t t' ⊢
      linarith [dist_triangle w a y]
    have b := measureReal_mono (μ := volume) z measure_ball_ne_top
    rw [measureReal_biUnion_finset (disjointPacking k) (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_ne_top),ballVolume y (by positivity)] at b
    simp_rw [ballVolume _ (half_pos p),Finset.sum_const,nsmul_eq_mul,div_pow] at b
    rw [le_div_iff₀ (by positivity)]
    field_simp at b
    exact b
  obtain ⟨⟨F,k,e⟩,a⟩ := boundedPacking p h
  refine ⟨?_,(le_div_iff₀ (by positivity)).mp a⟩
  have z : volume (⋃ t ∈ F, ball t ε) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := ∑ t ∈ F, volume (ball t ε)) (ENNReal.sum_ne_top.mpr fun _ _ => measure_ball_ne_top)
    exact measure_biUnion_finset_le _ _
  have b := (measureReal_mono (l.trans k.2) z).trans
    (measureReal_biUnion_finset_le F (fun t => ball t ε))
  simp_rw [ballVolume x hr,ballVolume _ p,Finset.sum_const,nsmul_eq_mul,e,← mul_assoc] at b
  exact le_of_mul_le_mul_right b v
abbrev InternalGridVolumeBounds := @midterm_3_9_region

-- 569:12-14 Taking binary logarithms gives an explicit two-sided entropy estimate.
theorem midterm_3_9_bits {n : ℕ} {S : Set (Point n)} {x y : Point n} {r R ε : ℝ}
    (hr : 0 < r) (hR : 0 < R) (l : ball x r ⊆ S) (u : S ⊆ ball y R)
    (p : 0 < ε) (q : ε < 1) :
    logb 2 ((r/ε)^n) ≤ logb 2 (netSize S ε) ∧
    logb 2 (netSize S ε) ≤ logb 2 (((2*R+1)/ε)^n) := by
  obtain ⟨a,b⟩ := midterm_3_9_region hr hR l u p q
  have z : 0 < (r/ε)^n := by positivity
  have k : (r/ε)^n ≤ netSize S ε := by
    rw [div_pow,div_le_iff₀ (by positivity)]; exact a
  refine ⟨logb_le_logb_of_le (by norm_num) z k,
    logb_le_logb_of_le (by norm_num) (z.trans_le k) ?_⟩
  rw [div_pow,le_div_iff₀ (by positivity)]; exact b
abbrev BinaryGridEntropyBounds := @midterm_3_9_bits

def entropyRatio {E : Type*} [MetricSpace E] (S : Set E) (ε : ℝ) :=
  logb 2 (netSize S ε)/logb 2 (1/ε)

private lemma logSqueeze {E : Type*} [MetricSpace E] {S : Set E} {m n : ℕ} {c C : ℝ}
    (p : 0 < m) (l : 0 < c) (u : 0 < C)
    (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), c ≤ (netSize S ε:ℝ)^m*ε^n ∧ (netSize S ε:ℝ)^m*ε^n ≤ C) :
    Tendsto (entropyRatio S) (𝓝[>] 0) (𝓝 ((n:ℝ)/m)) := by
  have t (r : ℝ) : Tendsto (fun ε : ℝ => ((n:ℝ)+log r/log (1/ε))/m)
      (𝓝[>] 0) (𝓝 ((n:ℝ)/m)) := by
    simpa [one_div] using (((tendsto_const_nhds (x := log r)).div_atTop
      (tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)).const_add (n:ℝ)).div_const (m:ℝ)
  have k : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ((n:ℝ)+log c/log (1/ε))/m ≤ entropyRatio S ε ∧
      entropyRatio S ε ≤ ((n:ℝ)+log C/log (1/ε))/m := by
    filter_upwards [h,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)] with ε b he a
    have e : 0 < ε := he
    have z : 0 < (netSize S ε:ℝ) := by
      by_contra! f
      have v := l.trans_le b.1
      rw [le_antisymm f (by positivity),zero_pow p.ne',zero_mul] at v
      exact lt_irrefl _ v
    have l₀ := log_le_log l b.1
    have l₁ := log_le_log (l.trans_le b.1) b.2
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at l₀ l₁
    have j := log_pos ((one_lt_div e).mpr (show ε < 1 from a))
    have f : entropyRatio S ε = log (netSize S ε)/log (1/ε) := by
      unfold entropyRatio logb; have := log_pos (by norm_num : (1:ℝ) < 2); field_simp
    rw [f]
    constructor <;> field_simp <;> rw [one_div,log_inv] <;> nlinarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (t c) (t C) (k.mono fun _ t => t.1)
    (k.mono fun _ t => t.2)

-- 569:12-15 Logarithmic growth has slope n for bounded sets with interior.
theorem midterm_3_9_dimension {n : ℕ} {S : Set (Point n)}
    (b : Bornology.IsBounded S) (h : (interior S).Nonempty) :
    Tendsto (entropyRatio S) (𝓝[>] 0) (𝓝 (n:ℝ)) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨r,hr,l⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨R,u⟩ := b.subset_ball (0 : Point n)
  have k : 0 < R := dist_nonneg.trans_lt (mem_ball.mp (u (l (mem_ball_self hr))))
  have t := logSqueeze (S := S) (m := 1) (n := n) one_pos (pow_pos hr n)
    (pow_pos (by positivity : 0 < 2*R+1) n) (by
      filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds zero_lt_one)] with ε p q
      simpa using midterm_3_9_region hr k l u p q)
  simpa using t
abbrev EntropyDimensionOfRegion := @midterm_3_9_dimension

-- 569:12-13 Segment, square and cube are the first three closed boxes, with positive half side r.
theorem midterm_3_9_box (n : ℕ) (r : ℝ) (h : 0 < r) :
    let B := {x : Point n | ∀ i, |x i| ≤ r}
    Tendsto (entropyRatio B) (𝓝[>] 0) (𝓝 (n:ℝ)) := by
  intro B
  apply midterm_3_9_dimension
  · apply (isBounded_closedBall (x := (0:Point n)) (r := √(n*r^2))).subset
    intro x hx
    rw [mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _),
      sq_sqrt (by positivity),EuclideanSpace.real_norm_sq_eq]
    have k := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show (x i)^2 ≤ r^2 by nlinarith [sq_abs (x i),hx i,abs_nonneg (x i)])
    simpa [nsmul_eq_mul] using k
  refine ⟨0,mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r,h,?_⟩)⟩
  intro x hx i
  rw [mem_ball,dist_zero_right] at hx
  exact (show |x i| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x i).trans hx.le
abbrev BoxEntropyDimension := @midterm_3_9_box

def reciprocals := range (fun n : ℕ => (n:ℝ)⁻¹)

private lemma reciprocalBound {ε : ℝ} (p : 0 < ε) (q : ε < 1)
    (F : Finset ℝ) (k : packing reciprocals ε F) : (F.card:ℝ) ≤ 6/√ε := by
  classical
  have r := sqrt_pos.mpr p
  have e := sq_sqrt p.le
  have l : √ε < 1 := by nlinarith
  let A := F.filter fun x => x ≤ √ε
  let B := F.filter fun x => ¬ x ≤ √ε
  have a : (A.card:ℝ)*ε ≤ 4*√ε := by
    have h : packing reciprocals ε A :=
      ⟨fun _ hx => k.1 (Finset.mem_filter.mp hx).1,k.2.mono (Finset.filter_subset _ _)⟩
    have b : (⋃ x ∈ A, ball x (ε/2)) ⊆ ball (0:ℝ) (2*√ε) := by
      intro t ht
      obtain ⟨x,hx,u⟩ := mem_iUnion₂.mp ht
      have v := (Finset.mem_filter.mp hx).2
      have w : 0 ≤ x := by obtain ⟨i,rfl⟩ := h.1 hx; positivity
      rw [mem_ball,Real.dist_eq,abs_lt] at u
      rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> nlinarith
    have d := measureReal_mono (μ := volume) b measure_ball_ne_top
    rw [measureReal_biUnion_finset (disjointPacking h) (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_ne_top),volume_real_ball (by positivity)] at d
    simp_rw [volume_real_ball (half_pos p).le,Finset.sum_const,nsmul_eq_mul] at d
    linarith
  have b : (B.card:ℝ) ≤ 2/√ε := by
    let N := ⌈1/√ε⌉₊
    have sub : B ⊆ (Finset.range N).image (fun n : ℕ => (n:ℝ)⁻¹) := by
      intro x hx
      obtain ⟨i,rfl⟩ := k.1 (Finset.mem_filter.mp hx).1
      have t : √ε < (i:ℝ)⁻¹ := not_le.mp (Finset.mem_filter.mp hx).2
      have z := inv_pos.mp (r.trans t)
      have j : (i:ℝ) < 1/√ε := by rw [one_div,lt_inv_comm₀ z r]; exact t
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr
        (by exact_mod_cast j.trans_le (Nat.le_ceil _)),rfl⟩
    have h : B.card ≤ N := (Finset.card_le_card sub).trans
      (Finset.card_image_le.trans (Finset.card_range N).le)
    apply (show (B.card:ℝ) ≤ N by exact_mod_cast h).trans
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/√ε)).le.trans
    field_simp; linarith
  have c : (A.card:ℝ)+(B.card:ℝ) = F.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := F) (fun x => x ≤ √ε)
  rw [← c]
  have t : (A.card:ℝ) ≤ 4/√ε := (le_div_iff₀ r).mpr (le_of_mul_le_mul_right
    (by rw [mul_assoc,← sq,e]; exact a) r)
  exact (add_le_add t b).trans_eq (by ring)

-- 569:15-16 For the reciprocal sequence including zero, εN² stays between two positive constants.
theorem midterm_3_9_half : Tendsto (entropyRatio reciprocals) (𝓝[>] 0) (𝓝 (1/2)) := by
  classical
  suffices t : Tendsto (entropyRatio reciprocals) (𝓝[>] 0) (𝓝 (((1:ℕ):ℝ)/((2:ℕ):ℝ))) by simpa using t
  apply logSqueeze (by decide) (by norm_num : (0:ℝ) < 1/16) (by norm_num : (0:ℝ) < 36)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))] with ε hε h
  have p : 0 < ε := hε
  have q : ε < 1/16 := h
  have r := sqrt_pos.mpr p
  have e := sq_sqrt p.le
  obtain ⟨⟨F,k,hF⟩,u⟩ := boundedPacking p (reciprocalBound p (by linarith))
  let N := ⌊1/(2*√ε)⌋₊
  have lo : 1/(4*√ε) ≤ (N:ℝ) := by
    have v := Nat.lt_floor_add_one (1/(2*√ε))
    change _ < (N:ℝ)+1 at v
    field_simp at v ⊢; nlinarith
  have hi : (N:ℝ)*(2*√ε) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have c (i : Fin N) : ∃ x ∈ F, dist (((i.val:ℝ)+1)⁻¹) x < ε := by
    obtain ⟨x,hx,hd⟩ := mem_iUnion₂.mp (k.2 (show ((i.val:ℝ)+1)⁻¹ ∈ reciprocals from ⟨i.val+1,by push_cast; rfl⟩))
    exact ⟨x,hx,Metric.mem_ball.mp hd⟩
  choose f hf hd using c
  have sep (i j : Fin N) (lt : i < j) : f i ≠ f j := by
    intro eq
    have d := dist_triangle (((i.val:ℝ)+1)⁻¹) (f i) (((j.val:ℝ)+1)⁻¹)
    rw [eq,dist_comm (f j)] at d
    have t := hd i; rw [eq] at t
    have w := d.trans_lt (add_lt_add t (hd j))
    rw [Real.dist_eq,abs_lt] at w
    have g : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
    have b : (j.val:ℝ)+1 ≤ N := by exact_mod_cast j.isLt
    have a : ((i.val:ℝ)+1)*((j.val:ℝ)+1) ≤ (N:ℝ)^2 := by rw [sq]; gcongr <;> linarith
    have z : 4*ε*(N:ℝ)^2 ≤ 1 := by
      rw [← e]; nlinarith [sq_le_sq₀ (by positivity) zero_le_one |>.mpr hi]
    have v := w.2; field_simp at v
    nlinarith [mul_le_mul_of_nonneg_left a p.le]
  have inj : Function.Injective (fun i => (⟨f i,hf i⟩ : F)) := by
    intro i j u
    rcases lt_trichotomy i j with a|a|a
    · exact (sep i j a (congrArg Subtype.val u)).elim
    · exact a
    exact (sep j i a (congrArg Subtype.val u.symm)).elim
  have b : N ≤ netSize reciprocals ε := by
    simpa [hF] using Fintype.card_le_of_injective _ inj
  have v := lo.trans (Nat.cast_le.mpr b)
  rw [div_le_iff₀ (by positivity)] at v
  rw [le_div_iff₀ r] at u
  rw [pow_one,show (netSize reciprocals ε:ℝ)^2*ε = ((netSize reciprocals ε:ℝ)*√ε)^2 by rw [mul_pow,e]]
  constructor <;> nlinarith [show 0 ≤ (netSize reciprocals ε:ℝ)*√ε by positivity]
abbrev HalfDimensionalSequence := @midterm_3_9_half

end
end Zorich.MathematicalAnalysis1.Midterms
