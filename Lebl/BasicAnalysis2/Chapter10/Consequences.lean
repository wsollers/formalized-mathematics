import Lebl.BasicAnalysis2.Chapter10.Staircase
import Lebl.BasicAnalysis2.Chapter10.Oscillation
import Lebl.BasicAnalysis2.Chapter10.OpenChange
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set MeasureTheory Metric Filter Real Cardinal
open scoped Classical Topology ENNReal
variable {ι : Type} [Fintype ι]

theorem p108_l31 :
    ∃ S : Set (X (Fin 1)), Null S ∧ ∀ (n : ℕ) (B : Fin n → Set (X (Fin 1))),
      (∀ i, Rectangle (B i)) → ¬S ⊆ ⋃ i, B i := by
  let f : ℕ → X (Fin 1) := fun k _ => k
  refine ⟨range f,by rw [Null,p108_l20,outerVolume]; exact (countable_range f).measure_zero _,
    fun n B h k => ?_⟩
  choose a b _ e using h
  obtain ⟨M,w⟩ := (finite_range fun i => b i 0).bddAbove
  obtain ⟨m,l⟩ := exists_nat_gt M
  obtain ⟨i,t⟩ := mem_iUnion.mp (k (mem_range_self m))
  rw [e] at t
  exact l.not_ge ((t 0 trivial).2.le.trans (w (mem_range_self i)))
abbrev FiniteCoversInsufficient := p108_l31 -- 108:29-31 An unbounded countable null set has no finite cover by bounded open intervals.

theorem p109_l21 (a b : X ι) {s : ℝ} (w : SideBound a b s) {x : X ι} (hx : x ∈ Icc a b) :
    ‖(WithLp.toLp 2 (x - (fun i => (a i+b i)/2)) : EuclideanSpace ℝ ι)‖ ≤
      Real.sqrt (Fintype.card ι) * s / 2 := by
  let y := fun i => x i - (a i+b i)/2
  have u : SideBound (fun i => min (y i) 0) (fun i => max (y i) 0) (s/2) := by
    intro i
    unfold y
    dsimp only
    cases le_total (x i-(a i+b i)/2) 0 with
    | inl k => rw [min_eq_left k,max_eq_right k]; linarith [hx.1 i,hx.2 i,w i]
    | inr k => rw [min_eq_right k,max_eq_left k]; linarith [hx.1 i,hx.2 i,w i]
  simpa only [sub_zero,← mul_div_assoc] using!
    (proposition_10_1_14 u (x := y) (y := 0)
      ⟨fun i => min_le_left _ _,fun i => le_max_left _ _⟩
      ⟨fun i => min_le_right _ _,fun i => le_max_right _ _⟩)
abbrev CenteredCubeRadius := @p109_l21 -- 109:21-24 The midpoint gives the sharper half-diagonal radius in the Euclidean norm, as noted in the footnote at 109:62–65.

theorem p109_l25 {a b : X ι} {s : ℝ} (p : 0 < s) (h : ∀ i, s ≤ b i-a i) :
    ∃ (n : ι → ℕ) (l : (∀ i, Fin (n i)) → X ι),
      Icc a b ⊆ ⋃ j, Icc (l j) (fun i => l j i+s) ∧
      (∑ _j : ∀ i, Fin (n i), s^Fintype.card ι) ≤ 2^Fintype.card ι * BoxVolume a b ∧
      ((∀ i, ∃ k : ℕ, b i-a i = k*s) →
        (∑ _j : ∀ i, Fin (n i), s^Fintype.card ι) = BoxVolume a b) := by
  let n := fun i => ⌈(b i-a i)/s⌉₊
  let l := fun (j : ∀ i, Fin (n i)) i => a i + (j i).val*s
  have pos (i) : 0 < n i := Nat.ceil_pos.mpr (div_pos (p.trans_le (h i)) p)
  have val : (∑ _j : ∀ i, Fin (n i), s^Fintype.card ι) = ∏ i, ((n i:ℝ)*s) := by
    simp [Fintype.card_pi,Finset.prod_mul_distrib]
  refine ⟨n,l,fun x hx => ?_,?_,?_⟩
  · let j := fun i => min ⌊(x i-a i)/s⌋₊ (n i-1)
    let t : ∀ i, Fin (n i) := fun i => ⟨j i,lt_of_le_of_lt (min_le_right _ _)
      (Nat.sub_lt (pos i) Nat.one_pos)⟩
    refine mem_iUnion.mpr ⟨t,fun i => ?_,fun i => ?_⟩
    · have z := Nat.floor_le (div_nonneg (sub_nonneg.mpr (hx.1 i)) p.le)
      have q : (j i:ℝ) ≤ (⌊(x i-a i)/s⌋₊:ℝ) := by exact_mod_cast min_le_left _ _
      change a i + (j i:ℝ)*s ≤ x i
      linarith [(le_div_iff₀ p).mp (q.trans z)]
    change x i ≤ a i+(j i:ℝ)*s+s
    unfold j
    rcases min_choice ⌊(x i-a i)/s⌋₊ (n i-1) with e|e <;> rw [e]
    · linarith [(div_lt_iff₀ p).mp (Nat.lt_floor_add_one ((x i-a i)/s))]
    rw [Nat.cast_sub (pos i),Nat.cast_one]
    have v : (b i-a i)/s ≤ (n i:ℝ) := Nat.le_ceil _
    linarith [(div_le_iff₀ p).mp v,hx.2 i]
  · rw [val,BoxVolume,p091_l17,show (2:ℝ)^Fintype.card ι = ∏ _i : ι, (2:ℝ) by simp,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intros; positivity
    intro i _
    have v : (n i:ℝ) < (b i-a i)/s+1 := Nat.ceil_lt_add_one (div_nonneg (p.trans_le (h i)).le p.le)
    linarith [(lt_div_iff₀ p).mp (show (n i:ℝ)-1 < (b i-a i)/s by linarith),h i]
  intro k
  rw [val,BoxVolume,p091_l17]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨m,e⟩ := k i
  simp [n,e,p.ne']
abbrev FixedCubeCover := @p109_l25 -- 109:25-42 Round the lengths up in units of the common side. Exact divisibility preserves volume; otherwise each side grows by at most a factor of two.

theorem p110_l26 (x : X ι) {r : ℝ} (d : 0 < r) :
    let a := fun i => x i - r
    let b := fun i => x i + r
    {y : X ι | ‖(WithLp.toLp 2 (y-x) : EuclideanSpace ℝ ι)‖ < r} ⊆ OpenBox a b ∧
      volume.real (OpenBox a b) = 2^Fintype.card ι * r^Fintype.card ι := by
  intro a b
  constructor
  · intro y h i _
    have k : |y i-x i| < r := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (WithLp.toLp 2 (y-x) : EuclideanSpace ℝ ι) i).trans_lt h
    rw [abs_lt] at k
    change x i - r < y i ∧ y i < x i + r
    constructor <;> linarith
  rw [(volumes (show a ≤ b by intro i; unfold a b; linarith)).2,← mul_pow]
  simp only [BoxVolume,p091_l17,a,b,show ∀ t : ℝ, t+r-(t-r) = 2*r by intro t; ring,
    Finset.prod_const,Finset.card_univ]
abbrev EuclideanBallBox := @p110_l26 -- 110:23-43 A Euclidean ball fits in the centered open cube of twice its radius; the covering volume is two to the dimension times the radius power.

theorem p111_l19 {i j : ι} (h : i ≠ j) (c : ℝ) :
    ¬ {x : X ι | x i = c}.Countable := by
  intro k
  apply Set.not_countable_univ (α := ℝ)
  apply (k.image fun x => x j).mono
  intro t _
  exact ⟨Function.update (fun _ => t) i c,by simp,by simp [h.symm]⟩
abbrev HyperplaneUncountable := @p111_l19 -- 111:18-19 Projecting to a second coordinate maps the hyperplane onto the entire real line.

theorem p111_l20 (i : ι) (c : ℝ) :
    {x : X ι | x i = c} = ⋃ n : ℕ, {x : X ι | x i = c ∧ ∀ j ≠ i, |x j| ≤ n} := by
  ext x
  constructor
  · intro hx
    obtain ⟨C,b⟩ := (finite_range fun j => |x j|).bddAbove
    obtain ⟨n,u⟩ := exists_nat_gt C
    exact mem_iUnion.mpr ⟨n,hx,fun j _ => (b (mem_range_self j)).trans u.le⟩
  exact fun h => (mem_iUnion.mp h).elim fun _ v => v.1
abbrev HyperplaneExhaustion := @p111_l20 -- 111:20-42 Bounded coordinate patches exhaust a coordinate hyperplane.

abbrev p114_l35 := @ContinuousOn.image_closure
abbrev ClosureImageBound := @p114_l35 -- 114:31-35 Continuity on the closure suffices for the image of the closure to lie in the closure of the image.

theorem p114_l50 {s u : Set (X ι)} {g : X ι → X ι} (h : IsCompact s) (o : IsOpen u)
    (k : s ⊆ u) (v : ContDiffOn ℝ 1 g u) :
    ∃ t : Set (X ι), IsCompact t ∧ t ⊆ u ∧ ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
      (∀ x ∈ s, ball x δ ⊆ t) ∧ (∀ y ∈ t, ‖fderiv ℝ g y‖ ≤ M) := by
  obtain ⟨t,c,_,a,b⟩ := exercise_10_5_6 h o k
  obtain ⟨M,z⟩ := c.exists_bound_of_continuousOn ((v.continuousOn_fderiv_of_isOpen o le_rfl).mono b)
  obtain ⟨δ,d,w⟩ := lebesgue_number_lemma_of_metric (ι := Unit) (c := fun _ => interior t) h
    (fun _ => isOpen_interior) (fun _ hx => mem_iUnion.mpr ⟨(),a hx⟩)
  refine ⟨t,c,b,δ,|M|+1,d,by positivity,fun x hx => ?_,fun y hy => ?_⟩
  · obtain ⟨_,e⟩ := w x hx; exact e.trans interior_subset
  linarith [z y hy,le_abs_self M]
abbrev DifferentiableBuffer := @p114_l50 -- 114:43-91 On a compact buffer around a compact subset there is a positive uniform bound on the derivative and a common interior radius.

theorem exercise_10_3_6_a [Nonempty ι] {s u : Set (X ι)} {g : X ι → X ι}
    (o : IsOpen u) (v : ContDiffOn ℝ 1 g u) (c : ∃ K, IsCompact K ∧ s ⊆ K ∧ K ⊆ u)
    (n : Null s) : Null (g '' s) := by
  obtain ⟨K,h,e,k⟩ := c
  obtain ⟨t,_,b,δ,M,d,m,r,w⟩ := p114_l50 h o k v
  simp only [Null,p108_l20,outerVolume] at n ⊢
  apply (proposition_10_3_2 volume _ zero_lt_one).mpr
  intro ε p
  let C := ENNReal.ofReal (M ^ Module.finrank ℝ (X ι))
  have c₀ : C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have c₁ : C ≠ ∞ := ENNReal.ofReal_ne_top
  have z : 0 < min (δ/2) (1/M) := by positivity
  obtain ⟨y,a,l,q,u⟩ := (proposition_10_3_2 volume _ z).mp n (ε/C) (ENNReal.div_pos p.ne' c₁)
  refine ⟨g ∘ y,fun j => M*a j,fun j => ⟨mul_pos m (l j).1,?_⟩,?_,?_⟩
  · dsimp only; rw [mul_comm]; exact (lt_div_iff₀ m).mp (lt_min_iff.mp (l j).2).2
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (q hx)
    have sub : ball (y j) (a j) ⊆ t := by
      intro x' hx'
      apply r _ (e hx)
      rw [mem_ball]
      linarith [dist_triangle x' (y j) x,mem_ball.mp hx',mem_ball.mp hj,
        dist_comm x (y j),(lt_min_iff.mp (l j).2).1]
    refine mem_iUnion.mpr ⟨j,lemma_10_3_9_corrected (f := g) m (l j).1 ?_
      (fun _ hy => w _ (sub hy)) (mem_image_of_mem _ hj)⟩
    exact fun _ hy => (v.contDiffAt (o.mem_nhds (b (sub hy)))).differentiableAt one_ne_zero
  simp_rw [mul_pow,ENNReal.ofReal_mul (show 0 ≤ M ^ Module.finrank ℝ (X ι) by positivity),
    ENNReal.tsum_mul_left]
  rw [mul_comm]
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl c₀) (Or.inl c₁)).mp u
abbrev RelativelyCompactNullImage := @exercise_10_3_6_a -- 115:32-38 Cover only the original null set by countably many small balls. Every ball meeting it lies in the uniform derivative buffer, and the radius budget scales by the dimension power.

theorem exercise_10_3_6_b [Nonempty ι] {s u : Set (X ι)} {g : X ι → X ι}
    (o : IsOpen u) (v : ContDiffOn ℝ 1 g u) (k : s ⊆ u) (n : Null s) :
    Null (g '' s) := by
  obtain ⟨A,_,c,e⟩ := p138_l36 o
  have sub (j) : A j ⊆ u := by rw [e]; exact subset_iUnion A j
  have cover : g '' s ⊆ ⋃ j, g '' (s ∩ A j) := by
    rintro _ ⟨x,hx,rfl⟩
    have h := k hx
    rw [e] at h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨j,x,⟨hx,hj⟩,rfl⟩
  apply p108_l47 cover
  exact proposition_10_3_4 _ fun j => exercise_10_3_6_a o v
    ⟨A j,(c j).1,inter_subset_right,sub j⟩ (p108_l47 inter_subset_left n)
abbrev GeneralNullImage := @exercise_10_3_6_b -- 115:39-40 Intersect the given set with compact inner layers of the open domain, then take a countable union of null images. The set and its closure need not be compact.

theorem p116_l06 (u : Set ℝ) (o : IsOpen u) :
    ∃ S : Set (Set ℝ), S.Countable ∧ S.PairwiseDisjoint id ∧ (⋃₀ S) = u ∧
      ∀ I ∈ S, IsOpen I ∧ I.OrdConnected := by
  let S := connectedComponentIn u '' u
  have h : S.PairwiseDisjoint id := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ e
    exact disjoint_left.mpr fun _ a b =>
      e ((connectedComponentIn_eq a).trans (connectedComponentIn_eq b).symm)
  have k : ∀ I ∈ S, IsOpen I ∧ I.OrdConnected ∧ I.Nonempty := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨o.connectedComponentIn,isPreconnected_connectedComponentIn.ordConnected,
      x,mem_connectedComponentIn hx⟩
  refine ⟨S,h.countable_of_isOpen (fun I hi => (k I hi).1) (fun I hi => (k I hi).2.2),
    h,?_,fun I hi => ⟨(k I hi).1,(k I hi).2.1⟩⟩
  ext x; rw [mem_sUnion]
  exact ⟨fun ⟨_,⟨y,_,e⟩,a⟩ => connectedComponentIn_subset u y (e.symm ▸ a),
    fun hx => ⟨_,mem_image_of_mem _ hx,mem_connectedComponentIn hx⟩⟩
abbrev OpenIntervals := p116_l06 -- 116:6-6 The nonempty components of an open subset of the real line form a countable disjoint collection of open intervals, allowing rays and the whole line.

theorem p116_l07 : IsClosed cantorSet ∧
    ¬∃ I : ℕ → Set ℝ, (∀ n, (I n).OrdConnected) ∧ cantorSet = ⋃ n, I n := by
  refine ⟨isClosed_cantorSet,?_⟩
  rintro ⟨I,h,e⟩
  have b (n) : (I n).Subsingleton := by
    have k {x y} (hx : x ∈ I n) (hy : y ∈ I n) : ¬ x < y := by
      intro l
      obtain ⟨z,hz,w⟩ := exercise_10_3_11 l
      rw [e] at w
      exact w (mem_iUnion.mpr ⟨n,(h n).out hx hy (Ioo_subset_Icc_self hz)⟩)
    exact fun _ hx _ hy => le_antisymm (le_of_not_gt (k hy hx)) (le_of_not_gt (k hx hy))
  have c : cantorSet.Countable := e.symm ▸ countable_iUnion (fun n => (b n).countable)
  have z : #cantorSet ≤ ℵ₀ := mk_le_aleph0_iff.mpr c.to_subtype
  obtain ⟨w⟩ := exercise_10_3_10_d
  rw [w.cardinal_eq,mk_Icc_real zero_lt_one] at z
  exact aleph0_lt_continuum.not_ge z
abbrev ClosedIntervalDecompositionFails := p116_l07 -- 116:6-7 Every interval in the Cantor set is a subsingleton, so even allowing point intervals a countable union cannot suffice.

theorem p117_l11 {E : Type} [MetricSpace E] {s : Set E} {f : E → ℝ} {x : E} {r : ℝ}
    (h : Bornology.IsBounded (f '' (ball x r ∩ s))) :
    Spread s f x r = ENNReal.ofReal (sSup (f '' (ball x r ∩ s)) - sInf (f '' (ball x r ∩ s))) :=
  Real.ediam_eq h
abbrev SpreadByExtrema := @p117_l11 -- 117:10-22 Bounded real images have extended diameter equal to the difference between supremum and infimum.

theorem p118_l38 {s : Set (X ι)} (f : X ι → ℝ) :
    {x ∈ s | ¬ContinuousWithinAt f s x} = {x ∈ s | 0 < Osc s f x} := by
  ext x; exact and_congr_right fun hx => by rw [proposition_10_4_1 hx,pos_iff_ne_zero]
abbrev PositiveOscillationSet := @p118_l38 -- 118:38-42 The relative discontinuity set consists exactly of points with positive oscillation.

theorem p119_l06 {s : Set (X ι)} {f : X ι → ℝ} (r : Riemann s f)
    {ε : ℝ≥0∞} (p : 0 < ε) :
    IsCompact {x ∈ s | ε ≤ Osc s f x} ∧ volume {x ∈ s | ε ≤ Osc s f x} = 0 := by
  have h := (theorem_10_4_3 r.1 r.2.1).mp r
  rw [p118_l38] at h
  refine ⟨r.1.of_isClosed_subset ?_ (fun _ hx => hx.1),
    measure_mono_null (t := {x ∈ s | 0 < Osc s f x}) (fun _ hx => ⟨hx.1,p.trans_le hx.2⟩) h⟩
  convert r.1.isClosed.inter (p118_l09 s f ε).isClosed_compl using 1
  ext x; simp
abbrev LargeOscillationCompactNull := @p119_l06 -- 119:5-16 A fixed positive oscillation threshold cuts out a compact null set to which the finite covering result applies.

theorem p120_l22 {s B : Set (X ι)} {f : X ι → ℝ} (b : Limited s f) (k : B ⊆ s)
    {x : X ι} (u : x ∈ interior B) :
    Osc s f x ≤ ENNReal.ofReal (sSup (f '' B) - sInf (f '' B)) := by
  obtain ⟨r,p,w⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp u)
  obtain ⟨C,_,h⟩ := b
  have d : Bornology.IsBounded (f '' B) := by
    apply (isCompact_Icc (a := -C) (b := C)).isBounded.subset
    rintro _ ⟨y,hy,rfl⟩
    exact abs_le.mp (h y (k hy))
  rw [← Real.ediam_eq d]
  exact iInf_le_of_le r (iInf_le_of_le p (ediam_mono (image_mono (inter_subset_left.trans w))))
abbrev InteriorOscillationBound := @p120_l22 -- 120:18-24 The oscillation at an interior point cannot exceed the spread across that closed cell.

theorem p120_l50 (s : Set (X ι)) (f : X ι → ℝ) :
    {x ∈ s | ¬ContinuousWithinAt f s x} =
      ⋃ n : ℕ, {x ∈ s | ENNReal.ofReal (1/((n:ℝ)+1)) ≤ Osc s f x} := by
  rw [p118_l38]
  ext x
  constructor
  · rintro ⟨hx,p⟩
    have t : Tendsto (fun n : ℕ => ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨n,a⟩ := (t.eventually (gt_mem_nhds p)).exists
    exact mem_iUnion.mpr ⟨n,hx,le_of_lt a⟩
  intro h
  obtain ⟨n,hx,v⟩ := mem_iUnion.mp h
  exact ⟨hx,(ENNReal.ofReal_pos.mpr (by positivity)).trans_le v⟩
abbrev OscillationLevels := @p120_l50 -- 120:48-55 The discontinuities are the union of the reciprocal positive oscillation levels, starting with threshold one.

end Lebl.BasicAnalysis2.Chapter10
