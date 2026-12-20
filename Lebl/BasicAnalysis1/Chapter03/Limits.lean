import Lebl.BasicAnalysis1.Chapter02.Extraction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Sequences

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter03
open Set Filter Real
open scoped Topology

variable {S A : Set ℝ} {c L M a b : ℝ} {f g h : ℝ → ℝ}

abbrev Cluster (S : Set ℝ) (c : ℝ) := AccPt c (𝓟 S)
abbrev punct (S : Set ℝ) (c : ℝ) := 𝓝[S \ {c}] c
abbrev Limit (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) := Tendsto f (punct S c) (𝓝 L)

theorem definition_3_1_1 : Cluster S c ↔
    ∀ ε : ℝ, 0 < ε → ((Ioo (c-ε) (c+ε) ∩ S) \ {c}).Nonempty := by
  rw [Cluster, Chapter02.p081_l105]
  simp only [Set.Nonempty, Set.mem_sdiff, mem_inter_iff, mem_singleton_iff]
  exact forall_congr' fun _ => imp_congr_right fun _ => exists_congr fun _ => by tauto
abbrev ClusterByIntervals := @definition_3_1_1

theorem p113_l15 : Cluster S c ↔ ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, y ≠ c ∧ |c-y| < ε := by
  rw [Cluster, accPt_principal_iff_nhdsWithin, ← mem_closure_iff_nhdsWithin_neBot,
    Metric.mem_closure_iff]
  simp only [Set.mem_sdiff, mem_singleton_iff, Real.dist_eq, and_assoc]
abbrev ClusterByDistance := @p113_l15

theorem proposition_3_1_2 : Cluster S c ↔
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ S \ {c}) ∧ Tendsto u atTop (𝓝 c) := by
  rw [Cluster, accPt_principal_iff_nhdsWithin, ← mem_closure_iff_nhdsWithin_neBot,
    mem_closure_iff_seq_limit]
abbrev ClusterBySequences := @proposition_3_1_2

theorem p113_l28 (h : Cluster S c) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ S \ {c} ∧ |c-u n| < Chapter02.reciprocal n) ∧
      Tendsto u atTop (𝓝 c) := by
  have v (n : ℕ) := p113_l15.mp h (Chapter02.reciprocal n)
    (one_div_pos.mpr (Chapter02.idxPos n))
  let u := fun n => (v n).choose
  have k (n) : u n ∈ S \ {c} ∧ |c-u n| < Chapter02.reciprocal n :=
    ⟨⟨(v n).choose_spec.1,(v n).choose_spec.2.1⟩,(v n).choose_spec.2.2⟩
  refine ⟨u,k,Metric.tendsto_nhds.mpr fun ε e => ?_⟩
  filter_upwards [Chapter02.example_2_1_4.eventually (gt_mem_nhds e)] with n hn
  rw [Real.dist_eq,abs_sub_comm]
  exact (k n).2.trans hn
abbrev ReciprocalRadiusSample := @p113_l28

theorem p113_l19 : (Cluster (range Chapter02.reciprocal) c ↔ c = 0) ∧
    0 ∉ range Chapter02.reciprocal := Chapter02.p081_l106
abbrev ReciprocalAccumulation := @p113_l19

theorem clusterMono (ha : A ⊆ S) (hc : Cluster A c) : Cluster S c := by
  obtain ⟨u,hu,t⟩ := proposition_3_1_2.mp hc
  exact proposition_3_1_2.mpr ⟨u,fun n => ⟨ha (hu n).1,(hu n).2⟩,t⟩

theorem clusterIoo (hab : a < b) (hc : c ∈ Icc a b) : Cluster (Ioo a b) c := by
  apply (Chapter02.p081_l105 _).mpr
  intro ε e
  rcases hc.2.eq_or_lt with rfl|k
  · obtain ⟨x,u,v⟩ := exists_between (max_lt hab (sub_lt_self _ e))
    exact ⟨x,⟨(le_max_left _ _).trans_lt u,v⟩,
      v.ne, (le_max_right _ _).trans_lt u, v.trans (lt_add_of_pos_right _ e)⟩
  · obtain ⟨x,u,v⟩ := exists_between (lt_min k (lt_add_of_pos_right _ e))
    exact ⟨x,⟨hc.1.trans_lt u, v.trans_le (min_le_left ..)⟩,u.ne',
      (sub_lt_self _ e).trans u, v.trans_le (min_le_right ..)⟩

theorem clusterClosed (hs : IsClosed S) (hc : Cluster A c) (sub : A ⊆ S) : c ∈ S := by
  obtain ⟨u,h,t⟩ := proposition_3_1_2.mp hc
  exact hs.mem_of_tendsto t (Eventually.of_forall fun n => sub (h n).1)

theorem p113_l20 : Cluster (Ioo 0 1) c ↔ c ∈ Icc 0 1 :=
  ⟨fun h => clusterClosed isClosed_Icc h Ioo_subset_Icc_self, clusterIoo zero_lt_one⟩
abbrev OpenUnitAccumulation := @p113_l20

abbrev rationals := range ((↑) : ℚ → ℝ)
theorem p113_l21 (c : ℝ) : Cluster rationals c := by
  apply (Chapter02.p081_l105 _).mpr
  intro ε e
  obtain ⟨q,u,v⟩ := exists_rat_btwn (lt_add_of_pos_right c e)
  exact ⟨q,mem_range_self q,u.ne',(sub_lt_self _ e).trans u,v⟩
abbrev RationalAccumulation := p113_l21

theorem p113_l22 : Cluster (Ico 0 1 ∪ {2}) c ↔ c ∈ Icc 0 1 := by
  constructor
  · intro hc
    have hu : Cluster (Ico 0 1) c := by
      apply (Chapter02.p081_l105 _).mpr
      intro ε e
      obtain ⟨y,⟨hy,hs⟩,hne⟩ := accPt_iff_nhds.mp hc _ (inter_mem
        (Ioo_mem_nhds (sub_lt_self c e) (lt_add_of_pos_right c e))
        (((finite_singleton (2 : ℝ)).sdiff (t := {c})).isClosed.isOpen_compl.mem_nhds (by simp)))
      exact ⟨y,hs.resolve_right (fun h => hy.2 ⟨h,hne⟩),hne,hy.1⟩
    exact clusterClosed isClosed_Icc hu Ico_subset_Icc_self
  · exact fun h => clusterMono (fun _ hx => Or.inl ⟨hx.1.le,hx.2⟩) (p113_l20.mpr h)
abbrev AdjoiningIsolatedPoint := @p113_l22

theorem p113_l23 (c : ℝ) : ¬ Cluster (range Chapter02.idx) c := by
  intro hc
  obtain ⟨N,hN⟩ := exists_nat_gt (c+1)
  have t := (((finite_Iio N).image Chapter02.idx).sdiff (t := {c})).isClosed.isOpen_compl
  obtain ⟨y,⟨⟨u,v⟩,n,rfl⟩,hne⟩ := accPt_iff_nhds.mp hc _
    (inter_mem (Iio_mem_nhds (show c < c+1 by linarith)) (t.mem_nhds (by simp)))
  apply v
  refine ⟨⟨n,?_,rfl⟩,hne⟩
  have : (n : ℝ) < N := by
    change (n : ℝ)+1 < c+1 at u
    linarith
  exact_mod_cast this
abbrev NaturalsHaveNoAccumulation := p113_l23

theorem clusterReal (c : ℝ) : Cluster univ c := clusterMono (subset_univ _) (p113_l21 c)

theorem p114_l15 (e : EqOn f g (S \ {c})) : Limit S f c L ↔ Limit S g c L :=
  tendsto_congr' (eventually_mem_nhdsWithin.mono fun _ hx => e hx)
abbrev IgnoreCenterValue := @p114_l15

theorem definition_3_1_3 (_ : Cluster S c) : Limit S f c L ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x⦄, x ∈ S \ {c} →
      |x-c| < δ → |f x-L| < ε := by
  simp only [Limit, punct, Metric.tendsto_nhdsWithin_nhds, Real.dist_eq]
abbrev PuncturedEpsilonDelta := @definition_3_1_3
abbrev p114_l35 (S : Set ℝ) (f : ℝ → ℝ) (c : ℝ) := ¬ ∃ L, Limit S f c L
abbrev Diverges := p114_l35

theorem proposition_3_1_4 (hc : Cluster S c) (u : Limit S f c L) (v : Limit S f c M) :
    L = M := by
  haveI : (punct S c).NeBot := accPt_principal_iff_nhdsWithin.mp hc
  exact tendsto_nhds_unique u v
abbrev LimitUnique := @proposition_3_1_4

theorem example_3_1_5 (c : ℝ) : Limit univ (fun x => x^2) c (c^2) :=
  (tendsto_id.mono_left nhdsWithin_le_nhds).pow 2
abbrev SquareLimit := example_3_1_5

theorem p115_l07 {ε x : ℝ} (e : 0 < ε) (h : |x-c| < min 1 (ε/(2*|c|+1))) :
    0 < min 1 (ε/(2*|c|+1)) ∧ |x^2-c^2| < ε := by
  refine ⟨by positivity,?_⟩
  rw [sq_sub_sq, abs_mul, mul_comm]
  apply lt_of_le_of_lt _ ((lt_div_iff₀ (by positivity : 0 < 2*|c|+1)).mp (lt_min_iff.mp h).2)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  linarith [abs_add_le x c, abs_sub_abs_le_abs_sub x c, (lt_min_iff.mp h).1]
abbrev ExplicitSquareRadius := @p115_l07

def resetOrigin (x : ℝ) := if x = 0 then (1 : ℝ) else x
theorem example_3_1_6 : Cluster (Ico 0 1) 0 ∧ Limit (Ico 0 1) resetOrigin 0 0 ∧
    resetOrigin 0 = 1 := by
  refine ⟨clusterMono Ioo_subset_Ico_self (p113_l20.mpr ⟨le_rfl,zero_le_one⟩),
    (p114_l15 (g := id) ?_).mpr (tendsto_id.mono_left nhdsWithin_le_nhds),by simp [resetOrigin]⟩
  intro x hx
  exact if_neg (show x ≠ 0 from hx.2)
abbrev ChangedEndpoint := example_3_1_6

theorem withinSeq : Tendsto f (𝓝[S] c) (𝓝 L) ↔
    ∀ u : ℕ → ℝ, (∀ n, u n ∈ S) → Tendsto u atTop (𝓝 c) →
      Tendsto (f ∘ u) atTop (𝓝 L) := by
  constructor
  · exact fun h u hu t => h.comp (tendsto_nhdsWithin_iff.mpr ⟨t,Eventually.of_forall hu⟩)
  intro h
  rw [Metric.tendsto_nhdsWithin_nhds]
  by_contra! hn
  obtain ⟨ε,e,bad⟩ := hn
  have cl : c ∈ closure {x ∈ S | ε ≤ dist (f x) L} := by
    refine Metric.mem_closure_iff.mpr fun δ d => ?_
    obtain ⟨x,hx,u,v⟩ := bad δ d
    exact ⟨x,⟨hx,v⟩,by rwa [dist_comm]⟩
  obtain ⟨u,hu,t⟩ := mem_closure_iff_seq_limit.mp cl
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (h u (fun i => (hu i).1) t) ε e).exists
  exact not_lt.mpr (hu n).2 hn

theorem lemma_3_1_7 (_ : Cluster S c) : Limit S f c L ↔
    ∀ u : ℕ → ℝ, (∀ n, u n ∈ S \ {c}) → Tendsto u atTop (𝓝 c) →
      Tendsto (f ∘ u) atTop (𝓝 L) := withinSeq
abbrev SequentialLimitCriterion := @lemma_3_1_7

def wave (x : ℝ) := sin (1/x)
def sample (a : ℝ) (n : ℕ) := (a + (n : ℝ) * (2*π))⁻¹
theorem angleTop (a : ℝ) : Tendsto (fun n : ℕ => a+n*(2*π)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((b-a)/(2*π)))] with n hn
  linarith [(div_le_iff₀ (by positivity : 0 < 2*π)).mp hn]
theorem sampleZero (a : ℝ) : Tendsto (sample a) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (angleTop a)
theorem readPhase (ha : 0 < a) (t : Limit univ f 0 L)
    (q : ∀ n, f (sample a n) = M) : M = L := by
  have s := (lemma_3_1_7 (clusterReal 0)).mp t (sample a)
    (fun n => ⟨mem_univ _, show sample a n ≠ 0 by unfold sample; positivity⟩) (sampleZero a)
  exact tendsto_nhds_unique (show Tendsto (f ∘ sample a) atTop (𝓝 M) from
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (q n).symm)) s

theorem phase (a : ℝ) (n : ℕ) : wave (sample a n) = sin a := by
  simp [wave,sample,one_div,sin_add_nat_mul_two_pi]

theorem damp {u v : ℝ → ℝ} (t : Limit S u c 0) (hv : ∀ x, |v x| ≤ 1) :
    Limit S (fun x => u x * v x) c 0 := by
  refine Metric.tendsto_nhds.mpr fun ε e => (Metric.tendsto_nhds.mp t ε e).mono fun x hx => ?_
  simp only [Real.dist_eq,sub_zero,abs_mul] at hx ⊢
  exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (hv x)) hx

theorem example_3_1_8 : Diverges univ wave 0 ∧ Limit univ (fun x => x * wave x) 0 0 := by
  refine ⟨?_,damp (u := id) (tendsto_id.mono_left nhdsWithin_le_nhds)
    (fun x => abs_sin_le_one _)⟩
  rintro ⟨L,t⟩
  have h := (readPhase (half_pos pi_pos) t (phase _)).trans
    (readPhase pi_pos t (phase _)).symm
  simp at h
abbrev ReciprocalOscillation := example_3_1_8

theorem p117_l43 :
    let u := fun n : ℕ => 1 / (π * Chapter02.idx n)
    Tendsto u atTop (𝓝 0) ∧ (∀ n, u n ≠ 0 ∧ wave (u n) = 0) ∧ Diverges univ wave 0 := by
  refine ⟨?_,?_,example_3_1_8.1⟩
  · simpa [Chapter02.reciprocal,one_div,mul_inv_rev] using
      Chapter02.example_2_1_4.mul_const π⁻¹
  · intro n
    have := Chapter02.idxPos n
    refine ⟨by positivity,?_⟩
    simpa [wave,one_div,Chapter02.idx,mul_comm] using sin_nat_mul_pi (n+1)
abbrev ZeroTraceDoesNotSuffice := p117_l43

theorem corollary_3_1_9 (hc : Cluster S c) (u : Limit S f c L) (v : Limit S g c M)
    (h : ∀ x ∈ S \ {c}, f x ≤ g x) : L ≤ M := by
  haveI : (punct S c).NeBot := accPt_principal_iff_nhdsWithin.mp hc
  exact le_of_tendsto_of_tendsto u v (eventually_mem_nhdsWithin.mono h)
abbrev OrderedLimits := @corollary_3_1_9

theorem corollary_3_1_10 (hc : Cluster S c) (u : Limit S f c L)
    (h : ∀ x ∈ S \ {c}, a ≤ f x ∧ f x ≤ b) : a ≤ L ∧ L ≤ b :=
  ⟨corollary_3_1_9 hc tendsto_const_nhds u (fun x hx => (h x hx).1),
   corollary_3_1_9 hc u tendsto_const_nhds (fun x hx => (h x hx).2)⟩
abbrev LimitBounds := @corollary_3_1_10

theorem corollary_3_1_11 (_ : Cluster S c) (u : Limit S f c L) (v : Limit S h c L)
    (k : ∀ x ∈ S \ {c}, f x ≤ g x ∧ g x ≤ h x) : Limit S g c L :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' u v
    (eventually_mem_nhdsWithin.mono fun x hx => (k x hx).1)
    (eventually_mem_nhdsWithin.mono fun x hx => (k x hx).2)
abbrev SqueezeLimit := @corollary_3_1_11

theorem corollary_3_1_12 (_ : Cluster S c) (u : Limit S f c L) (v : Limit S g c M) :
    Limit S (fun x => f x + g x) c (L+M) ∧ Limit S (fun x => f x - g x) c (L-M) ∧
    Limit S (fun x => f x * g x) c (L*M) ∧
    (M ≠ 0 → (∀ x ∈ S \ {c}, g x ≠ 0) → Limit S (fun x => f x / g x) c (L/M)) :=
  ⟨u.add v,u.sub v,u.mul v,fun h _ => u.div v h⟩
abbrev ArithmeticLimits := @corollary_3_1_12
theorem corollary_3_1_13 (_ : Cluster S c) (u : Limit S f c L) :
    Limit S (fun x => |f x|) c |L| := u.abs
abbrev AbsoluteLimit := @corollary_3_1_13

abbrev definition_3_1_14 (f : ℝ → ℝ) (A : Set ℝ) (_ : A ⊆ S) : A → ℝ := A.restrict f
abbrev Restriction := @definition_3_1_14
theorem proposition_3_1_15 (_ : A ⊆ S) {α : ℝ} (e : 0 < α)
    (q : (A \ {c}) ∩ Ioo (c-α) (c+α) = (S \ {c}) ∩ Ioo (c-α) (c+α)) :
    (Cluster A c ↔ Cluster S c) ∧ (Cluster S c → (Limit S f c L ↔ Limit A f c L)) := by
  have U := Ioo_mem_nhds (sub_lt_self c e) (lt_add_of_pos_right c e)
  have d : punct A c = punct S c := by
    rw [punct,punct,nhdsWithin_restrict' (A \ {c}) U,q,← nhdsWithin_restrict' _ U]
  unfold punct at d
  simp [Cluster,accPt_principal_iff_nhdsWithin,Limit,punct,d]
abbrev LocalRestriction := @proposition_3_1_15

inductive Side | left | right
def sideSet (s : Side) (c : ℝ) := match s with | .left => Iio c | .right => Ioi c
def definition_3_1_16 (s : Side) (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) :=
  Cluster (S ∩ sideSet s c) c ∧ Limit (S ∩ sideSet s c) f c L
abbrev SideLimit := definition_3_1_16

theorem p120_l13 (S : Set ℝ) (c : ℝ) : (S ∩ Iio c) ∪ (S ∩ Ioi c) = S \ {c} := by
  ext x
  simp only [mem_union,mem_inter_iff,mem_Iio,mem_Ioi,Set.mem_sdiff,mem_singleton_iff,
    ne_iff_lt_or_gt, and_or_left]
abbrev PunctureAsTwoSides := p120_l13

theorem proposition_3_1_17 (l : Cluster (S ∩ Iio c) c) (r : Cluster (S ∩ Ioi c) c) :
    Cluster S c ∧ (Limit S f c L ↔ SideLimit .left S f c L ∧ SideLimit .right S f c L) := by
  refine ⟨clusterMono inter_subset_left l,?_⟩
  have h : ((S ∩ Iio c) \ {c}) ∪ ((S ∩ Ioi c) \ {c}) = S \ {c} := by
    ext x
    simp only [mem_union,Set.mem_sdiff,mem_inter_iff,mem_Iio,mem_Ioi,mem_singleton_iff,
      ne_iff_lt_or_gt]
    tauto
  simp only [SideLimit,definition_3_1_16,sideSet,Limit,punct,l,r,true_and]
  rw [← h, nhdsWithin_union, tendsto_sup]
abbrev JoinOneSidedLimits := @proposition_3_1_17

end Lebl.BasicAnalysis1.Chapter03
