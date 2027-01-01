import Wilansky.TopologyForAnalysis.Appendix.FiniteSequences
import Wilansky.TopologyForAnalysis.Chapter08.Boundedness
import Wilansky.TopologyForAnalysis.Chapter10.Finiteness
import Wilansky.TopologyForAnalysis.Chapter13.JointObstructions
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.LocallyConvex

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology Chapter04 Chapter08 Chapter12 Chapter13
open scoped Pointwise BoundedContinuousFunction

variable {X : Type*} [TopologicalSpace X] [T35Space X]

namespace CompactOpenTests

private def extend (f : C(X,ℝ)) := (upsilonExtends f).choose

private lemma trace (f : C(X,ℝ)) (x : X) : extend f (upsilonMap x) = f x :=
  congrFun (upsilonExtends f).choose_spec x

private lemma unique (f : C(X,ℝ)) (F : C(↥(Upsilon X),ℝ))
    (agrees : ∀ x, F (upsilonMap x) = f x) (z : Upsilon X) : extend f z = F z :=
  congrFun (upsilonDense.equalizer (extend f).continuous F.continuous
    (funext fun x => (trace f x).trans (agrees x).symm)) z

private def value (z : Upsilon X) : C(X,ℝ) →ₗ[ℝ] ℝ where
  toFun f := extend f z
  map_add' f g := unique _ (extend f + extend g) (by intro x; simp [trace]) z
  map_smul' c f := unique _ (c • extend f) (by intro x; simp [trace]) z

private def evaluation (z : Upsilon X) := (normSeminorm ℝ ℝ).comp (value z)

-- Any countable family of extended values is realized simultaneously in X.
private lemma boundedEvaluation (z : Upsilon X) (S : Set C(X,ℝ)) (bounded : VectorBounded S) :
    BddAbove (evaluation z '' S) := by
  by_contra failure
  have large (n : ℕ) : ∃ f ∈ S, (n : ℝ) < ‖extend f z‖ := by
    by_contra! h
    apply failure
    refine ⟨n,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact h f hf
  choose f inside grows using large
  let F (n : ℕ) : C(↥(Upsilon X),ℝ) := extend (f n) - ContinuousMap.const _ (extend (f n) z)
  obtain ⟨x,hit⟩ := p181_l48 (z := z) F (by intro n; simp [F])
  have near : {g : C(X,ℝ) | ‖g x‖ < 1} ∈ 𝓝 0 :=
    ((continuous_eval_const x : Continuous (fun g : C(X,ℝ) => g x)).norm.tendsto 0)
      (gt_mem_nhds (by simp))
  obtain ⟨a,bound⟩ := bounded _ near
  obtain ⟨n,lt⟩ := exists_nat_gt ‖a‖
  obtain ⟨g,small,eq⟩ := bound (inside n)
  have same : f n x = extend (f n) z := by simpa [F,trace,sub_eq_zero] using hit n
  have bad := lt.trans (grows n)
  rw [← same,← eq,ContinuousMap.smul_apply,norm_smul] at bad
  exact bad.not_ge (mul_le_of_le_one_right (norm_nonneg a) (le_of_lt small))

-- A set can be erased if a single multiplier kills it without decreasing p.
private def Erases (p : Seminorm ℝ C(X,ℝ)) (A : Set (Beta X)) : Prop :=
  ∃ g : C(X,ℝ), (∀ x, eta x ∈ A → g x = 0) ∧ ∀ f, p f ≤ p (g * f)

private def carrier (p : Seminorm ℝ C(X,ℝ)) : Set (Beta X) :=
  {z | ¬ ∃ U ∈ 𝓝 z, Erases p U}

private lemma carrierClosed (p : Seminorm ℝ C(X,ℝ)) : IsClosed (carrier p) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨U,near,erase⟩ := not_not.mp (show ¬ ¬ ∃ U ∈ 𝓝 z, Erases p U from hz)
  exact mem_of_superset (eventually_eventually_nhds.mpr near) fun _ h missing =>
    missing ⟨U,h,erase⟩

private lemma eraseCompact (p : Seminorm ℝ C(X,ℝ)) {A : Set (Beta X)}
    (compact : IsCompact A) (away : Disjoint A (carrier p)) : Erases p A := by
  refine compact.induction_on (p := Erases p) ⟨1,by simp,by simp⟩ ?_ ?_ ?_
  · rintro S T sub ⟨g,zero,estimate⟩
    exact ⟨g,fun x hx => zero x (sub hx),estimate⟩
  · rintro S T ⟨g,left,hg⟩ ⟨h,right,hh⟩
    refine ⟨h * g,?_,fun f => (hg f).trans (by rw [mul_assoc]; exact hh _)⟩
    rintro x (hx | hx)
    · simp [left x hx]
    · simp [right x hx]
  · intro z hz
    obtain ⟨U,near,erase⟩ := not_not.mp
      (show ¬ ¬ ∃ U ∈ 𝓝 z, Erases p U from disjoint_left.mp away hz)
    exact ⟨U,mem_nhdsWithin_of_mem_nhds near,erase⟩

private lemma compareTests (p : Seminorm ℝ C(X,ℝ)) (f g : C(X,ℝ)) (small : p (f - g) ≤ 0) :
    p f ≤ p g := by
  have h := map_add_le_add p (f - g) g
  rw [sub_add_cancel] at h
  exact h.trans (add_le_of_nonpos_left small)

private def BoundedOnIntervals (p : Seminorm ℝ C(X,ℝ)) : Prop :=
  ∀ g : C(X,ℝ), (∀ x, 0 < g x) → BddAbove (p '' {f : C(X,ℝ) | ∀ x, |f x| ≤ g x})

-- If every shrinking tube carries a nonzero test, rescale those tests.
-- Their supports are locally finite, so one continuous function dominates them.
private lemma carrierFinite (p : Seminorm ℝ C(X,ℝ))
    (bounded : BoundedOnIntervals p) :
    carrier p ⊆ Upsilon X := by
  intro z hz
  by_contra outside
  obtain ⟨F,zero,avoids⟩ := remainderZero outside
  let U (n : ℕ) := {y : Beta X | (n : ℝ) * |F y| < 1}
  have large (n : ℕ) : ∃ f : C(X,ℝ), (∀ x, eta x ∉ U n → f x = 0) ∧ (n : ℝ) < p f := by
    by_contra! bound
    have opened : IsOpen (U n) := isOpen_lt (continuous_const.mul F.continuous.abs) continuous_const
    obtain ⟨K,near,closed,sub⟩ := exists_mem_nhds_isClosed_subset
      (opened.mem_nhds (show z ∈ U n by simp [U,zero]))
    obtain ⟨g,left,right,_⟩ := p081_l08 closed opened.isClosed_compl
      (disjoint_left.mpr fun _ h miss => miss (sub h))
    let mask : C(X,ℝ) := ⟨g ∘ eta,g.continuous.comp etaContinuous⟩
    apply hz
    refine ⟨K,near,mask,fun x hx => left hx,fun f => compareTests p f (mask * f) ?_⟩
    let d := f - mask * f
    by_contra! positive
    obtain ⟨a,ha⟩ := exists_nat_gt ((n : ℝ) / p d)
    have exceeds : (n : ℝ) < (a : ℝ) * p d := (div_lt_iff₀ positive).mp ha
    have upper := bound ((a : ℝ) • d) (by
      intro x miss
      have one : mask x = 1 := right miss
      simp [d,one])
    rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg a)] at upper
    exact exceeds.not_ge upper
  choose f supported grows using large
  let term := fun (n : ℕ) (x : X) => |f n x|
  have finite : LocallyFinite (fun n => Function.support (term n)) := by
    intro x
    obtain ⟨N,hN⟩ := exists_nat_gt (1 / |F (eta x)|)
    have near : {y : X | 1 < (N : ℝ) * |F (eta y)|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (continuous_const.mul
        (F.continuous.comp etaContinuous).abs)).mem_nhds
          ((div_lt_iff₀ (abs_pos.mpr (avoids x))).mp hN)
    refine ⟨_,near,(finite_Iio N).subset ?_⟩
    rintro n ⟨y,active,hy⟩
    change 1 < (N : ℝ) * |F (eta y)| at hy
    change n < N
    apply lt_of_not_ge
    intro late
    have miss : eta y ∉ U n := (hy.trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast late : (N : ℝ) ≤ n) (abs_nonneg _))).not_gt
    exact active (by simp [term,supported n y miss])
  let total : C(X,ℝ) := ⟨_,continuous_finsum (f := term) (fun n => (f n).continuous.abs) finite⟩
  have dominates (n : ℕ) (x : X) : |f n x| ≤ total x :=
    single_le_finsum n (finite.point_finite x) (fun i => abs_nonneg (f i x))
  have positive (x : X) : 0 < (total + 1) x :=
    add_pos_of_nonneg_of_pos ((abs_nonneg _).trans (dominates 0 x)) zero_lt_one
  obtain ⟨b,upper⟩ := bounded (total + 1) positive
  obtain ⟨n,lt⟩ := exists_nat_gt b
  exact (lt.trans (grows n)).not_ge
    (upper ⟨f n,fun x => (dominates n x).trans (lt_add_one _).le,rfl⟩)

private lemma boundedInterval (g : C(X,ℝ)) :
    VectorBounded {f : C(X,ℝ) | ∀ x, |f x| ≤ g x} := by
  intro V near
  obtain ⟨K,compact,r,pos,window⟩ := p301_l24 near
  obtain ⟨M,bound⟩ := compact.exists_bound_of_continuousOn g.continuous.continuousOn
  let t := r / (|M| + 1)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t⁻¹,fun f hf => ⟨t • f,window ?_,inv_smul_smul₀ ht.ne' f⟩⟩
  change MapsTo (t • f) K (Metric.ball 0 r)
  intro x hx
  rw [Metric.mem_ball,dist_zero_right,ContinuousMap.smul_apply,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht]
  have upper : |f x| ≤ M := (hf x).trans ((le_abs_self _).trans (bound x hx))
  exact (mul_lt_mul_of_pos_left (upper.trans_lt ((le_abs_self M).trans_lt (lt_add_one _))) ht).trans_eq
    (div_mul_cancel₀ r (by positivity : |M| + 1 ≠ 0))

-- Multiplication by g takes the Banach unit ball onto the order interval.
private lemma lowerBounded (p : Seminorm ℝ C(X,ℝ)) (lower : LowerSemicontinuous p) :
    BoundedOnIntervals p := by
  intro g positive
  let multiply : (X →ᵇ ℝ) →ₗ[ℝ] C(X,ℝ) :=
    { toFun := fun b => ⟨fun x => g x * b x,g.continuous.mul b.continuous⟩
      map_add' := by intro a b; ext x; exact mul_add (g x) (a x) (b x)
      map_smul' := by
        intro a b
        ext x
        change g x * (a * b x) = a * (g x * b x)
        exact mul_left_comm _ _ _ }
  have cont : Continuous multiply := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (X →ᵇ ℝ) × X => g z.2 * z.1 z.2)
    exact (g.continuous.comp continuous_snd).mul continuous_eval
  let q := p.comp multiply
  have continuous : Continuous q := by
    apply q.continuous_of_lowerSemicontinuous
    exact lowerSemicontinuous_iff_isClosed_preimage.mpr fun b => (lower.isClosed_preimage b).preimage cont
  obtain ⟨δ,pos,small⟩ := Metric.mem_nhds_iff.mp
    ((Seminorm.continuous_iff (p := q) zero_lt_one).mp continuous)
  refine ⟨1 / (δ/2),?_⟩
  rintro _ ⟨f,hf,rfl⟩
  let ratio : C(X,ℝ) := ⟨fun x => f x / g x,f.continuous.div g.continuous (fun x => (positive x).ne')⟩
  have unit (x : X) : ‖ratio x‖ ≤ 1 := by
    change ‖f x / g x‖ ≤ 1
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (positive x),div_le_iff₀ (positive x),one_mul]
    exact hf x
  let b := BoundedContinuousFunction.mkOfBound ratio (2 * 1) (BoundedContinuousFunction.dist_le_two_norm' unit)
  have bound : ‖b‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr unit
  have inside : (δ/2) • b ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos pos)]
    exact (mul_le_of_le_one_right (half_pos pos).le bound).trans_lt (half_lt_self pos)
  have estimate := q.mem_ball_zero.mp (small inside)
  have same : multiply b = f := by
    ext x
    exact mul_div_cancel₀ (f x) (positive x).ne'
  rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (half_pos pos),mul_comm] at estimate
  apply (le_div_iff₀ (half_pos pos)).mpr
  change p (multiply b) * (δ/2) < 1 at estimate
  rw [same] at estimate
  exact estimate.le

end CompactOpenTests

open CompactOpenTests

theorem p374_l15 (bornological : BornologicalVectorSpace C(X,ℝ)) : Realcompact X := by
  refine Subset.antisymm (fun point finite => ?_) p180_l43
  let z : Upsilon X := ⟨point,finite⟩
  by_contra missing
  have cont := bornological.2.2 (evaluation z) (boundedEvaluation z)
  have near : {f : C(X,ℝ) | evaluation z f < 1} ∈ 𝓝 0 :=
    (cont.tendsto 0) (gt_mem_nhds (by simp))
  obtain ⟨K,compact,r,pos,window⟩ := p301_l24 near
  have outside : z ∉ upsilonMap '' K := by
    rintro ⟨x,_,eq⟩
    exact missing ⟨x,congrArg Subtype.val eq⟩
  obtain ⟨g,zero,one,_⟩ := p081_l10.mp inferInstance z _
    (compact.image upsilonContinuous).isClosed outside
  let F : C(↥(Upsilon X),ℝ) := 1 - g
  let f : C(X,ℝ) := ⟨F ∘ upsilonMap,F.continuous.comp upsilonContinuous⟩
  have bound : ‖extend f z‖ < 1 := window (show MapsTo f K (Metric.ball 0 r) from by
    intro x hx
    have h : g (upsilonMap x) = 1 := one (mem_image_of_mem _ hx)
    simpa [f,F,h] using (Metric.mem_ball_self pos : (0 : ℝ) ∈ Metric.ball 0 r))
  rw [unique f F (fun _ => rfl) z] at bound
  have h : g z = 0 := zero rfl
  simp [F,h] at bound
abbrev BornologicalCompactOpenForcesRealcompact := @p374_l15

private lemma continuousOfIntervals (real : Realcompact X) (p : Seminorm ℝ C(X,ℝ))
    (bounded : BoundedOnIntervals p) : Continuous p := by
  let K := eta ⁻¹' carrier p
  have contained : carrier p ⊆ range eta := (carrierFinite p bounded).trans
    (show Upsilon X = range eta from real).le
  have compact : IsCompact K := etaEmbedding.isCompact_iff.mpr (by
    unfold K
    rw [image_preimage_eq_of_subset contained]
    exact (carrierClosed p).isCompact)
  obtain ⟨M,upper⟩ := bounded 1 (fun _ => zero_lt_one)
  apply Seminorm.continuous' (r := M)
  filter_upwards [ContinuousMap.eventually_mapsTo compact isOpen_Ioo
    (f := (0 : C(X,ℝ))) (U := Ioo (-1) 1) (fun _ _ => by simp)] with f small
  let g : C(X,ℝ) := ⟨fun x => max (-1) (min 1 (f x)),
    continuous_const.max (continuous_const.min f.continuous)⟩
  have unit : ∀ x, |g x| ≤ 1 := fun x => abs_le.mpr
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  let A := {x | f x ≠ g x}
  have away : Disjoint (closure (eta '' A)) (carrier p) := by
    refine disjoint_left.mpr fun z hz member => ?_
    obtain ⟨x,rfl⟩ := contained member
    have near : x ∈ closure A := by
      rw [etaEmbedding.closure_eq_preimage_closure_image]; exact hz
    obtain ⟨y,hy,different⟩ := mem_closure_iff.mp near _
      ((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).preimage f.continuous)
      (small (show x ∈ K from member))
    change -1 < f y ∧ f y < 1 at hy
    exact different (by simp [g,min_eq_right hy.2.le,max_eq_right hy.1.le])
  obtain ⟨mask,zero,estimate⟩ := eraseCompact p isClosed_closure.isCompact away
  have killed : mask * (f - g) = 0 := by
    ext x
    by_cases same : f x = g x
    · simp [same]
    · have h := zero x (subset_closure (mem_image_of_mem _ (show x ∈ A from same)))
      simp [h]
  apply p.mem_closedBall_zero.mpr
  exact (compareTests p f g (by simpa [killed] using estimate (f - g))).trans
    (upper (mem_image_of_mem _ (show g ∈ {u : C(X,ℝ) | ∀ x, |u x| ≤ 1} from unit)))

theorem p386_l15 (real : Realcompact X) : BornologicalVectorSpace C(X,ℝ) := by
  refine ⟨⟨inferInstance,inferInstance⟩,inferInstance,fun p bounded => ?_⟩
  exact continuousOfIntervals real p fun g _ => bounded _ (boundedInterval g)
abbrev RealcompactGivesBornologicalCompactOpen := @p386_l15

theorem p386_l15_a_counterexample (real : Realcompact X) : BarrelledSpace ℝ C(X,ℝ) :=
  ⟨fun p lower => continuousOfIntervals real p (lowerBounded p lower)⟩
abbrev RealcompactGivesBarrelledCompactOpen := @p386_l15_a_counterexample

-- Barrelled instead of possibly not barrelled, because of Errata Wilansky-112.
theorem p386_l15_a_corrected (real : Realcompact X) :
    BornologicalVectorSpace C(X,ℝ) ∧ BarrelledSpace ℝ C(X,ℝ) :=
  ⟨p386_l15 real,p386_l15_a_counterexample real⟩
abbrev RealcompactGivesBornologicalBarrelledCompactOpen := @p386_l15_a_corrected

end Wilansky.TopologyForAnalysis.Appendix
