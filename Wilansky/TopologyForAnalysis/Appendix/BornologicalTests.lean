import Wilansky.TopologyForAnalysis.Appendix.FiniteSequences
import Wilansky.TopologyForAnalysis.Chapter08.Boundedness
import Wilansky.TopologyForAnalysis.Chapter13.JointObstructions
import Mathlib.Topology.ContinuousMap.LocallyConvex

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology Chapter04 Chapter08 Chapter12 Chapter13
open scoped Pointwise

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

-- If every shrinking tube carries a nonzero test, rescale those tests.
-- They vanish eventually on each compact set but have unbounded p-values.
private lemma carrierFinite (p : Seminorm ℝ C(X,ℝ))
    (bounded : ∀ S : Set C(X,ℝ), VectorBounded S → BddAbove (p '' S)) :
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
  have limit : Tendsto f atTop (𝓝 0) := by
    intro V near
    change ∀ᶠ n in atTop, f n ∈ V
    obtain ⟨K,compact,r,pos,window⟩ := p301_l24 near
    rcases K.eq_empty_or_nonempty with empty | inhabited
    · exact Eventually.of_forall fun n => window (show MapsTo (f n) K (Metric.ball 0 r) by
        rw [empty]; exact mapsTo_empty _ _)
    obtain ⟨x,_,least⟩ := compact.exists_isMinOn inhabited
      (F.continuous.comp etaContinuous).abs.continuousOn
    obtain ⟨N,hN⟩ := exists_nat_gt (1 / |F (eta x)|)
    filter_upwards [eventually_ge_atTop N] with n hn
    apply window
    change MapsTo (f n) K (Metric.ball 0 r)
    intro y hy
    have lt : 1 < (n : ℝ) * |F (eta x)| :=
      (div_lt_iff₀ (abs_pos.mpr (avoids x))).mp (hN.trans_le (by exact_mod_cast hn))
    have miss : eta y ∉ U n :=
      (lt.trans_le (mul_le_mul_of_nonneg_left (least hy) (Nat.cast_nonneg n))).not_gt
    rw [supported n y miss]
    exact Metric.mem_ball_self pos
  have small : VectorBounded (range f) := by
    intro V near
    obtain ⟨M,estimate⟩ := absorbs_iff_norm.mp ((limit.isCompact_insert_range.isVonNBounded ℝ) near)
    exact ⟨M,(subset_insert _ _).trans (estimate M (by rw [Real.norm_eq_abs]; exact le_abs_self _))⟩
  obtain ⟨b,upper⟩ := bounded (range f) small
  obtain ⟨n,lt⟩ := exists_nat_gt b
  exact (lt.trans (grows n)).not_ge (upper (mem_image_of_mem _ (mem_range_self n)))

private lemma boundedUnit : VectorBounded {f : C(X,ℝ) | ∀ x, |f x| ≤ 1} := by
  intro V near
  obtain ⟨K,_,r,pos,window⟩ := p301_l24 near
  refine ⟨(r/2)⁻¹,fun f hf => ⟨(r/2) • f,window ?_,inv_smul_smul₀ (half_pos pos).ne' f⟩⟩
  change MapsTo ((r/2) • f) K (Metric.ball 0 r)
  intro x _
  rw [Metric.mem_ball,dist_zero_right,ContinuousMap.smul_apply,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (half_pos pos)]
  exact (mul_le_of_le_one_right (half_pos pos).le (hf x)).trans_lt (half_lt_self pos)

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

theorem p386_l15 (real : Realcompact X) : BornologicalVectorSpace C(X,ℝ) := by
  refine ⟨⟨inferInstance,inferInstance⟩,inferInstance,fun p bounded => ?_⟩
  let K := eta ⁻¹' carrier p
  have contained : carrier p ⊆ range eta := (carrierFinite p bounded).trans
    (show Upsilon X = range eta from real).le
  have compact : IsCompact K := etaEmbedding.isCompact_iff.mpr (by
    unfold K
    rw [image_preimage_eq_of_subset contained]
    exact (carrierClosed p).isCompact)
  obtain ⟨M,upper⟩ := bounded _ boundedUnit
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
abbrev RealcompactGivesBornologicalCompactOpen := @p386_l15

end Wilansky.TopologyForAnalysis.Appendix
