import Trench.IntroductionToRealAnalysis.Chapter08.Compactness
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Filter Set Metric Topology
variable {K : Type*} [MetricSpace K] [CompactSpace K] {F : Set C(K,ℝ)}

def definition_8_2_10_a (F : Set C(K,ℝ)) := ∃ M, ∀ f ∈ F, ∀ x, |f x| ≤ M
abbrev CommonBound := @definition_8_2_10_a
def definition_8_2_10_b (F : Set C(K,ℝ)) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : K, dist x y < δ → ∀ f ∈ F, |f x-f y| ≤ ε
abbrev CommonModulus := @definition_8_2_10_b

theorem p552_l03 (f : C(K,ℝ)) : CommonBound {f} ∧ UniformContinuous f := by
  refine ⟨⟨‖f‖,?_⟩,CompactSpace.uniformContinuous_of_continuous f.continuous⟩
  rintro g rfl x
  simpa using g.norm_coe_le_norm x
abbrev IndividualCompactBounds := @p552_l03

lemma commonFromCompact (k : IsCompact F) : CommonBound F ∧ CommonModulus F := by
  letI : CompactSpace F := isCompact_iff_compactSpace.mp k
  have u : Continuous (fun z : F × K => z.1.val z.2) :=
    (continuous_subtype_val.comp continuous_fst).eval continuous_snd
  have v := CompactSpace.uniformContinuous_of_continuous u
  obtain ⟨M,hM⟩ := (k.image continuous_norm).bddAbove
  refine ⟨⟨M,fun f hf x => ?_⟩,fun ε e => ?_⟩
  · exact (Real.norm_eq_abs _).symm.trans_le ((f.norm_coe_le_norm x).trans (hM ⟨f,hf,rfl⟩))
  obtain ⟨δ,d,h⟩ := Metric.uniformContinuous_iff.mp v ε e
  refine ⟨δ,d,fun x y hxy f hf => ?_⟩
  rw [← Real.dist_eq]
  exact (h (a := (⟨f,hf⟩,x)) (b := (⟨f,hf⟩,y)) (by simpa [Prod.dist_eq,d] using hxy)).le

lemma closureCompact (b : CommonBound F) (m : CommonModulus F) : IsCompact (closure F) := by
  obtain ⟨M,hM⟩ := b
  let E := ContinuousMap.isometryEquivBoundedOfCompact K ℝ
  have h : IsCompact (closure (E '' F)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc
    · rintro _ x ⟨f,hf,rfl⟩
      exact abs_le.mp (hM f hf x)
    apply UniformEquicontinuous.equicontinuous
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε e
    obtain ⟨δ,d,k⟩ := m _ (half_pos e)
    refine ⟨δ,d,?_⟩
    rintro x y l ⟨_,f,hf,rfl⟩
    rw [Real.dist_eq]
    exact (k x y l f hf).trans_lt (half_lt_self e)
  have a := h.image E.symm.continuous
  change IsCompact (E.symm.toHomeomorph '' closure (E '' F)) at a
  rwa [E.symm.toHomeomorph.image_closure,image_image,
    show (fun x => E.symm.toHomeomorph (E x)) = id from funext E.symm_apply_apply,image_id] at a

theorem theorem_8_2_11 : IsCompact F ↔ IsClosed F ∧ CommonBound F ∧ CommonModulus F := by
  refine ⟨fun k => ⟨k.isClosed,commonFromCompact k⟩,?_⟩
  rintro ⟨c,b,m⟩
  simpa [c.closure_eq] using closureCompact b m
abbrev CompactContinuousFamily := @theorem_8_2_11

theorem p553_l07 {I : Type*} [Finite I] (knots : I → K) (levels : Set ℝ)
    (q : levels.Finite) (G : Set C(K,ℝ)) (values : ∀ g ∈ G, ∀ i, g (knots i) ∈ levels)
    (pieces : ∀ x : K, ∃ i j : I, ∃ t : ℝ,
      ∀ g ∈ G, g x = (1-t)*g (knots i) + t*g (knots j)) : G.Finite := by
  letI := q.to_subtype
  let encode (g : G) (i : I) : levels := ⟨g.val (knots i),values _ g.property i⟩
  have inj : Function.Injective encode := by
    intro g f e
    apply Subtype.ext
    ext x
    obtain ⟨i,j,t,k⟩ := pieces x
    have h (l : I) : g.val (knots l) = f.val (knots l) :=
      congrArg Subtype.val (congrFun e l)
    rw [k _ g.property,k _ f.property,h i,h j]
  exact Set.finite_coe_iff.mp (Finite.of_injective encode inj)
abbrev FinitePiecewiseLinearTable := @p553_l07

theorem p553_l15_counterexample :
    ¬ ∀ x y u v : ℝ, |x-y| = |x-u| + |u-v| + |v-y| := by
  intro h
  have := h 0 0 1 1
  norm_num at this
abbrev PolygonalEqualityFails := p553_l15_counterexample
theorem p553_l15_corrected {x y u v z ε : ℝ} (a : |x-u| < ε) (b : |u-v| ≤ ε)
    (c : |v-y| < ε) (d : z ∈ uIcc x y) (w : ℝ) (e : |w-u| ≤ ε) :
    |x-y| ≤ |x-u| + |u-v| + |v-y| ∧ |x-y| < 3*ε ∧ |w-z| < 5*ε := by
  have p := abs_sub_le x u y
  have q := abs_sub_le u v y
  have r : |x-z| ≤ |x-y| := by
    rw [abs_le]
    rcases mem_uIcc.mp d with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
      constructor <;> linarith [h.1,h.2]
    rw [abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    constructor <;> linarith [h.1,h.2]
  exact ⟨by linarith,by linarith,by linarith [abs_sub_le w u z,abs_sub_le u x z,abs_sub_comm u x]⟩
abbrev PolygonalInterpolationBounds := @p553_l15_corrected

theorem p553_l31 (b : CommonBound F) (m : CommonModulus F) :
    CommonBound (closure F) ∧ CommonModulus (closure F) ∧ IsClosed (closure F) ∧
    ∀ f, f ∈ closure F ↔ ∃ u : ℕ → C(K,ℝ), (∀ n, u n ∈ F) ∧
      TendstoUniformly (fun n t => u n t) f atTop := by
  obtain ⟨h,l⟩ := commonFromCompact (closureCompact b m)
  refine ⟨h,l,isClosed_closure,fun f => ?_⟩
  simp only [mem_closure_iff_seq_limit,ContinuousMap.tendsto_iff_tendstoUniformly]
abbrev UniformClosurePreservesEstimates := @p553_l31

theorem theorem_8_2_12 (i : F.Infinite) (b : CommonBound F) (m : CommonModulus F) :
    ∃ u : ℕ → C(K,ℝ), Function.Injective u ∧ (∀ n, u n ∈ F) ∧
      ∃ f ∈ closure F, TendstoUniformly (fun n t => u n t) f atTop := by
  let u := i.natEmbedding F
  obtain ⟨f,hf,φ,k,t⟩ := (closureCompact b m).tendsto_subseq
    (fun n => subset_closure (u n).property)
  refine ⟨fun n => (u (φ n)).val,Subtype.val_injective.comp (u.injective.comp k.injective),
    fun n => (u (φ n)).property,f,hf,ContinuousMap.tendsto_iff_tendstoUniformly.mp t⟩
abbrev UniformlyConvergentDistinctSelection := @theorem_8_2_12
end Trench.IntroductionToRealAnalysis.Chapter08
