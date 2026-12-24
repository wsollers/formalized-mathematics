import Tao.Analysis2.Chapter06.CompositionError
import Tao.Analysis2.Chapter06.DerivativeMatrix

/-! Theorem 6.4.1 and Exercise 6.4.3, PDF 142–144.
Use the sequence test of Proposition 3.1.5 and squeeze by
the two remainders. The proof also applies on relative domains,
as needed for the one-variable rule and composition with a
linear map. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology

variable {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p]
variable {E : Set (RowVector n)} {F : Set (RowVector m)} {x : RowVector n}
variable {f L : RowVector n → RowVector m} {g K : RowVector m → RowVector p}

theorem withinError (hd : HasTotalDerivative E f x L) :
    Tendsto (relativeError f L x) (𝓝[E] x) (𝓝 0) := by
  have h := (totalDerivativeBridge hd.1 hd.2.1 hd.2.2.1).mp hd
  rw [hasFDerivWithinAt_iff_tendsto] at h
  unfold relativeError
  simp_rw [sub_add_eq_sub_sub,div_eq_inv_mul]
  exact h

theorem continuousWithinDerivative (hd : HasTotalDerivative E f x L) : ContinuousWithinAt f E x := by
  obtain ⟨A,_,hA⟩ := exercise_6_1_4_bound hd.2.2.1
  have ht : Tendsto (fun y => ‖y-x‖) (𝓝[E] x) (𝓝 0) := by
    simpa using ((continuous_id.sub (continuous_const (y := x))).norm.tendsto x).mono_left
      (nhdsWithin_le_nhds (s := E))
  have hu := ((withinError hd).add_const A).mul ht
  rw [mul_zero] at hu
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => norm_nonneg _) (p142_l20 hd.2.2.1 hA f x)

theorem compositionSequence (hm : MapsTo f E F) (hf : HasTotalDerivative E f x L)
    (hg : HasTotalDerivative F g (f x) K) (u : ℕ → RowVector n)
    (hu : Tendsto u atTop (𝓝[E \ {x}] x)) :
    Tendsto (relativeError (g ∘ f) (K ∘ L) x ∘ u) atTop (𝓝 0) := by
  obtain ⟨A,_,hA⟩ := exercise_6_1_4_bound hf.2.2.1
  obtain ⟨B,_,hB⟩ := exercise_6_1_4_bound hg.2.2.1
  have ht := hf.2.2.2.comp hu
  have hv : Tendsto (f ∘ u) atTop (𝓝[F] (f x)) :=
    ((continuousWithinDerivative hf).tendsto_nhdsWithin hm).comp
      (hu.mono_right (nhdsWithin_mono _ sdiff_subset))
  have hg' := (withinError hg).comp hv
  have hs := (hg'.mul (ht.add_const A)).add (ht.const_mul B)
  rw [zero_mul,mul_zero,zero_add] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
  · exact .of_forall fun k => div_nonneg (norm_nonneg _) (norm_nonneg _)
  · filter_upwards [hu.eventually self_mem_nhdsWithin] with k hk
    exact compositionErrorBound hf.2.2.1 hg.2.2.1 hA hB f g x (u k) hk.2

theorem relativeChain (hm : MapsTo f E F) (hf : HasTotalDerivative E f x L)
    (hg : HasTotalDerivative F g (f x) K) :
    HasTotalDerivative E (g ∘ f) x (K ∘ L) :=
  ⟨hf.1,hf.2.1,exercise_6_1_2 hg.2.2.1 hf.2.2.1,
    tendsto_iff_seq_tendsto.mpr (compositionSequence hm hf hg)⟩

theorem theorem_6_4_1 (hm : MapsTo f E F) (hx : x ∈ interior E)
    (hf : HasTotalDerivative E f x L) (hy : f x ∈ interior F)
    (hg : HasTotalDerivative F g (f x) K) :
    HasTotalDerivative E (g ∘ f) x (K ∘ L) ∧
    ∀ (df : ∃ L, HasTotalDerivative E f x L) (dg : ∃ K, HasTotalDerivative F g (f x) K)
      (dc : ∃ T, HasTotalDerivative E (g ∘ f) x T),
      totalDerivative dc = totalDerivative dg ∘ totalDerivative df := by
  have h := relativeChain hm hf hg
  refine ⟨h,fun df dg dc => ?_⟩
  rw [← (p134_l36 hx dc).2.2 _ h,← (p134_l36 hy dg).2.2 _ hg,← (p134_l36 hx df).2.2 _ hf]

abbrev MultivariableChainRule := @theorem_6_4_1
abbrev exercise_6_4_3 := @theorem_6_4_1
abbrev VerifyMultivariableChainRule := @exercise_6_4_3

theorem p142_l30 (hm : MapsTo f E F) (hx : x ∈ interior E) (hy : f x ∈ interior F)
    (hf : HasTotalDerivative E f x L) (hg : HasTotalDerivative F g (f x) K) :
    HasTotalDerivative E (g ∘ f) x (matrixAction (matrixProduct (imageColumns K) (imageColumns L))) ∧
    imageColumns (K ∘ L) = matrixProduct (imageColumns K) (imageColumns L) := by
  have he : K ∘ L = matrixAction (matrixProduct (imageColumns K) (imageColumns L)) := by
    rw [← lemma_6_1_16,← p131_l16 hg.2.2.1,← p131_l16 hf.2.2.1]
  exact ⟨he ▸ (theorem_6_4_1 hm hx hf hy hg).1,remark_6_1_15 _ he⟩

abbrev MatrixChainRule := @p142_l30

theorem exercise_6_4_1 (hL : LinearTransformation L) :
    ContinuouslyDifferentiable univ L ∧
    (∀ x, HasTotalDerivative univ L x L) ∧
    ∀ x, derivativeMatrix (fun j _ => L (basisRow j)) x = imageColumns L := by
  have hd (x : RowVector n) : HasTotalDerivative univ L x L :=
    totalDerivativeOfLinear hL (mem_univ _) (interiorAccumulation (by simp))
  exact ⟨⟨fun j _ => L (basisRow j),fun j x _ => (p137_l29 (by simp) (hd x) j).1,
    fun _ => continuousOn_const⟩,hd,fun _ => rfl⟩

abbrev DerivativeOfLinearTransformation := @exercise_6_4_1

theorem p143_l31 (hf : HasTotalDerivative E f x L) (hK : LinearTransformation K) :
    HasTotalDerivative E (K ∘ f) x (K ∘ L) :=
  relativeChain (mapsTo_univ _ _) hf ((exercise_6_4_1 hK).2.1 _)

abbrev PostcomposeByLinearMap := @p143_l31

end

end Tao.Analysis2.Chapter06
