import Wilansky.TopologyForAnalysis.Chapter14.HausdorffArrows
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Logic.Denumerable

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set CategoryTheory Chapter05

private abbrev mixedLine := ℝ ⊕ ℕ
private def projectLine : mixedLine → ℝ := Sum.elim id (fun _ => 0)

private theorem mixedReversible : Reversible mixedLine := by
  intro perm cont
  let onLine := fun x : ℝ => projectLine (perm (.inl x))
  have regular : Continuous onLine :=
    (show Continuous projectLine from continuous_sum_dom.mpr
      ⟨continuous_id,continuous_const⟩).comp (cont.comp continuous_inl)
  have stays (x : ℝ) : perm (.inl x) = .inl (onLine x) := by
    unfold onLine
    cases image : perm (.inl x) with
    | inl y => rfl
    | inr n =>
      have isolated : IsOpen ({Sum.inr n} : Set mixedLine) := by
        rw [← image_singleton]
        exact isOpenMap_inr _ (isOpen_discrete _)
      have opened := isolated.preimage (cont.comp (continuous_inl (Y := ℕ)))
      apply False.elim
      apply not_isOpen_singleton x
      convert opened using 1
      ext y
      change y = x ↔ perm (.inl y) = .inr n
      rw [← image,perm.injective.eq_iff,Sum.inl.injEq]
  have one : Function.Injective onLine := by
    intro x y same
    exact Sum.inl.inj (perm.injective (by rw [stays,stays,same]))
  have dense : Dense (range onLine) := by
    apply ((countable_range (fun n : ℕ => projectLine (perm (.inr n)))).dense_compl ℝ).mono
    intro y outside
    obtain ⟨x | n,hit⟩ := perm.surjective (.inl y)
    · exact ⟨x,congrArg projectLine hit⟩
    exact False.elim (outside ⟨n,congrArg projectLine hit⟩)
  have onto : Function.Surjective onLine := by
    intro y
    obtain ⟨_,below,a,rfl⟩ := dense.inter_open_nonempty (Iio y) isOpen_Iio (nonempty_Iio y)
    obtain ⟨_,above,b,rfl⟩ := dense.inter_open_nonempty (Ioi y) isOpen_Ioi (nonempty_Ioi y)
    exact intermediate_value_univ a b regular ⟨le_of_lt below,le_of_lt above⟩
  let linePerm := Equiv.ofBijective onLine ⟨one,onto⟩
  apply continuous_sum_dom.mpr
  refine ⟨?_,continuous_of_discreteTopology⟩
  have same : perm.symm ∘ Sum.inl = Sum.inl ∘ linePerm.symm := by
    funext y
    apply perm.injective
    rw [Function.comp_apply,perm.apply_symm_apply,Function.comp_apply,stays]
    exact congrArg Sum.inl (linePerm.apply_symm_apply y).symm
  rw [same]
  exact continuous_inl.comp (problem_5_1_207_c linePerm regular)

private abbrev labels := {q : ℚ // (q : ℝ) < 0} ⊕ ℕ
private def scatter : labels → mixedLine :=
  Sum.elim (fun q => .inl (q.val : ℝ)) Sum.inr

theorem problem_14_3_102_counterexample :
    Reversible (ℝ ⊕ ℕ) ∧ ¬ ReversibleObject (asHaus (ℝ ⊕ ℕ)) := by
  letI := (nonempty_denumerable labels).some
  let code := (Denumerable.eqv labels).symm
  let fold : mixedLine → mixedLine := Sum.elim (Sum.inl ∘ Real.exp) (scatter ∘ code)
  have regular : Continuous fold := continuous_sum_dom.mpr
    ⟨continuous_inl.comp Real.continuous_exp,continuous_of_discreteTopology⟩
  have avoids (p : labels) (y : ℝ) (positive : 0 ≤ y) : scatter p ≠ .inl y := by
    cases p with
    | inl q => exact fun eq => q.property.not_ge (positive.trans (Sum.inl.inj eq).ge)
    | inr n => exact fun eq => Sum.noConfusion eq
  have one : Function.Injective fold := by
    rintro (x | m) (y | n) eq
    · exact congrArg Sum.inl (Real.exp_injective (Sum.inl.inj eq))
    · exact False.elim (avoids (code n) _ (Real.exp_pos x).le eq.symm)
    · exact False.elim (avoids (code m) _ (Real.exp_pos y).le eq)
    have injective : Function.Injective scatter := by
      rintro (q | a) (r | b) same
      · exact congrArg Sum.inl (Subtype.ext (Rat.cast_injective (Sum.inl.inj same)))
      · cases same
      · cases same
      exact congrArg Sum.inr (Sum.inr.inj same)
    exact congrArg Sum.inr (code.injective (injective eq))
  have packed (p : labels) : scatter p ∈ range fold :=
    ⟨.inr (code.symm p),congrArg scatter (code.apply_symm_apply p)⟩
  have dense : DenseRange fold := by
    rintro (y | n)
    · have rationals : Dense (range (fun q : ℚ => (q : ℝ)) ∩ {0}ᶜ) :=
        (show Dense (range (fun q : ℚ => (q : ℝ))) from Rat.denseRange_cast).inter_of_isOpen_right
          (dense_compl_singleton _) isOpen_compl_singleton
      have closed := (isClosed_closure (s := range fold)).preimage continuous_inl
      refine closure_minimal (s := range (fun q : ℚ => (q : ℝ)) ∩ {0}ᶜ) ?_ closed (rationals y)
      rintro _ ⟨⟨q,rfl⟩,nonzero⟩
      apply subset_closure
      rcases lt_or_gt_of_ne (show (q : ℝ) ≠ 0 from nonzero) with neg | pos
      · exact packed (.inl ⟨q,neg⟩)
      exact ⟨.inl (Real.log q),congrArg Sum.inl (Real.exp_log pos)⟩
    exact subset_closure (packed (.inr n))
  let f : asHaus mixedLine ⟶ asHaus mixedLine :=
    ObjectProperty.homMk (TopCat.ofHom (X := mixedLine) (Y := mixedLine) ⟨fold,regular⟩)
  refine ⟨mixedReversible,fun reversible => ?_⟩
  haveI : IsIso f := reversible f (epicOfDense dense) ((problem_14_3_6 f).mpr one)
  have hit : fold ((inv f).hom (.inl 0)) = .inl 0 :=
    congrArg (fun g : asHaus mixedLine ⟶ asHaus mixedLine => g.hom (.inl 0)) (IsIso.inv_hom_id f)
  generalize (inv f).hom (.inl 0) = source at hit
  cases source with
  | inl x => exact (Real.exp_pos x).ne' (Sum.inl.inj hit)
  | inr n => exact avoids (code n) 0 le_rfl hit
abbrev ReversibleSumWithProperEpicSelfInjection := problem_14_3_102_counterexample -- 334:22-24 | A line with a countable discrete summand is reversible for permutations, but admits a dense injective endomorphism missing zero. | Set.Countable.dense_compl,Denumerable.eqv

end Wilansky.TopologyForAnalysis.Chapter14
