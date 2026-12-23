import Kinsey.TopologyOfSurfaces.Chapter08.Moves
import Kinsey.TopologyOfSurfaces.Chapter08.Functor

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Chapter06 Chapter07
noncomputable section

theorem p179_l02 (P Q R : PlaneChain) (a : Same P R) (b : Same Q R) : Same P Q :=
  a.trans b.symm
abbrev CompareViaCommonDiagram := p179_l02

theorem p179_l09 (P Q : PlaneChain)
    (h : Relation.EqvGen Move P Q) : Same P Q := by
  induction h with
  | rel _ _ e => exact lemma_8_1 _ _ (.inl e)
  | refl _ => exact ⟨⟨LinearEquiv.refl _ _⟩,⟨LinearEquiv.refl _ _⟩,⟨LinearEquiv.refl _ _⟩⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh
abbrev CutAndReassemble := p179_l09

/-- In adapted bases an elementary expansion adds an independent pair
with unit incidence. At a given degree the extra summands are the pairs
ending here and the pairs starting here. -/
structure Expansion (S T : Graded) where
  inc : Action S T
  aux : ℕ → Type
  [extra : ∀ k, AddCommGroup (aux k)]
  atZero : T.C 0 ≃ₗ[ℤ] S.C 0 × aux 0
  above : ∀ k, T.C (k+1) ≃ₗ[ℤ] S.C (k+1) × aux (k+1) × aux k
  incZero : ∀ x, atZero (inc.m 0 x) = (x,0)
  incAbove : ∀ k x, above k (inc.m (k+1) x) = (x,0,0)
  ends : ∀ y, atZero (T.d 0 y) = (S.d 0 (above 0 y).1,(above 0 y).2.2)
  next : ∀ k y, above k (T.d (k+1) y) =
    (S.d (k+1) (above (k+1) y).1,(above (k+1) y).2.2,0)

attribute [instance] Expansion.extra

theorem p178_l32 {S T : Graded} (a : Expansion S T) (j : ℕ) :
    Function.Bijective (a.inc.arrow j).onH := by
  apply detects
  · intro x y h
    change T.d j y = a.inc.m j x at h
    refine ⟨(a.above j y).1,?_⟩
    change S.d j (a.above j y).1 = x
    cases j with
    | zero =>
      have e := congrArg a.atZero h
      rw [a.ends,a.incZero] at e
      exact congrArg Prod.fst e
    | succ j =>
      have e := congrArg (a.above j) h
      rw [a.next,a.incAbove] at e
      exact congrArg Prod.fst e
  · intro y hy
    change T.C j at y
    cases j with
    | zero =>
      refine ⟨(a.atZero y).1,rfl,(a.above 0).symm (0,0,(a.atZero y).2),?_⟩
      apply a.atZero.injective
      change a.atZero (T.d 0 _) = a.atZero (y - a.inc.m 0 _)
      rw [a.ends,LinearEquiv.apply_symm_apply,map_sub,a.incZero]
      apply Prod.ext <;> simp
    | succ j =>
      change T.d j y = 0 at hy
      have both : S.d j (a.above j y).1 = 0 ∧ (a.above j y).2.2 = 0 := by
        cases j with
        | zero =>
          have e := a.ends y
          rw [hy,map_zero] at e
          exact Prod.mk.inj e.symm
        | succ i =>
          have e := a.next i y
          rw [hy,map_zero] at e
          exact ⟨congrArg Prod.fst e.symm,congrArg (fun p => p.2.1) e.symm⟩
      refine ⟨(a.above j y).1,both.1,(a.above (j+1)).symm (0,0,(a.above j y).2.1),?_⟩
      apply (a.above j).injective
      change a.above j (T.d (j+1) _) = a.above j (y - a.inc.m (j+1) _)
      rw [a.next,LinearEquiv.apply_symm_apply,map_sub,a.incAbove]
      apply Prod.ext
      · simp
      · apply Prod.ext <;> simp [both.2]
abbrev UnitPairCancellationAnyDegree := @p178_l32

def expands (S T : Graded) := Nonempty (Expansion S T)

lemma sequenceIso {S T : Graded} (h : Relation.ReflTransGen expands S T) (j : ℕ) :
    Iso (S.window j) (T.window j) := by
  induction h with
  | refl => exact ⟨LinearEquiv.refl _ _⟩
  | tail _ e ih =>
    obtain ⟨a⟩ := e
    exact ih.trans ⟨LinearEquiv.ofBijective _ (p178_l32 a j)⟩

theorem corollary_8_5_elementary (S T R : Graded) (a : Relation.ReflTransGen expands S R)
    (b : Relation.ReflTransGen expands T R) (j : ℕ) : Iso (S.window j) (T.window j) :=
  (sequenceIso a j).trans (sequenceIso b j).symm
abbrev CommonExpansionAnyDegree := corollary_8_5_elementary

end
end Kinsey.TopologyOfSurfaces.Chapter08
