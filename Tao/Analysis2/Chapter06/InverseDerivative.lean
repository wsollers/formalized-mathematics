import Tao.Analysis2.Chapter06.MultivariableChainRule

/-! Lemma 6.7.1 and the first step of Theorem 6.7.2.
Differentiate the inverse identities on the two open sets and
use uniqueness of the total derivative of the identity. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Function

variable {n m : ℕ} [NeZero n] [NeZero m]
variable {E U V : Set (RowVector n)} {x : RowVector n}
variable {f g L K : RowVector n → RowVector n}

theorem lemma_6_7_1 (hL : LinearTransformation L) (hb : Bijective L) :
    LinearTransformation (invFun L) := by
  have hr := rightInverse_invFun hb.2
  constructor
  · intro u v
    apply hb.1
    rw [hr _,hL.1,hr _,hr _]
  · intro u c
    apply hb.1
    rw [hr _,hL.2,hr _]

abbrev LinearInverse := @lemma_6_7_1
abbrev exercise_6_7_2 := @lemma_6_7_1
abbrev VerifyLinearInverse := @exercise_6_7_2

theorem derivativeInterior {F A : RowVector n → RowVector m} (hx : x ∈ interior E)
    (hd : HasTotalDerivative E F x A) (hu : x ∈ interior U) :
    HasTotalDerivative U F x A := by
  refine ⟨interior_subset hu,interiorAccumulation hu,hd.2.2.1,?_⟩
  rw [puncturedInterior hu,← puncturedInterior hx]
  exact hd.2.2.2

theorem derivativeIdentity (hx : x ∈ interior U) : HasTotalDerivative U id x id :=
  totalDerivativeOfLinear (example_6_1_9 n).2.2 (interior_subset hx) (interiorAccumulation hx)

theorem p150_l18 (hu : x ∈ interior U) (hv : f x ∈ interior V)
    (hf : MapsTo f U V) (hi : LeftInvOn g f U)
    (hd : HasTotalDerivative U f x L) (hk : HasTotalDerivative V g (f x) K) :
    K ∘ L = id :=
  p134_l48 hu (show EqOn (g ∘ f) id U from fun _ hx => hi hx)
    (theorem_6_4_1 hf hu hd hv hk).1 (derivativeIdentity hu)

abbrev ChainInverseIdentity := @p150_l18

theorem p150_l19 (hu : x ∈ interior U) (hv : f x ∈ interior V)
    (hf : MapsTo f U V) (hg : MapsTo g V U) (hi : InvOn g f U V)
    (hd : HasTotalDerivative U f x L) (hk : HasTotalDerivative V g (f x) K) :
    Bijective L ∧ K = invFun L := by
  have he := hi.1 (interior_subset hu)
  have hl : LeftInverse K L := fun t => congrFun (p150_l18 hu hv hf hi.1 hd hk) t
  have hr : RightInverse K L := by
    have hu' : g (f x) ∈ interior U := by rwa [he]
    have hd' : HasTotalDerivative U f (g (f x)) L := by rwa [he]
    exact fun t => congrFun (p150_l18 hv hu' hg hi.2 hk hd') t
  exact ⟨⟨hl.injective,hr.surjective⟩,funext fun t =>
    hl.injective ((hr t).trans ((rightInverse_invFun hr.surjective) t).symm)⟩

abbrev DerivativeOfLocalInverse := @p150_l19

theorem p150_l20 (hu : x ∈ interior U) (hv : f x ∈ interior V)
    (hf : MapsTo f U V) (hg : MapsTo g V U) (hi : InvOn g f U V)
    (hd : HasTotalDerivative U f x L) (hn : ¬ Bijective L) :
    ¬ ∃ K, HasTotalDerivative V g (f x) K :=
  fun ⟨_,hk⟩ => hn (p150_l19 hu hv hf hg hi hd hk).1

abbrev SingularDerivativeBlocksInverse := @p150_l20

end

end Tao.Analysis2.Chapter06
