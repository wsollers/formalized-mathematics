import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.WeightedBoundary

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 AppendixB Set Metric Filter Polynomial
open scoped Topology
variable {n k : ℕ} {V : Set (Space n)} {f : Space n × ℂ → ℂ} {r : ℝ}

def ListsZeros (g : ℂ → ℂ) (r : ℝ) (α : Space k) :=
  ∃ S : Finset ℂ, (∀ z, z ∈ S ↔ z ∈ ball 0 r ∧ g z = 0) ∧
    (∀ i, α i ∈ S) ∧ ∀ h : ℂ → ℂ,
      ∑ i, h (α i) = ∑ z ∈ S, (analyticOrderNatAt g z : ℂ) * h z

/-- Label the zeros separately on each fiber. An order-d zero gets d
labels, with no continuity imposed on the labeling. -/
lemma labelZeros {g : ℂ → ℂ} (count : CountIn g (ball 0 r) k) :
    ∃ α : Space k, ListsZeros g r α := by
  classical
  obtain ⟨S, zeros, _, sum⟩ := count
  let labels := Σ z : S, Fin (analyticOrderNatAt g z)
  have card : Fintype.card labels = k := by
    simp only [labels, Fintype.card_sigma, Fintype.card_fin]
    rw [Finset.sum_coe_sort S (analyticOrderNatAt g), sum]
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨fun i => (e i).1.val, S, zeros, fun i => (e i).1.property, fun h => ?_⟩
  rw [e.sum_comp (fun i : labels => h i.1.val)]
  simp only [labels, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact Finset.sum_coe_sort S (fun z => (analyticOrderNatAt g z : ℂ) * h z)

def rootProduct (α : Space k) : ℂ[X] :=
  ((Finset.univ.val.map α).map (fun z => X - C z)).prod

lemma productDegree (α : Space k) : (rootProduct α).natDegree = k := by
  rw [rootProduct, natDegree_multiset_prod_X_sub_C_eq_card]
  simp

lemma powerToElementary {α : Space n → Space k}
    (power : ∀ m : ℕ, DifferentiableOn ℂ (fun x => ∑ i, α x i ^ m) V) {j : ℕ} (hj : j ≤ k) :
    DifferentiableOn ℂ (fun x => p173_l10 (α x) j) V := by
  simp only [p173_l10, ← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin k) ℂ j]
  refine Algebra.adjoin_induction (p := fun P _ =>
    DifferentiableOn ℂ (fun x => MvPolynomial.aeval (α x) P) V) ?_ ?_ ?_ ?_
    (exercise_6_2_1 k j hj)
  · rintro _ ⟨i, rfl⟩
    simpa [MvPolynomial.psum] using power (i.val + 1)
  · intro c
    simp
  · intro P Q _ _ hd he
    simpa only [map_add] using! hd.add he
  · intro P Q _ _ hd he
    simpa only [map_mul] using! hd.mul he


theorem p172_l17 (pos : 0 < r) (o : IsOpen V) (base : IsPreconnected V)
    (origin : (0 : Space n) ∈ V)
    (d : ∀ x ∈ V, ∀ z ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ f (x,z))
    (nz : ∀ x ∈ V, ∀ z ∈ sphere (0 : ℂ) r, f (x,z) ≠ 0)
    (central : CountIn (fiber f 0) (ball 0 r) k)
    (only : ∀ z ∈ ball (0 : ℂ) r, f (0,z) = 0 → z = 0) :
    ∃ α : Space n → Space k, (∀ x ∈ V, ListsZeros (fiber f x) r (α x)) ∧
      (∀ m : ℕ, EqOn (fun x => ∑ i, α x i ^ m) (moment f r m) V ∧
        DifferentiableOn ℂ (fun x => ∑ i, α x i ^ m) V) ∧
      WeierstrassPolynomial V k (fun x => rootProduct (α x)) := by
  classical
  have counts := p170_l34 pos base d nz origin central
  choose! α labels using (fun x hx => labelZeros (counts x hx).1)
  have sums (m : ℕ) : EqOn (fun x => ∑ i, α x i ^ m) (moment f r m) V := by
    intro x hx
    obtain ⟨S, zeros, _, sum⟩ := labels x hx
    obtain ⟨W, ow, sub, diff⟩ := fiberDomain (d x hx)
    exact (sum (fun z => z ^ m)).trans
      (p171_l52_powers pos ow sub diff (nz x hx) zeros m).symm
  have power (m : ℕ) : DifferentiableOn ℂ (fun x => ∑ i, α x i ^ m) V := by
    have derivative : DifferentiableOn ℂ (moment f r m) V := fun x hx =>
      (momentDifferentiable m pos (fun z hz => d x hx z (sphere_subset_closedBall hz))
        (nz x hx)).differentiableWithinAt
    exact derivative.congr (sums m)
  refine ⟨α, labels, fun m => ⟨sums m, power m⟩, o, origin,
    fun x _ => ⟨monic_multisetProd_X_sub_C _, productDegree _⟩, ?_, ?_⟩
  · obtain ⟨S, zeros, cover, _⟩ := labels 0 origin
    have atZero (i : Fin k) : α 0 i = 0 := by
      have pair := (zeros _).mp (cover i)
      exact only _ pair.1 pair.2
    simp [rootProduct, atZero]
  intro i hi
  have elementary := powerToElementary power (Nat.sub_le k i)
  apply ((differentiableOn_const ((-1 : ℂ) ^ (k-i))).mul elementary).congr
  intro x _
  have formula := p171_l40 (P := rootProduct (α x)) (monic_multisetProd_X_sub_C _)
    (i := i) (by rw [productDegree]; exact hi.le)
  rw [productDegree, rootProduct, roots_multiset_prod_X_sub_C] at formula
  exact formula

abbrev HolomorphicPowerSumsAndCoefficients := @p172_l17

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
