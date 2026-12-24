import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.DiscChains
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.DiscPullback
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Maximum

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Chapter01 Chapter02 Metric

/-- Propagate the maximum along the finite chain of Exercise 6.7.9.
On every link harmonic comparison pulls back to the parameter disc. -/
theorem exercise_6_7_10 {n : ℕ} {U X : Set (Space n)} (a : Subvariety U X)
    (ir : ¬ p193_l15 U X) {p : Space n} (hp : p ∈ X)
    {f : Space n → EReal} (h : p084_l03 U f) (m : IsMaxOn f X p) :
    EqOn f (fun _ => f p) X := by
  intro q hq
  change f q = f p
  have chain := exercise_6_7_9_forward a ir hp hq
  clear hq
  induction chain with
  | refl => rfl
  | @tail x y _ link ih =>
    obtain ⟨γ,d,s,⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := link
    have maps : MapsTo γ (ball 0 1) U := fun _ i => a.2.1 (s i)
    have sub : p078_l30 (ball 0 1) (f ∘ γ) := by
      refine ⟨fun _ i => h.1 _ (maps i),h.2.1.comp d.1.continuousOn maps,?_⟩
      intro z r hr fit g c harm b
      exact compare_curve a.1 h hr (d.1.mono (ball_subset_closedBall.trans fit))
        (d.1.continuousOn.mono fit) (maps.mono_left fit) c harm b
    have top : IsMaxOn (f ∘ γ) (ball 0 1) u := by
      intro t ht
      change f (γ t) ≤ f (γ u)
      rw [eu,ih]
      exact m (s ht)
    have eq := proposition_2_4_4 ⟨isOpen_ball,isConnected_ball one_pos⟩ sub hu top hv
    simpa [ev,eu,ih] using eq

abbrev IrreducibleSubvarietyMaximum := @exercise_6_7_10

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
