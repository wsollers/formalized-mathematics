import Zorich.MathematicalAnalysis2.Chapter09.CompletionUniqueness

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology

variable {X : Type*} [MetricSpace X]

-- PDF 43:35–39. Confinality is a relation on Cauchy sequences.
abbrev FundamentalSequence (X : Type*) [MetricSpace X] :=
  {u : ℕ → X // CauchySeq u}

def p043_l35 (u v : FundamentalSequence X) : Prop :=
  Tendsto (fun n => dist (u.val n) (v.val n)) atTop (𝓝 0)

theorem p043_l38 (X : Type*) [MetricSpace X] :
    Equivalence (p043_l35 (X := X)) := by
  constructor
  · intro u
    simp [p043_l35]
  · intro u v related
    simpa only [p043_l35,dist_comm] using related
  intro u v w left right
  unfold p043_l35 at *
  have upper := left.add right
  rw [zero_add] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun _ => dist_nonneg) (fun n => dist_triangle _ (v.val n) _)

def confinality (X : Type*) [MetricSpace X] : Setoid (FundamentalSequence X) :=
  ⟨p043_l35,p043_l38 X⟩

-- Keep the quotient type opaque to instance search. Its topology
-- must be induced by (9.19), not inherited from a sequence space.
def p043_l39 (X : Type*) [MetricSpace X] := Quotient (confinality X)

def sequenceClass (u : FundamentalSequence X) : p043_l39 X := Quotient.mk (confinality X) u

-- PDF 43:47–50. The distances form a numerical Cauchy sequence by (9.15).
theorem p043_l47 (u v : FundamentalSequence X) :
    ∃ d, Tendsto (fun n => dist (u.val n) (v.val n)) atTop (𝓝 d) := by
  apply (definition_9_5_3 ℝ).mp example_9_5_1
  apply (definition_9_5_1 _).mpr
  intro ε positive
  obtain ⟨N,near⟩ := (definition_9_5_1 _).mp u.property (ε / 2) (half_pos positive)
  obtain ⟨M,close⟩ := (definition_9_5_1 _).mp v.property (ε / 2) (half_pos positive)
  refine ⟨max N M,fun m hm n hn => ?_⟩
  have bound := add_lt_add
    (near m ((le_max_left N M).trans_lt hm) n ((le_max_left N M).trans_lt hn))
    (close m ((le_max_right N M).trans_lt hm) n ((le_max_right N M).trans_lt hn))
  rw [add_halves] at bound
  rw [Real.dist_eq]
  exact (p042_l15 _ _ _ _).trans_lt bound

def sequenceDistance (u v : FundamentalSequence X) : ℝ :=
  (p043_l47 u v).choose

lemma sequenceDistanceLimit (u v : FundamentalSequence X) :
    Tendsto (fun n => dist (u.val n) (v.val n)) atTop (𝓝 (sequenceDistance u v)) :=
  (p043_l47 u v).choose_spec

-- Apply (9.15) once more, this time comparing two choices of representatives.
theorem p043_l49 {u v a b : FundamentalSequence X}
    (left : p043_l35 u a) (right : p043_l35 v b) :
    sequenceDistance u v = sequenceDistance a b := by
  unfold p043_l35 at left right
  have bound := le_of_tendsto_of_tendsto'
    ((sequenceDistanceLimit u v).sub (sequenceDistanceLimit a b)).abs
    (left.add right) (fun n => p042_l15 _ _ _ _)
  rw [zero_add] at bound
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm bound (abs_nonneg _)))

-- PDF 43:40–46, (9.19).
def p043_l40 : p043_l39 X → p043_l39 X → ℝ :=
  Quotient.lift₂ sequenceDistance (fun _ _ _ _ left right => p043_l49 left right)

theorem p043_l43 (u v : FundamentalSequence X) :
    Tendsto (fun n => dist (u.val n) (v.val n)) atTop
      (𝓝 (p043_l40 (sequenceClass u) (sequenceClass v))) :=
  sequenceDistanceLimit u v

-- PDF 44:3–5. Zero distance means exactly confinality. Symmetry and
-- the triangle inequality pass to the limit from the original space.
theorem p044_l03 (X : Type*) [MetricSpace X] :
    definition_9_1_1 (p043_l40 (X := X)) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y fun u v => ?_
    constructor
    · intro zero
      change p043_l40 (sequenceClass u) (sequenceClass v) = 0 at zero
      have limit := p043_l43 u v
      rw [zero] at limit
      exact Quotient.sound limit
    intro related
    have limit : p043_l35 u v := Quotient.exact related
    exact tendsto_nhds_unique (p043_l43 u v) limit
  · intro x y
    refine Quotient.inductionOn₂ x y fun u v => ?_
    apply tendsto_nhds_unique (p043_l43 u v)
    have reverse := p043_l43 v u
    simp only [dist_comm] at reverse ⊢
    exact reverse
  intro x y z
  refine Quotient.inductionOn₃ x y z fun u v w => ?_
  exact le_of_tendsto_of_tendsto' (p043_l43 u w)
    ((p043_l43 u v).add (p043_l43 v w)) (fun n => dist_triangle _ (v.val n) _)

instance confinalMetric : MetricSpace (p043_l39 X) :=
  (p044_l03 X).toMetricSpace

abbrev Confinal := @p043_l35
abbrev ConfinalityEquivalence := @p043_l38
abbrev ConfinalClasses := @p043_l39
abbrev ConvergenceOfDistances := @p043_l47
abbrev IndependenceOfRepresentatives := @p043_l49
abbrev ClassDistance := @p043_l40
abbrev ClassDistanceLimit := @p043_l43
abbrev ClassMetricAxioms := @p044_l03

end
end Zorich.MathematicalAnalysis2.Chapter09
