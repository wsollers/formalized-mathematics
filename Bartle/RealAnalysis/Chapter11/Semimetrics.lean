import Bartle.RealAnalysis.Chapter11.MetricTopology
import Bartle.RealAnalysis.Chapter10.Riesz
import Mathlib.Topology.MetricSpace.Basic

namespace Bartle.RealAnalysis.Chapter11
noncomputable section
open Set Filter Topology Chapter10 MeasureTheory
variable {S : Type*} {d : S → S → ℝ}

structure definition_11_4_13 (d : S → S → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  diagonal : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x y ≤ d x z + d z y

abbrev SemimetricLaws := @definition_11_4_13

def p344_l29 (h : SemimetricLaws d) : PseudoMetricSpace S where
  dist := d
  dist_self := h.diagonal
  dist_comm := h.symm
  dist_triangle x y z := h.triangle x z y

theorem p344_l30 (h : MetricLaws d) : SemimetricLaws d :=
  ⟨h.nonneg,fun x => (h.separates x x).mpr rfl,h.symm,h.triangle⟩

def horizontal (p q : Plane) := |p.1-q.1|

theorem p344_l32 : SemimetricLaws horizontal ∧ ¬ MetricLaws horizontal ∧
    ∀ p q, horizontal p q = 0 ↔ p.1 = q.1 := by
  refine ⟨⟨fun _ _ => abs_nonneg _,fun _ => by simp [horizontal],fun _ _ => abs_sub_comm ..,
    fun _ _ _ => abs_sub_le ..⟩,fun h => ?_,fun _ _ => abs_eq_zero.trans sub_eq_zero⟩
  have e := (h.separates (0,0) (0,1)).mp (by norm_num [horizontal])
  norm_num at e

abbrev LFunctions (a b : ℝ) := {f : ℝ → ℝ // Leb f a b}
def meanGap {a b : ℝ} (f g : LFunctions a b) := gap f.val g.val a b

variable {a b : ℝ}

theorem p344_l42 (l : a < b) :
    SemimetricLaws (meanGap (a := a) (b := b)) ∧ ¬ MetricLaws (meanGap (a := a) (b := b)) := by
  refine ⟨⟨fun f g => theorem_10_2_11_j l f.property g.property,
    fun _ => theorem_10_2_11_jj l.le (fun _ _ => rfl),
    fun _ _ => theorem_10_2_11_jjj ..,
    fun f g h => theorem_10_2_11_jv l f.property h.property g.property⟩,fun h => ?_⟩
  obtain ⟨f,F,p,z⟩ := exercise_10_2_14 l
  have e := (h.separates ⟨f,F⟩ ⟨fun _ => 0,zeroL l⟩).mp (by simpa [meanGap,gap] using z)
  exact p (congrArg (fun g : LFunctions a b => g.val a) e)

theorem p344_l49 (l : a < b) (f g : LFunctions a b) :
    meanGap f g = 0 ↔ f.val =ᵐ[localVol a b] g.val := by
  rw [meanGap,gapRep l f.property g.property,dist_eq_zero]
  exact Integrable.toL1_eq_toL1_iff _ _ ((p302_l35 l).mp f.property) ((p302_l35 l).mp g.property)

theorem p344_l48 (l : a < b) (f g : LFunctions a b)
    (h : {x ∈ Icc a b | f.val x ≠ g.val x}.Countable) : meanGap f g = 0 := by
  apply (p344_l49 l f g).mpr
  filter_upwards [h.ae_notMem (localVol a b),ae_restrict_mem (μ := volume) measurableSet_Icc]
    with x hx m
  exact not_not.mp fun e => hx ⟨m,e⟩

theorem p344_l52 (h : SemimetricLaws d) {u : ℕ → S} {x : S}
    (t : ConvergesIn d u x) (y : S) : ConvergesIn d u y ↔ d x y = 0 := by
  constructor
  · intro k
    apply le_antisymm _ (h.nonneg x y)
    by_contra! p
    obtain ⟨N,_,a⟩ := t _ (half_pos p)
    obtain ⟨M,_,b⟩ := k _ (half_pos p)
    have r : d x (u (max N M)) < d x y/2 := a _ (le_max_left ..)
    have s : d y (u (max N M)) < d x y/2 := b _ (le_max_right ..)
    linarith [h.symm y (u (max N M)),h.triangle x y (u (max N M))]
  · intro e ε p
    obtain ⟨N,q,r⟩ := t ε p
    refine ⟨N,q,fun n i => ?_⟩
    have m : d x (u n) < ε := r n i
    change d y (u n) < ε
    linarith [h.symm y x,h.triangle y (u n) x]

theorem p344_l54 :
    let u : ℕ → Plane := fun _ => (0,0)
    ((0,0) : Plane) ≠ (0,1) ∧ ConvergesIn horizontal u (0,0) ∧ ConvergesIn horizontal u (0,1) := by
  intro u
  have h : ConvergesIn horizontal u (0,0) := fun _ p =>
    ⟨1,le_rfl,fun _ _ => by simpa [u,definition_11_4_3,horizontal] using p⟩
  exact ⟨by norm_num,h,(p344_l52 p344_l32.1 h _).mpr (by norm_num [horizontal])⟩

theorem p344_l56 [PseudoMetricSpace S] (x y : S) :
    (SeparationQuotient.mk x = SeparationQuotient.mk y ↔ dist x y = 0) ∧
    dist (SeparationQuotient.mk x) (SeparationQuotient.mk y) = dist x y :=
  ⟨by rw [← dist_eq_zero,SeparationQuotient.dist_mk],SeparationQuotient.dist_mk ..⟩

abbrev SemimetricSpaceOfLaws := @p344_l29
abbrev MetricImpliesSemimetric := @p344_l30
abbrev HorizontalSemimetric := @p344_l32
abbrev IntegralSemimetric := @p344_l42
abbrev ZeroGapAlmostEverywhere := @p344_l49
abbrev CountableDifferencesZeroGap := @p344_l48
abbrev SemimetricLimitClass := @p344_l52
abbrev DistinctLimits := @p344_l54
abbrev IdentifyZeroDistance := @p344_l56

end
end Bartle.RealAnalysis.Chapter11
