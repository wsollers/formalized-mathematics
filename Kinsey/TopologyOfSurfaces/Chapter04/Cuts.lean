import Kinsey.TopologyOfSurfaces.Chapter04.Diagrams

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Function Set Topology
noncomputable section

private def first : Path (1 : Circle) (-1) := Circle.path 1 (-1)
private def second : Path (-1 : Circle) 1 := Circle.path (-1) 1
private lemma inj₁ : Injective first :=
  Circle.path_injective_of_ne (Circle.neg_ne_self 1).symm
private lemma inj₂ : Injective second :=
  Circle.path_injective_of_ne (Circle.neg_ne_self 1)

private lemma join_arcs (s t : unitInterval) :
    first s = second t ↔ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  constructor
  · intro h
    have he : first s ∈ range first ∩ range second := ⟨mem_range_self _,t,h.symm⟩
    rw [show range first ∩ range second = {1,-1} from
      Circle.range_path_inter_range_path (Circle.neg_ne_self 1).symm] at he
    rcases he with a | b
    · exact Or.inl ⟨inj₁ (a.trans first.source.symm),
        inj₂ (h.symm.trans (a.trans second.target.symm))⟩
    · have e : first s = -1 := b
      exact Or.inr ⟨inj₁ (e.trans first.target.symm),
        inj₂ (h.symm.trans (e.trans second.source.symm))⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact first.source.trans second.target.symm
    · exact first.target.trans second.source.symm

theorem figure_4_2_right :
    range first ∪ range second = univ ∧ range first ∩ range second = {1,-1} ∧
      Injective first ∧ Injective second :=
  ⟨Circle.range_path_union_range_path (Circle.neg_ne_self 1).symm,
    Circle.range_path_inter_range_path (Circle.neg_ne_self 1).symm,inj₁,inj₂⟩
abbrev SplitCircleIntoClosedArcs := figure_4_2_right

def pairedMap : Square ⊕ Square → Cylinder :=
  Sum.elim (fun p => (first p.1,p.2)) (fun p => (second p.1,unitInterval.symm p.2))

theorem figure_4_16 :
    Injective (pairedMap ∘ Sum.inl) ∧ Injective (pairedMap ∘ Sum.inr) ∧
    (∀ p q : Square, pairedMap (.inl p) = pairedMap (.inr q) ↔
      ((p.1 = 0 ∧ q.1 = 1) ∨ (p.1 = 1 ∧ q.1 = 0)) ∧ p.2.val + q.2.val = 1) ∧
    Nonempty (Quotient (Setoid.ker pairedMap) ≃ₜ Cylinder) := by
  have hc : Continuous pairedMap :=
    ((first.continuous.comp continuous_fst).prodMk continuous_snd).sumElim
      ((second.continuous.comp continuous_fst).prodMk
        (unitInterval.continuous_symm.comp continuous_snd))
  have hs : Surjective pairedMap := by
    rintro ⟨z,u⟩
    have hz : z ∈ range first ∪ range second := figure_4_2_right.1.symm ▸ mem_univ z
    rcases hz with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · exact ⟨.inl (s,u),rfl⟩
    · exact ⟨.inr (s,unitInterval.symm u),Prod.ext rfl (unitInterval.symm_symm u)⟩
  refine ⟨fun p q h => Prod.ext (inj₁ (congrArg Prod.fst h)) (congrArg (fun z : Cylinder => z.2) h),
    fun p q h => Prod.ext (inj₂ (congrArg Prod.fst h))
      (unitInterval.symm_inj.mp (congrArg (fun z : Cylinder => z.2) h)),fun p q => ?_,
    ⟨quotientModel (IsQuotientMap.of_surjective_continuous hs hc)⟩⟩
  change (first p.1,p.2) = (second q.1,unitInterval.symm q.2) ↔ _
  rw [Prod.mk.injEq,join_arcs]
  apply and_congr_right
  intro _
  rw [Subtype.ext_iff,unitInterval.coe_symm_eq,eq_sub_iff_add_eq]
abbrev PairedReversedStripsGiveCylinder := figure_4_16

/-- A transverse cut keeps both banks. Piece i is parameterized upwards
from i/n; at the seam its reflected parameter belongs to piece n-1-i. -/
def stripLevel (n i : ℕ) (t : unitInterval) := ((i : ℝ) + t.val) / n

theorem p070_l08 {n i : ℕ} (hi : i < n) (t : unitInterval) :
    1 - stripLevel n i t = stripLevel n (n-1-i) (unitInterval.symm t) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h : ((n-1-i : ℕ) : ℝ) + i + 1 = n := by
    exact_mod_cast (show n-1-i + i + 1 = n by omega)
  unfold stripLevel
  rw [unitInterval.coe_symm_eq]
  field_simp
  linarith
abbrev ReflectedStripCoordinate := @p070_l08

def StripOrbits (n pairs centers : ℕ) : Prop :=
  (∀ i < n, i < n-1-i ↔ i < pairs) ∧
  (∀ i < n, i = n-1-i ↔ centers = 1 ∧ i = pairs) ∧
  (∀ i < n, n-1-i < i → n-1-i < pairs ∧ n-1-(n-1-i) = i) ∧
  2 * pairs + centers = n ∧ centers ≤ 1

theorem exercise_4_2_rule (n : ℕ) (hn : 0 < n) :
    StripOrbits n (n / 2) (n % 2) ∧
    Nonempty (Quotient (Setoid.ker pairedMap) ≃ₜ Cylinder) ∧
    Nonempty (Quotient (Setoid.ker mobiusMap) ≃ₜ MobiusBand) :=
  ⟨by unfold StripOrbits; refine ⟨?_,?_,?_,?_,?_⟩ <;> intros <;> omega,
   figure_4_16.2.2.2,figure_4_15.2⟩
abbrev CylindersAndOptionalMiddleBand := exercise_4_2_rule

theorem exercise_4_2_3 : StripOrbits 3 1 1 := (exercise_4_2_rule 3 (by decide)).1
abbrev ThirdsOnePairAndMiddle := exercise_4_2_3

theorem exercise_4_2_4 : StripOrbits 4 2 0 := (exercise_4_2_rule 4 (by decide)).1
abbrev FourthsTwoPairs := exercise_4_2_4

theorem exercise_4_2_5 : StripOrbits 5 2 1 := (exercise_4_2_rule 5 (by decide)).1
abbrev FifthsTwoPairsAndMiddle := exercise_4_2_5

end
end Kinsey.TopologyOfSurfaces.Chapter04
