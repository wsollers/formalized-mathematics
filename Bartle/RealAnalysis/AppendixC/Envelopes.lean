import Bartle.RealAnalysis.AppendixC.Retagging
import Bartle.RealAnalysis.Chapter05.Interpolation

namespace Bartle.RealAnalysis.AppendixC
noncomputable section
open Chapter05 Chapter07 Set
open scoped Classical

variable {a b x : ℝ} {P : Panels} {f : ℝ → ℝ} {I : Panel}

def core (I : Panel) := Ioo I.l I.r
def nodes (P : Panels) := (Panel.l '' {I | I ∈ P}) ∪ (Panel.r '' {I | I ∈ P})

theorem finiteNodes (P : Panels) : (nodes P).Finite :=
  (P.finite_toSet.image Panel.l).union (P.finite_toSet.image Panel.r)

theorem locate (p : Chain a b P) (hx : x ∈ Icc a b) :
    x ∈ nodes P ∨ ∃ I ∈ P, x ∈ core I := by
  obtain ⟨I, i, u, v⟩ := ((p157_l27 p).2 x).mp hx
  rcases u.eq_or_lt with h|h
  · exact Or.inl (.inl ⟨I, i, h⟩)
  rcases v.eq_or_lt with k|k
  · exact Or.inl (.inr ⟨I, i, k.symm⟩)
  exact Or.inr ⟨I, i, h, k⟩

theorem nodeIn (p : Chain a b P) (h : x ∈ nodes P) : x ∈ Icc a b := by
  rcases h with ⟨I, i, rfl⟩|⟨I, i, rfl⟩
  · exact (panelIn p I i).2.2 (left_mem_Icc.mpr (panelIn p I i).1.le)
  · exact (panelIn p I i).2.2 (right_mem_Icc.mpr (panelIn p I i).1.le)

theorem interiorUnique (p : Chain a b P) (i : I ∈ P) (h : x ∈ core I)
    {K : Panel} (j : K ∈ P) (k : x ∈ K.span) : I = K := by
  induction p with
  | single _ _ => exact (List.mem_singleton.mp i).trans (List.mem_singleton.mp j).symm
  | join p q L R =>
    rcases List.mem_append.mp i with i|i <;> rcases List.mem_append.mp j with j|j
    · exact L i j
    · have u := (panelIn p I i).2.2 (right_mem_Icc.mpr (panelIn p I i).1.le)
      exact (h.2.not_ge (u.2.trans ((panelIn q K j).2.2 k).1)).elim
    · have u := (panelIn q I i).2.2 (left_mem_Icc.mpr (panelIn q I i).1.le)
      exact (h.1.not_ge (((panelIn p K j).2.2 k).2.trans u.1)).elim
    · exact R i j

theorem notNode (p : Chain a b P) (i : I ∈ P) (h : x ∈ core I) : x ∉ nodes P := by
  rintro (⟨K, j, rfl⟩|⟨K, j, rfl⟩)
  · have e := interiorUnique p i h j (left_mem_Icc.mpr (panelIn p K j).1.le)
    exact h.1.ne (congrArg Panel.l e)
  · have e := interiorUnique p i h j (right_mem_Icc.mpr (panelIn p K j).1.le)
    exact h.2.ne (congrArg Panel.r e.symm)

def boxes (k : Panel → ℝ) (P : Panels) (x : ℝ) :=
  (P.map fun I => k I * box I.l I.r x).sum

def p360_l03 (f : ℝ → ℝ) (k : Panel → ℝ) (P : Panels) (x : ℝ) :=
  if x ∈ nodes P then f x else boxes k P x

theorem boxesOff (k : Panel → ℝ) (h : ∀ I ∈ P, x ∉ I.span) : boxes k P x = 0 := by
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨I, i, rfl⟩ := List.mem_map.mp hy
  rw [box, if_neg (h I i), mul_zero]

theorem boxesAt (p : Chain a b P) (k : Panel → ℝ) (i : I ∈ P) (h : x ∈ core I) :
    boxes k P x = k I := by
  induction p with
  | single _ _ =>
    obtain rfl := List.mem_singleton.mp i
    simp [boxes, box, h.1.le, h.2.le]
  | @join a b c P Q p q L R =>
    rw [show boxes k (P ++ Q) x = boxes k P x + boxes k Q x by simp [boxes]]
    rcases List.mem_append.mp i with i|i
    · have u := (panelIn p I i).2.2 (right_mem_Icc.mpr (panelIn p I i).1.le)
      have w : ∀ K ∈ Q, x ∉ K.span :=
        fun K j y => h.2.not_ge (u.2.trans ((panelIn q K j).2.2 y).1)
      rw [L i, boxesOff k w, add_zero]
    · have u := (panelIn q I i).2.2 (left_mem_Icc.mpr (panelIn q I i).1.le)
      have w : ∀ K ∈ P, x ∉ K.span :=
        fun K j y => h.1.not_ge (((panelIn p K j).2.2 y).2.trans u.1)
      rw [R i, boxesOff k w, zero_add]

theorem p360_l05 (p : Chain a b P) (f : ℝ → ℝ) (k : Panel → ℝ) :
    (∀ I ∈ P, ∀ x ∈ core I, p360_l03 f k P x = k I) ∧
    EqOn (p360_l03 f k P) f (nodes P) := by
  refine ⟨fun I i x h => ?_, fun x hx => if_pos hx⟩
  rw [p360_l03, if_neg (notNode p i h), boxesAt p k i h]

theorem p360_l09 (B : Bnd f a b) (p : Chain a b P) (x : ℝ) (hx : x ∈ Icc a b) :
    p360_l03 f (low f) P x ≤ f x ∧ f x ≤ p360_l03 f (high f) P x := by
  rcases locate p hx with e|⟨I, i, h⟩
  · simp [p360_l03, e]
  rw [(p360_l05 p f (low f)).1 I i x h, (p360_l05 p f (high f)).1 I i x h]
  exact panelBounds B p i (Ioo_subset_Icc_self h)

theorem p360_l10 (p : Chain a b P) (f : ℝ → ℝ) (k : Panel → ℝ) :
    Steps (p360_l03 f k P) (Icc a b) := by
  refine ⟨ordConnected_Icc, (core '' {I | I ∈ P}) ∪ ((fun y => {y}) '' nodes P),
    (P.finite_toSet.image core).union ((finiteNodes P).image _), ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨U, (⟨I, i, rfl⟩|⟨y, h, rfl⟩), hx⟩
      · exact (panelIn p I i).2.2 (Ioo_subset_Icc_self hx)
      · exact (mem_singleton_iff.mp hx).symm ▸ nodeIn p h
    intro hx
    rcases locate p hx with e|⟨I, i, h⟩
    · exact ⟨{x}, .inr ⟨x, e, rfl⟩, rfl⟩
    exact ⟨core I, .inl ⟨I, i, rfl⟩, h⟩
  rintro U (⟨I, i, rfl⟩|⟨y, _, rfl⟩)
  · exact ⟨ordConnected_Ioo, k I, (p360_l05 p f k).1 I i⟩
  · exact ⟨ordConnected_singleton, p360_l03 f k P y, fun x hx => congrArg _ (mem_singleton_iff.mp hx)⟩

theorem boxesIntegral (k : Panel → ℝ)
    (h : ∀ I ∈ P, I.l < I.r ∧ I.span ⊆ Icc a b) :
    HasR (boxes k P) a b (weighted k P) := by
  induction P with
  | nil =>
    rw [show boxes k [] = (fun _ => 0) by funext; simp [boxes]]
    simpa [weighted] using example_7_1_3_a 0 a b
  | cons I P ih =>
    obtain ⟨l, s⟩ := h I (by simp)
    have H := boxR (s (left_mem_Icc.mpr l.le)).1 l.le (s (right_mem_Icc.mpr l.le)).2
    have T := ih (fun J j => h J (List.mem_cons_of_mem _ j))
    rw [show boxes k (I :: P) = (fun x => k I * box I.l I.r x + boxes k P x) by
      funext; simp [boxes]]
    simpa only [weighted, List.map_cons, List.sum_cons] using
      theorem_7_1_4_b (theorem_7_1_4_a H (k I)) T

theorem p360_l12 (p : Chain a b P) (f : ℝ → ℝ) (k : Panel → ℝ) :
    HasR (p360_l03 f k P) a b (weighted k P) := by
  apply exercise_7_1_14 (boxesIntegral k (P := P)
    fun I i => ⟨(panelIn p I i).1, (panelIn p I i).2.2⟩)
  exact (finiteNodes P).subset fun _ h => by
    by_contra n
    exact h.2 (if_neg n)

theorem p360_l16 (p : Chain a b P) (f : ℝ → ℝ) :
    weighted (high f) P - weighted (low f) P = weighted (spread f) P ∧
    HasR (fun x => p360_l03 f (high f) P x - p360_l03 f (low f) P x)
      a b (weighted (spread f) P) := by
  have e : weighted (high f) P - weighted (low f) P = weighted (spread f) P :=
    (weightedSub (high f) (low f) P).symm
  refine ⟨e, ?_⟩
  rw [← e]
  exact (p360_l12 p f (high f)).sub (p360_l12 p f (low f))

theorem p360_l22 (l : a < b) (B : Bnd f a b) (h : p359_l28 f a b) : R f a b := by
  apply (theorem_7_2_3 l).mpr
  intro ε he
  obtain ⟨P, p, hP⟩ := h (ε / 2) (by positivity)
  refine ⟨_, _, _, _, p360_l12 p f (low f), p360_l12 p f (high f), p360_l09 B p, ?_⟩
  rw [(p360_l16 p f).1]
  linarith

theorem theorem_c_1 (l : a < b) (B : Bnd f a b) :
    (R f a b ↔ p359_l23 f a b) ∧ (p359_l23 f a b ↔ p359_l28 f a b) := by
  exact ⟨⟨p359_l34 l, fun t => p360_l22 l B (p359_l66 B t)⟩,
    ⟨p359_l66 B, fun t => p359_l34 l (p360_l22 l B t)⟩⟩

abbrev CutPreservingEnvelope := @p360_l03
abbrev InteriorAndNodeValues := @p360_l05
abbrev LowerAndUpperEnclosure := @p360_l09
abbrev EnvelopesAreSteps := @p360_l10
abbrev EnvelopeIntegralFormula := @p360_l12
abbrev EnvelopeDifferenceIntegral := @p360_l16
abbrev SqueezeBySmallSpread := @p360_l22
abbrev RiemannIntegrabilityCriterion := @theorem_c_1

end
end Bartle.RealAnalysis.AppendixC
