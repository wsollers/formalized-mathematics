import Bartle.RealAnalysis.Chapter07.Criterion

namespace Bartle.RealAnalysis.AppendixC
noncomputable section
open Chapter05 Chapter07 Set

variable {a b ε d : ℝ} {P Q : Panels} {f : ℝ → ℝ}

def cuts (P : Panels) := P.map fun I => (I.l, I.r)

def p359_l23 (f : ℝ → ℝ) (a b : ℝ) :=
  ∀ ε > 0, ∃ P, Chain a b P ∧ ∀ Q T, Chain a b Q → Chain a b T →
    cuts Q = cuts P → cuts T = cuts P → |S f Q - S f T| < ε

def weighted (k : Panel → ℝ) (P : Panels) :=
  (P.map fun I => k I * (I.r - I.l)).sum

def low (f : ℝ → ℝ) (I : Panel) := sInf (f '' I.span)
def high (f : ℝ → ℝ) (I : Panel) := sSup (f '' I.span)
def spread (f : ℝ → ℝ) (I : Panel) := high f I - low f I

def p359_l28 (f : ℝ → ℝ) (a b : ℝ) :=
  ∀ ε > 0, ∃ P, Chain a b P ∧ weighted (spread f) P < 2 * ε

@[simp] theorem weightedAppend (k : Panel → ℝ) (P Q : Panels) :
    weighted k (P ++ Q) = weighted k P + weighted k Q := by simp [weighted]

@[simp] theorem weightedOne (k : Panel → ℝ) (I : Panel) :
    weighted k [I] = k I * (I.r - I.l) := by simp [weighted]

theorem weightedSub (g h : Panel → ℝ) (P : Panels) :
    weighted (fun I => g I - h I) P = weighted g P - weighted h P := by
  induction P with
  | nil => simp [weighted]
  | cons I P ih =>
    simp only [weighted, List.map_cons, List.sum_cons, sub_mul] at *
    rw [ih]; ring

theorem sameMesh (h : cuts Q = cuts P) : mesh Q = mesh P := by
  induction Q generalizing P with
  | nil => cases P <;> simp_all [cuts, mesh]
  | cons I Q ih =>
    cases P with
    | nil => simp [cuts] at h
    | cons J P =>
      obtain ⟨⟨l, r⟩, w⟩ := show (I.l = J.l ∧ I.r = J.r) ∧ cuts Q = cuts P by
        simpa [cuts] using h
      simp only [mesh, l, r, ih w]

theorem p359_l34 (l : a < b) (h : R f a b) : p359_l23 f a b := by
  intro ε he
  obtain ⟨η, hη, H⟩ := (theorem_7_2_1 l).mp h ε he
  obtain ⟨P, p, m⟩ := small l hη
  exact ⟨P, p, fun Q T q t u v => H Q T q t ((sameMesh u).trans_lt m)
    ((sameMesh v).trans_lt m)⟩

theorem panelBounds (B : Bnd f a b) (p : Chain a b P) {I : Panel} (i : I ∈ P)
    {x : ℝ} (hx : x ∈ I.span) : low f I ≤ f x ∧ f x ≤ high f I := by
  have bdd := (p141_l81.mp B).subset (image_mono (panelIn p I i).2.2)
  exact ⟨csInf_le bdd.bddBelow (mem_image_of_mem f hx),
    le_csSup bdd.bddAbove (mem_image_of_mem f hx)⟩

theorem spreadNonneg (B : Bnd f a b) (p : Chain a b P) {I : Panel} (i : I ∈ P) :
    0 ≤ spread f I := by
  obtain ⟨s, t⟩ := panelBounds B p i (panelIn p I i).2.1
  exact sub_nonneg.mpr (s.trans t)

theorem p359_l38 (B : Bnd f a b) (p : Chain a b P) (he : 0 < ε) :
    ∃ u v : Panel → ℝ, ∀ I ∈ P, u I ∈ I.span ∧ v I ∈ I.span ∧
      f (u I) ∈ Ico (low f I) (low f I + ε / (2 * (b - a))) ∧
      f (v I) ∈ Ioc (high f I - ε / (2 * (b - a))) (high f I) ∧
      spread f I < f (v I) - f (u I) + ε / (b - a) := by
  have h := sub_pos.mpr (chainLt p)
  have ht : 0 < ε / (2 * (b - a)) := by positivity
  have E : ε / (b - a) = 2 * (ε / (2 * (b - a))) := by field_simp
  have pick (I) (i : I ∈ P) :
      ∃ u v, u ∈ I.span ∧ v ∈ I.span ∧ f u ∈ Ico (low f I) (low f I + ε / (2 * (b - a))) ∧
        f v ∈ Ioc (high f I - ε / (2 * (b - a))) (high f I) ∧
        spread f I < f v - f u + ε / (b - a) := by
    have ne : (f '' I.span).Nonempty := ⟨_, mem_image_of_mem _ (panelIn p I i).2.1⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, U⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right _ ht)
    obtain ⟨_, ⟨v, hv, rfl⟩, V⟩ := exists_lt_of_lt_csSup ne (sub_lt_self _ ht)
    refine ⟨u, v, hu, hv, ⟨(panelBounds B p i hu).1, U⟩, ⟨V, (panelBounds B p i hv).2⟩, ?_⟩
    unfold spread high low
    linarith
  choose! u v H using pick
  exact ⟨u, v, H⟩

theorem weightedStrict (p : Chain a b P) (g h : Panel → ℝ)
    (e : ∀ I ∈ P, g I < h I + d) :
    weighted g P < weighted h P + d * (b - a) := by
  induction p with
  | @single a b t l _ =>
    simpa only [weightedOne, add_mul] using
      mul_lt_mul_of_pos_right (e _ (List.mem_singleton_self _)) (sub_pos.mpr l)
  | @join a b c P Q _ _ l r =>
    rw [weightedAppend, weightedAppend]
    calc
      _ < (weighted h P + d * (c - a)) + (weighted h Q + d * (b - c)) :=
        add_lt_add (l fun _ i => e _ (List.mem_append_left _ i))
          (r fun _ i => e _ (List.mem_append_right _ i))
      _ = _ := by ring

theorem p359_l57 (p : Chain a b P) (u v : Panel → ℝ)
    (H : ∀ I ∈ P, spread f I < f (v I) - f (u I) + ε / (b - a)) :
    weighted (spread f) P < weighted (fun I => f (v I) - f (u I)) P + ε ∧
    weighted (fun I => f (v I) - f (u I)) P = S f (retag v P) - S f (retag u P) := by
  have m := weightedStrict p (spread f) (fun I => f (v I) - f (u I)) H
  rw [div_mul_cancel₀ _ (sub_pos.mpr (chainLt p)).ne'] at m
  refine ⟨m, ?_⟩
  rw [weightedSub (fun I => f (v I)) (fun I => f (u I))]
  simp [weighted, S, retag, Function.comp_def]

theorem p359_l66 (B : Bnd f a b) (h : p359_l23 f a b) : p359_l28 f a b := by
  intro ε he
  obtain ⟨P, p, H⟩ := h ε he
  obtain ⟨u, v, A⟩ := p359_l38 B p he
  have U := (retagged p u fun I i => (A I i).1).1
  have V := (retagged p v fun I i => (A I i).2.1).1
  have E := H _ _ V U (by simp [cuts, retag, Function.comp_def])
    (by simp [cuts, retag, Function.comp_def])
  obtain ⟨m, e⟩ := p359_l57 (f := f) (ε := ε) p u v fun I i => (A I i).2.2.2.2
  rw [e] at m
  exact ⟨P, p, by linarith [(abs_lt.mp E).2]⟩

abbrev CommonCutTest := @p359_l23
abbrev WeightedSpreadTest := @p359_l28
abbrev CauchyGivesCommonCuts := @p359_l34
abbrev TagsNearBothExtremes := @p359_l38
abbrev DifferenceOfRetaggedSums := @p359_l57
abbrev CommonCutsGiveSmallSpread := @p359_l66

end
end Bartle.RealAnalysis.AppendixC
