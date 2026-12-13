import Bruckner.ElementaryRealAnalysis.Chapter06.CantorArithmetic
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Set

/-! ## §6.5.2 · Matching the exceptional sets (PDF 389–390)

The digit map itself is not injective on the whole Cantor set. We first
identify its exceptional fibres, then match the two countably infinite
exceptions separately. Neither 0 nor 1 is removed.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Chapter04 Real Set

noncomputable section

private def doubleBit (b : Fin 2) : Fin 3 := if b = 0 then 0 else 2
private def halfDigit (a : Fin 3) : Fin 2 := ⟨a.val / 2, by omega⟩

private def encode (d : ℕ → Fin 2) : ℝ := ofDigits (fun i => doubleBit (d i))

private lemma encode_mem (d : ℕ → Fin 2) : encode d ∈ cantorSet :=
  ofDigits_zero_two_sequence_mem_cantorSet
    (fun i => (show ∀ b : Fin 2, doubleBit b ≠ 1 by decide) (d i))

private lemma recover (a : ℕ → Fin 3) (ha : ∀ i, a i ≠ 1) :
    encode (fun i => halfDigit (a i)) = ofDigits a := by
  have he : ∀ t : Fin 3, t ≠ 1 → doubleBit (halfDigit t) = t := by decide
  unfold encode
  exact congrArg (ofDigits (b := 3)) (funext fun i => he _ (ha i))

def p389_l39 (x : ℝ) : ℝ :=
  ofDigits (fun i => halfDigit ((cantorToTernary x).get i))

abbrev CantorDigitHalving := p389_l39

theorem p390_l05 (a : ℕ → Fin 3) (ha : ∀ i, a i ≠ 1) :
    ∃ d : ℕ → Fin 2, (∀ i, 2 * (d i).val = (a i).val) ∧
      ofDigits d = CantorDigitHalving (ofDigits a) := by
  have he := ofDigits_zero_two_sequence_unique (a := (cantorToTernary (ofDigits a)).get)
    (fun _ => cantorToTernary_ne_one) ha
    (ofDigits_cantorToTernary (ofDigits_zero_two_sequence_mem_cantorSet ha))
  refine ⟨fun i => halfDigit (a i), fun i => ?_, ?_⟩
  · exact (show ∀ t : Fin 3, t ≠ 1 → 2 * (halfDigit t).val = t.val by decide) _ (ha i)
  · unfold CantorDigitHalving p389_l39
    rw [he]

abbrev CantorDigitCorrespondence := p390_l05

private lemma decode_encode (d : ℕ → Fin 2) : CantorDigitHalving (encode d) = ofDigits d := by
  have he := ofDigits_zero_two_sequence_unique (a := (cantorToTernary (encode d)).get)
    (b := fun i => doubleBit (d i)) (fun _ => cantorToTernary_ne_one)
    (fun i => (show ∀ t : Fin 2, doubleBit t ≠ 1 by decide) (d i))
    (ofDigits_cantorToTernary (encode_mem d))
  unfold CantorDigitHalving p389_l39
  rw [he]
  exact congrArg (ofDigits (b := 2))
    (funext fun i => (show ∀ t : Fin 2, halfDigit (doubleBit t) = t by decide) (d i))

private lemma represented {x : ℝ} (hx : x ∈ cantorSet) : ∃ d, encode d = x :=
  ⟨_, (recover (cantorToTernary x).get (fun _ => cantorToTernary_ne_one)).trans
    (ofDigits_cantorToTernary hx)⟩

private def tail (d : ℕ → Fin 2) (i : ℕ) := d (i + 1)

private lemma bit_step (d : ℕ → Fin 2) :
    (d 0 = 0 ∧ ofDigits d = ofDigits (tail d) / 2 ∧ encode d = encode (tail d) / 3) ∨
    (d 0 = 1 ∧ ofDigits d = (1 + ofDigits (tail d)) / 2 ∧
      encode d = (2 + encode (tail d)) / 3) := by
  have hb := ofDigits_eq_sum_add_ofDigits d 1
  have ht := ternaryHeadValue (fun i => doubleBit (d i))
  change ofDigits d = _ + _ * ofDigits (tail d) at hb
  change encode d = ((doubleBit (d 0)).val + encode (tail d)) / 3 at ht
  rcases (show ∀ t : Fin 2, t = 0 ∨ t = 1 by decide) (d 0) with h | h
  · left
    norm_num [h, ofDigitsTerm, doubleBit] at hb ht
    exact ⟨h, by linarith, by linarith⟩
  · right
    norm_num [h, ofDigitsTerm, doubleBit] at hb ht
    exact ⟨h, by linarith, by linarith⟩

private lemma extreme_bits (d : ℕ → Fin 2) :
    (ofDigits d = 0 → encode d = 0) ∧ (ofDigits d = 1 → encode d = 1) := by
  have step (u : ℕ → Fin 2) :
      (ofDigits u = 0 → u 0 = 0 ∧ ofDigits (tail u) = 0) ∧
      (ofDigits u = 1 → u 0 = 1 ∧ ofDigits (tail u) = 1) := by
    have hl := ofDigits_nonneg (tail u)
    have hr := ofDigits_le_one (tail u)
    rcases bit_step u with ⟨h, e, _⟩ | ⟨h, e, _⟩
    · exact ⟨fun hx => ⟨h, by linarith⟩, fun hx => by linarith⟩
    · exact ⟨fun hx => by linarith, fun hx => ⟨h, by linarith⟩⟩
  constructor
  · intro h
    have hd : d = fun _ => 0 := by
      funext i
      induction i generalizing d with
      | zero => exact ((step d).1 h).1
      | succ i ih => exact ih (tail d) ((step d).1 h).2
    rw [hd]
    simp [encode, doubleBit, ofDigits, ofDigitsTerm]
  · intro h
    have hd : d = fun _ => 1 := by
      funext i
      induction i generalizing d with
      | zero => exact ((step d).2 h).1
      | succ i ih => exact ih (tail d) ((step d).2 h).2
    rw [hd]
    exact ofDigits_const_last_eq_one 2

private lemma first_collision (d e : ℕ → Fin 2) (h : ofDigits d = ofDigits e)
    (hne : d 0 ≠ e 0) : encode d ∈ CantorArithmeticEndpoints := by
  refine ⟨[], ?_⟩
  simp only [cantorGapPoint]
  have hd₀ := ofDigits_nonneg (tail d)
  have hd₁ := ofDigits_le_one (tail d)
  have he₀ := ofDigits_nonneg (tail e)
  have he₁ := ofDigits_le_one (tail e)
  rcases bit_step d with ⟨hd, bd, td⟩ | ⟨hd, bd, td⟩ <;>
    rcases bit_step e with ⟨he, be, _⟩ | ⟨he, be, _⟩
  · exact (hne (hd.trans he.symm)).elim
  · exact Or.inl (by linarith [(extreme_bits (tail d)).2 (by linarith)])
  · exact Or.inr (by linarith [(extreme_bits (tail d)).1 (by linarith)])
  · exact (hne (hd.trans he.symm)).elim

private lemma collision (d e : ℕ → Fin 2) (h : ofDigits d = ofDigits e)
    (n : ℕ) (hne : d n ≠ e n) : encode d ∈ CantorArithmeticEndpoints := by
  induction n generalizing d e with
  | zero => exact first_collision d e h hne
  | succ n ih =>
    by_cases h₀ : d 0 = e 0
    · rcases bit_step d with ⟨hd, bd, td⟩ | ⟨hd, bd, td⟩ <;>
        rcases bit_step e with ⟨he, be, _⟩ | ⟨he, be, _⟩
      · obtain ⟨w, hw⟩ := ih (tail d) (tail e) (by linarith) hne
        refine ⟨false :: w, ?_⟩
        simp only [cantorGapPoint, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact hw.imp (fun h' => by linarith) (fun h' => by linarith)
      · simp [hd, he] at h₀
      · simp [hd, he] at h₀
      · obtain ⟨w, hw⟩ := ih (tail d) (tail e) (by linarith) hne
        refine ⟨true :: w, ?_⟩
        simp only [cantorGapPoint, ↓reduceIte]
        exact hw.imp (fun h' => by linarith) (fun h' => by linarith)
    · exact first_collision d e h h₀

private lemma add_bit (b : Bool) {x : ℝ} (hx : x ∈ cantorSet) :
    let y := ((if b then 2 else 0) + x) / 3
    y ∈ cantorSet ∧ CantorDigitHalving y =
      ((if b then 1 else 0) + CantorDigitHalving x) / 2 := by
  obtain ⟨d, rfl⟩ := represented hx
  let e (n : ℕ) : Fin 2 := match n with
    | 0 => if b then 1 else 0
    | i + 1 => d i
  have ht : tail e = d := rfl
  have h : encode e = ((if b then 2 else 0) + encode d) / 3 ∧
      ofDigits e = ((if b then 1 else 0) + ofDigits d) / 2 := by
    have h₀ : e 0 = if b then 1 else 0 := rfl
    rcases bit_step e with ⟨hd, hb, he⟩ | ⟨hd, hb, he⟩ <;> cases b
    · simpa [ht] using And.intro he hb
    · simp [hd] at h₀
    · simp [hd] at h₀
    · simpa [ht] using And.intro he hb
  change ((if b then 2 else 0) + encode d) / 3 ∈ cantorSet ∧
    CantorDigitHalving (((if b then 2 else 0) + encode d) / 3) =
      ((if b then 1 else 0) + CantorDigitHalving (encode d)) / 2
  rw [← h.1, decode_encode, decode_encode]
  exact ⟨encode_mem e, h.2⟩

private lemma map_zero : CantorDigitHalving 0 = 0 := by
  have hz : encode (fun _ => 0) = 0 := by simp [encode, doubleBit, ofDigits, ofDigitsTerm]
  simpa only [hz, show ofDigits (fun _ => (0 : Fin 2)) = 0 by simp [ofDigits, ofDigitsTerm]]
    using decode_encode (fun _ => 0)

private lemma endpoint_pair (w : List Bool) :
    cantorGapPoint w (1 / 3) ∈ cantorSet ∧ cantorGapPoint w (2 / 3) ∈ cantorSet ∧
    CantorDigitHalving (cantorGapPoint w (1 / 3)) =
      CantorDigitHalving (cantorGapPoint w (2 / 3)) := by
  induction w with
  | nil =>
    have h₁ : encode (fun _ => 1) = 1 := ofDigits_const_last_eq_one 2
    have f₁ : CantorDigitHalving 1 = 1 := by
      have he := decode_encode (fun _ => 1)
      rw [h₁] at he
      exact he.trans (ofDigits_const_last_eq_one 1)
    have l := add_bit false (show (1 : ℝ) ∈ cantorSet from h₁ ▸ encode_mem (fun _ => 1))
    have r := add_bit true zero_mem_cantorSet
    norm_num [map_zero, f₁] at l r
    exact ⟨l.1, r.1, l.2.trans r.2.symm⟩
  | cons b w ih =>
    have l := add_bit b ih.1
    have r := add_bit b ih.2.1
    exact ⟨l.1, r.1, l.2.trans (by rw [ih.2.2]; exact r.2.symm)⟩

def p390_l07 : Set ℝ :=
  {y | ∃ d e : ℕ → Fin 2, d ≠ e ∧ ofDigits d = y ∧ ofDigits e = y}

abbrev AmbiguousBinaryValues := p390_l07

private lemma endpoints_subset : CantorArithmeticEndpoints ⊆ cantorSet := by
  rintro x ⟨w, rfl | rfl⟩
  · exact (endpoint_pair w).1
  · exact (endpoint_pair w).2.1

private lemma ambiguous_subset : AmbiguousBinaryValues ⊆ Icc (0 : ℝ) 1 := by
  rintro y ⟨d, e, _, rfl, _⟩
  exact ⟨ofDigits_nonneg d, ofDigits_le_one d⟩

private lemma endpoint_iff {x : ℝ} (hx : x ∈ cantorSet) :
    x ∈ CantorArithmeticEndpoints ↔ CantorDigitHalving x ∈ AmbiguousBinaryValues := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hl, hr, h⟩ := endpoint_pair w
    obtain ⟨d, hd⟩ := represented hl
    obtain ⟨e, he⟩ := represented hr
    have ne : d ≠ e := fun eq => (cantorGapBounds w).2.1.ne
      (hd.symm.trans ((congrArg encode eq).trans he))
    have hx' : CantorDigitHalving x = CantorDigitHalving (cantorGapPoint w (2 / 3)) := by
      rcases hw with rfl | rfl
      · exact h
      · rfl
    rw [hx']
    exact ⟨d, e, ne, (decode_encode d).symm.trans ((congrArg CantorDigitHalving hd).trans h),
      (decode_encode e).symm.trans (congrArg CantorDigitHalving he)⟩
  · obtain ⟨u, rfl⟩ := represented hx
    rw [decode_encode]
    rintro ⟨d, e, hne, hd, he⟩
    by_cases hu : u = d
    · subst d
      obtain ⟨n, hn⟩ := Function.ne_iff.mp hne
      exact collision u e he.symm n hn
    · obtain ⟨n, hn⟩ := Function.ne_iff.mp hu
      exact collision u d hd.symm n hn

theorem p390_l06 :
    BijOn CantorDigitHalving (cantorSet \ CantorComplementaryEndpoints)
      (Icc (0 : ℝ) 1 \ AmbiguousBinaryValues) := by
  rw [p389_l30_endpoints]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨ofDigits_nonneg _, ofDigits_le_one _⟩, mt (endpoint_iff hx.1).mpr hx.2⟩
  · intro x hx y hy h
    obtain ⟨d, rfl⟩ := represented hx.1
    obtain ⟨e, rfl⟩ := represented hy.1
    rw [decode_encode, decode_encode] at h
    by_contra ne
    have hne : d ≠ e := fun he => ne (congrArg encode he)
    obtain ⟨n, hn⟩ := Function.ne_iff.mp hne
    exact hx.2 (collision d e h n hn)
  · intro y hy
    obtain ⟨d, _, hd⟩ := ofDigits_SurjOn (b := 2) (by decide) hy.1
    have he := (decode_encode d).trans hd
    refine ⟨encode d, ⟨encode_mem d, fun h => hy.2 ?_⟩, he⟩
    exact he ▸ (endpoint_iff (encode_mem d)).mp h

abbrev DigitHalvingBijectionOffEndpoints := p390_l06

theorem p390_l07_countable :
    CantorComplementaryEndpoints.Countable ∧ AmbiguousBinaryValues.Countable ∧
    CantorComplementaryEndpoints.Infinite ∧ AmbiguousBinaryValues.Infinite := by
  rw [p389_l30_endpoints]
  have hc : CantorArithmeticEndpoints.Countable := p389_l30_endpoints ▸ p387_l23.1
  have him : CantorDigitHalving '' CantorArithmeticEndpoints = AmbiguousBinaryValues := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (endpoint_iff (endpoints_subset hx)).mp hx
    · intro hy
      have hy' := hy
      obtain ⟨d, e, _, hd, _⟩ := hy'
      have he := (decode_encode d).trans hd
      exact ⟨encode d, (endpoint_iff (encode_mem d)).mpr (he.symm ▸ hy), he⟩
  have hi : AmbiguousBinaryValues.Infinite := by
    have hpow (n : ℕ) :
        CantorDigitHalving (cantorGapPoint (List.replicate n false) (1 / 3)) =
          (1 / 2 : ℝ) ^ (n + 1) := by
      induction n with
      | zero =>
        have h := add_bit true zero_mem_cantorSet
        norm_num [map_zero] at h
        simp only [Nat.zero_add, pow_one]
        exact (endpoint_pair []).2.2.trans h.2
      | succ n ih =>
        have h := (add_bit false (endpoint_pair (List.replicate n false)).1).2
        simp only [List.replicate_succ, cantorGapPoint, Bool.false_eq_true, ↓reduceIte,
          zero_add, ih] at h ⊢
        rw [h, pow_succ _ (n + 1)]
        ring
    refine infinite_of_injective_forall_mem
      (f := fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1))
      (fun i j h => Nat.succ.inj ((pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)).injective h)) ?_
    intro n
    rw [← hpow, ← him]
    exact ⟨_, ⟨List.replicate n false, Or.inl rfl⟩, rfl⟩
  exact ⟨hc, him ▸ hc.image CantorDigitHalving,
    Set.Infinite.of_image CantorDigitHalving (him.symm ▸ hi), hi⟩

abbrev BothDigitExceptionsCountablyInfinite := p390_l07_countable

theorem p390_l08 : Nonempty (cantorSet ≃ Icc (0 : ℝ) 1) := by
  classical
  obtain ⟨hc, hd, hi, hj⟩ := p390_l07_countable
  letI : _root_.Countable CantorComplementaryEndpoints := hc.to_subtype
  letI : _root_.Countable AmbiguousBinaryValues := hd.to_subtype
  letI : _root_.Infinite CantorComplementaryEndpoints := infinite_coe_iff.mpr hi
  letI : _root_.Infinite AmbiguousBinaryValues := infinite_coe_iff.mpr hj
  obtain ⟨e⟩ : Nonempty (CantorComplementaryEndpoints ≃ AmbiguousBinaryValues) := inferInstance
  exact ⟨(Equiv.Set.sumDiffSubset p387_l22.1).symm.trans
    ((Equiv.sumCongr e p390_l06.equiv).trans (Equiv.Set.sumDiffSubset ambiguous_subset))⟩

abbrev CantorSetEquinumerousWithClosedUnitInterval := p390_l08

end

end Bruckner.ElementaryRealAnalysis.Chapter06
