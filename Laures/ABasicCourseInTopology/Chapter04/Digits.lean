import Laures.ABasicCourseInTopology.Chapter04.Products
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.Real.Cardinality

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Filter Topology Chapter02

private def pole (b : Bool) : UnitSphere 0 :=
  ⟨EuclideanSpace.single 0 (if b then 1 else -1 : ℝ), by cases b <;> simp⟩

private theorem pole_bij : Function.Bijective pole := by
  constructor
  · intro a b h
    have he := congrArg (fun x : UnitSphere 0 => x.val 0) h
    cases a <;> cases b <;> first | rfl | norm_num [pole] at he
  · intro x
    have hn : ‖x.val‖ = 1 := x.property
    have hx : |x.val 0| = 1 := by
      simpa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs] using hn
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hx with h | h
    · refine ⟨true, Subtype.ext ?_⟩
      ext i
      fin_cases i
      simp [pole, h]
    · refine ⟨false, Subtype.ext ?_⟩
      ext i
      fin_cases i
      simp [pole, h]

def twoPoles : Bool ≃ₜ UnitSphere 0 :=
  (corollary_4_1_7 (continuous_of_discreteTopology (f := pole)) pole_bij).homeomorph pole

private def shift (d : ℕ → Fin 10) (n : ℕ) := Real.ofDigits (fun j => d (j + n))

private theorem recurrence (d : ℕ → Fin 10) (n : ℕ) :
    10 * shift d n = (d n).val + shift d (n + 1) := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun j => d (j + n)) 1
  simp [Real.ofDigitsTerm, Nat.add_assoc, Nat.add_comm 1] at h
  unfold shift
  linarith

private theorem binaryDecimal (d : ℕ → Fin 10) (h : ∀ n, (d n).val ≤ 1) :
    ∃ x : Ico (0 : ℝ) 1, Real.digits x 10 = d := by
  have pos (n) : 0 ≤ shift d n := Real.ofDigits_nonneg _
  have small (n) : shift d n < 1 := by
    have h₁ : ((d n).val : ℝ) ≤ 1 := by exact_mod_cast h n
    have h₂ : shift d (n+1) ≤ 1 := Real.ofDigits_le_one _
    linarith [recurrence d n]
  let x := shift d 0
  have scale (n : ℕ) : ∃ k : ℕ, x * 10 ^ n = k + shift d n := by
    induction n with
    | zero => exact ⟨0, by simp [x]⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨10*k + (d n).val, ?_⟩
      rw [pow_succ, ← mul_assoc, hk]
      push_cast
      linarith [recurrence d n]
  refine ⟨⟨x, pos 0, small 0⟩, ?_⟩
  funext n
  obtain ⟨k, hk⟩ := scale n
  have hn : ⌊x * 10 ^ (n+1)⌋₊ = 10*k + (d n).val := by
    have hx : 0 ≤ x := pos 0
    apply (Nat.floor_eq_iff (by positivity)).mpr
    rw [pow_succ, ← mul_assoc, hk]
    push_cast
    constructor <;> linarith [recurrence d n, pos (n+1), small (n+1)]
  apply Fin.ext
  simp only [Real.digits, Nat.cast_ofNat, Fin.val_ofNat, hn, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (d n).isLt]

def p069_l20 (n : ℕ) (x : Ico (0 : ℝ) 1) : Fin 10 := Real.digits x 10 n
abbrev DecimalCoordinate := p069_l20

private theorem oscillation (φ : ℕ → ℕ) (hm : StrictMono φ) :
    ∃ x, ∀ k, p069_l20 (φ k) x = (if k % 2 = 0 then 0 else 1) := by
  let d (n : ℕ) : Fin 10 := if Function.invFun φ n % 2 = 0 then 0 else 1
  obtain ⟨x, h⟩ := binaryDecimal d (by intro i; unfold d; split <;> decide)
  exact ⟨x, fun k => by rw [p069_l20, h]; simp [d, Function.leftInverse_invFun hm.injective k]⟩

private theorem noLimit {Y : Type*} [TopologicalSpace Y] [T2Space Y] {a b y : Y}
    (hne : a ≠ b) {u : ℕ → Y} (hu : ∀ k, u k = if k % 2 = 0 then a else b)
    (ht : Tendsto u atTop (𝓝 y)) : False := by
  have he : StrictMono (fun n : ℕ => 2*n) := by intro n m h; dsimp; omega
  have ho : StrictMono (fun n : ℕ => 2*n+1) := by intro n m h; dsimp; omega
  have ha : Tendsto (fun _ : ℕ => a) atTop (𝓝 y) :=
    (ht.comp he.tendsto_atTop).congr (fun n => by simp [Function.comp, hu])
  have hb : Tendsto (fun _ : ℕ => b) atTop (𝓝 y) :=
    (ht.comp ho.tendsto_atTop).congr (fun n => by
      simp [Function.comp, hu, show (2*n+1) % 2 ≠ 0 by omega])
  exact hne ((tendsto_nhds_unique tendsto_const_nhds ha).trans
    (tendsto_nhds_unique hb tendsto_const_nhds))

theorem p069_l19 : CompactSpace (Ico (0 : ℝ) 1 → Fin 10) ∧
    ¬ ∃ y, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (p069_l20 ∘ φ) atTop (𝓝 y) := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨y, φ, hm, ht⟩
  obtain ⟨x, hx⟩ := oscillation φ hm
  exact noLimit zero_ne_one hx (tendsto_pi_nhds.mp ht x)
abbrev DecimalSequenceCounterexample := p069_l19

theorem exercise_4_1_70_real : ¬ SeqCompactSpace (ℝ → ↥(UnitSphere 0)) := by
  intro hc
  let u (n : ℕ) (x : ℝ) := twoPoles (decide (Real.digits x 10 n = 1))
  obtain ⟨y, φ, hm, ht⟩ := SeqCompactSpace.tendsto_subseq u
  obtain ⟨x, hx⟩ := oscillation φ hm
  apply noLimit (twoPoles.injective.ne Bool.false_ne_true) _ (tendsto_pi_nhds.mp ht x.val)
  intro k
  change twoPoles (decide (p069_l20 (φ k) x = 1)) = _
  rw [hx]
  split <;> simp
abbrev RealPowerNotSequential := exercise_4_1_70_real

def sparse : Set (ℝ → Bool) := {f | {x | f x = true}.Countable}

theorem p070_l10_converse : SeqCompactSpace sparse ∧ ¬ CompactSpace sparse := by
  classical
  rw [← isSeqCompact_iff_seqCompactSpace, ← isCompact_iff_compactSpace]
  constructor
  · intro a ha
    let S := ⋃ n, {x | a n x = true}
    have hs : S.Countable := countable_iUnion (fun n => ha n)
    letI : Countable S := hs.to_subtype
    letI : SeqCompactSpace (S → Bool) := exercise_4_1_70_forward
    obtain ⟨y, φ, hm, ht⟩ := SeqCompactSpace.tendsto_subseq (fun n (x : S) => a n x)
    let z (x : ℝ) := if h : x ∈ S then y ⟨x,h⟩ else false
    refine ⟨z, hs.mono (by intro x hx; by_contra h; simp [z, h] at hx), φ, hm,
      tendsto_pi_nhds.mpr ?_⟩
    intro x
    by_cases h : x ∈ S
    · simpa [z, h] using tendsto_pi_nhds.mp ht ⟨x, h⟩
    · have hax (n) : a n x = false := Bool.eq_false_iff.mpr fun e => h (mem_iUnion.mpr ⟨n,e⟩)
      simp [Function.comp_def, z, h, hax, tendsto_const_nhds]
  · intro hc
    have ht : (fun _ => true) ∈ closure sparse := by
      apply mem_closure_iff_nhds.mpr
      intro V hv
      obtain ⟨I, hi⟩ := exists_finset_piecewise_mem_of_mem_nhds hv (fun _ => false)
      refine ⟨_, hi, I.finite_toSet.countable.mono ?_⟩
      intro x hx
      by_contra h
      simp [Finset.piecewise, show x ∉ I from h] at hx
    have hh := hc.isClosed.closure_subset ht
    exact not_countable_univ (α := ℝ) (by simpa [sparse] using hh)
abbrev SequentialWithoutCompactness := p070_l10_converse

end Laures.ABasicCourseInTopology.Chapter04
