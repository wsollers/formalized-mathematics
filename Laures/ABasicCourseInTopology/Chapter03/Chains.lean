import Laures.ABasicCourseInTopology.Chapter03.Urysohn
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Separation.Connected

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter03
open Topology Set Filter
open scoped Classical
variable {X : Type*} [TopologicalSpace X] {A B : Set X} {N : ℕ}

theorem p058_l11 [NormalSpace X] (ha : IsClosed A) (hb : IsClosed B) (d : Disjoint A B) :
    ∃ U : Set X, A ⊆ interior U ∧ closure U ⊆ Bᶜ := by
  obtain ⟨U,ho,hs,h⟩ := normal_exists_closure_subset ha hb.isOpen_compl
    (fun _ hx => Set.disjoint_left.mp d hx)
  exact ⟨U,by rwa [ho.interior_eq],h⟩
abbrev ClosedSetInsertion := @p058_l11

-- N counts the sets before the terminal sentinel; the constant tail makes indexing total.
structure p058_l18 (A B : Set X) (N : ℕ) where
  cell : ℕ → Set X
  first : cell 0 = A
  last : ∀ i, N ≤ i → cell i = univ
  avoid : ∀ i, i < N → closure (cell i) ⊆ Bᶜ
  step : ∀ i, closure (cell i) ⊆ interior (cell (i+1))
abbrev AdmissibleChain := @p058_l18

theorem p058_l22 [NormalSpace X] (hb : IsClosed B) (C : AdmissibleChain A B N) :
    ∃ D : AdmissibleChain A B (N*2), ∀ i, D.cell (2*i) = C.cell i := by
  have insertOne (i : ℕ) : ∃ U : Set X, closure (C.cell i) ⊆ interior U ∧
      closure U ⊆ interior (C.cell (i+1)) ∧ (i < N → closure U ⊆ Bᶜ) ∧
      (N ≤ i → U = univ) := by
    by_cases hi : i < N
    · obtain ⟨U,ho,hs,hc⟩ := normal_exists_closure_subset isClosed_closure
        (isOpen_interior.inter hb.isOpen_compl) (subset_inter (C.step i) (C.avoid i hi))
      exact ⟨U,by rwa [ho.interior_eq],hc.trans inter_subset_left,
        fun _ => hc.trans inter_subset_right,fun h => (hi.not_ge h).elim⟩
    · exact ⟨univ,by simp,by simp [C.last (i+1) (by omega)],fun h => (hi h).elim,fun _ => rfl⟩
  choose U left right avoid last using insertOne
  let d (j : ℕ) := if j % 2 = 0 then C.cell (j/2) else U (j/2)
  have even (i : ℕ) : d (2*i) = C.cell i := by simp [d]
  have odd (i : ℕ) : d (2*i+1) = U i := by
    simp [d,show (2*i+1)%2 = 1 by omega,show (2*i+1)/2 = i by omega]
  refine ⟨⟨d,C.first,?_,?_,?_⟩,even⟩
  · intro i hi
    unfold d
    split
    · exact C.last _ (by omega)
    · exact last _ (by omega)
  · intro i hi
    unfold d
    split
    · exact C.avoid _ (by omega)
    · exact avoid _ (by omega)
  · intro j
    obtain ⟨i,hi⟩ : ∃ i, j = 2*i ∨ j = 2*i+1 := ⟨j/2,by omega⟩
    rcases hi with rfl|rfl
    · rw [even,odd]; exact left i
    · rw [odd,show 2*i+1+1 = 2*(i+1) by omega,even]
      exact right i
abbrev DoubleChain := @p058_l22

theorem p058_l28 [NormalSpace X] (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B) :
    ∃ C : ∀ n : ℕ, AdmissibleChain A B (2^n),
      ∀ n i, (C (n+1)).cell (2*i) = (C n).cell i := by
  let start : AdmissibleChain A B 1 :=
    { cell := fun i => if i = 0 then A else univ
      first := rfl
      last := fun i hi => if_neg (by omega)
      avoid := by
        intro i hi
        have : i = 0 := by omega
        simp only [this,if_true,ha.closure_eq]
        exact fun _ hx => Set.disjoint_left.mp hd hx
      step := fun i => by simp }
  let c : ∀ n : ℕ, AdmissibleChain A B (2^n) :=
    Nat.rec (motive := fun n => AdmissibleChain A B (2^n)) start
      (fun _ C => (p058_l22 hb C).choose)
  exact ⟨c,fun n => (p058_l22 hb (c n)).choose_spec⟩
abbrev DyadicRefinements := @p058_l28

private theorem hasCell (C : AdmissibleChain A B N) (x : X) : ∃ j, x ∈ C.cell j :=
  ⟨N,by rw [C.last N le_rfl]; trivial⟩

def level (C : AdmissibleChain A B N) (x : X) : ℕ := Nat.find (hasCell C x)
private theorem inLevel (C : AdmissibleChain A B N) (x : X) :
    x ∈ C.cell (level C x) := Nat.find_spec (hasCell C x)
private theorem firstLevel (C : AdmissibleChain A B N) {x : X} {j : ℕ} (h : x ∈ C.cell j) :
    level C x ≤ j := Nat.find_min' (hasCell C x) h
private theorem nested (C : AdmissibleChain A B N) : Monotone C.cell :=
  monotone_nat_of_le_succ fun i => (subset_closure.trans (C.step i)).trans interior_subset

def p058_l30 {n : ℕ} (C : AdmissibleChain A B (2^n)) (x : X) : ℝ :=
  level C x * (1/2 : ℝ)^n
abbrev Staircase := @p058_l30

theorem p058_l32 {n : ℕ} (C : AdmissibleChain A B (2^n)) (x : X) :
    p058_l30 C x ∈ Icc 0 1 ∧ (x ∈ A → p058_l30 C x = 0) ∧
      (x ∈ B → p058_l30 C x = 1) := by
  have hle : level C x ≤ 2^n := firstLevel C (by rw [C.last _ le_rfl]; trivial)
  have hpow : ((2^n : ℕ) : ℝ) * (1/2 : ℝ)^n = 1 := by
    push_cast
    rw [← mul_pow]; norm_num
  unfold p058_l30
  refine ⟨⟨by positivity,le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hle) (by positivity)) hpow.le⟩,?_,?_⟩
  · intro ha
    have h : level C x ≤ 0 := firstLevel C (by rwa [C.first])
    simp [Nat.eq_zero_of_le_zero h]
  · intro hb
    have he : level C x = 2^n := hle.antisymm (le_of_not_gt fun h =>
      C.avoid _ h (subset_closure (inLevel C x)) hb)
    rwa [he]
abbrev StaircaseBounds := @p058_l32

theorem p058_l36 [PreconnectedSpace X] (ha : A.Nonempty) (hb : B.Nonempty)
    {n : ℕ} (C : AdmissibleChain A B (2^n)) : ¬ Continuous (p058_l30 C) := by
  intro h
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  have h₀ : 0 ∈ range (p058_l30 C) := ⟨x,(p058_l32 C x).2.1 hx⟩
  have h₁ : 1 ∈ range (p058_l30 C) := ⟨y,(p058_l32 C y).2.2 hy⟩
  apply (isPreconnected_range h).infinite_of_nontrivial ⟨0,h₀,1,h₁,zero_ne_one⟩
  apply ((finite_Iic (2^n : ℕ)).image (fun k : ℕ => k * (1/2 : ℝ)^n)).subset
  rintro _ ⟨z,rfl⟩
  exact ⟨level C z,firstLevel C (by rw [C.last _ le_rfl]; trivial),rfl⟩
abbrev DiscontinuousStaircases := @p058_l36

variable (C : ∀ n : ℕ, AdmissibleChain A B (2^n))
    (refines : ∀ n i, (C (n+1)).cell (2*i) = (C n).cell i)

include refines in
theorem p058_l37 (n : ℕ) (x : X) :
    p058_l30 (C (n+1)) x ≤ p058_l30 (C n) x ∧
    |p058_l30 (C n) x - p058_l30 (C (n+1)) x| ≤ (1/2 : ℝ)^(n+1) := by
  have hi : level (C (n+1)) x ≤ 2 * level (C n) x :=
    firstLevel _ (by rw [refines]; exact inLevel _ _)
  have lo : 2 * level (C n) x ≤ level (C (n+1)) x + 1 := by
    let j := level (C (n+1)) x
    have h : level (C n) x ≤ (j+1)/2 := firstLevel _ (by
      rw [← refines]
      exact nested _ (show j ≤ 2*((j+1)/2) by omega) (inLevel _ _))
    change 2 * level (C n) x ≤ j + 1
    omega
  have hi' : (level (C (n+1)) x : ℝ) ≤ 2 * level (C n) x := by exact_mod_cast hi
  have lo' : 2 * (level (C n) x : ℝ) ≤ level (C (n+1)) x + 1 := by exact_mod_cast lo
  have hp : 0 ≤ (1/2 : ℝ)^n := by positivity
  unfold p058_l30
  rw [pow_succ]
  have h := mul_le_mul_of_nonneg_right hi' hp
  have h' := mul_le_mul_of_nonneg_right lo' hp
  constructor
  · linarith
  · rw [abs_le]; constructor <;> linarith
abbrev RefinementError := @p058_l37

def stairLimit (x : X) := ⨅ n, p058_l30 (C n) x

include refines in
theorem p058_l33 (x : X) :
    Antitone (fun n => p058_l30 (C n) x) ∧
    Tendsto (fun n => p058_l30 (C n) x) atTop (𝓝 (stairLimit C x)) ∧
    ∀ n, stairLimit C x ∈ Icc (p058_l30 (C n) x - (1/2 : ℝ)^n) (p058_l30 (C n) x) := by
  have ha : Antitone (fun n => p058_l30 (C n) x) :=
    antitone_nat_of_succ_le fun n => (p058_l37 C refines n x).1
  have hb : BddBelow (range fun n => p058_l30 (C n) x) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (p058_l32 _ _).1.1
  have hm : Monotone (fun n => p058_l30 (C n) x - (1/2 : ℝ)^n) := by
    apply monotone_nat_of_le_succ
    intro n
    have h := (abs_le.mp (p058_l37 C refines n x).2).2
    rw [pow_succ] at h ⊢
    linarith
  refine ⟨ha,tendsto_atTop_ciInf ha hb,fun n => ⟨le_ciInf fun m => ?_,ciInf_le hb n⟩⟩
  rcases le_total m n with h|h
  · exact le_trans (sub_le_self _ (by positivity)) (ha h)
  · exact le_trans (hm h) (sub_le_self _ (by positivity))
abbrev MonotoneLimitAndTail := @p058_l33

def band (D : AdmissibleChain A B N) (k : ℕ) : Set X :=
  interior (D.cell (k+1)) ∩ ⋂ j ∈ Finset.range k, (closure (D.cell j))ᶜ

theorem figure_3_6 {n : ℕ} (D : AdmissibleChain A B (2^n)) :
    (∀ x, ∃ k, band D k ∈ 𝓝 x) ∧
    ∀ k, ∀ x ∈ band D k, ∀ y ∈ band D k, |p058_l30 D x - p058_l30 D y| ≤ (1/2 : ℝ)^n := by
  constructor
  · intro x
    have h : ∃ j, x ∈ closure (D.cell j) := ⟨_,subset_closure (inLevel D x)⟩
    refine ⟨Nat.find h,IsOpen.mem_nhds (isOpen_interior.inter
      (isOpen_biInter_finset fun _ _ => isClosed_closure.isOpen_compl)) ?_⟩
    exact ⟨D.step _ (Nat.find_spec h),mem_iInter₂.mpr
      (fun j hj => Nat.find_min h (Finset.mem_range.mp hj))⟩
  · intro k
    have bounds (x) (hx : x ∈ band D k) : k ≤ level D x ∧ level D x ≤ k+1 :=
      ⟨le_of_not_gt fun h => mem_iInter₂.mp hx.2 _ (Finset.mem_range.mpr h)
        (subset_closure (inLevel D x)),firstLevel D (interior_subset hx.1)⟩
    intro x hx y hy
    have h₁ := bounds x hx
    have h₂ := bounds y hy
    have a : (level D x : ℝ) ≤ level D y + 1 := by
      exact_mod_cast (show level D x ≤ level D y + 1 by omega)
    have b : (level D y : ℝ) ≤ level D x + 1 := by
      exact_mod_cast (show level D y ≤ level D x + 1 by omega)
    have hp : 0 ≤ (1/2 : ℝ)^n := by positivity
    unfold p058_l30
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right a hp,mul_le_mul_of_nonneg_right b hp]
abbrev NeighboringLayers := @figure_3_6

include refines in
theorem p059_l17 (n k : ℕ) (x y : X) (hx : x ∈ band (C n) k) (hy : y ∈ band (C n) k) :
    |stairLimit C x - stairLimit C y| ≤ 3 * (1/2 : ℝ)^n := by
  obtain ⟨a,b⟩ := (p058_l33 C refines x).2.2 n
  obtain ⟨c,d⟩ := (p058_l33 C refines y).2.2 n
  obtain ⟨e,f⟩ := abs_le.mp ((figure_3_6 (C n)).2 k x hx y hy)
  rw [abs_le]
  constructor <;> linarith [show 0 < (1/2 : ℝ)^n by positivity]
abbrev LimitBandOscillation := @p059_l17

include refines in
theorem p059_l27 : UrysohnFunction A B (stairLimit C) := by
  refine ⟨continuous_iff_continuousAt.mpr ?_,fun x => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · intro x
    apply Metric.continuousAt_iff'.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε/3) (by norm_num : (1/2 : ℝ) < 1)
    obtain ⟨k,hk⟩ := (figure_3_6 (C n)).1 x
    filter_upwards [hk] with y hy
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (p059_l17 C refines n k y x hy (mem_of_mem_nhds hk)) (by linarith)
  · exact isClosed_Icc.mem_of_tendsto (p058_l33 C refines x).2.1
      (Eventually.of_forall fun n => (p058_l32 (C n) x).1)
  · exact tendsto_nhds_unique (p058_l33 C refines x).2.1
      (tendsto_const_nhds.congr (Eventually.of_forall fun n => ((p058_l32 (C n) x).2.1 hx).symm))
  · exact tendsto_nhds_unique (p058_l33 C refines x).2.1
      (tendsto_const_nhds.congr (Eventually.of_forall fun n => ((p058_l32 (C n) x).2.2 hx).symm))
abbrev StaircaseLimitSeparator := @p059_l27

end Laures.ABasicCourseInTopology.Chapter03
