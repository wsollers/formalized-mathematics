import Bruckner.ElementaryRealAnalysis.Chapter13.Ascoli
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Choose

/-! Exercises 13.12.55–56. The diagonal selection uses boundedness
separately at each point, not a common bound on the sequence. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set
open scoped Topology

variable {a b : ℝ}

def p922_l36 (a b : ℝ) : Set C(Icc a b, ℝ) :=
  {f | ∀ x y, |f x - f y| ≤ dist x y}

abbrev IntervalLipOne := p922_l36

theorem p923_l04 (f : Icc a b → ℝ) :
    (∀ x y, |f x - f y| ≤ |x.val - y.val|) ↔
      ∃ g : IntervalLipOne a b, ∀ x, g.val x = f x := by
  constructor
  · intro h
    have hl : LipschitzWith 1 f := by
      rw [lipschitzWith_iff_dist_le_mul]
      simpa only [Real.dist_eq, Subtype.dist_eq, NNReal.coe_one, one_mul] using h
    refine ⟨⟨⟨f, hl.continuous⟩, ?_⟩, fun _ => rfl⟩
    intro x y
    rw [Subtype.dist_eq, Real.dist_eq]
    exact h x y
  · rintro ⟨g, hg⟩ x y
    rw [← hg x, ← hg y, ← Real.dist_eq]
    simpa only [Subtype.dist_eq, Real.dist_eq] using g.property x y

abbrev LipOneFunctionsAreContinuousIntervalMaps := @p923_l04

theorem note_370 (hab : a ≤ b) (F : ℕ → IntervalLipOne a b)
    (h : ∀ x, ∃ l, Tendsto (fun n => (F n).val x) atTop (𝓝 l)) :
    ∃ K : Set C(Icc a b, ℝ), IsCompact K ∧ K ⊆ IntervalLipOne a b ∧
      ∀ n, (F n).val ∈ K := by
  let z : Icc a b := ⟨a, le_rfl, hab⟩
  obtain ⟨l, hl⟩ := h z
  obtain ⟨M, hM, hm⟩ := (Metric.isBounded_range_of_tendsto _ hl).exists_pos_norm_le
  let K := {f : C(Icc a b, ℝ) | |f z| ≤ M} ∩ IntervalLipOne a b
  have hc : IsClosed K := by
    unfold K IntervalLipOne p922_l36
    refine (isClosed_le (continuous_eval_const z).abs continuous_const).inter ?_
    simp only [setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_eval_const x).sub (continuous_eval_const y)).abs continuous_const
  refine ⟨K, (theorem_13_102 hc).mpr ⟨?_, ?_⟩, inter_subset_right, fun n => ⟨?_, (F n).property⟩⟩
  · refine ⟨b - a + M, add_pos_of_nonneg_of_pos (sub_nonneg.mpr hab) hM, fun f x => ?_⟩
    have h₁ := f.property.2 x z
    rw [Subtype.dist_eq, Real.dist_eq, show z.val = a from rfl,
      abs_of_nonneg (sub_nonneg.mpr x.property.1)] at h₁
    have h₂ : |f.val z| ≤ M := f.property.1
    change |f.val x| ≤ _
    have ht := abs_sub_le (f.val x) (f.val z) 0
    rw [sub_zero, sub_zero] at ht
    linarith [x.property.2]
  · refine p918_l19 zero_lt_one fun f x y => ?_
    rw [one_mul]
    exact f.property.2 x y
  · exact (Real.norm_eq_abs _).symm.le.trans (hm _ (mem_range_self n))

abbrev AnchoredLipOneSequenceLiesInCompactLipOneSet := @note_370

theorem exercise_13_12_55 (hab : a ≤ b) (F : ℕ → IntervalLipOne a b) :
    (∃ g, Tendsto F atTop (𝓝 g)) ↔
      ∀ x, ∃ l, Tendsto (fun n => (F n).val x) atTop (𝓝 l) := by
  let u (n : ℕ) := (F n).val
  have ev (x : Icc a b) : Continuous (fun f : C(Icc a b, ℝ) => f x) := continuous_eval_const x
  constructor
  · rintro ⟨g, hg⟩ x
    exact ⟨g.val x, ((ev x).tendsto g.val).comp (tendsto_subtype_rng.mp hg)⟩
  · intro h
    obtain ⟨K, hc, hk, hm⟩ := note_370 hab F h
    obtain ⟨g, hg, φ, hφ, hu⟩ := hc.tendsto_subseq (x := u) hm
    refine ⟨⟨g, hk hg⟩, tendsto_subtype_rng.mpr ?_⟩
    change Tendsto u atTop (𝓝 g)
    apply tendsto_of_subseq_tendsto
    intro ψ hψ
    obtain ⟨v, _, θ, hθ, hv⟩ := hc.tendsto_subseq (x := u ∘ ψ) (fun n => hm (ψ n))
    have he : v = g := by
      ext x
      obtain ⟨l, hl⟩ := h x
      exact (tendsto_nhds_unique (((ev x).tendsto v).comp hv)
        (hl.comp (hψ.comp hθ.tendsto_atTop))).trans
        (tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) (((ev x).tendsto g).comp hu))
    subst v
    exact ⟨θ, hv⟩

abbrev LipOneConvergenceIffPointwise := @exercise_13_12_55

theorem note_371_diagonal {X : Type*} (F : ℕ → X → ℝ) (r : ℕ → X)
    (hb : ∀ x, Bornology.IsBounded (range fun n => F n x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, ∃ l, Tendsto (fun n => F (φ n) (r j)) atTop (𝓝 l) := by
  have step (j : ℕ) (p : ℕ → ℕ) : ∃ k : ℕ → ℕ, StrictMono k ∧
      ∃ l, Tendsto (fun n => F (p (k n)) (r j)) atTop (𝓝 l) := by
    obtain ⟨l, _, k, hk, hl⟩ := (hb (r j)).isCompact_closure.tendsto_subseq
      (x := fun n => F (p n) (r j)) (fun n => subset_closure (mem_range_self (p n)))
    exact ⟨k, hk, l, hl⟩
  choose k hk hlim using step
  let P : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) id (fun j p => p ∘ k j p)
  have hp (j : ℕ) : StrictMono (P j) := by
    induction j with
    | zero => exact strictMono_id
    | succ j ih => exact ih.comp (hk j (P j))
  have nested (j m : ℕ) (h : j ≤ m) (u : ℕ) : ∃ v ≥ u, P m u = P j v := by
    induction m, h using Nat.le_induction generalizing u with
    | base => exact ⟨u, le_rfl, rfl⟩
    | succ m _ ih =>
      obtain ⟨v, hv, he⟩ := ih (k m (P m) u)
      exact ⟨v, ((hk m (P m)).id_le u).trans hv, he⟩
  let φ (n : ℕ) := P (n + 1) n
  refine ⟨φ, strictMono_nat_of_lt_succ ?_, fun j => ?_⟩
  · intro n
    exact hp (n + 1) ((Nat.lt_succ_self n).trans_le ((hk (n + 1) (P (n + 1))).id_le (n + 1)))
  · obtain ⟨l, hl⟩ := hlim j (P j)
    refine ⟨l, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N, hn⟩ := Metric.tendsto_atTop.mp hl ε hε
    refine ⟨max j N, fun n h => ?_⟩
    obtain ⟨v, hv, he⟩ := nested (j + 1) (n + 1) (Nat.succ_le_succ ((le_max_left j N).trans h)) n
    change dist (F (P (n + 1) n) (r j)) l < ε
    rw [he]
    exact hn v (((le_max_right _ _).trans h).trans hv)

abbrev DiagonalSelectionFromNestedSubsequences := @note_371_diagonal

abbrev intervalRat (a b : ℝ) := {q : ℚ // (q : ℝ) ∈ Icc a b}
abbrev IntervalRationalIndices := intervalRat

abbrev rationalNode (q : intervalRat a b) : Icc a b := ⟨(q.val : ℝ), q.property⟩
abbrev RationalNode := @rationalNode

variable {F : ℕ → Icc a b → ℝ}

theorem exercise_13_12_56_a (hb : ∀ x, Bornology.IsBounded (range fun n => F n x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ q : intervalRat a b, ∃ l, Tendsto (fun n => F (φ n) (rationalNode q)) atTop (𝓝 l) := by
  by_cases h : Nonempty (intervalRat a b)
  · letI := h
    obtain ⟨r, hr⟩ := exists_surjective_nat (intervalRat a b)
    obtain ⟨φ, hφ, hu⟩ := note_371_diagonal F (rationalNode ∘ r) hb
    refine ⟨φ, hφ, fun q => ?_⟩
    obtain ⟨j, rfl⟩ := hr q
    exact hu j
  · exact ⟨id, strictMono_id, fun q => (h ⟨q⟩).elim⟩

abbrev PointwiseBoundedSubsequenceConvergesAtRationals := @exercise_13_12_56_a

theorem note_371_net (hab : a < b) {δ : ℝ} (hd : 0 < δ) :
    ∃ S : Finset (intervalRat a b), ∀ x : Icc a b,
      ∃ q ∈ S, dist x (rationalNode q) < δ := by
  let U (q : intervalRat a b) := Metric.ball (rationalNode q) δ
  have hcover : (Set.univ : Set (Icc a b)) ⊆ ⋃ q, U q := by
    intro x _
    have h : max a (x.val - δ) < min b (x.val + δ) :=
      max_lt (lt_min hab (by linarith [x.property.1]))
        (lt_min (by linarith [x.property.2]) (by linarith))
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
    obtain ⟨ha, hx⟩ := max_lt_iff.mp h₁
    obtain ⟨hb, hy⟩ := lt_min_iff.mp h₂
    refine mem_iUnion.mpr ⟨⟨q, ha.le, hb.le⟩, ?_⟩
    unfold U
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |x.val - (q : ℝ)| < δ
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨S, hs⟩ := isCompact_univ.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcover
  refine ⟨S, fun x => ?_⟩
  obtain ⟨q, hq, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨q, hq, Metric.mem_ball.mp hx⟩

abbrev FiniteRationalNetForNondegenerateInterval := @note_371_net

theorem note_371 (hab : a < b) (he : UniformEquicontinuous F)
    (hr : ∀ q : intervalRat a b, ∃ l, Tendsto (fun n => F n (rationalNode q)) atTop (𝓝 l)) :
    UniformCauchySeqOn F atTop univ := by
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
  have h₃ : 0 < ε / 3 := by positivity
  obtain ⟨δ, hd, hu⟩ := Metric.uniformEquicontinuous_iff.mp he _ h₃
  obtain ⟨S, hs⟩ := note_371_net hab hd
  have hc (q : intervalRat a b) := Metric.cauchySeq_iff.mp (hr q).choose_spec.cauchySeq _ h₃
  choose N hN using hc
  refine ⟨S.sup N, fun m hm n hn x _ => ?_⟩
  obtain ⟨q, hq, hx⟩ := hs x
  have hq' : N q ≤ S.sup N := Finset.le_sup hq
  have hmid := hN q m (hq'.trans hm) n (hq'.trans hn)
  apply (dist_triangle4 _ (F m (rationalNode q)) (F n (rationalNode q)) _).trans_lt
  rw [dist_comm (F n (rationalNode q)) (F n x)]
  linarith [hu x _ hx m, hu x _ hx n]

abbrev RationalConvergenceGivesUniformCauchyControl := @note_371

theorem exercise_13_12_56_b (hab : a < b) (he : UniformEquicontinuous F)
    (φ : ℕ → ℕ)
    (hr : ∀ q : intervalRat a b, ∃ l, Tendsto (fun n => F (φ n) (rationalNode q)) atTop (𝓝 l)) :
    ∃ g : Icc a b → ℝ, (∀ x, Tendsto (fun n => F (φ n) x) atTop (𝓝 (g x))) ∧
      TendstoUniformly (F ∘ φ) g atTop := by
  have hc := note_371 hab (he.comp φ) hr
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hc.cauchySeq (mem_univ x))
  exact ⟨g, hg, tendstoUniformlyOn_univ.mp
    (hc.tendstoUniformlyOn_of_tendsto fun x _ => hg x)⟩

abbrev SameRationalSubsequenceConvergesUniformly := @exercise_13_12_56_b

theorem exercise_13_12_56_b_exists (hab : a ≤ b)
    (hb : ∀ x, Bornology.IsBounded (range fun n => F n x)) (he : UniformEquicontinuous F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g, TendstoUniformly (F ∘ φ) g atTop := by
  rcases hab.lt_or_eq with hab | hab
  · obtain ⟨φ, hφ, hr⟩ := exercise_13_12_56_a hb
    obtain ⟨g, _, hg⟩ := exercise_13_12_56_b hab he φ hr
    exact ⟨φ, hφ, g, hg⟩
  · let z : Icc a b := ⟨a, le_rfl, hab.le⟩
    obtain ⟨l, _, φ, hφ, hl⟩ := (hb z).isCompact_closure.tendsto_subseq
      (x := fun n => F n z) (fun n => subset_closure (mem_range_self n))
    refine ⟨φ, hφ, fun _ => l, Metric.tendstoUniformly_iff.mpr fun ε hε => ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp hl ε hε] with n hn x
    have hx : x = z := Subtype.ext (le_antisymm (x.property.2.trans hab.ge) x.property.1)
    rw [hx, dist_comm]
    exact hn

abbrev UniformSubsequenceIncludingSingletonIntervals := @exercise_13_12_56_b_exists

theorem exercise_13_12_56_c {K : Set C(Icc a b, ℝ)} (hab : a ≤ b) (hc : IsClosed K) :
    IsCompact K ↔ definition_13_98 (ascoliFamily K) ∧ UniformEquicontinuous (ascoliFamily K) := by
  refine ⟨fun h => p919_l10 h.totallyBounded, ?_⟩
  rintro ⟨⟨M, _, hm⟩, he⟩
  apply isCompact_iff_isSeqCompact.mpr
  intro u hu
  let F (n : ℕ) (x : Icc a b) := u n x
  have hb (x) : Bornology.IsBounded (range fun n => F n x) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Real.norm_eq_abs]
    exact hm ⟨u n, hu n⟩ x
  have he' : UniformEquicontinuous F := he.comp (fun n => ⟨u n, hu n⟩)
  obtain ⟨φ, hφ, g, hg⟩ := exercise_13_12_56_b_exists hab hb he'
  let v : C(Icc a b, ℝ) :=
    ⟨g, hg.continuous (Frequently.of_forall fun n => (u (φ n)).continuous)⟩
  have ht : Tendsto (u ∘ φ) atTop (𝓝 v) := ContinuousMap.tendsto_iff_tendstoUniformly.mpr hg
  exact ⟨v, hc.mem_of_tendsto ht (Eventually.of_forall fun n => hu (φ n)), φ, hφ, ht⟩

abbrev SequentialArzelaAscoliViaRationalDiagonal := @exercise_13_12_56_c

end Bruckner.ElementaryRealAnalysis.Chapter13
