import Bartle.RealAnalysis.AppendixC.DyadicLevels

namespace Bartle.RealAnalysis.AppendixC
noncomputable section
open Chapter05 Chapter07 MeasureTheory Set
open scoped Classical

variable {a b t ε M : ℝ} {P : Panels} {I : Panel} {f δ : ℝ → ℝ} {u v : ℕ → ℝ}

def strictCover (D : Set ℝ) (u v : ℕ → ℝ) (r : ℝ) :=
  (∀ n, u n < v n) ∧ (D ⊆ ⋃ n, Ioo (u n) (v n)) ∧
  (∑' n, ENNReal.ofReal (v n - u n)) < ENNReal.ofReal r

theorem p361_l53 (N : Null (exceptions f a b)) (he : 0 < ε) (hM : 0 < M) :
    ∃ u v, strictCover (exceptions f a b) u v (ε / (2 * M)) := by
  have h : 0 < ε / (2 * M) := by positivity
  obtain ⟨u, v, o, s, d⟩ := N _ (half_pos h)
  exact ⟨u, v, o, s, d.trans_lt ((ENNReal.ofReal_lt_ofReal_iff h).mpr (half_lt_self h))⟩

theorem p362_l03 (ht : t ∈ Icc a b) (n : t ∉ exceptions f a b) (he : 0 < ε) :
    ContinuousWithinAt f (Icc a b) t ∧
    ∃ r > 0, (∀ x ∈ V (Icc a b) t r, |f x - f t| < ε / 2) ∧
      0 ≤ W f (V (Icc a b) t r) ∧ W f (V (Icc a b) t r) ≤ ε := by
  have C : ContinuousWithinAt f (Icc a b) t := not_not.mp (fun h => n ⟨ht, h⟩)
  obtain ⟨r, hr, w, _, _, _, d⟩ := p361_l09 ht C he
  exact ⟨C, r, hr, w, Metric.diam_nonneg, d⟩

theorem p362_l06 (hM : 0 < M) (m : ∀ x ∈ Icc a b, |f x| ≤ M)
    (s : exceptions f a b ⊆ ⋃ n, Ioo (u n) (v n)) (h : t ∈ exceptions f a b) :
    ∃ r > 0, (∃ n, V (Icc a b) t r ⊆ Ioo (u n) (v n)) ∧
      0 ≤ W f (V (Icc a b) t r) ∧ W f (V (Icc a b) t r) ≤ 2 * M := by
  obtain ⟨n, i⟩ := mem_iUnion.mp (s h)
  obtain ⟨r, hr, j⟩ := Metric.isOpen_iff.mp isOpen_Ioo t i
  exact ⟨r, hr, ⟨n, inter_subset_left.trans j⟩, Metric.diam_nonneg,
    oscTwice hM.le m inter_subset_right⟩

def localChoice (f : ℝ → ℝ) (a b ε M : ℝ) (u v : ℕ → ℝ) (t r : ℝ) :=
  (t ∉ exceptions f a b → (∀ x ∈ V (Icc a b) t r, |f x - f t| < ε / 2) ∧
    W f (V (Icc a b) t r) ≤ ε) ∧
  (t ∈ exceptions f a b → (∃ n, V (Icc a b) t r ⊆ Ioo (u n) (v n)) ∧
    W f (V (Icc a b) t r) ≤ 2 * M)

theorem p362_l08 (he : 0 < ε) (hM : 0 < M) (m : ∀ x ∈ Icc a b, |f x| ≤ M)
    (s : exceptions f a b ⊆ ⋃ n, Ioo (u n) (v n)) :
    ∃ δ, Gauge δ a b ∧ ∀ t ∈ Icc a b, localChoice f a b ε M u v t (δ t) := by
  have pick (t) (ht : t ∈ Icc a b) : ∃ r > 0, localChoice f a b ε M u v t r := by
    by_cases i : t ∈ exceptions f a b
    · obtain ⟨r, hr, j, _, z⟩ := p362_l06 hM m s i
      exact ⟨r, hr, fun n => (n i).elim, fun _ => ⟨j, z⟩⟩
    obtain ⟨_, r, hr, j, _, z⟩ := p362_l03 ht i he
    exact ⟨r, hr, fun _ => ⟨j, z⟩, fun n => (i n).elim⟩
  choose! δ H G using pick
  exact ⟨δ, H, G⟩

theorem p362_l14_counterexample :
    let f := box 1 1
    let I : Panel := ⟨0, 1, 0⟩
    Bnd f 0 1 ∧ Null (exceptions f 0 1) ∧
    ∃ u v δ, strictCover (exceptions f 0 1) u v ((1 / 2) / (2 * 1)) ∧
      Gauge δ 0 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, localChoice f 0 1 (1 / 2) 1 u v t (δ t)) ∧
      Chain 0 1 [I] ∧ Fine δ [I] ∧ ¬I.span ⊆ V (Icc 0 1) 0 (δ 0) ∧
      W f (V (Icc 0 1) 0 (δ 0)) < spread f I := by
  let f := box 1 1
  let I : Panel := ⟨0, 1, 0⟩
  have p : Chain 0 1 [I] := .single zero_lt_one (by simp)
  have m : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ 1 := by
    intro x _
    unfold f box
    split <;> norm_num
  have B : Bnd f 0 1 := ⟨1, one_pos, m⟩
  have N := p361_l51 zero_lt_one B ⟨_, boxR zero_le_one le_rfl le_rfl⟩
  have he : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨u, v, s⟩ := p361_l53 N he one_pos
  obtain ⟨γ, G, H⟩ := p362_l08 he one_pos m s.2.1
  let δ := fun t => if t = 0 then 1 else γ t
  have d : δ 0 = 1 := if_pos rfl
  have z (x) (h : x ∈ V (Icc 0 1) 0 1) : f x = 0 := by
    have t := (memV.mp h).1
    have n : x ≠ 1 := by rintro rfl; norm_num at t
    simp [f, box, Icc_self, n]
  have w : W f (V (Icc 0 1) 0 1) ≤ 0 :=
    oscLe le_rfl fun x hx y hy => by rw [z x hx, z y hy]; norm_num
  have c : ContinuousWithinAt f (Icc 0 1) 0 := by
    apply (definition_5_1_1 (show (0 : ℝ) ∈ Icc 0 1 by simp)).mpr
    intro e h
    exact ⟨1, one_pos, fun x hx t => by rw [z x (memV.mpr ⟨t, hx⟩)]; simpa [f, box] using h⟩
  refine ⟨B, N, u, v, δ, s, ?_, ?_, p, ?_, ?_, ?_⟩
  · intro t ht
    by_cases e : t = 0
    · rw [e, d]; exact one_pos
    simpa only [δ, if_neg e] using G t ht
  · intro t ht
    by_cases e : t = 0
    · subst t
      rw [d]
      exact ⟨fun _ => ⟨fun x hx => by change |f x - f 0| < _; rw [z x hx]; norm_num [f, box], w.trans he.le⟩,
        fun n => (n.2 c).elim⟩
    simpa only [δ, if_neg e] using H t ht
  · apply oneFine.mpr
    change Icc (0 : ℝ) 1 ⊆ Icc (0 - δ 0) (0 + δ 0)
    rw [d]
    exact Icc_subset_Icc (by norm_num) (by norm_num)
  · intro h
    have e := (memV.mp (h (show (1 : ℝ) ∈ I.span by norm_num [I, Panel.span]))).1
    norm_num [d] at e
  · rw [d]
    have l := (panelBounds B p (List.mem_singleton_self I)
      (show (0 : ℝ) ∈ I.span by simp [I, Panel.span])).1
    have r := (panelBounds B p (List.mem_singleton_self I)
      (show (1 : ℝ) ∈ I.span by simp [I, Panel.span])).2
    rw [show f 0 = 0 by norm_num [f, box]] at l
    rw [show f 1 = 1 by norm_num [f, box]] at r
    have gap : low f I < high f I := by linarith
    exact w.trans_lt (sub_pos.mpr gap)

theorem p362_l14_corrected (B : Bnd f a b) (g : Gauge δ a b)
    (p : Chain a b P) (q : Fine (fun t => δ t / 2) P) (i : I ∈ P) :
    I.span ⊆ V (Icc a b) I.tag (δ I.tag) ∧
      spread f I ≤ W f (V (Icc a b) I.tag (δ I.tag)) := by
  have s : I.span ⊆ V (Icc a b) I.tag (δ I.tag) := by
    intro x hx
    exact memV.mpr ⟨(inWindow.mp (q I i hx)).trans_lt (half_lt_self (g _ (tagIn p i))),
      (panelIn p I i).2.2 hx⟩
  rw [← panelOsc B p i]
  exact ⟨s, oscMono B s inter_subset_right⟩

theorem p362_l15 (B : Bnd f a b) (g : Gauge δ a b)
    (h : ∀ t ∈ Icc a b, localChoice f a b ε M u v t (δ t))
    (p : Chain a b P) (q : Fine (fun t => δ t / 2) P) (i : I ∈ P) :
    (I.tag ∉ exceptions f a b → spread f I ≤ ε) ∧
    (I.tag ∈ exceptions f a b → spread f I ≤ 2 * M ∧ I.span ⊆ ⋃ n, Ioo (u n) (v n)) := by
  obtain ⟨s, w⟩ := p362_l14_corrected B g p q i
  obtain ⟨l, r⟩ := h _ (tagIn p i)
  refine ⟨fun e => w.trans (l e).2, fun e => ?_⟩
  obtain ⟨⟨n, k⟩, d⟩ := r e
  exact ⟨w.trans d, fun _ hx => mem_iUnion.mpr ⟨n, k (s hx)⟩⟩

abbrev StrictCountableBudget := @p361_l53
abbrev ContinuousTagNeighborhood := @p362_l03
abbrev ExceptionalTagNeighborhood := @p362_l06
abbrev GordonGaugeChoice := @p362_l08
abbrev ClosedWindowMissesStrictBall := @p362_l14_counterexample
abbrev HalfGaugeEnsuresContainment := @p362_l14_corrected
abbrev PanelEstimatesByTag := @p362_l15

end
end Bartle.RealAnalysis.AppendixC
