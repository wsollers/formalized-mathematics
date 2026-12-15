import Bartle.RealAnalysis.Chapter09.Absolute
import Bartle.RealAnalysis.Chapter08.Interchange

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Chapter06 Chapter07 Chapter08 Set Filter Topology
variable {F G : Family} {f g : ℝ → ℝ} {D : Set ℝ} {a b c : ℝ} {M : SeqR}

-- 279:6-10 FunctionSeriesPrefixes
def p279_l06 (F : Family) : Family := fun n x => ps (fun i => F i x) n
abbrev pref := p279_l06
-- 279:6-17 FunctionSeriesConvergence
def definition_9_4_1_a (F : Family) (f : ℝ → ℝ) (D : Set ℝ) := Pointwise (pref F) f D
-- 279:19-20 FunctionSeriesAbsolute
def definition_9_4_1_b (F : Family) (D : Set ℝ) := ∀ x ∈ D, Absolute (fun i => F i x)
-- 279:20-22 FunctionSeriesUniform
def definition_9_4_1_c (F : Family) (f : ℝ → ℝ) (D : Set ℝ) := UniformLimit (pref F) f D
abbrev USum := definition_9_4_1_c
abbrev UniformSeries (F : Family) (D : Set ℝ) := ∃ f, USum F f D
theorem pref_zero : pref F 0 = fun _ => 0 := by ext; simp [pref,p279_l06,ps,definition_3_7_1]
theorem pref_step (n) : pref F (n+1) = fun x => pref F n x + F (n+1) x :=
  funext fun x => (p101_l26 (fun i => F i x)).2 _

-- 279:28-32 ContinuousSeriesLimit
theorem theorem_9_4_2 (h : ∀ n ≥ 1, ContinuousOn (F n) D) (u : USum F f D) :
    ContinuousOn f D := by
  apply theorem_8_2_2 _ u
  intro n hn
  clear hn
  induction n with
  | zero => rw [pref_zero]; exact continuousOn_const
  | succ n ih => rw [pref_step]; exact ih.add (h _ (by omega))

-- 279:34-40 RiemannSeriesInterchange
theorem theorem_9_4_3 (l : a < b) (h : ∀ n ≥ 1, R (F n) a b) (u : USum F f (Icc a b)) :
    R f a b ∧ sumsTo (fun n => J (F n) a b) (J f a b) := by
  have w (n) : HasR (pref F n) a b (ps (fun i => J (F i) a b) n) := by
    induction n with
    | zero => rw [pref_zero]; simpa [ps,definition_3_7_1] using example_7_1_3_a 0 a b
    | succ n ih => rw [pref_step,(p101_l26 _).2]; exact theorem_7_1_4_b ih (value l (h _ (by omega)))
  obtain ⟨r,t⟩ := theorem_8_2_4 l (fun i _ => ⟨_,w i⟩) u
  exact ⟨r,t.congr' (.of_forall fun i => (w i).val l)⟩

-- 279:42-51 DifferentiatedFunctionSeries
theorem theorem_9_4_4 (h : ∀ n ≥ 1, Relative (F n) (G n) (Icc a b)) (i : c ∈ Icc a b)
    (p : ordered (fun n => F n c)) (u : USum G g (Icc a b)) :
    ∃ f, USum F f (Icc a b) ∧ Relative f g (Icc a b) := by
  have r (n) : Relative (pref F n) (pref G n) (Icc a b) := by
    induction n with
    | zero =>
      rw [pref_zero,pref_zero]
      exact fun x _ => (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt
    | succ n ih =>
      rw [pref_step,pref_step]
      exact fun x hx => (ih x hx).add (h _ (by omega) x hx)
  obtain ⟨f,v,_,d⟩ := theorem_8_2_3 ordConnected_Icc (Metric.isBounded_Icc a b) i p.choose_spec (fun n _ => r n) u
  exact ⟨_,v,d⟩

-- 280:10-14 UniformSeriesCauchy
theorem theorem_9_4_5 : UniformSeries F D ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ n ≥ N, ∀ k : ℕ, 0 < k → ∀ x ∈ D, |∑ i ∈ Finset.range k, F (n+i+1) x| < ε := by
  change (∃ f, UniformLimit (pref F) f D) ↔ _
  rw [p244_l21]
  constructor
  · intro h ε p
    obtain ⟨N,_,w⟩ := h (ε/2) (by positivity)
    exact ⟨N,fun n hn k _ x hx => by
      rw [← p103_l11 (fun i => F i x)]
      exact (w _ (by omega : N ≤ n+k) _ hn x hx).trans_lt (by linarith)⟩
  · intro h ε p
    obtain ⟨N,w⟩ := h ε p
    have e (n m : ℕ) (l : N ≤ n) (r : n < m) (x) (hx : x ∈ D) :
        |pref F m x-pref F n x| ≤ ε := by
      have s := w n l (m-n) (by omega) x hx
      rw [← p103_l11 (fun i => F i x),Nat.add_sub_of_le r.le] at s
      exact s.le
    refine ⟨N+1,by omega,fun m hm n hn x hx => ?_⟩
    rcases lt_trichotomy m n with l|rfl|l
    · rw [abs_sub_comm]; exact e _ _ (by omega) l _ hx
    · simpa using p.le
    · exact e _ _ (by omega) l _ hx

-- 280:16-21 WeierstrassMajorantTest
theorem theorem_9_4_6 (b : ∀ n ≥ 1, ∀ x ∈ D, |F n x| ≤ M n) (h : ordered M) :
    UniformSeries F D := by
  apply theorem_9_4_5.mpr
  intro ε p
  obtain ⟨N,w⟩ := theorem_3_7_4.mp h ε p
  refine ⟨N,fun n hn k hk x hx => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum fun i _ =>
    b (n+i+1) (by omega) x hx).trans_lt ((le_abs_self _).trans_lt (w n hn k hk)))

theorem uniformTerm (h : UniformSeries F D) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ D, |F n x| < ε := by
  obtain ⟨N,w⟩ := theorem_9_4_5.mp h ε p
  filter_upwards [eventually_ge_atTop (N+1)] with n hn x hx
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using w (n-1) (by omega) 1 one_pos x hx

abbrev zeroFamily (F : Family) : Family := fun n => F (n-1)
abbrev seriesLimit (a : SeqR) (s : ℝ) := Lim (fun n => ∑ i ∈ Finset.range n, a i) s
theorem zeroPref (F : Family) (n) (x) : pref (zeroFamily F) n x = ∑ i ∈ Finset.range n, F i x :=
  by simp [pref,p279_l06,zeroFamily,ps,definition_3_7_1]
theorem uniformZero {A : SeqR} (s : Summable A) (w : ∀ n x, x ∈ D → ‖F n x‖ ≤ A n) :
    USum (zeroFamily F) (fun x => ∑' n, F n x) D := by
  have e : pref (zeroFamily F) = fun n x => ∑ i ∈ Finset.range n, F i x :=
    funext fun n => funext (zeroPref F n)
  rw [USum,definition_9_4_1_c,e]; exact tendstoUniformlyOn_tsum_nat s w

abbrev FunctionSeriesPrefixes := @p279_l06
abbrev FunctionSeriesConvergence := @definition_9_4_1_a
abbrev FunctionSeriesAbsolute := @definition_9_4_1_b
abbrev FunctionSeriesUniform := @definition_9_4_1_c
abbrev ContinuousSeriesLimit := @theorem_9_4_2
abbrev RiemannSeriesInterchange := @theorem_9_4_3
abbrev DifferentiatedFunctionSeries := @theorem_9_4_4
abbrev UniformSeriesCauchy := @theorem_9_4_5
abbrev WeierstrassMajorantTest := @theorem_9_4_6

end
end Bartle.RealAnalysis.Chapter09
