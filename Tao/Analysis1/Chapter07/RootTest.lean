import Tao.Analysis1.Chapter07.Condensation

/-! §7.5. Roots are taken only at positive labels. The exponent is the
reciprocal of the original label, never the reciprocal of an offset. -/

noncomputable section
namespace Tao.Analysis1.Chapter07
open Chapter05 Chapter06 Filter
variable {a b : Stream} {r : ℝ}

def dropTerms (k : ℕ) (a : Stream) : Stream := fun i => a (k+i)

theorem drop_iff (a : Stream) (k : ℕ) : SeriesConverges (dropTerms k a) ↔ SeriesConverges a := by
  constructor
  · intro h
    obtain ⟨_,t,_⟩ := PrefixPlusTail a k (.inr h)
    exact ⟨_,t⟩
  · rintro ⟨x,hx⟩
    exact ⟨_,(DropPrefixLimit a k x).mp hx⟩

theorem drop_abs_iff (a : Stream) (k : ℕ) : Absolute (dropTerms k a) ↔ Absolute a :=
  drop_iff (fun i => |a i|) k

def rootTail (d : ℕ) (a : Stream) (i : ℕ) := |a i| ^ (((i+d+1:ℕ):ℝ)⁻¹)

-- 195:8-10 Skip exactly the labels below one, keeping the integer starting index in the root degree.
def theorem_7_5_1_roots (m : ℤ) (a : Stream) :=
  rootTail (m-1).toNat (dropTerms (1-m).toNat a)
abbrev LabelledRoots := theorem_7_5_1_roots

-- 195:8-10 Match every retained degree with the constructed positive-degree root at that label.
theorem theorem_7_5_1_labels (m : ℤ) (a : FormalSeries m) (i : ℕ) :
    let j := (1-m).toNat+i
    let n := i+(m-1).toNat+1
    m+(j:ℤ) = (n:ℤ) ∧ LabelledRoots m (offsets m a) i =
      RootOf |offsets m a j| (abs_nonneg _) n (by dsimp [n]; omega) := by
  dsimp only
  exact ⟨by omega,(RootPowerBridge _ _ _ _).symm⟩
abbrev RootLabelAgreement := theorem_7_5_1_labels

theorem nonnegEnvelopes (p : ∀ i, 0 ≤ a i) : 0 ≤ LowerLimit a ∧ 0 ≤ UpperLimit a := by
  have h : (0:EReal) ≤ LowerLimit a :=
    (lowerBound (a := a) (N := 0) (y := 0) fun i _ => EReal.coe_le_coe_iff.mpr (p i)).trans
      (belowSup a 0)
  exact ⟨h,h.trans (EnvelopeOrder a).2.1⟩

-- 195:18-21 All root magnitudes and their upper limiting value are nonnegative.
theorem p195_l18 (d : ℕ) (a : Stream) :
    (∀ i, 0 ≤ rootTail d a i) ∧ 0 ≤ LowerLimit (rootTail d a) ∧ 0 ≤ UpperLimit (rootTail d a) := by
  have h (i : ℕ) : 0 ≤ rootTail d a i := Real.rpow_nonneg (abs_nonneg _) _
  exact ⟨h,nonnegEnvelopes h⟩
abbrev NonnegativeRootEnvelopes := p195_l18

-- 195:20-21 The half-gap supplies a positive error and a ratio strictly between the upper limit and one.
theorem p195_l20 (α : ℝ) (p : 0 ≤ α) (h : α < 1) :
    let ε := (1-α)/2
    0 < ε ∧ 0 < α+ε ∧ α+ε < 1 := by
  dsimp
  exact ⟨by linarith,by linarith,by linarith⟩
abbrev RootHalfGap := p195_l20

-- 195:21-23 An eventual upper bound on roots gives an eventual geometric bound on terms.
theorem p195_l21 (d : ℕ) (h : UpperLimit (rootTail d a) < (r:EReal)) :
    ∃ N, ∀ i ≥ N, |a i| ≤ r^(i+d+1) := by
  obtain ⟨N,H⟩ := (EventualOuterBounds _).1 _ h
  refine ⟨N,fun i hi => ?_⟩
  have t : rootTail d a i < r := EReal.coe_lt_coe_iff.mp (H i hi)
  have u := pow_le_pow_left₀ ((p195_l18 d a).1 i) t.le (i+d+1)
  rwa [rootTail,Real.rpow_inv_natCast_pow (abs_nonneg _) (by omega : i+d+1 ≠ 0)] at u
abbrev EventualGeometricMajorant := @p195_l21

-- 195:23-31 Comparison needs only a tail; the first retained geometric power can have any positive degree.
theorem p195_l23 (d N : ℕ) (p : 0 < r) (u : r < 1)
    (b : ∀ i ≥ N, |a i| ≤ r^(i+d+1)) : Absolute a := by
  have t : SeriesConverges (fun n => r^n) := (GeometricRadius r).mpr (by rwa [abs_of_pos p])
  have s := (drop_iff _ (N+d+1)).mpr t
  apply (drop_abs_iff a N).mp
  have cmp (i : ℕ) : |dropTerms N a i| ≤ dropTerms (N+d+1) (fun n => r^n) i := by
    change |a (N+i)| ≤ r^(N+d+1+i)
    rw [show N+d+1+i=N+i+d+1 by omega]
    exact b _ (by omega)
  obtain ⟨_,ha,_⟩ := corollary_7_3_2 cmp s
  exact ha
abbrev GeometricTailComparison := @p195_l23

-- 195:11-13 A root upper limit below one implies absolute and hence ordinary convergence.
theorem theorem_7_5_1_a (m : ℤ) (a : Stream) (h : UpperLimit (LabelledRoots m a) < 1) :
    Absolute a ∧ Conditional a := by
  obtain ⟨r,l,u⟩ := EReal.exists_between_coe_real h
  have p : 0 < r := EReal.coe_lt_coe_iff.mp (((p195_l18 _ _).2.2).trans_lt l)
  obtain ⟨N,H⟩ := p195_l21 (m-1).toNat (a := dropTerms (1-m).toNat a) l
  have ha := (drop_abs_iff a (1-m).toNat).mp (p195_l23 _ _ p (EReal.coe_lt_coe_iff.mp u) H)
  exact ⟨ha,(proposition_7_2_9 ha).choose⟩
abbrev RootTestConvergence := theorem_7_5_1_a

-- 195:33-37 A weak lower bound of one alone does not preclude being within the closed unit budget.
theorem p195_l35_counterexample :
    (∀ N : ℕ, ∃ n ≥ N, 1 ≤ |(fun _ : ℕ => (1:ℝ)) n|) ∧ TailCloseTo (fun _ => 1) 0 1 :=
  ⟨fun N => ⟨N,le_rfl,by norm_num⟩,one_pos,0,fun _ _ => by norm_num⟩
abbrev UnitDistanceStillClose := p195_l35_counterexample

-- 195:32-37 Strict crossings of one by the root give arbitrarily late strict violations of the unit budget.
theorem p195_l35_corrected (m : ℤ) (h : 1 < UpperLimit (LabelledRoots m a)) :
    (∀ N, ∃ i ≥ N, 1 < |a i|) ∧ ¬TailCloseTo a 0 1 := by
  have c (N : ℕ) : ∃ i ≥ N, 1 < |a i| := by
    obtain ⟨j,hj,H⟩ := (RepeatedCrossings _).1 _ h N
    have u : 1 < LabelledRoots m a j := EReal.coe_lt_coe_iff.mp H
    change (1:ℝ) < |a ((1-m).toNat+j)| ^ (((j+(m-1).toNat+1:ℕ):ℝ)⁻¹) at u
    refine ⟨_,show N ≤ (1-m).toNat+j by omega,?_⟩
    rcases (Real.one_lt_rpow_iff (abs_nonneg _)).mp u with t|t
    · exact t.1
    · exact False.elim ((not_lt_of_ge (by positivity)) t.2.2)
  refine ⟨c,fun ⟨_,N,t⟩ => ?_⟩
  obtain ⟨i,hi,l⟩ := c N
  exact l.not_ge (by simpa using t i hi)
abbrev StrictRootCrossings := @p195_l35_corrected

-- 195:14-16 Above one, including a positive infinite upper limit, neither convergence is possible.
theorem theorem_7_5_1_b (m : ℤ) (a : Stream) (h : 1 < UpperLimit (LabelledRoots m a)) :
    SeriesDiverges a ∧ ¬Absolute a := by
  have d : SeriesDiverges a := fun t => (p195_l35_corrected m h).2
    ((definition_6_1_5_iff a 0).mp (exercise_7_2_3 t) 1 one_pos)
  exact ⟨d,fun k => d (proposition_7_2_9 k).choose⟩
abbrev RootTestDivergence := theorem_7_5_1_b

-- 195:43-46 When the roots have a finite limit it can replace their upper limit in both implications.
theorem p195_l43 (m : ℤ) (h : Approaches (LabelledRoots m a) r) :
    UpperLimit (LabelledRoots m a) = r ∧ (r < 1 → Absolute a) ∧ (1 < r → SeriesDiverges a) := by
  have u := ((EqualEnvelopes ..).mp h).1
  refine ⟨u,fun l => (theorem_7_5_1_a m a ?_).1,fun l => (theorem_7_5_1_b m a ?_).1⟩
  · rw [u]; exact EReal.coe_lt_coe_iff.mpr l
  · rw [u]; exact EReal.coe_lt_coe_iff.mpr l
abbrev RootTestWithLimit := @p195_l43

end Tao.Analysis1.Chapter07
