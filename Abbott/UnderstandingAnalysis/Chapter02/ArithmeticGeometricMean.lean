import Abbott.UnderstandingAnalysis.Chapter02.RecursiveLimits

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem GeometricArithmeticBounds (x y : ℝ) (hx : 0≤x) (hxy : x≤y) :
    x ≤ Real.sqrt (x*y) ∧ Real.sqrt (x*y) ≤ (x+y)/2 ∧ (x+y)/2 ≤ y := by
  have hy := hx.trans hxy
  have hs := Real.sq_sqrt (mul_nonneg hx hy)
  have hsp := Real.sqrt_nonneg (x*y)
  refine ⟨?_,?_,by linarith⟩
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr hxy)]
  · nlinarith [sq_nonneg (x-y)]

theorem exercise_2_4_6_a (x y : ℝ) (hx : 0<x) (hy : 0<y) : Real.sqrt (x*y) ≤ (x+y)/2 := by
  rcases le_total x y with h | h
  · exact (GeometricArithmeticBounds x y hx.le h).2.1
  · simpa only [mul_comm,add_comm] using (GeometricArithmeticBounds y x hy.le h).2.1
abbrev GeometricMeanDoesNotExceedArithmeticMean := exercise_2_4_6_a

noncomputable def AgmIterate (x y : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x,y)
  | n+1 => (Real.sqrt ((AgmIterate x y n).1*(AgmIterate x y n).2),
    ((AgmIterate x y n).1+(AgmIterate x y n).2)/2)

theorem AgmIterateBounds (x y : ℝ) (hx : 0≤x) (hxy : x≤y) :
    ∀ n, 0 ≤ (AgmIterate x y n).1 ∧ (AgmIterate x y n).1 ≤ (AgmIterate x y n).2 ∧ (AgmIterate x y n).2 ≤ y := by
  intro n
  induction n with
  | zero => exact ⟨hx,hxy,le_rfl⟩
  | succ n ih =>
    have hh := GeometricArithmeticBounds _ _ ih.1 ih.2.1
    exact ⟨Real.sqrt_nonneg _,hh.2.1,hh.2.2.trans ih.2.2⟩

theorem AgmFirstMonotone (x y : ℝ) (hx : 0≤x) (hxy : x≤y) : Monotone (fun n => (AgmIterate x y n).1) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := AgmIterateBounds x y hx hxy n
  exact (GeometricArithmeticBounds _ _ h.1 h.2.1).1

theorem AgmSecondAntitone (x y : ℝ) (hx : 0≤x) (hxy : x≤y) : Antitone (fun n => (AgmIterate x y n).2) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := AgmIterateBounds x y hx hxy n
  exact (GeometricArithmeticBounds _ _ h.1 h.2.1).2.2

noncomputable def AgmLowerSequence (x y : ℝ) (n : ℕ+) := (AgmIterate x y n.natPred).1
noncomputable def AgmUpperSequence (x y : ℝ) (n : ℕ+) := (AgmIterate x y n.natPred).2

theorem AgmInitialAndRecurrence (x y : ℝ) :
    AgmLowerSequence x y 1=x ∧ AgmUpperSequence x y 1=y ∧
    ∀ n : ℕ+, AgmLowerSequence x y (n+1)=Real.sqrt (AgmLowerSequence x y n*AgmUpperSequence x y n) ∧
      AgmUpperSequence x y (n+1)=(AgmLowerSequence x y n+AgmUpperSequence x y n)/2 := by
  refine ⟨rfl,rfl,fun n => ?_⟩
  have he : (n+1).natPred=n.natPred+1 := by change (n:ℕ)+1-1=(n:ℕ)-1+1; have := n.pos; omega
  simp only [AgmLowerSequence,AgmUpperSequence,he,AgmIterate]
  trivial

theorem exercise_2_4_6_b (x y : ℝ) (hx : 0≤x) (hxy : x≤y) :
    ∃ L, Tendsto (AgmLowerSequence x y) atTop (𝓝 L) ∧ Tendsto (AgmUpperSequence x y) atTop (𝓝 L) := by
  have hb := AgmIterateBounds x y hx hxy
  have h1 : Tendsto (fun n => (AgmIterate x y n).1) atTop (𝓝 (⨆ n, (AgmIterate x y n).1)) :=
    tendsto_atTop_ciSup (AgmFirstMonotone x y hx hxy) ⟨y,fun _ ⟨n,hn⟩ => hn ▸ ((hb n).2.1.trans (hb n).2.2)⟩
  have h2 : Tendsto (fun n => (AgmIterate x y n).2) atTop (𝓝 (⨅ n, (AgmIterate x y n).2)) :=
    tendsto_atTop_ciInf (AgmSecondAntitone x y hx hxy) ⟨0,fun _ ⟨n,hn⟩ => hn ▸ ((hb n).1.trans (hb n).2.1)⟩
  let A := ⨆ n, (AgmIterate x y n).1
  let B := ⨅ n, (AgmIterate x y n).2
  have hstep : Tendsto (fun n => (AgmIterate x y (n+1)).2) atTop (𝓝 ((A+B)/2)) := (h1.add h2).div_const 2
  have he : B=(A+B)/2 := tendsto_nhds_unique (h2.comp (tendsto_add_atTop_nat 1)) hstep
  have hab : A=B := by linarith
  refine ⟨B,?_,?_⟩
  · have hh := h1.comp OrderIso.pnatIsoNat.tendsto_atTop
    change Tendsto (AgmLowerSequence x y) atTop (𝓝 A) at hh
    rwa [hab] at hh
  · exact h2.comp OrderIso.pnatIsoNat.tendsto_atTop
abbrev ArithmeticGeometricMeanSequencesConvergeTogether := exercise_2_4_6_b

end Abbott.UnderstandingAnalysis.Chapter02
