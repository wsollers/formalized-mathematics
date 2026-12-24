import Tao.Analysis2.Chapter06.DerivativeUniqueness

/-! PDF 135. Agreement at a point does not determine derivatives
of ambient maps. On the singleton itself the accumulation condition
fails. For a genuine nonunique derivative on a domain, take the axis
annihilated by the plane projection. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {E : Set (RowVector n)} {f g L : RowVector n → RowVector m} {x : RowVector n}

theorem totalDerivativeOfLinear (h : LinearTransformation L) (hx : x ∈ E)
    (ha : x ∈ closure (E \ {x})) : HasTotalDerivative E L x L := by
  refine ⟨hx,ha,h,?_⟩
  have he (y) : L (y-x) = L y - L x := map_sub (asLinearMap h) _ _
  unfold relativeError
  simp only [he,add_sub_cancel,sub_self,zero_div,norm_zero]
  exact tendsto_const_nhds

theorem transferTotalDerivative (h : HasTotalDerivative E f x L) (he : EqOn f g E) :
    HasTotalDerivative E g x L := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [relativeError,relativeError,he hy.1,he h.1]

theorem zeroTransformation (n m : ℕ) [NeZero n] [NeZero m] :
    LinearTransformation (0 : RowVector n → RowVector m) := by
  constructor <;> intros <;> simp

theorem p135_l05 (x : RowVector n) :
    ∃ f g L K : RowVector n → RowVector n, EqOn f g {x} ∧
      HasTotalDerivative univ f x L ∧ HasTotalDerivative univ g x K ∧ L ≠ K := by
  have ha := interiorAccumulation (x := x) (E := univ) (by simp)
  refine ⟨id,fun _ => x,id,0,?_,totalDerivativeOfLinear (example_6_1_9 n).2.2
    (mem_univ x) ha,?_,?_⟩
  · intro y hy
    exact hy
  · refine ⟨mem_univ _,ha,zeroTransformation _ _,?_⟩
    unfold relativeError
    simp
    exact tendsto_const_nhds
  · intro h
    have he := congrArg (fun F : RowVector n → RowVector n => F (basisRow 0) 0) h
    simp [basisRowValue] at he

abbrev SingletonAgreementFailsForAmbientMaps := @p135_l05

theorem p135_l05_singleton : ¬HasTotalDerivative {x} f x L := by
  intro h
  simpa using h.2.1

abbrev NoIntrinsicSingletonDerivative := @p135_l05_singleton

def verticalAxis : Set (RowVector 3) := {y | planeProjection y = 0}

theorem verticalAccumulation : (0 : RowVector 3) ∈ closure (verticalAxis \ {0}) := by
  apply mem_closure_of_tendsto (rayTendsto 0 (basisRow (2:Fin 3)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine ⟨?_,?_⟩
  · change planeProjection (0 + t • basisRow (2:Fin 3)) = 0
    ext i
    fin_cases i <;> simp [planeProjection,basisRowValue]
  · change 0 + t • basisRow (2:Fin 3) ≠ 0
    intro h
    have he := congrArg (fun y : RowVector 3 => y 2) h
    exact (ne_of_gt (show (0:ℝ) < t from ht)) (by simpa [basisRowValue] using he)

theorem p135_l04 : (0 : RowVector 3) ∈ frontier verticalAxis ∧
    HasTotalDerivative verticalAxis (0 : RowVector 3 → RowVector 2) 0 0 ∧
    HasTotalDerivative verticalAxis 0 0 planeProjection ∧ planeProjection ≠ 0 := by
  have hp := (example_6_1_9 3).1
  have hz : (0 : RowVector 3) ∈ verticalAxis := map_zero (asLinearMap hp)
  have h₁ := totalDerivativeOfLinear (zeroTransformation 3 2) hz verticalAccumulation
  have h₂ : HasTotalDerivative verticalAxis 0 0 planeProjection :=
    transferTotalDerivative (totalDerivativeOfLinear hp hz verticalAccumulation) (fun _ h => h)
  have hn : planeProjection ≠ 0 := by
    intro h
    have he := congrArg (fun F : RowVector 3 → RowVector 2 => F (basisRow 0) 0) h
    simp [planeProjection,basisRowValue] at he
  exact ⟨⟨subset_closure hz,fun h => hn (lemma_6_2_4 h h₂ h₁)⟩,h₁,h₂,hn⟩

abbrev BoundaryDerivativeNonuniqueness := p135_l04

end

end Tao.Analysis2.Chapter06
