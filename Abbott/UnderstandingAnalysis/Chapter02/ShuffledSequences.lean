import Abbott.UnderstandingAnalysis.Chapter02.LimitAlgebra

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem PositiveIndexTendsto (f : ℕ+ → ℕ+) (h : ∀ n, n ≤ f n) : Tendsto f atTop atTop := by
  apply tendsto_atTop.2
  intro N
  exact eventually_atTop.2 ⟨N,fun n hn => hn.trans (h n)⟩

theorem PositiveValTendsto : Tendsto (fun n : ℕ+ => (n:ℕ)) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  refine eventually_atTop.2 ⟨⟨N+1,by omega⟩,fun n hn => ?_⟩
  have hn' : N+1 ≤ (n:ℕ) := hn
  omega

theorem PositiveSuccTendsto : Tendsto (fun n : ℕ => (⟨n+1,by omega⟩:ℕ+)) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  refine eventually_atTop.2 ⟨(N:ℕ),fun n hn => ?_⟩
  change (N:ℕ) ≤ n+1
  omega

noncomputable def ShuffledSequence (a b : ℕ+ → ℝ) (n : ℕ+) : ℝ :=
  if (n:ℕ)%2=1 then a ⟨n.natPred/2+1,by omega⟩ else b ⟨n.natPred/2+1,by omega⟩

def PositiveOddIndex (n : ℕ+) : ℕ+ := ⟨2*(n:ℕ)-1,by have := n.pos; omega⟩

theorem ShuffledOdd (a b : ℕ+ → ℝ) (n : ℕ+) : ShuffledSequence a b (PositiveOddIndex n)=a n := by
  have hn := n.pos
  have hm : (2*(n:ℕ)-1)%2=1 := by omega
  have hi : ((2*(n:ℕ)-1)-1)/2+1=(n:ℕ) := by omega
  have he : (⟨((2*(n:ℕ)-1)-1)/2+1,by omega⟩:ℕ+) = n := Subtype.ext hi
  change (if (2*(n:ℕ)-1)%2=1 then a _ else b _) = a n
  rw [if_pos hm]
  exact congrArg a he

theorem ShuffledEven (a b : ℕ+ → ℝ) (n : ℕ+) : ShuffledSequence a b (2*n)=b n := by
  have hn := n.pos
  have hi : (2*(n:ℕ)-1)/2+1=(n:ℕ) := by omega
  have he : (⟨(2*(n:ℕ)-1)/2+1,by omega⟩:ℕ+) = n := Subtype.ext hi
  change (if (2*(n:ℕ))%2=1 then a _ else b _) = b n
  rw [if_neg (by omega)]
  exact congrArg b he

theorem ShuffleConvergesIff (a b : ℕ+ → ℝ) (L : ℝ) :
    Tendsto (ShuffledSequence a b) atTop (𝓝 L) ↔
    Tendsto a atTop (𝓝 L) ∧ Tendsto b atTop (𝓝 L) := by
  constructor
  · intro h
    have ho := h.comp (PositiveIndexTendsto PositiveOddIndex (fun n => by
      change (n:ℕ) ≤ 2*(n:ℕ)-1; have := n.pos; omega))
    have he := h.comp (PositiveIndexTendsto (fun n => 2*n) (fun n => by
      change (n:ℕ) ≤ 2*(n:ℕ); omega))
    exact ⟨by simpa only [Function.comp_def,ShuffledOdd] using ho,
      by simpa only [Function.comp_def,ShuffledEven] using he⟩
  · rintro ⟨ha,hb⟩
    rw [definition_2_2_3]
    intro ε hε
    obtain ⟨A,hA⟩ := (definition_2_2_3 _ _).1 ha ε hε
    obtain ⟨B,hB⟩ := (definition_2_2_3 _ _).1 hb ε hε
    refine ⟨2*(max A B),fun n hn => ?_⟩
    have hn' : 2*max (A:ℕ) (B:ℕ) ≤ (n:ℕ) := hn
    have hAi : A ≤ (⟨n.natPred/2+1,by omega⟩:ℕ+) := by
      change (A:ℕ) ≤ ((n:ℕ)-1)/2+1
      omega
    have hBi : B ≤ (⟨n.natPred/2+1,by omega⟩:ℕ+) := by
      change (B:ℕ) ≤ ((n:ℕ)-1)/2+1
      omega
    unfold ShuffledSequence
    split
    · exact hA _ hAi
    · exact hB _ hBi

theorem exercise_2_3_5 (a b : ℕ+ → ℝ) :
    (∃ L, Tendsto (ShuffledSequence a b) atTop (𝓝 L)) ↔
    ∃ L M, Tendsto a atTop (𝓝 L) ∧ Tendsto b atTop (𝓝 M) ∧ L=M := by
  constructor
  · rintro ⟨L,hL⟩
    exact ⟨L,L,(ShuffleConvergesIff a b L).1 hL |>.1,(ShuffleConvergesIff a b L).1 hL |>.2,rfl⟩
  · rintro ⟨L,M,ha,hb,rfl⟩
    exact ⟨L,(ShuffleConvergesIff a b L).2 ⟨ha,hb⟩⟩
abbrev ShuffledSequenceConvergesExactlyWhenBothLimitsAgree := exercise_2_3_5

end Abbott.UnderstandingAnalysis.Chapter02
