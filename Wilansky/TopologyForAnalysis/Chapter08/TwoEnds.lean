import Wilansky.TopologyForAnalysis.Chapter08.Comparison
import Wilansky.TopologyForAnalysis.Chapter08.InfinityLimits

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter OnePoint

private abbrev Grid := (ℕ × Bool) × Bool
private abbrev TwoEnds := OnePoint (ℕ × Bool) × Bool
private def attach : Grid → TwoEnds := Prod.map (↑) id
private def exchange : Grid ≃ₜ Grid :=
  Equiv.toHomeomorphOfDiscrete
    ⟨fun p => ((p.1.1,p.2),p.1.2),fun p => ((p.1.1,p.2),p.1.2),fun _ => rfl,fun _ => rfl⟩

private theorem twoEndsFacts :
    HausdorffCompactification attach ∧ (range attach)ᶜ = {(∞,false),(∞,true)} := by
  refine ⟨⟨⟨inferInstance,isOpenEmbedding_coe.isEmbedding.prodMap .id,
    denseRange_coe.prodMap Function.surjective_id.denseRange⟩,inferInstance⟩,?_⟩
  ext ⟨p,b⟩
  induction p using OnePoint.rec with
  | infty => cases b <;> simp [attach,Prod.map,mem_range]
  | coe p =>
    exact iff_of_false (fun outside => outside ⟨(p,b),rfl⟩) (by simp)

private theorem approachEnd (row col : Bool) :
    Tendsto (fun n : ℕ => attach ((n,row),col)) atTop (𝓝 (∞,col)) := by
  have injective : Function.Injective (fun n : ℕ => ((n,row) : OnePoint (ℕ × Bool))) :=
    fun _ _ equal => congrArg Prod.fst (coe_injective equal)
  have escapes := injective.tendsto_cofinite.mono_left
    (show (atTop : Filter ℕ) ≤ cofinite by rw [Nat.cofinite_eq_atTop])
  exact (escapes.mono_right problem_8_1_131).prodMk_nhds tendsto_const_nhds

theorem problem_8_4_102 :
    ∃ e j : Grid → TwoEnds, HausdorffCompactification e ∧ HausdorffCompactification j ∧
      (range e)ᶜ = {(∞,false),(∞,true)} ∧ (range j)ᶜ = {(∞,false),(∞,true)} ∧
      ¬ EquivalentOver e j := by
  obtain ⟨⟨⟨compact,embedding,dense⟩,separated⟩,remainder⟩ := twoEndsFacts
  refine ⟨attach,attach ∘ exchange,twoEndsFacts.1,⟨⟨compact,embedding.comp exchange.isEmbedding,
    dense.comp exchange.surjective.denseRange embedding.continuous⟩,separated⟩,remainder,
    by rw [range_comp,exchange.surjective.range_eq,image_univ,remainder],?_⟩
  rintro ⟨change,agrees⟩
  have forced (b : Bool) : change (∞,false) = (∞,b) := by
    have limit := (change.continuous.tendsto _).comp (approachEnd b false)
    exact tendsto_nhds_unique (limit.congr' (.of_forall fun n =>
      show change (attach ((n,b),false)) = attach ((n,false),b) from
        congrFun agrees ((n,b),false))) (approachEnd false b)
  exact Bool.false_ne_true (congrArg Prod.snd ((forced false).symm.trans (forced true)))
abbrev TwoPointCompactificationsNeedNotBeEquivalent := problem_8_4_102

end Wilansky.TopologyForAnalysis.Chapter08
