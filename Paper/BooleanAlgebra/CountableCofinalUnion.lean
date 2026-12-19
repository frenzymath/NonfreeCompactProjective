import Mathlib.Order.BooleanSubalgebra
import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import Paper.BooleanAlgebra.CCC

/-!
# Unions with a countable cofinal family of ccc subalgebras

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Lemma 7.10,
p. 48, the last-stage and countable-cofinality cases.
-/

universe u v

namespace Paper.BooleanAlgebra

/-- A union of an increasing family of ccc Boolean subalgebras is ccc if the index
order has a countable cofinal subset.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Lemma 7.10,
p. 48. This includes a last stage, whose singleton is cofinal.

Proof: Choose a cofinal subset `s` of the index order of cardinality its
cofinality. The assumed bound makes `s` countable. For any positive pairwise
disjoint set `M` in the union, pull back `M` to each subalgebra at an index in
`s`. These pullbacks are antichains, so are countable. Their images in the
ambient algebra are countable. Cofinality and monotonicity show that the union
of these images contains `M`, and hence `M` is countable.
-/
theorem isCCC_of_countable_cofinal_chain {B : Type u} [BooleanAlgebra B]
    {I : Type v} [Preorder I] (A : I → BooleanSubalgebra B)
    (hmono : Monotone A) (hccc : ∀ i, IsCCC (A i))
    (hcover : ∀ b : B, ∃ i, b ∈ A i)
    (hcof : Order.cof I ≤ Cardinal.aleph0) : IsCCC B := by
  classical
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq I
  have hsc : s.Countable := Cardinal.le_aleph0_iff_set_countable.mp (hcard ▸ hcof)
  let : Countable s := hsc.to_subtype
  intro M hpos hdisj
  have hc (i : I) : ((A i).subtype '' ((A i).subtype ⁻¹' M)).Countable := by
    apply Set.Countable.image
    apply hccc i
    · intro a ha hz
      exact hpos a ha (congrArg Subtype.val hz)
    · intro a ha b hb hne
      apply disjoint_iff.mpr
      apply Subtype.ext
      exact disjoint_iff.mp (hdisj ha hb (fun h ↦ hne (Subtype.ext h)))
  apply (Set.countable_iUnion (fun i : s ↦ hc i)).mono
  intro b hb
  obtain ⟨i, hi⟩ := hcover b
  obtain ⟨j, hjs, hij⟩ := hs i
  exact Set.mem_iUnion.mpr ⟨⟨j, hjs⟩, ⟨⟨b, hmono hij hi⟩, hb, rfl⟩⟩

end Paper.BooleanAlgebra
