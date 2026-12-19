import Paper.BooleanAlgebra.CoproductFactorRegularity

/-!
# Regularity of factor embeddings in a Boolean coproduct

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 6.6, pp. 37–38.
The theorem states the regularity of the canonical embedding of either nontrivial
factor into a two-factor Boolean coproduct. We formulate it for every coproduct
presentation with the displayed two-factor family; this includes the chosen
coproduct and avoids depending on a particular representative of the universal
object.
-/

universe u w

namespace Paper.BooleanAlgebra

/-- Lemma 6.6 (Regularity of factor embeddings), pp. 37–38.

For nontrivial Boolean algebras `A` and `G`, let `B false = A` and `B true = G`.
For every Boolean coproduct presentation `K` of this two-factor family, the
canonical map from `A` (the `false` factor) into `K` is a regular Boolean
embedding.

Proof: Let `M` be a maximal antichain in `A`. The rectangle test gives injectivity
of `K.inclusion false`. To prove that its image is maximal, take a nonzero
`h : K.Carrier`. The rectangle part of the same test supplies a finite rectangle
below `h` with nonzero entries. In the two-factor family, its support has at most
two indices; the `false` entry is some nonzero `a : A` when that factor occurs,
and the `true` entry is some nonzero `g : G` when it occurs. If the `false` factor
does not occur, take `a = ⊤`; the factor is nontrivial, so this entry is nonzero,
and the rectangle is unchanged. Maximality of `M` gives `p ∈ M` with
`p ⊓ a ≠ ⊥`. Apply the rectangle test to the rectangle whose `false` entry is
`p ⊓ a` and whose `true` entry is `g` when present. Both entries are nonzero,
so this rectangle is nonzero. It is below the original rectangle and therefore
below `h`, and it is also below `K.inclusion false p`. Thus `h` is compatible with
an image element of `M`. The image is an antichain because the factor map
preserves meets and is injective; the preceding compatibility proves maximality.
Together with injectivity, this is exactly `IsRegularEmbedding (K.inclusion false)`.
The empty-support rectangle, either singleton support, and the full two-factor
support are all covered; no completeness, finiteness beyond each rectangle, or
extra nontriviality assumption is used.
-/
theorem regular_factor_embedding {A G : Type u}
    [BooleanAlgebra A] [BooleanAlgebra G]
    [Nontrivial A] [Nontrivial G] :
    let B : Bool → Type u := fun i ↦ match i with
      | false => A
      | true => G
    letI : ∀ i, BooleanAlgebra (B i) := by
      intro i
      cases i <;> infer_instance
    ∀ K : Paper.BooleanCoproductData.{0, u, w} B,
      IsRegularEmbedding (K.inclusion false) := by
  intro B K
  let : ∀ i, BooleanAlgebra (B i) := by
    intro i
    cases i <;> infer_instance
  let : ∀ i, Nontrivial (B i) := by
    intro i
    cases i <;> infer_instance
  exact regular_coproduct_factor K.inclusion K.isCoproduct false

end Paper.BooleanAlgebra
