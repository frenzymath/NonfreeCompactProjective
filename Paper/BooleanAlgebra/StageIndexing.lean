import Paper.BooleanAlgebra.InsertionChainSize

/-!
# Online indexing of first-appearance elements

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 8.7 and the preceding
scheduling paragraph, p. 60.

`InsertionChain.newElements` removes the images of earlier complete stages from the current
stage. `indexStageSubset` chooses indices from a cardinal bound using only the current carrier
and its specified subset. The indexing theorem assembles these local choices for an insertion
chain, so no choice of indices requires information about a later stage.
-/

universe u

namespace Paper

/-- A fixed rule indexing a specified subset of a carrier of size at most `κ`.

Source: the first-appearance indexing in Definition 8.7, p. 60 of
`literature/nonfree_tree_algebra_lecture.pdf`. The subset inclusion is composed with an embedding
of the current carrier into the initial ordinal of `κ`, chosen using `Cardinal.le_def` and
`Cardinal.mk_ord_toType`. All data are supplied by these existing cardinal principles. The rule
has no insertion chain as an argument: applying it at a stage needs only its carrier, its new
elements, and that stage's cardinal bound. It also applies to the empty subset.
-/
noncomputable def indexStageSubset (κ : Cardinal.{u}) {C : Type u} (N : Set C)
    (hsize : Cardinal.mk C ≤ κ) : N ↪ κ.ord.ToType :=
  (Function.Embedding.subtype (· ∈ N)).trans
    (Classical.choice ((Cardinal.le_def C κ.ord.ToType).mp
      (hsize.trans_eq (Cardinal.mk_ord_toType κ).symm)))

namespace InsertionChain

/-- The elements of `C_β` outside every earlier complete-stage image.

Source: Definition 8.7, p. 60 of `literature/nonfree_tree_algebra_lecture.pdf`. The range of
each recorded embedding lies in `C_β`, so the union compares the dependent stage carriers
through their embeddings. The strict index bound excludes `β` itself and all later stages;
for `β = 0` the union is empty. The definition is explicit and requires no choice of indices.
-/
def newElements {F : TestFamily.{u}} (K : Paper.InsertionChain F) (β : F.Index) :
    Set (K.stage (β : InsertionChainIndex F)).Carrier :=
  Set.univ \ ⋃ (α : InsertionChainIndex F) (hα : α < (β : InsertionChainIndex F)),
    Set.range (K.embedding (le_of_lt hα))

/-- The first-appearance elements at each proper stage can be indexed injectively below `λ`,
using the same rule that needs only the data already available at that stage.

Source: Definition 8.7 and the preceding paragraph, p. 60 of
`literature/nonfree_tree_algebra_lecture.pdf`. `hsize` is the proper-stage portion of the size
conclusion of Lemma 8.6; no hypothesis about the final stage or its elements is needed here.

Proof: At `β`, every earlier complete stage is represented by the range of its compatible
embedding into `C_β`. Removing their union gives precisely the first-appearance subset
`newElements K β`. Its subtype inclusion is injective. The cardinal bound on `C_β` and the
identity `Cardinal.mk F.Index = F.lam` give an embedding of `C_β` into `F.Index` by
`Cardinal.le_def`. Compose it with the subtype inclusion. This is exactly `indexStageSubset`
applied to the current subset and current bound. Define `iota β` to be this embedding for
each `β`; it is injective because it is a composition of embeddings, and the displayed
identity holds by definition. The rule `indexStageSubset` takes no chain as an argument and
`newElements K β` uses only `C_β` and earlier-stage images. Thus this choice can be made as
soon as `C_β` is constructed, independently of every later stage. At zero all elements of
`C₀` are indexed; an empty new subset has the empty embedding. Surjectivity is never required.
-/
theorem exists_stage_indexing {F : TestFamily.{u}} (K : Paper.InsertionChain F)
    (hsize : ∀ β : F.Index,
      Cardinal.mk (K.stage (β : InsertionChainIndex F)).Carrier ≤ F.lam) :
    ∃ iota : ∀ β : F.Index, newElements K β ↪ F.Index,
      ∀ β, iota β = indexStageSubset F.lam (newElements K β) (hsize β) := by
  exact ⟨fun β ↦ indexStageSubset F.lam (newElements K β) (hsize β), fun _ ↦ rfl⟩

end InsertionChain
end Paper
