import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Order.BooleanSubalgebra
import Mathlib.Order.Hom.BoundedLattice
import Paper.BooleanAlgebra.TestFamily
import Paper.BooleanAlgebra.Insertion
import Paper.BooleanAlgebra.CCC
import Paper.BooleanAlgebra.CompletionData
import Paper.BooleanAlgebra.OrderDensity

/-!
# Insertion chains

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 7.6, pp. 46--49.

This module records the data of an insertion chain.  The family of stages is indexed by
all ordinals at most the initial ordinal of the test-family cardinal, represented as
`WithTop F.Index`; `⊤` is the final stage.  The successor rule is expressed by the
chosen `BooleanInsertion` and the compatibility fields record the maps between every
pair of stages.  At a limit, `limit_union` says exactly that the designated dense
subalgebra is the directed union of earlier dense images.
-/

universe u

namespace Paper

/-- The stage indices `α ≤ λ` in Definition 7.6.  The top element represents `λ` itself.

`F.Index` is the ordered copy of the ordinals below `λ` supplied by `TestFamily`; adjoining
`⊤` therefore adds exactly the final stage. -/
abbrev InsertionChainIndex (F : TestFamily.{u}) : Type u := WithTop F.Index

/-- A complete Boolean stage together with its designated Boolean subalgebra.

The subalgebra is represented literally as a `BooleanSubalgebra` of the stage carrier.  Its
order density is recorded by `InsertionChain.stage_dense`, so the same record can also be used
for the output of `BooleanInsertion`, whose density is one of the conclusions of Proposition
7.3 rather than a field of Definition 7.1 itself. -/
structure InsertionStage where
  /-- The carrier of the complete Boolean algebra at this stage. -/
  Carrier : Type u
  /-- Completeness of the stage. -/
  [completeBooleanAlgebra : CompleteBooleanAlgebra Carrier]
  /-- The designated dense Boolean subalgebra at this stage. -/
  dense : BooleanSubalgebra Carrier

attribute [instance] InsertionStage.completeBooleanAlgebra

/-- The stage record underlying a one-step insertion.

This only repackages the carrier, complete Boolean algebra, and designated subalgebra already
present in `BooleanInsertion`; it introduces no new choice or quotient. -/
def BooleanInsertion.toStage {C G : Type u} [BooleanAlgebra C]
    (I : BooleanInsertion C G) : InsertionStage where
  Carrier := I.Carrier
  completeBooleanAlgebra := I.completeBooleanAlgebra
  dense := I.dense

/-- The zero index of an insertion chain.

The uncountability hypothesis on `F.lam` makes its initial ordinal nonzero, so the ordinal
zero belongs to `F.Index`. -/
noncomputable def InsertionChainIndex.zero (F : TestFamily.{u}) : F.Index := by
  exact Ordinal.ToType.mk ⟨0, by
    apply (Cardinal.ord_pos).2
    exact (Cardinal.aleph0_pos.trans F.uncountable)
  ⟩

/-- The successor stage index associated with a stage `γ < λ`.

The `WithTop` successor is used so that a successor remains an ordinary stage below `⊤`, while
the final stage itself is available for limit clauses. -/
noncomputable def InsertionChainIndex.succ (F : TestFamily.{u}) (γ : F.Index) :
    InsertionChainIndex F :=
  Order.succ (γ : InsertionChainIndex F)

/-- A compatible one-step insertion in a chain.

The parameters are exactly those of Definition 7.1: in particular they contain the chosen
element, the maximal disjoint family of old dense pieces, and the generating set of `Gγ`.
`stage_eq` identifies the next pair with the output of that insertion, and `old_eq` identifies
the adjacent chain map with its old-stage embedding. -/
structure InsertionChainStep {F : TestFamily.{u}}
    (S T : InsertionStage) (γ : F.Index)
    (oldMap : BoundedLatticeHom S.Carrier T.Carrier) where
  /-- Parameters, including the chosen maximal disjoint family, for the insertion. -/
  parameters : BooleanInsertionParameters S.Carrier (F.G γ)
  /-- The successor stage is the output of Definition 7.1. -/
  stage_eq : T = (booleanInsertion parameters).toStage
  /-- The adjacent stage map is the old map of the insertion. -/
  old_eq : oldMap = stage_eq ▸ (booleanInsertion parameters).old

/-- The data of an insertion chain through the test-family cardinal.

This is Definition 7.6 in bundled form.  The fields `embedding_id` and `embedding_comp` say
that the map on a stage is the identity and that a direct map agrees with every two-step
composite.  `embedding_dense` lets the dense subalgebras be compared through these maps rather
than by silently identifying their carriers.  At a nonzero limit, `limit_union` says that each
element of the designated dense algebra comes from an earlier dense stage; together with
`embedding_dense` this is equality with the directed union.  Since every stage is complete,
this is the completion clause in the definition.  The ccc and order-density fields record the
invariants of the stages produced by the insertion construction. -/
structure InsertionChain (F : TestFamily.{u}) where
  /-- The initial stage, consisting of `A₀ ⊆ C₀`. -/
  initial : InsertionStage
  /-- The stage at every index `α ≤ λ`. -/
  stage : InsertionChainIndex F → InsertionStage
  /-- Identification of the initial stage with stage zero. -/
  stage_zero : stage (↑(InsertionChainIndex.zero F)) = initial
  /-- Every stage has the ccc property required by the construction. -/
  stage_ccc : ∀ α, BooleanAlgebra.IsCCC (stage α).Carrier
  /-- Every designated dense algebra is order dense in its completion. -/
  stage_dense : ∀ α, IsOrderDense (stage α).dense.carrier
  /-- The embedding from every earlier stage into every later stage. -/
  embedding : ∀ {α β : InsertionChainIndex F}, α ≤ β →
    BoundedLatticeHom (stage α).Carrier (stage β).Carrier
  /-- Every stage embedding is injective. -/
  embedding_injective : ∀ {α β} (h : α ≤ β), Function.Injective (embedding h)
  /-- The identity compatibility of stage embeddings. -/
  embedding_id : ∀ α, embedding (le_refl α) = BoundedLatticeHom.id (stage α).Carrier
  /-- Composition compatibility of stage embeddings. -/
  embedding_comp : ∀ {α β γ} (hab : α ≤ β) (hbc : β ≤ γ),
    embedding (α := α) (β := γ) (hab.trans hbc) =
      (embedding (α := β) (β := γ) hbc).comp (embedding (α := α) (β := β) hab)
  /-- Stage embeddings carry each dense algebra into every later dense algebra. -/
  embedding_dense : ∀ {α β} (h : α ≤ β) (a : (stage α).Carrier),
    a ∈ (stage α).dense.carrier → embedding h a ∈ (stage β).dense.carrier
  /-- The successor stage is obtained by one insertion below a chosen element. -/
  successor : ∀ γ : F.Index,
    InsertionChainStep (stage (γ : InsertionChainIndex F))
      (stage (InsertionChainIndex.succ F γ)) γ
      (embedding (show (γ : InsertionChainIndex F) ≤ InsertionChainIndex.succ F γ by
        exact Order.le_succ (γ : InsertionChainIndex F)))
  /-- At every nonzero limit, the dense algebra is the union of earlier dense images. -/
  limit_union : ∀ δ : InsertionChainIndex F, Order.IsSuccLimit δ →
    ∀ a : (stage δ).Carrier, a ∈ (stage δ).dense.carrier →
      ∃ α : InsertionChainIndex F, ∃ hα : α < δ,
        ∃ x : (stage α).Carrier, x ∈ (stage α).dense.carrier ∧
          embedding (le_of_lt hα) x = a

end Paper
