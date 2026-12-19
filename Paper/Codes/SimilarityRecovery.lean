import Paper.Codes.ShapePadding
import Paper.Codes.Similarity
import Paper.Tree.TypeRestriction

/-!
# Recovering code similarity from padded tuples

Source: the last paragraph of the proof of Lemma 4.20, printed page 34, using
Definitions 3.19–3.20 on printed pages 18–19 and the restriction observation
of Lemma 3.8.

The theorem below packages the projection step.  A selector chooses, from a
common padded tuple, the position assigned to every canonical code address.
The selector is required to recover `Code.parameterAt` for both code tuples;
thus invalid finite-shape addresses select root padding.  Equality of the
padded qftp records then restricts to equality of the qftp records of the
joint parameter values, while the injective length code recovers the shapes.
-/

namespace Paper

universe u v w

/-- Equal padded types recover similarity of the original finite code tuples.

The ordinal assignment `ell` is the injective shape-length assignment supplied
by `exists_shape_padding`.  The equality `hlen` says that corresponding
entries have the same encoded padded length, so injectivity of `ell` recovers
their shapes.  The common index type `ι` represents the joint padded tuple;
`select` picks the position associated to each code/address pair.  The two
components of `hpad` say that these selected values are exactly the original
parameter values, with `Code.parameterAt` supplying the root on non-slot
addresses.  Applying the qftp restriction lemma to `select` therefore gives
the parameter-free qftp equality required by `CodeTupleSimilarFin`.

Proof (the paper's projection argument): for each `i`, apply injectivity of
`ell` to `hlen i`; this gives equality of the two code shapes at position
`i`, which is the first conjunct of `CodeTupleSimilarFin`.  Apply the second
component of `Tree.qftp_restrictions` to the common tree `I`, the empty
parameter type, the padded tuples, and `select`.  Its hypothesis is `hqftp`,
and it yields equality of the qftp records of
`fun p => padded (select p)` and `fun p => padded' (select p)` on the joint
index `Fin n × CodeShape.Address`.  By `hpad`, these two functions are
pointwise equal to `Code.jointParameterValues codes` and
`Code.jointParameterValues codes'`, respectively.  Rewriting by these two
pointwise equalities gives the second conjunct of `CodeTupleSimilarFin`.
The argument includes invalid finite addresses because `Code.parameterAt`
maps exactly those addresses to the root, which is the root padding used by
the construction.

Source: Lemma 4.20, final paragraph of its proof, printed page 34; Definitions
3.19–3.20 and Lemma 3.8, printed pages 18–19. -/
theorem recover_code_tuple_similarity
    {L : Set (Ordinal.{u})} {I : Tree L}
    {A : CodeAlphabet.{v}} {n : Nat} {ι : Type w}
    (ell : CodeShape A → Ordinal.{u})
    (codes codes' : Fin n → Code A I.Node)
    (padded padded' : ι → I.Node)
    (select : Fin n × CodeShape.Address → ι)
    (hell : Function.Injective ell)
    (hlen : ∀ i : Fin n,
      ell (codes i).shape = ell (codes' i).shape)
    (hpad : ∀ p : Fin n × CodeShape.Address,
      padded (select p) = (codes p.1).parameterAt p.2 ∧
        padded' (select p) = (codes' p.1).parameterAt p.2)
    (hqftp : Tree.qftp padded = Tree.qftp padded') :
    CodeTupleSimilarFin codes codes' := by
  refine ⟨fun i ↦ hell (hlen i), ?_⟩
  have hp : padded ∘ select = Code.jointParameterValues codes :=
    funext fun p ↦ (hpad p).1
  have hp' : padded' ∘ select = Code.jointParameterValues codes' :=
    funext fun p ↦ (hpad p).2
  rw [← hp, ← hp']
  exact (Tree.qftp_restrictions I).2 I
    (fun p : Empty ↦ p.elim) (fun p : Empty ↦ p.elim) padded padded' select hqftp

end Paper
