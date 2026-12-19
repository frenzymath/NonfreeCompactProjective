import Paper.BooleanAlgebra.QuotientInsertionHistory
import Paper.BooleanAlgebra.QuotientPrefixRecursion
import Paper.BooleanAlgebra.SmallModel

/-!
# Simultaneous insertion recursion for an arbitrary local kernel rule

Source: Definition 7.6, its construction after Lemma 7.10, and the proof of Theorem 8.2,
printed pp. 46--49 and 61--62 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v

namespace Paper

/-- Assemble a chain and compatible quotient maps for a rule that chooses a killed point
using only the stages and embeddings available at the current turn.

Source: Definition 7.6 and the construction after Lemma 7.10, pp. 46--49, together with
the initial, successor, and limit paragraphs of Theorem 8.2, pp. 61--62 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Perform well-founded recursion through the initial ordinal of `F.lam`, including
its final limit. Store the stages already constructed, their designated dense subalgebras,
all injective complete transition maps, their identity and composition equations, regular
maps between the dense subalgebras, the quotient homomorphisms and their compatibility,
and the carrier bounds. At zero use `S`, the identity identification, and `q0`. The initial
carrier bound follows from the countable-dense-join bound and `hsize0`.

At a proper turn `γ`, restrict the constructed diagram to indices at most `γ`; this is a
`QuotientInsertionHistory`. Apply `point` to that record. Its image under the current
quotient is zero by `hpoint`. Apply `exists_quotientInsertionSuccessor` to this killed
point, the current stage, and `iota γ`. That proved theorem provides insertion parameters
with exactly the current designated old dense algebra and the specified factor generators,
the successor quotient and factor lift, ccc, density, a complete old embedding, the regular
dense inclusion, and the successor cardinal bound. Set the adjacent map to this old map;
compose with the earlier maps. Composition preserves all diagram laws, completeness,
dense inclusions, and quotient equations. Retain the parameter equality as the local rule.

At a nonzero limit `δ`, form the algebraic direct limit of the earlier dense Boolean
algebras and their injective maps. Explicitly identify two tagged representatives when
their images agree in a common later proper stage; directedness and compatibility make
this an equivalence relation and make all finite Boolean operations independent of
representatives. The canonical maps are injective. The direct limit is the union of their
images, continuously at its nonzero limit indices. Lemma 7.10 makes it ccc and makes each
preceding dense map regular. Its cardinal is at most `F.lam`, by the disjoint-union count.
Choose its Boolean completion by Proposition 6.5. Use Lemma 6.12 to extend the regular
maps uniquely to complete embeddings from every earlier complete stage. Uniqueness makes
the resulting embeddings compatible, gives identity and composition, and identifies the
image of the direct limit with the designated dense union. Density and ccc transfer to
the completion. Countable dense joins bound the completion's cardinal by
`F.lam ^ aleph0 = F.lam`; if necessary replace a larger-universe completion by its small
carrier model and transport the complete Boolean structure, designated dense algebra,
and all maps along the order isomorphism. This is legitimate because the carrier has
already been bounded, and changes no earlier stage.

The images of the preceding complete stages in this limit completion are directed Boolean
subalgebras. Transport each preceding quotient to its image using injectivity. Given two
representatives, move them to one common later stage; the quotient compatibility there
proves that their values agree. Apply `exists_extension_of_directed_subalgebras` to extend
the glued map to the whole limit completion. The resulting quotient agrees with all old
quotients. No preservation of infinite joins by these quotients is asserted or needed.

The same limit construction applies at the final index. Extract `K`, its initial
identification, all quotients and factor lifts, and the proper-stage size proofs. A
restricted history in this final diagram is the very record used at its turn: later
steps retain all earlier stage data and maps. The size proofs agree by proof irrelevance.
Thus its local rule is exactly the displayed equation. Empty new-element sets, unused
turns, a zero chosen point, and arbitrary universes of the target cause no additional
cases; `hpoint` already rules out a trivial source stage mapping to a nontrivial target.
-/
theorem exists_localQuotientRecursion (F : TestFamily.{u})
    {Q : Type v} [CompleteBooleanAlgebra Q] [Nontrivial Q]
    (S : InsertionStage.{u}) (hSdense : IsOrderDense (S.dense : Set S.Carrier))
    (hSccc : BooleanAlgebra.IsCCC S.Carrier) (hsize0 : Cardinal.mk S.dense ≤ F.lam)
    (q0 : BoundedLatticeHom S.Carrier Q)
    (iota : ∀ γ : F.Index, BoundedLatticeHom (F.G γ) Q)
    (point : ∀ γ : F.Index, (H : QuotientInsertionHistory F Q γ) →
      (H.stage ⟨(γ : InsertionChainIndex F), le_refl (γ : InsertionChainIndex F)⟩).Carrier)
    (hpoint : ∀ (γ : F.Index) (H : QuotientInsertionHistory F Q γ),
      H.quotient (point γ H) = ⊥) :
    ∃ K : InsertionChain F, K.initial = S ∧
      ∃ e0 : S.Carrier ≃o (K.stage (InsertionChainIndex.zero F)).Carrier,
        ∃ q : ∀ α : InsertionChainIndex F, BoundedLatticeHom (K.stage α).Carrier Q,
          (∀ x, q (InsertionChainIndex.zero F) (e0 x) = q0 x) ∧
          (∀ {α β : InsertionChainIndex F} (h : α ≤ β),
            (q β).comp (K.embedding h) = q α) ∧
          (∀ γ : F.Index,
            ∃ g : BoundedLatticeHom (F.G γ) (K.stage (InsertionChainIndex.succ F γ)).Carrier,
              (q (InsertionChainIndex.succ F γ)).comp g = iota γ) ∧
          ∃ hsize : ∀ β : F.Index,
              Cardinal.mk (K.stage (β : InsertionChainIndex F)).Carrier ≤ F.lam,
            ∀ γ : F.Index, (K.successor γ).parameters.element =
              (point γ (K.quotientHistory q hsize γ))ᶜ := by
  obtain ⟨P, hP⟩ := exists_fullQuotientInsertionPrefix F S hSdense hSccc hsize0
    q0 iota point hpoint
  obtain ⟨e0, he0⟩ := hP.2.1
  refine ⟨P.toChain, hP.1, e0, (fun α ↦ P.quotient ⟨α, show (α : InsertionChainIndex F) ≤ ⊤ from le_top⟩), he0,
    (fun h ↦ P.quotient_comp h), (fun γ ↦ hP.2.2.1 γ le_top),
    (fun β ↦ P.size ⟨β, show (β : InsertionChainIndex F) ≤ ⊤ from le_top⟩), ?_⟩
  intro γ
  exact hP.2.2.2 γ le_top

end Paper
