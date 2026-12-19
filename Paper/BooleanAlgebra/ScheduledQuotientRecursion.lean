import Paper.BooleanAlgebra.InsertionChainWellFormed
import Paper.BooleanAlgebra.LocalQuotientRecursion

/-!
# The local simultaneous insertion and quotient recursion

Source: Definition 8.7 and the successor and limit paragraphs in the proof of Theorem 8.2,
pp. 60--62 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v

namespace Paper

/-- Run the insertion recursion from a specified initial stage and quotient, using a fixed
reservation of turns. The successor rule is stated for a new element at its reserved turn,
so all its inputs are available when that successor is constructed.

Source: Definition 8.7 and the initial, successor, and limit stages in the proof of
Theorem 8.2, pp. 60--62 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Use transfinite recursion on the ordinals at most `F.lam.ord`. The recursive state
contains the stages already built, all their compatible complete embeddings, their dense
subalgebras, and their compatible quotient maps. At zero use `S`, the identity identification
`e0`, and `q0`. At a constructed stage `β`, the finite-expression and countable-join counts
of Lemma 8.6 give its size bound from `hsize0`. Apply `indexStageSubset` to the complement
of the earlier images. This uses only the current stage and earlier embeddings. Reserve its
new element `x` for `τ (β, index x)`. Distinct elements have distinct turns: injectivity of
`τ` first identifies their birth stages and their indices, and injectivity of the local
index then identifies the elements. The inequality `hτ` ensures that each element can be
transported to its turn using only already constructed embeddings.

At a turn `γ`, if there is an assigned positive element `y` with current quotient image
zero, let `b = y`; otherwise let `b = 0`. Choose a maximal disjoint family of positive
current dense elements below `bᶜ`, which is countable by ccc. Use these pieces, the current
dense algebra, and the specified generators `F.GGenerators γ` as insertion parameters.
The quotient image of `bᶜ` is one, so it is positive because `Q` is nontrivial. Lemma 8.8
supplies the new quotient and the successor factor lift. Proposition 7.3 supplies ccc,
density, injectivity, and preservation of arbitrary joins for the adjacent old map.
Compose it with every earlier embedding. These compositions preserve the compatibility
and dense-subalgebra invariants. The choice `b = y` gives exactly the displayed local rule.

At a nonzero limit form the algebraic directed union of the preceding dense algebras along
their injective maps, and choose its completion. Lemma 7.10 makes the union ccc and its
preceding dense inclusions regular. Lemma 6.12 extends those inclusions to complete stage
embeddings; uniqueness gives their compatibility. The preceding complete stages therefore
have compatible images in the new completion. Their union is a Boolean subalgebra, since
any finite set of its elements lies in a common preceding stage. On this union the old
quotient maps agree: move two representatives to a common preceding stage and use
injectivity and compatibility. They define a bounded lattice homomorphism there. Sikorski's
theorem extends it to the whole new completion, agreeing with every earlier quotient.
The size count applies again to this union and its completion; if a carrier was constructed
in a larger universe, replace it by a carrier of the bounded cardinality and transport all
data along the resulting isomorphism. This is the same resizing used in the insertion-chain
construction. Continue through the final limit. The recursion invariants give `K`, `e0`,
the compatible maps, all local factor lifts, and the displayed local successor rule.
No property of a final element or final quotient is used in choosing an earlier successor.
-/
theorem exists_scheduledQuotientRecursion (F : TestFamily.{u})
    {Q : Type v} [CompleteBooleanAlgebra Q] [Nontrivial Q]
    (S : InsertionStage.{u}) (hSdense : IsOrderDense (S.dense : Set S.Carrier))
    (hSccc : BooleanAlgebra.IsCCC S.Carrier) (hsize0 : Cardinal.mk S.dense ≤ F.lam)
    (q0 : BoundedLatticeHom S.Carrier Q)
    (iota : ∀ γ : F.Index, BoundedLatticeHom (F.G γ) Q)
    (τ : (F.Index × F.Index) ↪ F.Index) (hτ : ∀ β ξ : F.Index, β ≤ τ (β, ξ)) :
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
            ∀ (β : F.Index) (x : K.newElements β),
              let ξ := indexStageSubset F.lam (K.newElements β) (hsize β) x
              let γ := τ (β, ξ)
              let y := K.embedding (WithTop.coe_le_coe.mpr (hτ β ξ)) x.val
              ⊥ < y → q (γ : InsertionChainIndex F) y = ⊥ →
                (K.successor γ).parameters.element = yᶜ := by
  obtain ⟨K, hKS, e0, q, hq0, hcompat, hlifts, hsize, hlocal⟩ :=
    exists_localQuotientRecursion F S hSdense hSccc hsize0 q0 iota
      (fun _ H ↦ H.kernelPoint τ) (fun _ H ↦ H.kernelPoint_killed τ)
  refine ⟨K, hKS, e0, q, hq0, hcompat, hlifts, hsize, ?_⟩
  intro β x
  dsimp only
  intro hpos hkill
  rw [hlocal]
  exact congrArg (fun y ↦ yᶜ)
    (K.quotientHistory_kernelPoint_eq q hsize τ hτ β x hpos hkill)

end Paper
