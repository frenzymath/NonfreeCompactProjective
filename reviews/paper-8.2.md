# Review of Theorem 8.2 (target `paper-8.2`)

## Source statement

The source is `literature/nonfree_tree_algebra_lecture.pdf`, Theorem 8.2, page 58 (section 8.1, with the clarification immediately following the theorem):

> Theorem 8.2 (Boolean retraction with an interval obstruction). There are nontrivial complete
> ccc Boolean algebras D ⊆ B and a Boolean retraction p : B → D such that ker p is order
> dense in B and
>
> `0 < b ∈ ker p,   0 < d ∈ D   =⇒   D ↾ d does not embed into B ↾ b.`
>
> Completeness of D refers to joins computed internally in D.

The source definitions used here are Definition 2.5 (Boolean homomorphism, embedding, and
subalgebra, page 4), Definition 2.7 (relative algebra on an interval, page 5), and Definition
8.1 (retraction, kernel, and order density, page 58). In particular, an embedding is an
injective Boolean homomorphism, and the relative algebra `B ↾ b` has unit `b` and complement
`a ↦ b ∧ ¬a`.

## Lean statement

`lean/Targets/BooleanRetractionObstruction.lean` declares:

```lean
theorem exists_booleanRetractionObstruction :
    ∃ (B : Type u) (_ : CompleteBooleanAlgebra B),
      Nontrivial B ∧ BooleanAlgebra.IsCCC B ∧
        ∃ D : BooleanSubalgebra B,
          Nontrivial D ∧ (∀ S : Set D, ∃ d : D, IsLUB S d) ∧ BooleanAlgebra.IsCCC D ∧
            ∃ p : BoundedLatticeHom B D,
              IsBooleanRetraction D p ∧ IsOrderDense (booleanKernel p) ∧
                ∀ b : B, ⊥ < b → b ∈ booleanKernel p → ∀ d : D, ⊥ < d →
                  ∀ f : BoundedLatticeHom (BooleanInterval d) (BooleanInterval b),
                    ¬ Function.Injective f
```

The implicit universe `u` is universe bookkeeping: the source imposes no cardinal or universe
bound, and the witnesses can be taken in one common universe. It does not add a mathematical
size condition.

## Hypothesis and conclusion matching

- The existential `B : Type u` with a `CompleteBooleanAlgebra B` structure is the source complete Boolean algebra `B`. Mathlib's `CompleteBooleanAlgebra` combines a complete lattice with a Boolean algebra, so it supplies precisely arbitrary joins/meets and the finite Boolean operations required by the source.
- `Nontrivial B` is `0 ≠ 1`, exactly the source's nontriviality condition.
- `BooleanAlgebra.IsCCC B` is the project definition of the source's Definition 2.18: every set of nonzero elements that is pairwise disjoint is countable. Thus it is the ccc condition in the theorem.
- `D : BooleanSubalgebra B` is a literal Boolean subalgebra of `B`, with the inherited order and Boolean operations. Mathlib's closure data includes bottom, finite sup/inf, and complement (top follows from bottom and complement), matching the source's subalgebra `D ⊆ B`.
- `Nontrivial D` is the source's nontriviality of the retract.
- `∀ S : Set D, ∃ d : D, IsLUB S d` says that every subset of `D` has a least upper bound in the inherited order of `D`. This is exactly the source clarification that completeness of `D` is internal. Since the Boolean operations are inherited, this is the complete Boolean algebra structure intended by the paper; it does not require the inclusion `D → B` to preserve ambient arbitrary joins.
- `BooleanAlgebra.IsCCC D` applies the same ccc definition to the inherited Boolean algebra on the subtype `D`, matching the source's ccc condition for `D`.
- `p : BoundedLatticeHom B D` is a map preserving `0`, `1`, finite meets, and finite joins. Between Boolean algebras this also preserves complements (`map_compl'`), so it is exactly the Boolean homomorphism `p : B → D` of the source.
- `IsBooleanRetraction D p` unfolds to `Function.LeftInverse p D.subtype`, i.e. `p (D.subtype d) = d` for every `d : D`. This is precisely the source requirement that the retraction fixes every element of `D`.
- `booleanKernel p` is `{b : B | p b = ⊥}`. The codomain bottom is the zero of `D`, so this is exactly `ker p = {b | p(b) = 0}` from Definition 8.1.
- `IsOrderDense (booleanKernel p)` unfolds to: for every `x : B` with `⊥ < x`, there is `b ∈ booleanKernel p` with `⊥ < b ∧ b ≤ x`. This is word-for-word the source condition that the kernel is order dense in `B`.
- The final quantifiers range over `b : B` with `⊥ < b` and `b ∈ ker p`, then `d : D` with `⊥ < d`. These are exactly `0 < b ∈ ker p` and `0 < d ∈ D` in the source implication.
- `BooleanInterval d` and `BooleanInterval b` are the relative Boolean algebras below `d` and `b`, respectively. A map `f : BoundedLatticeHom (BooleanInterval d) (BooleanInterval b)` preserves the relative bottom, relative unit, meets, joins, and therefore relative complements. `¬ Function.Injective f` says that no such Boolean homomorphism is an embedding. This is exactly “`D ↾ d` does not embed into `B ↾ b`”; injectivity is the only extra property an embedding has under Definition 2.5.

Every source hypothesis and every part of its conclusion is present, with no added positivity,
cardinality, preservation-of-infinite-joins, or other condition. The formal theorem also makes
explicit the inherited Boolean structures and the internal least-upper-bound formulation of
completeness that the source states in prose.

## Definition and primitive matching

- `CompleteBooleanAlgebra`, `BooleanSubalgebra`, `Nontrivial`, `Set`, `IsLUB`, `⊥`, `<`, and `≤` have their standard Mathlib meanings and agree with the paper's complete Boolean algebra, subalgebra, nontriviality, subsets, internal least upper bounds, zero, and Boolean order.
- `Paper.BooleanAlgebra.IsCCC` is the project formalization of Definition 2.18: `Set.PairwiseDisjoint` expresses pairwise zero meet and the pointwise nonzero premise expresses positivity.
- `Paper.IsBooleanRetraction` is the project formalization of Definition 8.1's fixing condition, using the canonical subtype inclusion `D.subtype`.
- `Paper.booleanKernel` is the project formalization of Definition 8.1's fiber over zero.
- `Paper.IsOrderDense` is the project formalization of Definition 8.1's positive-element order density.
- `Paper.BooleanInterval` is `Set.Iic b` equipped with the relative Boolean algebra structure from Definition 2.7: inherited finite meets/joins, bottom `0`, top `b`, and complement `b ⊓ aᶜ`.
- Mathlib's `BoundedLatticeHom` has exactly the finite-operation and endpoint fields used by the paper's Boolean homomorphism. Complement preservation is derivable in Boolean algebras by uniqueness of complements, as the paper notes after Definition 2.5. `Function.Injective` is the standard injectivity condition on the underlying function.

The target statement therefore has the same meaning as Theorem 8.2, including its internal
completeness convention and its interval-map direction.

Verdict: locked
