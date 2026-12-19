import Paper.BooleanAlgebra.FiniteExpansion
import Paper.Tree.Knaster

/-!
# The Knaster property of tree algebras

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 6.17, pages 41–42.
For every tree of Definition 3.3, its Boolean algebra of Definition 3.10 has the
Knaster property of Definition 6.14. The given families are indexed and may contain
repeated elements. Only pairwise compatibility is asserted.
-/

namespace Paper

universe u

/-- Every tree algebra is Knaster.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 6.17 and its proof,
pages 41–42, with the preparation paragraph following Definition 6.15 on page 41.
This is the three-choice tree algebra with exactly the relations of Definition 3.10.
There is no hypothesis on the size of the tree or its ordinal label set, and the
uncountable family in `IsKnaster` need not have distinct values.

Proof: First prove compatibility of any two nonzero signed cells prepared at a
common integer `k ≥ 1` whose signs agree on their common support. Write their
positive and negative finite node sets as `P₀, N₀` and `P₁, N₁`, their supports as
`Sⱼ = Pⱼ ∪ Nⱼ`, and put `P = P₀ ∪ P₁`, `N = N₀ ∪ N₁`. Agreement of signs makes
`P` and `N` disjoint. The meet of the cells is the cell with positive set `P` and
negative set `N`. The forced set of a positive set consists of that set together
with every zeroth restriction of its branches, so `T(P) = T(P₀) ∪ T(P₁)`.

For either original cell, every finite node of length at most `k` in `T(Pⱼ)` is
already in `Pⱼ`. Indeed, an added forced node has the form `Res⁰_i(η)`, of length
`i + 1`; this length bound gives `i < k`. Preparation puts it in the support, and
a negative sign there would violate the first nonzero-cell test of Lemma 3.14.
Every branch in `T(Pⱼ)` also belongs to `Pⱼ`, since all added restrictions are
finite. Each node in `Nⱼ` is a branch or has finite length at most `k`, by
preparation. It avoids `T(Pⱼ)` by the original cell test. If it belonged to the
other forced set, the preceding observation would put it in the other positive
set, contradicting sign agreement. Hence `N` is disjoint from `T(P)`.

For the second cell test, fix a branch `η ∈ Pⱼ`. At a level `i < k`, its first and
second restrictions are both in `Sⱼ`. If either belongs to the other forced set,
its length at most `k` puts it in the other positive set, and sign agreement puts
it in `Pⱼ`. Thus either forbidden restriction lying in `T(P)` already lies in
`T(Pⱼ)`. The original cell test prevents both from doing so.

At a level `i ≥ k`, both forbidden restrictions have length `i + 1 > k`, so they
are in neither support. If one belongs to `T(P)`, it must be a zeroth restriction
of a positive branch `ζ`. Equality of lengths forces its restriction level to be
`i`. Equality of the terminal-node representations forces the raw prefixes of
`ζ` and `η` of length `i`, and therefore of length `k`, to agree. Preparation
distinguishes the length-`k` prefixes of distinct branches in each support. If
`ζ` belongs to `Pⱼ`, it is `η`, whose zeroth restriction differs from both
forbidden restrictions because the three scalars in a triple are distinct.
Consequently a supplying branch must be in the other positive set. There is at
most one such branch there with this prefix, and its single zeroth restriction
at level `i` cannot equal both distinct forbidden restrictions. They therefore
cannot both belong to `T(P)`. Lemma 3.14 now shows that the two cells have nonzero
meet. This argument includes `i = k` and branches shared by the two supports.

Now let `b` be any uncountable indexed family of nonzero elements of `BA(I)`.
Generation expresses each element as a finite Boolean term in node generators.
By the cell expansion of Lemma 2.10 choose a nonzero signed cell below each
element. Repeated same-sign factors can be collapsed; opposite signs at the same
node would make the cell zero. Thus each chosen cell has disjoint finite positive
and negative node sets.

Prepare each chosen cell as follows. Choose `k ≥ 1` at least as large as every
finite length in its support and larger than the first disagreement position of
each pair of distinct support branches. These are finitely many bounds. Add all
three restrictions at every `i < k` of every support branch. There are finitely
many added nodes, all finite of length at most `k`, so finite length bounds and
branch prefix separation are preserved. Give them the signs of a satisfying
assignment in the original cell. Such an assignment exists by the nonzero-cell
test; explicitly, the characteristic assignment of its forced set works: its
positive branches are exactly the original positive branches, all their zeroth
restrictions are positive, and their forbidden restriction pairs are not both
positive. The refined cell contains this assignment, is nonzero, lies below the
original cell, and satisfies all three preparation conditions of Definition 6.15.

The preparation integers take countably many values, so the uncountable-fiber
result retains an uncountable set of indices with one fixed `k`.
Apply the indexed finite-set delta-system lemma to the prepared supports to
retain an uncountable set of indices whose distinct supports intersect in one
fixed finite root `R`. Repeated supports cause no difficulty because the lemma
selects indices. Every selected support contains `R`, since there is a second
selected index and its intersection with that support is `R`. There are only
finitely many sign functions on `R`, so a second uncountable-fiber selection
retains uncountably many indices having the same signs there. If `R` is empty,
there is just one such sign function.

Every two distinct retained indices now give nonzero cells prepared at the same
`k` and agreeing on their common support. The two-cell argument proves their
meet nonzero. This meet lies below the meet of the original family members,
which is consequently also nonzero. The retained index set is the uncountable
pairwise compatible subfamily required by Definition 6.14. The argument permits
empty supports, trees without branches, and repeated original values throughout.
-/
theorem Tree.isKnasterViaFiniteCells {L : Set (Ordinal.{u})} (I : Tree L) :
    IsKnaster I.Algebra := by
  exact I.isKnaster

end Paper
