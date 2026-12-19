import Paper.Tree.Algebra
import Paper.Tree.Generators
import Paper.Tree.PositivePartObstruction
import Paper.BooleanAlgebra.CodeRepresentation
import Paper.BooleanAlgebra.DenseSubalgebra

/-!
# Conditional exclusion of a tree algebra

Source: Proposition 3.29 of `literature/nonfree_tree_algebra_lecture.pdf`, page 21.

The three-similar-pairs property for all assignments with finite branch codes excludes
embeddings into an ordinarily represented Boolean algebra whose codes are finite on a
dense subalgebra. Finite nodes may receive countable codes.
-/

namespace Paper

universe u v w z

/-- The three-similar-pairs property excludes an embedding into an algebra ordinarily
represented over `J` with finite codes on a dense Boolean subalgebra.

Source: Proposition 3.29, page 21 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Suppose `h` is an embedding. For each branch `ζ` of `I`, Corollary 3.17 makes
`I.generator ζ` nonzero, and preservation of bottom and injectivity of `h` make its
image positive. Density of `S` gives `a_ζ ∈ S` with `0 < a_ζ ≤ h (I.generator ζ)`.
Choose these elements simultaneously for all branches. Define `g` on every node: on a
branch `ζ` use `c a_ζ`, and on a finite node `v` use `c (h (I.generator v))`. Every
branch code is finite by the assumption on `S`; no finiteness is needed at finite nodes.
Apply the three-pairs hypothesis to obtain a branch `η` and level `n`. All three
restrictions of `η` at level `n` are finite nodes, so their assigned codes are the
codes of their generator images. Lemma 3.27, applied with `d = a_η`, contradicts the
similarity of these three pairs. Thus no embedding exists. The comparison with `m = 0`
is reflexive; the other two comparisons state that all three pairs are similar.
-/
theorem Tree.conditional_exclusion
    {L : Set (Ordinal.{u})} (I : Tree L)
    {M : Set (Ordinal.{v})} (J : Tree M) (A : CodeAlphabet.{w})
    (hpair : ∀ g : I.Node → Code A J.Node,
      (∀ η : I.Node, η.length = Ordinal.omega0 → (g η).IsFinite) →
        ∃ (η : I.Node) (_ : η.length = Ordinal.omega0) (n : ℕ),
          ∀ m : Fin 3,
            CodeTupleSimilarFin
              (fun i : Fin 2 ↦ if i = 0 then g η else g (η.restrict n 0))
              (fun i : Fin 2 ↦ if i = 0 then g η else g (η.restrict n m)))
    {C : Type z} [BooleanAlgebra C]
    (c : CodeRepresentation.Assignment J A C) (hc : CodeRepresentation.IsOrdinary c)
    (S : BooleanSubalgebra C) (hS : IsDenseSubalgebra S)
    (hfinite : CodeRepresentation.IsFiniteOnSubalgebra c S) :
    ¬ ∃ h : BoundedLatticeHom I.Algebra C, IsBooleanEmbedding h := by
  classical
  rintro ⟨h, hh⟩
  have hpos (v : I.Node) : ⊥ < h (I.generator v) := by
    apply bot_lt_iff_ne_bot.mpr
    intro heq
    exact (I.generator_nonzero_and_injective.1 v) (hh (heq.trans (map_bot h).symm))
  choose a haS hapos hale using fun v ↦ hS (h (I.generator v)) (hpos v)
  let g (v : I.Node) : Code A J.Node :=
    if v.length = Ordinal.omega0 then c (a v) else c (h (I.generator v))
  have hg : ∀ η : I.Node, η.length = Ordinal.omega0 → (g η).IsFinite := by
    intro η hη
    simpa only [g, ite_eq_left hη] using hfinite (a η) (haS η)
  obtain ⟨η, hη, n, hsim⟩ := hpair g hg
  have hrestrict (m : Fin 3) : (η.restrict n m).length ≠ Ordinal.omega0 :=
    ((I.branch_restriction_properties η hη).1 n m).ne
  apply I.positivePart_codePairs_not_all_similar h η hη n (a η) (hapos η) (hale η) c hc
  constructor
  · simpa only [g, ite_eq_left hη, ite_eq_right (hrestrict 0),
      ite_eq_right (hrestrict 1)] using hsim 1
  · simpa only [g, ite_eq_left hη, ite_eq_right (hrestrict 0),
      ite_eq_right (hrestrict 2)] using hsim 2

end Paper
