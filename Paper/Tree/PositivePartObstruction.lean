import Paper.Tree.GeneratorRelations
import Paper.BooleanAlgebra.CodeRepresentation
import Paper.BooleanAlgebra.FiniteThreePair

/-!
# Passing to a positive part of a branch image

Source: Lemma 3.27, statement on page 20 and proof on page 21 of
`literature/nonfree_tree_algebra_lecture.pdf`.

The source tree and the code-parameter tree are independent. A homomorphism need not be
injective, and the ordinary representation may use finite or countable codes.
-/

namespace Paper

universe u v w z

/-- A positive part of a branch-generator image cannot have all three corresponding
code pairs similar.

Source: Lemma 3.27, statement on page 20 and proof on page 21 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Write `y_m = h (I.generator (η.restrict n m))`. The first defining relation of
`BA(I)` and monotonicity of `h` give `d ≤ h (I.generator η) ≤ y_0`. The second
defining relation, preservation of finite meets and bottom, and the bound on `d` give
`d ⊓ y_1 ⊓ y_2 = ⊥`. The Boolean equation `z_0 ⊓ z_1ᶜ = ⊥` therefore holds on
`(d,y_0)`. If its code pair is similar to each of the other two pairs, ordinariness
transfers this equation to `(d,y_1)` and `(d,y_2)`. Boolean decomposition makes these
equations equivalent to `d ≤ y_1` and `d ≤ y_2`. Hence the displayed triple meet
is also `d`, contradicting `⊥ < d`. Equivalently apply Lemma 3.1 after ordinariness
transfers every two-variable Boolean equation. The first coordinate is the same `d`
in each comparison. No injectivity of `h` or finiteness of any code is used.
-/
theorem Tree.positivePart_codePairs_not_all_similar
    {L : Set (Ordinal.{u})} (I : Tree L)
    {M : Set (Ordinal.{v})} {J : Tree M} {A : CodeAlphabet.{w}}
    {C : Type z} [BooleanAlgebra C]
    (h : BoundedLatticeHom I.Algebra C)
    (η : I.Node) (hη : η.length = Ordinal.omega0) (n : ℕ)
    (d : C) (hd : ⊥ < d) (hdη : d ≤ h (I.generator η))
    (c : CodeRepresentation.Assignment J A C) (hc : CodeRepresentation.IsOrdinary c) :
    ¬ (CodeTupleSimilarFin
        (fun i : Fin 2 ↦ if i = 0 then c d else c (h (I.generator (η.restrict n 0))))
        (fun i : Fin 2 ↦ if i = 0 then c d else c (h (I.generator (η.restrict n 1)))) ∧
      CodeTupleSimilarFin
        (fun i : Fin 2 ↦ if i = 0 then c d else c (h (I.generator (η.restrict n 0))))
        (fun i : Fin 2 ↦ if i = 0 then c d else c (h (I.generator (η.restrict n 2))))) := by
  intro hsimilar
  have hrelations := I.generator_branch_relations η hη n
  have hle : d ≤ h (I.generator (η.restrict n 0)) :=
    hdη.trans (OrderHomClass.monotone h hrelations.1)
  have hzero : d ⊓ h (I.generator (η.restrict n 1)) ⊓
      h (I.generator (η.restrict n 2)) = ⊥ := by
    apply le_bot_iff.mp
    calc
      d ⊓ h (I.generator (η.restrict n 1)) ⊓ h (I.generator (η.restrict n 2)) ≤
          h (I.generator η) ⊓ h (I.generator (η.restrict n 1)) ⊓
            h (I.generator (η.restrict n 2)) :=
        inf_le_inf_right _ (inf_le_inf_right _ hdη)
      _ = h (I.generator η ⊓ I.generator (η.restrict n 1) ⊓
          I.generator (η.restrict n 2)) := by rw [map_inf, map_inf]
      _ = ⊥ := by rw [hrelations.2, map_bot]
  apply finiteThreePairObstruction hd ?_ ⟨hle, hzero⟩
  intro e
  constructor
  · apply hc (fun i ↦ if i = 0 then d else h (I.generator (η.restrict n 0)))
      (fun i ↦ if i = 0 then d else h (I.generator (η.restrict n 1)))
      ?_ e.lhs e.rhs
    simpa only [apply_ite] using hsimilar.1
  · apply hc (fun i ↦ if i = 0 then d else h (I.generator (η.restrict n 0)))
      (fun i ↦ if i = 0 then d else h (I.generator (η.restrict n 2)))
      ?_ e.lhs e.rhs
    simpa only [apply_ite] using hsimilar.2

end Paper
