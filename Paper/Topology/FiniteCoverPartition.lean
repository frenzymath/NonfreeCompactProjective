import Mathlib.Topology.ExtremallyDisconnected
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Clopen

/-!
# Clopen partitions refining finite covers

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 10.8, pages 68–69,
especially its finite-cover conclusion. This is the topological input to the proof of
Lemma 10.11(ii), pages 69–70.

The covering family is jointly surjective; no individual member need be surjective.
The resulting clopen pieces are indexed by the original finite family, and empty pieces
are allowed, as in the paper's convention preceding Lemma 10.8.
-/

namespace Paper

universe u v w

/-- A finite jointly surjective family over an extremally disconnected compact Hausdorff
space admits sections on a clopen partition subordinate to the family.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 10.8 and the last sentence
of its proof, pages 68–69; used in the proof of Lemma 10.11(ii), page 70.

Proof: Form the finite topological disjoint union `Y = Σ j, U j`. It is compact because
the index type is finite and each summand is compact, and Hausdorff because each summand
is Hausdorff. The maps `q j` define a continuous map `q' : Y → X`, since continuity out
of a topological disjoint union is continuity on each summand. The covering hypothesis
says exactly that `q'` is surjective. Apply Lemma 10.8, namely
`CompactT2.ExtremallyDisconnected.projective` with the identity of `X`, to obtain a
continuous section `t : X → Y` with `q' (t x) = x`.

For each `j`, let `V j` be the inverse image under `t` of the range of `Sigma.mk j`.
The summand ranges are clopen, disjoint for distinct indices, and cover `Y`, so their
inverse images are clopen, pairwise disjoint, and cover `X`. The inclusion of `U j` into
its summand range is a homeomorphism for the subspace topology. Restricting `t` to `V j`
and composing with its inverse therefore gives a continuous map `s j : V j → U j`.
For `x : V j`, the identity `Sigma.mk j (s j x) = t x` and the section identity imply
`q j (s j x) = x.val`. This gives every part of the conclusion. The construction can
be carried out in a common ambient universe by homeomorphic universe lifts and then
transported back, so the three universe levels need not coincide.

No space or cover member is assumed nonempty. If `J` is empty, the covering hypothesis
forces `X` to be empty. Empty partition pieces may be discarded; retaining them gives
one piece for each member of the original family. The maps use the induced topology on
each subtype `V j`. In a bounded test site these pieces are again test spaces, since
they are closed subsets of compact Hausdorff `X` and their cardinalities are at most
that of `X`.
-/
theorem exists_clopen_partition_of_finite_cover
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ExtremallyDisconnected X] {J : Type v} [Finite J]
    (U : J → Type w) [∀ j, TopologicalSpace (U j)] [∀ j, CompactSpace (U j)]
    [∀ j, T2Space (U j)] (q : ∀ j, C(U j, X))
    (hcover : ∀ x : X, ∃ j, ∃ y : U j, q j y = x) :
    ∃ V : J → Set X,
      (∀ j, IsClopen (V j)) ∧
      Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧
      (⋃ j, V j) = Set.univ ∧
      ∃ s : ∀ j, C(V j, U j), ∀ (j : J) (x : V j), q j (s j x) = x.val := by
  classical
  let Q : (Σ j, U j) → X := fun z ↦ q z.1 z.2
  have hQ : Continuous Q := continuous_sigma fun j ↦ (q j).continuous
  have hQsurj : Function.Surjective Q := by
    intro x
    obtain ⟨j, y, hy⟩ := hcover x
    exact ⟨⟨j, y⟩, hy⟩
  -- The projectivity theorem takes spaces in one universe.
  let X' := ULift.{max v w} X
  let Y' := ULift.{u} (Σ j, U j)
  have : ExtremallyDisconnected X' :=
    extremallyDisconnected_of_homeo (Homeomorph.ulift.symm : X ≃ₜ X')
  let Q' : Y' → X' := fun y ↦ ⟨Q y.down⟩
  have hQ' : Continuous Q' :=
    continuous_uliftUp.comp (hQ.comp continuous_uliftDown)
  have hQsurj' : Function.Surjective Q' := by
    intro x
    obtain ⟨y, hy⟩ := hQsurj x.down
    exact ⟨⟨y⟩, congrArg ULift.up hy⟩
  obtain ⟨t', ht', hsec'⟩ :=
    (CompactT2.ExtremallyDisconnected.projective (A := X')) continuous_id hQ' hQsurj'
  let t : X → Σ j, U j := fun x ↦ (t' ⟨x⟩).down
  have ht : Continuous t :=
    continuous_uliftDown.comp (ht'.comp continuous_uliftUp)
  have hsec (x : X) : Q (t x) = x :=
    congrArg (fun z : X' ↦ z.down) (congr_fun hsec' ⟨x⟩)
  let V : J → Set X := fun j ↦ t ⁻¹' Set.range (@Sigma.mk J U j)
  refine ⟨V, fun j ↦ isClopen_range_sigmaMk.preimage ht, ?_, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨a, ha⟩ ⟨b, hb⟩
    exact hij (congrArg Sigma.fst (ha.trans hb.symm))
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨(t x).1, (t x).2, by cases t x; rfl⟩
  · let e (j : J) : U j ≃ₜ Set.range (@Sigma.mk J U j) :=
      Topology.IsEmbedding.sigmaMk.toHomeomorph
    let s (j : J) : C(V j, U j) :=
      ⟨fun x ↦ (e j).symm ⟨t x, x.property⟩,
        (e j).symm.continuous.comp
          ((ht.comp continuous_subtype_val).subtype_mk fun x ↦ x.property)⟩
    refine ⟨s, fun j x ↦ ?_⟩
    have h : Sigma.mk j (s j x) = t x :=
      congrArg Subtype.val ((e j).apply_symm_apply ⟨t x, x.property⟩)
    exact (congrArg Q h).trans (hsec x)

end Paper
