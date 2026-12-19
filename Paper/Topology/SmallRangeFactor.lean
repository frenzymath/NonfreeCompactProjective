import Paper.Topology.TestSpaceCategory

/-!
# A small compact-Hausdorff factor covering the range of a map

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 10.15, printed p. 72.
This is an alternative implementation of its small-lift construction using
Mathlib's continuous extension from the compact space of ultrafilters.
-/

universe u

open CategoryTheory

namespace Paper

/-- A map into a small compact Hausdorff space has a small compact Hausdorff
domain mapping into its source and still covering its entire range.

Source: the small-lift and double-power-set argument of Lemma 10.15, printed
p. 72 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Let `E` be the range of `f`, regarded as a subset of its target. Choose
one preimage in the source for each element of `E`. The compact Hausdorff
space `Ultrafilter E` has cardinality at most `2 ^ (2 ^ |E|) < κ`, since
`|E| ≤ |U| < κ` and `κ` is strong-limit. Extend the chosen-preimage function
continuously from `E` to `Ultrafilter E`. At the principal ultrafilter of an
element `e`, the extension is its chosen preimage, so its composite with `f`
hits `e`. The construction also applies when `E` is empty.
-/
theorem exists_small_range_factor
    {κ : Cardinal.{u}} (hκ : Cardinal.IsStrongLimit κ)
    {U Y : CompHaus.{u}} (hU : BoundedTestSpace κ U) (f : Y ⟶ U) :
    ∃ (V : TestSpaceCategory κ) (g : V.obj ⟶ Y),
      Set.range f ⊆ Set.range (g ≫ f) := by
  classical
  let E := Set.range f
  have hE : Cardinal.mk E < κ :=
    (Cardinal.mk_le_of_injective Subtype.val_injective).trans_lt hU
  have hV : BoundedTestSpace κ (CompHaus.of (Ultrafilter E)) := by
    change Cardinal.mk (Ultrafilter E) < κ
    calc
      Cardinal.mk (Ultrafilter E) ≤ Cardinal.mk (Set (Set E)) :=
        Cardinal.mk_le_of_injective (Filter.sets_injective.comp Ultrafilter.coe_injective)
      _ = (2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.mk E) := by
        rw [Cardinal.mk_set, Cardinal.mk_set]
      _ < κ := hκ.isStrongPrelimit (hκ.isStrongPrelimit hE)
  let s : E → Y := fun e ↦ Classical.choose e.property
  have hs (e : E) : f (s e) = e.val := Classical.choose_spec e.property
  let g : CompHaus.of (Ultrafilter E) ⟶ Y :=
    CompHausLike.ofHom _ ⟨Ultrafilter.extend s, continuous_ultrafilter_extend s⟩
  refine ⟨⟨CompHaus.of (Ultrafilter E), hV⟩, g, ?_⟩
  intro x hx
  refine ⟨pure (⟨x, hx⟩ : E), ?_⟩
  change f (Ultrafilter.extend s (pure (⟨x, hx⟩ : E))) = x
  rw [ultrafilter_extend_pure]
  exact hs ⟨x, hx⟩

end Paper
