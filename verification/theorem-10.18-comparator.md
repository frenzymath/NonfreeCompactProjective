# Theorem 10.18: Mathlib statement and comparator verification

Scheme A is complete with Lean 4.35.0 and the pinned Mathlib v4.35.0. The library
proves the following statement without `sorry` or additional axioms:

```lean
import Mathlib

open CategoryTheory CategoryTheory.Limits

universe u

theorem Paper.exists_nonfree_compact_projective_condensed :
    ∃ P : CondensedAb.{u},
      ¬ IsZero P ∧ IsFinitelyPresentable.{u+1} P ∧ Projective P ∧
        ∀ X : Stonean.{u},
          ¬ Nonempty (P ≅ Condensed.freeAb.obj X.toCondensed) := by
  sorry
```

This is the complete, 12-line `Challenge.lean`; its single `sorry` is the
comparator obligation. There are **zero supporting declarations**. Every
concept in the statement comes from Mathlib. `CategoryTheory.Limits` is opened
because that is the namespace of `IsZero`. The checked proof is
[`Paper/Condensed/NonfreeCompactProjective.lean`](../Paper/Condensed/NonfreeCompactProjective.lean),
imported by `TargetsCheck`.

## Universe choice

`CondensedAb.{u} : Type (u+2)` has native category `Category.{u+1,u+2}`.
Mathlib provides **all** colimits of size `{u+1,u+1}`, and in particular
`HasFilteredColimitsOfSize.{u+1,u+1} CondensedAb.{u}`. Both instances are
checked in [`theorem-10.18-research.lean`](theorem-10.18-research.lean).

We prove `IsFinitelyPresentable.{u+1}`: `Hom(P,-)` preserves colimits indexed
by every filtered category with objects and morphisms in `Type (u+1)`.
This is the native Mathlib notion of small filtered diagrams in this category
and includes the smaller `u`-sized diagrams. The `.{u}` version alone would
only quantify over that smaller class. The implementation therefore proves
the stronger natural choice rather than weakening compactness to `u`.
No claim of arbitrary larger-universe colimits is needed.

The test-space universe remains `u`, exactly as requested. The final quantifier
is over **all** `Stonean.{u}`, including the empty space, with no fixed
cardinal bound.

## Research and proof

The pinned Mathlib sources provide the necessary general tools:

- `Mathlib/Condensed/Module.lean`: `CondensedAb`, `Condensed.freeAb`, and the
  free/forgetful adjunction.
- `Mathlib/Condensed/Equivalence.lean`: coherent Stonean/CompHaus equivalence.
- `Mathlib/CategoryTheory/Sites/Coherent/SheafComparison.lean`: coherent and
  extensive sheaves agree on the projective Stonean site.
- `Mathlib/CategoryTheory/Sites/Coherent/ExtensiveColimits.lean`: colimits of
  extensive sheaves with additive coefficients are computed objectwise.
- `Mathlib/Condensed/Epi.lean`: epimorphisms of condensed modules are precisely
  maps surjective on every Stonean evaluation.
- The general Kan-extension, sheafification, local-bijectivity, and presentable
  retract APIs complete the comparison with the existing bounded development.

The resulting proof has these parts:

1. **Coefficients.** Forgetting the unique module structure over `ULift ℤ` is
   an equivalence with abelian groups. Apply it pointwise and restrict to the
   coherent sheaf subcategories. All section groups stay in universe `u+1`.
2. **Bounded-to-full extension.** Include `TestSpaceCategory κ` in `CompHaus`.
   The finite-cover sheaf criteria agree. The existing small-range
   factorization supplies a bounded refinement of every full-site cover of
   a bounded space. Actual restriction consequently has a left adjoint:
   left Kan extension followed by sheafification. The adjunction unit is
   locally bijective and hence invertible; the left adjoint is fully faithful.
3. **Free objects and maps.** Free evaluation identifies both
   `Hom(L(Zκ[X]),G)` and `Hom(Z[X],G)` with `G(X)`. The identity generator
   determines their comparison; Yoneda makes it an isomorphism. Naturality in
   `X` identifies the maps induced by every bounded continuous map.
4. **Compact projectivity in the full category.** Factor Stonean evaluation
   through the coherent Stonean and extensive Stonean equivalences.
   Extensive sheaf colimits with module coefficients are pointwise; the
   underlying-set functor preserves filtered colimits. Thus evaluation
   preserves `{u+1,u+1}` filtered colimits. Free evaluation proves
   `IsFinitelyPresentable.{u+1} (Condensed.freeAb.obj S.toCondensed)`.
   The Stonean epimorphism-surjectivity criterion gives projectivity.
5. **Split kernel.** A left adjoint preserves binary coproducts and zero maps,
   hence the split-kernel biproduct bicone. It therefore preserves the kernel
   of the specified free split epimorphism. Combine this with the natural
   free comparison to identify the bounded kernel with the full-site kernel
   of the same retraction.
6. **Nonfreeness and conclusion.** Proposition 10.17 supplies `S,T,i,r` with
   the retract/clopen obstruction. Set `Q = ker(Z[r])` on the full site.
   It is a retract of `Z[S]`, hence compact and projective. For each proposed
   Stonean basis `X`, choose an uncountable strong limit above
   `max (max |S| |T|) |X|`. The existing bounded Theorem 10.14, the kernel
   comparison, and full faithfulness exclude `Q ≅ Z[X]`. The same comparison
   reflects nonzeroness from the bounded kernel. Transport `Q` back through
   the coefficient equivalence to obtain the required `CondensedAb` object.

## Relation to the paper-global version

All thirteen original target theorems remain proved, including
`Paper.exists_nonfree_compact_projective`. The previous alias
`Paper.exists_nonfree_compact_projective_global` also remains proved.
These assert the result in `Paper.GlobalCondensedCategory`, assembled from
the cardinal-bounded categories, with its original `u`-small compactness.

The new theorem realizes the same split-kernel construction in Mathlib's
full coherent CompHaus category. The witnesses in both formulations come
from the same Proposition 10.17 retraction: at every sufficiently large
bound, the bounded kernel maps isomorphically to the full-site kernel, and
the old proof maps it into the global localization. Compactness and
projectivity in the new ambient category are proved directly, including
targets outside the image of any fixed bounded extension.

This supplies the paper's intended existence conclusion using Mathlib-only
concepts, with native `u+1` compactness. It does not assume or claim an
equivalence of the entire two ambient categories, or that every full-site
sheaf has a bounded representative.

## New files and cleanup

Seven new modules, **621 lines** in total; each is below 500 lines:

| File under `Paper/Condensed/` | Lines | Content |
| --- | ---: | --- |
| `Coefficients.lean` | 44 | coefficient equivalence |
| `BoundedSite.lean` | 149 | restriction, cocontinuity, fully faithful extension |
| `Free.lean` | 89 | full-site free evaluation and naturality |
| `FreeComparison.lean` | 111 | natural free-object comparison |
| `CompactProjective.lean` | 69 | native-size compactness and projectivity |
| `KernelComparison.lean` | 52 | comparison for split free kernels |
| `NonfreeCompactProjective.lean` | 107 | nonfreeness and final theorem |

`Paper/Theorem1018Definitions.lean` is removed. Its 26 source modules are
restored to their pre-centralization contents. The two previously necessary
recursor disambiguations in `GlobalCondensedTransitionUniversal.lean` and the
global alias are retained. No original target proof body changes.
The Lake module list and `TargetsCheck` include the new development.
README describes the new challenge, universe choice, and both proved versions.

## Validation

Full project build exits **0**:

```text
Build completed successfully (9556 jobs).
```

See [`theorem-10.18-build.log`](theorem-10.18-build.log). The library and the
new modules have no `sorry`; the one expected challenge placeholder produces
the usual warning. Existing module-system and linter warnings remain.

The research/axiom file exits **0**. In particular:

```text
'Paper.exists_nonfree_compact_projective_condensed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

It also checks the main comparison lemmas, all thirteen original targets,
and the previous global alias; each has exactly those same three axioms.
See [`theorem-10.18-research.log`](theorem-10.18-research.log).

The actual comparator exits **0**:

```text
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

See the complete [`theorem-10.18-comparator.log`](theorem-10.18-comparator.log).
`comparator.json` compares only the new theorem, has `definition_names: []`,
and permits only `propext`, `Classical.choice`, and `Quot.sound`.
The rebuilt Lean 4.35.0 comparator/exporter use the real Landrun executable;
no sandbox replacement or bypass is used. `enable_nanoda` is `false`, so
this records the Lean default kernel check. Raw logs retain Lean's trailing
spaces in `Try this:` diagnostics; source/document whitespace checks pass.

This run used the standalone Lean 4.35.0 comparator and `lean4export` from
[leanprover/comparator](https://github.com/leanprover/comparator) (now archived; it is
built into Lean from v4.35.0 as `lake comparator`) with the Landrun sandbox. Standalone
Lean checks used `-j 2`. To reproduce from the repository root with the comparator built
into Lean 4.35.0 (Linux, with bubblewrap installed):

```bash
lake exe cache get
lake build
lake env lean verification/theorem-10.18-research.lean
lake comparator
```
