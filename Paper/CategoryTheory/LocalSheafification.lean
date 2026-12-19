import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Local representatives and local equality for abelian sheafification

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the paragraph after Definition 10.3,
p. 67, used in the proof of Lemma 10.11 on p. 70.

We use Mathlib's abelian sheafification and its canonical unit. A covering image sieve says
that a sheafified section has presheaf representatives locally. A covering equalizer sieve
says that two presheaf sections become equal locally. For the paper's topology, a covering
sieve contains a finite jointly surjective covering family, giving the stated family version.
-/

open CategoryTheory Opposite

universe u v

namespace Paper.CategoryTheory

/-- The two local properties of the unit of abelian sheafification.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 10.3, p. 67.

The first sieve consists of maps `f : V ⟶ U` for which the restriction of `s` is the
image of an element of `F.obj (op V)`. The second consists of maps on which `x` and `y`
have equal restrictions. Thus covering sieves express exactly the two local assertions.
The coefficient universe contains both the object and morphism universes of the site.
There is no nonemptiness hypothesis: an empty covering sieve is permitted.

Proof: Use the plus-plus construction of sheafification. A section of the second plus
construction is represented on a cover by sections of the first plus construction. Each
of those sections is represented on a further cover by sections of `F`. Transitivity of
the topology combines these covers, proving that the image sieve covers. Equality of two
images in the second plus construction means equality in the first plus construction on
a cover. Equality in the first plus construction in turn means equality in `F` on a
refining cover. Transitivity therefore makes the equalizer sieve covering. The canonical
isomorphism from plus-plus to the adjunction-defined sheafification commutes with the
units, so both conclusions hold for `toSheafify J F`. Forgetting abelian-group structure
preserves this construction, since the forgetful functor preserves limits and filtered
colimits. In Mathlib these facts are `Presheaf.isLocallySurjective_toSheafify'` and
`Presheaf.isLocallyInjective_toSheafify'`; their fields give the two covering assertions.
-/
theorem localSheafification {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) :
    (∀ (U : C) (s : (sheafify J F).obj (op U)),
      Presheaf.imageSieve (toSheafify J F) s ∈ J U) ∧
    (∀ (U : C) (x y : F.obj (op U)),
      (toSheafify J F).app (op U) x = (toSheafify J F).app (op U) y →
        Presheaf.equalizerSieve x y ∈ J U) := by
  constructor
  · intro U s
    exact Presheaf.imageSieve_mem J (toSheafify J F) s
  · intro U x y h
    exact Presheaf.equalizerSieve_mem J (toSheafify J F) x y h

end Paper.CategoryTheory
