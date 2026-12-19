import Paper.CategoryTheory.FreeCondensed
import Paper.CategoryTheory.LocalSheafification
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.EpiMono
import Paper.Topology.FiniteCoverBasis

/-!
# Local lifts along epimorphisms of bounded abelian sheaves

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Proposition 10.9,
printed p. 69, using local equality from Definition 10.3 on p. 67.

The site and coefficient universe are exactly those used for the free objects in
Definition 10.4. The conclusion uses a finite jointly surjective family of test-space
maps, with a lift of the given section over every member of the family.
-/

universe u

open CategoryTheory Opposite

namespace Paper

/-- A section of an abelian sheaf lifts locally along every categorical epimorphism.

Source: proof of Proposition 10.9, printed p. 69 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Form the presheaf `C` whose value at each test space `U` is the cokernel of
`M(U) → N(U)`. Its sheafification is the cokernel of `q` in abelian sheaves: a map
from it to a sheaf is, by the sheafification adjunction and the objectwise cokernel
universal property, precisely a map out of `N` whose composite with `q` is zero.
Since `q` is an epimorphism, this sheaf cokernel is zero. Therefore the image of
`n` in `C(X)` and the zero section have equal images in the sheafification.
Local equality for sheafification gives a covering sieve on which these sections
agree already in `C`. Such a sieve contains a finite jointly surjective covering
family: these families contain identities, are stable under pullback using bounded
fiber products, and are stable under composition, since a finite union of finite
families is finite and joint surjectivity composes. Thus they are a basis for
`generatedTopology`. Choose a family in the sieve and reindex it by `Fin k`.
On each member `U j`, the restriction of `n` has zero image in the ordinary group
cokernel, so it lies in the image of `M(U j) → N(U j)`. Choose a preimage `m j`.
These choices give the required equations. All fiber products stay below the same
cardinal bound, and no regularity of `κ` is needed.

The finite family may be empty, so an empty test space needs no exceptional
nonemptiness hypothesis. The assumption `[Epi q]` is categorical; no surjectivity
on values is assumed, and no compatibility between the chosen local lifts is claimed.
-/
theorem epi_hasFiniteCoverLifts {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    {M N : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1}}
    (q : M ⟶ N) [Epi q] (X : TestSpaceCategory κ) (n : N.obj.obj (op X)) :
    ∃ (k : ℕ) (U : Fin k → TestSpaceCategory κ) (p : ∀ j, U j ⟶ X)
      (m : ∀ j, M.obj.obj (op (U j))),
      IsCoveringFamily X U p ∧
        ∀ j, q.hom.app (op (U j)) (m j) = N.obj.map (p j).op n := by
  classical
  have : Sheaf.IsLocallySurjective q :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat q).2 inferInstance
  obtain ⟨k, U, p, hp, hm⟩ :=
    exists_finiteCover_of_mem_generatedTopology hκ.1.le (Presheaf.imageSieve q.hom n)
      (Presheaf.imageSieve_mem _ q.hom n)
  choose m hm using hm
  exact ⟨k, U, p, m, hp, hm⟩

end Paper
