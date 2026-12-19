import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Sites.Equivalence
import Paper.CategoryTheory.SitePair
import Paper.Topology.TestSpaceSmall

/-!
# Extension between bounded sites by Kan extension and sheafification

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Proposition 10.16,
first paragraph, printed p. 72.

First extend an abelian presheaf along the opposite of the bounded-site inclusion.
For a smaller-site sheaf, sheafify that extension on the larger site. The canonical
map to its restriction is the composite of the Kan unit and the sheafification unit.
The existence of small representatives is explicit, so these operations retain the
existing bounded sites and the coefficient category `AddCommGrpCat.{u}`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Paper

/-- The pointwise colimits defining extension along the bounded-site inclusion exist.

Source: the universe and small-representatives sentence in Proposition 10.16, p. 72.
The source site is essentially `u`-small by `boundedTestSpaceCategory_essentiallySmall`.
Each costructured-arrow category is also essentially `u`-small, since the target site
has homs in `Type u`. Abelian groups have all `u`-small colimits, and transporting a
colimit from a small model gives the required pointwise colimit.
-/
instance boundedSite_hasPointwiseLeftKanExtension
    {κ κ' : Cardinal.{u}} (hκκ' : κ ≤ κ') (F : AbelianPresheaf κ) :
    Functor.HasPointwiseLeftKanExtension (boundedSiteInclusion hκκ').op F := by
  intro Y
  have : HasColimitsOfShape (CostructuredArrow (boundedSiteInclusion hκκ').op Y)
      AddCommGrpCat.{u} := hasColimitsOfShape_of_essentiallySmall.{u} _ _
  infer_instance

/-- Sheafification exists on the fixed bounded site without enlarging the value groups.

Source: Proposition 10.16, p. 72, the small-representatives and sheafification sentences.
Transport Mathlib's abelian sheafification from a `u`-small model of the site along its
site equivalence. No additional hypothesis on values of the presheaves is needed.
-/
noncomputable instance boundedSite_hasSheafify (κ : Cardinal.{u})
    (hκ : Cardinal.aleph0 ≤ κ) :
    HasSheafify (generatedTopology κ hκ) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- Left Kan extension of abelian presheaves along the opposite bounded-site inclusion.

Source: the first construction in the proof of Proposition 10.16, p. 72.
Mathlib's `lan` is functorial in the presheaf. Its chosen Kan extension is pointwise
because the required colimits exist; its value at `op U` is canonically isomorphic to
the colimit indexed by maps `U → j(V)` from the larger space to smaller test spaces.
-/
noncomputable def boundedPresheafExtension
    {κ κ' : Cardinal.{u}} (hκκ' : κ ≤ κ') :
    AbelianPresheaf κ ⥤ AbelianPresheaf κ' :=
  (boundedSiteInclusion hκκ').op.lan

/-- The natural unit from a smaller presheaf to the restriction of its Kan extension.

Source: the universal property in the proof of Proposition 10.16, p. 72.
This is the unit of the ordinary left-Kan/precomposition adjunction before sheafification.
-/
noncomputable def boundedPresheafExtensionUnit
    {κ κ' : Cardinal.{u}} (hκκ' : κ ≤ κ') :
    𝟭 (AbelianPresheaf κ) ⟶
      boundedPresheafExtension hκκ' ⋙ boundedPresheafRestriction hκκ' :=
  (boundedSiteInclusion hκκ').op.lanUnit

/-- Extend a smaller-site abelian sheaf by Kan extension and then larger-site sheafification.

Source: the first two sentences of the proof of Proposition 10.16, p. 72.
The initial functor forgets only the sheaf condition, the middle functor is left Kan
extension along `j.op`, and the last is Mathlib's sheafification functor.
-/
noncomputable def boundedSiteExtension
    {κ κ' : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ') (hκκ' : κ < κ') :
    CondensedAbelianGroups κ hκ ⥤ CondensedAbelianGroups κ' hκ' :=
  sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u} ⋙
    boundedPresheafExtension hκκ'.le ⋙
      presheafToSheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat.{u}

/-- The canonical map from a smaller sheaf to its sheafified extension restricted back.

Source: the unit considered in the proof of Proposition 10.16, pp. 72--73.
On underlying presheaves this is the Kan unit followed by the restriction of the
sheafification unit. Since the sheaf category is full, the composite defines a sheaf
morphism. The adjunction and its unit identification are separate downstream statements.
-/
noncomputable def boundedSiteExtensionUnit
    {κ κ' : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ') (hκκ' : κ < κ')
    (F : CondensedAbelianGroups κ hκ) :
    F ⟶ (boundedSiteRestriction hκ hκ' hκκ').obj
      ((boundedSiteExtension hκ hκ' hκκ').obj F) :=
  ⟨(boundedPresheafExtensionUnit hκκ'.le).app F.obj ≫
    Functor.whiskerLeft (boundedSiteInclusion hκκ'.le).op
      (toSheafify (generatedTopology κ' hκ'.1.le)
        ((boundedPresheafExtension hκκ'.le).obj F.obj))⟩

end Paper
