import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.CategoryTheory.Sites.Sheaf

universe u v w

open CategoryTheory Opposite

namespace Paper

/-- Abelian-group-valued sheafhood is detected on underlying sets, with no site-size bound.

Source: the hom-valued definition in Mathlib's `CategoryTheory.Sites.Sheaf`,
combined with the underlying-set forgetful functor corepresented by `ULift ℤ`.
Forward, the underlying-set presheaf is isomorphic to that hom presheaf.
Conversely, glue a compatible family of homomorphisms pointwise. Uniqueness
of set-valued gluing shows that the resulting map preserves zero and addition,
and also gives uniqueness as a homomorphism.
-/
theorem addCommGrpSheaf_iff_forget {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (M : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
    Presheaf.IsSheaf J M ↔ Presieve.IsSheaf J (M ⋙ forget AddCommGrpCat) := by
  constructor
  · intro h
    exact Presieve.isSheaf_iso J
      (Functor.isoWhiskerLeft M AddCommGrpCat.coyonedaObjIsoForget)
      (h (AddCommGrpCat.of (ULift.{w} ℤ)))
  · intro h E X S hS m hm
    have hS := h S hS
    let x (e : E) : Presieve.FamilyOfElements (M ⋙ forget AddCommGrpCat) S.arrows :=
      fun Y f hf ↦ (ConcreteCategory.hom (C := AddCommGrpCat) (m f hf)) e
    have hx (e : E) : (x e).Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hg
      exact ConcreteCategory.congr_hom (hm g₁ g₂ hf₁ hf₂ hg) e
    let s : E → M.obj (op X) := fun e ↦ hS.amalgamate (x e) (hx e)
    have hs (e : E) {Y : C} (f : Y ⟶ X) (hf : S f) :
        M.map f.op (s e) = (ConcreteCategory.hom (C := AddCommGrpCat) (m f hf)) e :=
      hS.valid_glue (hx e) f hf
    let sHom : E ⟶ M.obj (op X) := AddCommGrpCat.ofHom
      { toFun := s
        map_zero' := by
          apply hS.isSeparatedFor.ext
          intro Y f hf
          change M.map f.op (s 0) = M.map f.op 0
          rw [hs _ f hf, map_zero, map_zero]
        map_add' := by
          intro a b
          apply hS.isSeparatedFor.ext
          intro Y f hf
          change M.map f.op (s (a + b)) = M.map f.op (s a + s b)
          rw [hs _ f hf, map_add, map_add, hs _ f hf, hs _ f hf] }
    refine ⟨sHom, ?_, ?_⟩
    · intro Y f hf
      apply ConcreteCategory.hom_ext
      intro e
      exact hs e f hf
    · intro t ht
      apply ConcreteCategory.hom_ext
      intro e
      apply hS.isSeparatedFor.ext
      intro Y f hf
      change M.map f.op ((ConcreteCategory.hom (C := AddCommGrpCat) t) e) = M.map f.op (s e)
      rw [hs _ f hf]
      exact ConcreteCategory.congr_hom (ht f hf) e

end Paper
