import Paper.BooleanAlgebra.Coproduct

universe u v

namespace Paper

/-- Coproducts of isomorphic Boolean factor families are isomorphic over the factors.
Source: the universal property in Definition 2.16, p. 8 of the supplied paper.
Extend the factor isomorphisms and their inverses. Uniqueness of extension makes
both composites identity maps, giving the required order isomorphism. -/
theorem booleanCoproduct_congr {ι : Type v} {B D : ι → Type u}
    [∀ i, BooleanAlgebra (B i)] [∀ i, BooleanAlgebra (D i)]
    (K : BooleanCoproductData.{v, u, u} B) (L : BooleanCoproductData.{v, u, u} D)
    (e : ∀ i, B i ≃o D i) :
    ∃ f : K.Carrier ≃o L.Carrier,
      ∀ i (b : B i), f (K.inclusion i b) = L.inclusion i (e i b) := by
  obtain ⟨f, hf, _⟩ := K.isCoproduct.universal
    (fun i ↦ (L.inclusion i).comp (e i : BoundedLatticeHom (B i) (D i)))
  obtain ⟨g, hg, _⟩ := L.isCoproduct.universal
    (fun i ↦ (K.inclusion i).comp ((e i).symm : BoundedLatticeHom (D i) (B i)))
  have hf' (i) (b : B i) : f (K.inclusion i b) = L.inclusion i (e i b) :=
    DFunLike.congr_fun (hf i) b
  have hg' (i) (d : D i) : g (L.inclusion i d) = K.inclusion i ((e i).symm d) :=
    DFunLike.congr_fun (hg i) d
  have hgf : g.comp f = BoundedLatticeHom.id K.Carrier := by
    obtain ⟨h, _, hh⟩ := K.isCoproduct.universal K.inclusion
    apply (hh _ ?_).trans (hh _ ?_).symm
    · intro i
      ext b
      change g (f (K.inclusion i b)) = K.inclusion i b
      rw [hf', hg', (e i).symm_apply_apply]
    · intro i
      rfl
  have hfg : f.comp g = BoundedLatticeHom.id L.Carrier := by
    obtain ⟨h, _, hh⟩ := L.isCoproduct.universal L.inclusion
    apply (hh _ ?_).trans (hh _ ?_).symm
    · intro i
      ext d
      change f (g (L.inclusion i d)) = L.inclusion i d
      rw [hg', hf', (e i).apply_symm_apply]
    · intro i
      rfl
  let E : K.Carrier ≃ L.Carrier :=
    { toFun := f
      invFun := g
      left_inv := DFunLike.congr_fun hgf
      right_inv := DFunLike.congr_fun hfg }
  exact ⟨E.toOrderIso (OrderHomClass.monotone f) (OrderHomClass.monotone g), hf'⟩

end Paper
