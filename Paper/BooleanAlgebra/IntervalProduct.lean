import Paper.BooleanAlgebra.Interval

universe u v

namespace Paper

/-- The interval below a product element is the product of its coordinate intervals.
Source: Definition 2.7 and its product decomposition paragraph, p. 5 of the
supplied paper. The inverse pairs the coordinates and both maps preserve order. -/
def booleanInterval_prod {B : Type u} {D : Type v} [BooleanAlgebra B] [BooleanAlgebra D]
    (b : B) (d : D) :
    BooleanInterval (b, d) ≃o BooleanInterval b × BooleanInterval d where
  toFun a := (⟨a.val.1, a.property.1⟩, ⟨a.val.2, a.property.2⟩)
  invFun a := ⟨(a.1, a.2), a.1.property, a.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Paper
