import Paper.BooleanAlgebra.Interval

universe u v

namespace Paper

/-- Flattening two lower intervals does not change their order.
Source: Definition 2.7, p. 5 of the supplied paper. Both maps retain the
ambient element; the inverse inserts its inherited upper-bound witness. -/
def booleanInterval_nested {B : Type u} [BooleanAlgebra B] {c : B}
    (v : BooleanInterval c) : BooleanInterval v ≃o BooleanInterval (v : B) where
  toFun a := ⟨(a : BooleanInterval c), a.property⟩
  invFun a := ⟨⟨a, a.property.trans v.property⟩, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Paper
