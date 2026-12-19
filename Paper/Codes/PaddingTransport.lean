import Paper.Codes.ShapePadding

/-! Supporting lemmas for the projection argument of paper Lemma 4.20,
printed p. 34. These declarations have no additional mathematical hypotheses. -/

namespace Paper.PaddingTransport

universe u v w

/-- Equal short tuples have heterogeneously equal entry functions. -/
theorem shortTuple_entries_heq {J : Type (u + 1)}
    {a b : Ordinal.{u}} {ha : a < Cardinal.continuum.{u}.ord}
    {hb : b < Cardinal.continuum.{u}.ord}
    {x : a.ToType → J} {y : b.ToType → J}
    (h : (⟨a, ha, x⟩ : ShortTuple.{u, u + 1} J) = ⟨b, hb, y⟩) : HEq x y := by
  cases h
  rfl

/-- Shape equality makes transported padded slot indices agree. -/
theorem cast_slot_transport {A : CodeAlphabet.{v}}
    (ell : CodeShape A → Ordinal.{u})
    (slotIndex : (σ : CodeShape A) → σ.PaddingSlot → (ell σ).ToType)
    {ρ : Ordinal.{u}} {s t : CodeShape A} (h : s = t)
    (a : s.PaddingSlot) (hs : ell s = ρ) (ht : ell t = ρ) :
    cast (congrArg (fun o : Ordinal.{u} ↦ o.ToType) hs) (slotIndex s a) =
      cast (congrArg (fun o : Ordinal.{u} ↦ o.ToType) ht)
        (slotIndex t (h ▸ a)) := by
  cases h
  cases hs
  cases ht
  rfl

/-- Transporting a slot along shape equality preserves its address. -/
theorem padding_address_transport {A : CodeAlphabet.{v}}
    {s t : CodeShape A} (h : s = t) (a : s.PaddingSlot) :
    ((h ▸ a : t.PaddingSlot) : CodeShape.Address) = (a : CodeShape.Address) := by
  cases h
  rfl

end Paper.PaddingTransport
