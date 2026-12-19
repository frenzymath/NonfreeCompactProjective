import Paper.SetTheory.CardinalParameters
import Paper.Codes.ShapeLengths
import Paper.Codes.ShapeSlotRanks

/-!
# Ordinal-length padding of code shapes

Source: Lemma 4.20 (proof), printed page 34, together with the shape count
following Definition 3.20 on printed page 19 of
`literature/nonfree_tree_algebra_lecture.pdf`.

The paper replaces the ordered parameter list of each finite or countable code
by a tuple whose length depends only on its shape.  The tuple starts with all
actual parameter slots and is filled with the root afterwards.  The theorem
below records the shape-length injection and this recovery property in a form
that can be used with `ShortTuple` in the proof of Lemma 4.20.
-/

namespace Paper

universe u

/-- Strict lexicographic order on finite application paths, with a proper
prefix preceding its extension. -/
def ListPathBefore : List Nat → List Nat → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | i :: p, j :: q => i < j ∨ (i = j ∧ ListPathBefore p q)

/-- The reading order of canonical shape addresses: pair index first, then the
left member before the right member, then the finite application path. -/
def CodeShape.AddressBefore : CodeShape.Address → CodeShape.Address → Prop
  | (n, b, p), (n', b', q) =>
      n < n' ∨
        (n = n' ∧
          (b = false ∧ b' = true ∨
            (b = b' ∧ ListPathBefore p q)))

/-- The paths occupied by slots in a finite shape.  This is the address-level
version of the ordered parameter list from Definition 3.19; it forgets the
values filling the slots and therefore depends only on the shape. -/
def FiniteCodeShape.HasSlot (shape : FiniteCodeShape A) : List Nat → Prop
  | [] => match shape with
      | .slot => True
      | .app _ _ => False
  | i :: path => match shape with
      | .slot => False
      | .app (n := n) _ inputs =>
          ∃ h : i < n, FiniteCodeShape.HasSlot (inputs ⟨i, h⟩) path

/-- The valid address positions of a code shape.  For a finite shape only the
zero/first-side block is used; a countable shape uses both sides of every
natural-number pair. -/
def CodeShape.HasSlot (shape : CodeShape A) : CodeShape.Address → Prop
  | (n, false, path) => match shape with
      | .finite finiteShape => n = 0 ∧ FiniteCodeShape.HasSlot finiteShape path
      | .countable countableShape =>
          FiniteCodeShape.HasSlot (countableShape.pairs n).1 path
  | (n, true, path) => match shape with
      | .finite _ => False
      | .countable countableShape =>
          FiniteCodeShape.HasSlot (countableShape.pairs n).2 path

/-- The shape-level subtype of addresses occupied by actual parameters.  Since
the subtype depends only on the shape, one canonical embedding of it into the
initial segment of the padded tuple can be used for every code of that shape.

Source: Definition 3.19, p. 18, and the padding construction in the proof of
Lemma 4.20, p. 34. -/
abbrev CodeShape.PaddingSlot (shape : CodeShape A) : Type :=
  {a : CodeShape.Address // shape.HasSlot a}

/-- Countable code shapes admit distinct ordinal lengths below the continuum,
and every code can be padded to its shape length.  The valid parameter slots
occupy an initial segment of the padded tuple, in their original values, and
all positions outside that segment contain the root.

The first conjunct is the shape-count assertion: finite shapes are coded by
finite words over a countable alphabet, while countable shapes are coded by a
subset of `ℕ^3`, so there are at most `c = 2^aleph₀` of them.  The second
conjunct chooses distinct indices below `c` and uses
`ell σ = omega * (xi σ + 1)`.  Such lengths are at least `omega`, so both
finite and countable parameter lists fit.  For each code, the map `e` embeds
the actual parameter addresses into the initial segment of its padded tuple;
the displayed existential identifies the original parameter value, and the
last clause says that every remaining position is the tree root.

Source: the proof of Lemma 4.20, p. 34, and the shape count immediately after
Definition 3.20, p. 19. -/
theorem exists_shape_padding (A : CodeAlphabet.{u})
    (L : Set (Ordinal.{u})) (I : Tree L) :
    Cardinal.mk (CodeShape A) ≤ Cardinal.continuum.{u} ∧
      ∃ (ell : CodeShape A → Ordinal.{u})
        (slotIndex : (σ : CodeShape A) →
          σ.PaddingSlot → (ell σ).ToType)
        (values : (code : Code A I.Node) →
          (ell code.shape).ToType → I.Node)
        (pack : (code : Code A I.Node) →
          ShortTuple.{u, u + 1} I.Node),
        (∀ σ : CodeShape A,
          Ordinal.omega0 ≤ ell σ ∧
            ell σ < Cardinal.continuum.{u}.ord) ∧
        Function.Injective ell ∧
        (∀ σ : CodeShape A,
          Function.Injective (slotIndex σ) ∧
            (∀ {a b : σ.PaddingSlot},
              CodeShape.AddressBefore a.1 b.1 →
                slotIndex σ a < slotIndex σ b) ∧
            (∀ {i j : (ell σ).ToType},
              i < j → j ∈ Set.range (slotIndex σ) →
                i ∈ Set.range (slotIndex σ))) ∧
        (∀ code : Code A I.Node,
          ∃ h : ell code.shape < Cardinal.continuum.{u}.ord,
            pack code =
              ⟨ell code.shape, h, values code⟩) ∧
        (∀ code : Code A I.Node,
          (∀ a : code.shape.PaddingSlot, ∃ j : I.Node,
            CodeShape.parameterAt code.shape code.parameterList a.1 = some j ∧
              (values code) (slotIndex code.shape a) = j) ∧
            (∀ i : (ell code.shape).ToType,
              i ∉ Set.range (slotIndex code.shape) →
                (values code) i = I.root)) := by
  classical
  have finiteValues : ∀ (s : FiniteCodeShape A) (p : s.ParameterList I.Node)
      (path : List Nat), s.HasSlot path →
      ∃ j, FiniteCodeShape.parameterAt s p path = some j := by
    intro s
    induction s with
    | slot =>
        intro p path hp
        cases path with
        | nil => exact ⟨p, rfl⟩
        | cons _ _ => simp [FiniteCodeShape.HasSlot] at hp
    | @app n sym inputs ih =>
        intro p path hp
        cases path with
        | nil => simp [FiniteCodeShape.HasSlot] at hp
        | cons i path =>
            obtain ⟨hi, hp⟩ := hp
            simpa only [FiniteCodeShape.parameterAt, dite_eq_left hi] using
              ih ⟨i, hi⟩ (p ⟨i, hi⟩) path hp
  have slotValues : ∀ (σ : CodeShape A) (p : σ.ParameterList I.Node)
      (a : σ.PaddingSlot), ∃ j, CodeShape.parameterAt σ p a.1 = some j := by
    intro σ p a
    rcases a with ⟨⟨n, side, path⟩, ha⟩
    cases σ with
    | finite s =>
        cases side with
        | false =>
            obtain ⟨hn, ha⟩ := ha
            subst n
            simpa [CodeShape.parameterAt] using
              finiteValues s p path ha
        | true => exact ha.elim
    | countable s =>
        cases side with
        | false => exact finiteValues (s.pairs n).1 (p n).1 path ha
        | true => exact finiteValues (s.pairs n).2 (p n).2 path ha
  have pathLex : ∀ p q, ListPathBefore p q → List.Lex (· < ·) p q := by
    intro p
    induction p with
    | nil =>
        intro q h
        cases q with
        | nil => exact h.elim
        | cons _ _ => exact .nil
    | cons i p ih =>
        intro q h
        cases q with
        | nil => exact h.elim
        | cons j q =>
            rcases h with h | ⟨h, hp⟩
            · exact .rel h
            · subst j
              exact .cons (ih q hp)
  have addressLex {a b : CodeShape.Address} (h : CodeShape.AddressBefore a b) :
      ShapeSlotRank.AddressLex a b := by
    rcases a with ⟨n, side, path⟩
    rcases b with ⟨m, side', path'⟩
    rcases h with h | ⟨h, h'⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rcases h' with h' | ⟨hs, hp⟩
      · exact Or.inl h'
      · exact Or.inr ⟨hs, pathLex _ _ hp⟩
  let rec finiteFill (s : FiniteCodeShape A) : s.ParameterList I.Node :=
    match s with
    | .slot => I.root
    | .app _ inputs => fun i => finiteFill (inputs i)
  let fill (σ : CodeShape A) : σ.ParameterList I.Node :=
    match σ with
    | .finite s => finiteFill s
    | .countable s => fun n => (finiteFill (s.pairs n).1, finiteFill (s.pairs n).2)
  let ell := ShapePaddingCardinality.shapeLength A
  have ell_bounds := ShapePaddingCardinality.shapeLength_bounds A
  have indices (σ : CodeShape A) :
      ∃ e : σ.PaddingSlot → (ell σ).ToType,
        Function.Injective e ∧
        (∀ {a b}, CodeShape.AddressBefore a.1 b.1 → e a < e b) ∧
        (∀ {i j}, i < j → j ∈ Set.range e → i ∈ Set.range e) := by
    obtain ⟨e, hinj, horder, hinit⟩ := ShapeSlotRank.exists_initialSlotIndex
      σ (fill σ) σ.HasSlot
      (by
        intro a ha
        obtain ⟨j, hj⟩ := slotValues σ (fill σ) ⟨a, ha⟩
        simp only [hj, Option.isSome_some])
      (ell σ) (ell_bounds σ).1
    exact ⟨e, hinj, fun h => horder (addressLex h), hinit⟩
  let slotIndex (σ : CodeShape A) := Classical.choose (indices σ)
  have slotIndex_spec (σ : CodeShape A) := Classical.choose_spec (indices σ)
  let values (code : Code A I.Node) : (ell code.shape).ToType → I.Node :=
    Function.extend (slotIndex code.shape)
      (fun a : code.shape.PaddingSlot => code.parameterAt a.1) (fun _ => I.root)
  let pack (code : Code A I.Node) : ShortTuple.{u, u + 1} I.Node :=
    ⟨ell code.shape, (ell_bounds code.shape).2, values code⟩
  refine ⟨ShapePaddingCardinality.shape_count A,
    ell, slotIndex, values, pack, ell_bounds,
    ShapePaddingCardinality.shapeLength_injective A, slotIndex_spec, ?_, ?_⟩
  · intro code
    exact ⟨(ell_bounds code.shape).2, rfl⟩
  · intro code
    constructor
    · intro a
      obtain ⟨j, hj⟩ := slotValues code.shape code.parameterList a
      refine ⟨j, hj, ?_⟩
      change Function.extend (slotIndex code.shape)
        (fun a : code.shape.PaddingSlot => code.parameterAt a.1)
        (fun _ => I.root) (slotIndex code.shape a) = j
      rw [(slotIndex_spec code.shape).1.extend_apply]
      simp only [Code.parameterAt, hj]
    · intro i hi
      exact Function.extend_apply' _ _ i hi

end Paper
