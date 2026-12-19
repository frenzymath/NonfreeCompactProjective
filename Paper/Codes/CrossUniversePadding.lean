import Paper.Codes.ShapePadding

/-! Supporting lemmas for the projection argument of paper Lemma 4.20,
printed p. 34. These declarations have no additional mathematical hypotheses. -/

namespace Paper.CrossUniversePadding

universe u v w

/-- The shape-count bound transported between the alphabet and label universes. -/
theorem generalized_shape_count (A : CodeAlphabet.{v}) :
    Cardinal.lift.{u, v} (Cardinal.mk (CodeShape A)) ≤
      Cardinal.lift.{v, u} (Cardinal.continuum.{u}) := by
  have h := ShapePaddingCardinality.shape_count A
  have h' : Cardinal.lift.{u, v} (Cardinal.mk (CodeShape A)) ≤
      Cardinal.lift.{u, v} Cardinal.continuum.{v} := Cardinal.lift_le.mpr h
  simpa only [Cardinal.lift_continuum] using h'

/-- An injection of shapes into the continuum ordinal of the label universe. -/
noncomputable def generalized_shape_embed (A : CodeAlphabet.{v}) :
    CodeShape A ↪ Cardinal.continuum.{u}.ord.ToType :=
  Classical.choice (Cardinal.lift_mk_le'.mp (by
    simpa only [Cardinal.mk_ord_toType] using generalized_shape_count A))

/-- The padding length omega times the successor of the shape index. -/
noncomputable def generalized_shape_length (A : CodeAlphabet.{v}) :
    CodeShape A → Ordinal.{u} :=
  fun σ => Ordinal.omega0 * ((generalized_shape_embed A σ : Ordinal.{u}) + 1)

/-- The assigned padding length determines the shape. -/
theorem generalized_shape_length_injective (A : CodeAlphabet.{v}) :
    Function.Injective (generalized_shape_length A) := by
  intro σ τ h
  apply (generalized_shape_embed A).injective
  apply (Ordinal.ToType.mk.symm).injective
  apply Subtype.ext
  simp only [generalized_shape_length] at h
  have h' := mul_left_cancel₀ Ordinal.omega0_ne_zero h
  exact (Ordinal.add_right_cancel 1).mp (by simpa only [Nat.cast_one] using h')

/-- Each padding length lies between omega and the continuum ordinal. -/
theorem generalized_shape_length_bounds (A : CodeAlphabet.{v})
    (σ : CodeShape A) :
    (Ordinal.omega0 : Ordinal.{u}) ≤ generalized_shape_length A σ ∧
      generalized_shape_length A σ < (Cardinal.continuum.{u}.ord : Ordinal.{u}) := by
  constructor
  · have h : (1 : Ordinal.{u}) ≤
        (generalized_shape_embed A σ : Ordinal.{u}) + 1 := le_add_left (le_refl _)
    simpa only [generalized_shape_length, mul_one] using
      mul_le_mul_right h Ordinal.omega0
  · rw [Cardinal.lt_ord]
    unfold generalized_shape_length
    rw [Ordinal.card_mul, Ordinal.card_omega0, Ordinal.card_add_one]
    exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum
      Cardinal.aleph0_lt_continuum
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
        (Cardinal.lt_ord.mp
          (Ordinal.ToType.toOrd (generalized_shape_embed A σ)).property)
        (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum))

/-- Read the natural number represented by an ordinal below omega. -/
noncomputable def omegaNatOf
    (x : (Ordinal.omega0 : Ordinal.{v}).ToType) : Nat :=
  Classical.choose (Ordinal.lt_omega0.mp (Ordinal.ToType.toOrd x).property)

/-- Reading a natural ordinal preserves its ordinal value. -/
theorem omegaNatOf_spec
    (x : (Ordinal.omega0 : Ordinal.{v}).ToType) :
    (x : Ordinal.{v}) = (omegaNatOf x : Ordinal.{v}) := by
  exact Classical.choose_spec
    (Ordinal.lt_omega0.mp (Ordinal.ToType.toOrd x).property)

/-- Map a natural ordinal into an ordinal at least omega in another universe. -/
noncomputable def omegaToU {ell : Ordinal.{u}}
    (hell : (Ordinal.omega0 : Ordinal.{u}) ≤ ell)
    (x : (Ordinal.omega0 : Ordinal.{v}).ToType) : ell.ToType :=
  Ordinal.ToType.mk ⟨(omegaNatOf x : Ordinal.{u}),
    (Ordinal.natCast_lt_omega0 _).trans_le hell⟩

/-- Transport an initial enumeration below omega into another universe. -/
theorem transport_initial_index {P : Type w} {ell : Ordinal.{u}}
    (hell : (Ordinal.omega0 : Ordinal.{u}) ≤ ell)
    (e0 : P → (Ordinal.omega0 : Ordinal.{v}).ToType)
    (he0 : Function.Injective e0)
    (hinit : ∀ {i j : (Ordinal.omega0 : Ordinal.{v}).ToType}, i < j →
      j ∈ Set.range e0 → i ∈ Set.range e0) :
    ∃ e : P → ell.ToType, Function.Injective e ∧
      (∀ {a b}, e0 a < e0 b → e a < e b) ∧
      (∀ {i j : ell.ToType}, i < j → j ∈ Set.range e → i ∈ Set.range e) := by
  let e : P → ell.ToType := fun a => omegaToU hell (e0 a)
  have einj : Function.Injective e := by
    intro a b hab
    apply he0
    apply (Ordinal.ToType.mk.symm.injective)
    apply Subtype.ext
    have h' := congrArg (fun z : ell.ToType => (Ordinal.ToType.toOrd z).val) hab
    have h'' : (omegaNatOf (e0 a) : Ordinal.{u}) =
        (omegaNatOf (e0 b) : Ordinal.{u}) := by
      simpa [e, omegaToU] using h'
    have hn : omegaNatOf (e0 a) = omegaNatOf (e0 b) := by exact_mod_cast h''
    rw [omegaNatOf_spec, omegaNatOf_spec]
    exact_mod_cast hn
  have eorder : ∀ {a b : P}, e0 a < e0 b → e a < e b := by
    intro a b hab
    apply (Ordinal.ToType.mk.symm.lt_iff_lt).2
    change (Ordinal.ToType.toOrd (omegaToU hell (e0 a))).val <
      (Ordinal.ToType.toOrd (omegaToU hell (e0 b))).val
    simp [omegaToU]
    have hv : (e0 a : Ordinal.{v}) < (e0 b : Ordinal.{v}) := by
      exact (Ordinal.ToType.mk.symm.lt_iff_lt).1 hab
    rw [omegaNatOf_spec, omegaNatOf_spec] at hv
    exact_mod_cast hv
  have einit : ∀ {i j : ell.ToType}, i < j → j ∈ Set.range e →
      i ∈ Set.range e := by
    intro i j hij hj
    rcases hj with ⟨b, rfl⟩
    have hvalj : (Ordinal.ToType.toOrd (e b)).val =
        (omegaNatOf (e0 b) : Ordinal.{u}) := by
      simp [e, omegaToU]
    have hij' : (Ordinal.ToType.toOrd i).val <
        (Ordinal.ToType.toOrd (e b)).val :=
      (Ordinal.ToType.mk.symm.lt_iff_lt).1 hij
    have hiomega : (Ordinal.ToType.toOrd i).val <
        (Ordinal.omega0 : Ordinal.{u}) := by
      rw [hvalj] at hij'
      exact hij'.trans (Ordinal.natCast_lt_omega0 _)
    obtain ⟨ni, hni⟩ := Ordinal.lt_omega0.1 hiomega
    let i0 : (Ordinal.omega0 : Ordinal.{v}).ToType :=
      Ordinal.ToType.mk ⟨(ni : Ordinal.{v}), Ordinal.natCast_lt_omega0 _⟩
    have hni' : (Ordinal.ToType.toOrd i).val = (ni : Ordinal.{u}) := hni
    have hnrank : ni < omegaNatOf (e0 b) := by
      have hni_lt : (ni : Ordinal.{u}) <
          (Ordinal.ToType.toOrd (e b)).val := by
        simpa [hni'] using hij'
      have hh : (ni : Ordinal.{u}) < (omegaNatOf (e0 b) : Ordinal.{u}) := by
        rw [hvalj] at hni_lt
        exact hni_lt
      exact_mod_cast hh
    have hsource : i0 < e0 b := by
      apply (Ordinal.ToType.mk.symm.lt_iff_lt).2
      change (Ordinal.ToType.toOrd i0).val <
        (Ordinal.ToType.toOrd (e0 b)).val
      simp [i0]
      rw [omegaNatOf_spec]
      exact_mod_cast hnrank
    rcases hinit hsource ⟨b, rfl⟩ with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply (Ordinal.ToType.mk.symm.injective)
    apply Subtype.ext
    have hvala : (Ordinal.ToType.toOrd (e a)).val =
        (omegaNatOf (e0 a) : Ordinal.{u}) := by
      simp [e, omegaToU]
    have hvalia : (Ordinal.ToType.toOrd i).val = (ni : Ordinal.{u}) := hni
    have hna : omegaNatOf (e0 a) = ni := by
      have hh := congrArg (fun z => (Ordinal.ToType.toOrd z).val) ha
      simp [i0] at hh
      rw [omegaNatOf_spec] at hh
      exact_mod_cast hh
    rw [hvala, hvalia, hna]
  exact ⟨e, einj, eorder, einit⟩

/-- Shape padding with independent alphabet and ordinal universes.

Source: Lemma 4.20, printed p. 34; the proof uses the lifted shape count,
omega-block lengths, and transport of the initial slot enumeration. It preserves
all parameter values and fills unused positions with the root. -/
theorem exists_shape_padding_lift (A : CodeAlphabet.{v})
    (L : Set (Ordinal.{u})) (I : Tree L) :
    Cardinal.lift.{u, v} (Cardinal.mk (CodeShape A)) ≤
      Cardinal.lift.{v, u} (Cardinal.continuum.{u}) ∧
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
  let ell : CodeShape A → Ordinal.{u} := generalized_shape_length A
  have ell_bounds : ∀ σ : CodeShape A,
      (Ordinal.omega0 : Ordinal.{u}) ≤ ell σ ∧
        ell σ < (Cardinal.continuum.{u}.ord : Ordinal.{u}) := by
    intro σ
    exact generalized_shape_length_bounds A σ
  have indices (σ : CodeShape A) :
      ∃ e : σ.PaddingSlot → (ell σ).ToType,
        Function.Injective e ∧
        (∀ {a b}, CodeShape.AddressBefore a.1 b.1 → e a < e b) ∧
        (∀ {i j}, i < j → j ∈ Set.range e → i ∈ Set.range e) := by
    obtain ⟨e0, he0inj, he0order, he0init⟩ := ShapeSlotRank.exists_initialSlotIndex
      σ (fill σ) σ.HasSlot
      (by
        intro a ha
        obtain ⟨j, hj⟩ := slotValues σ (fill σ) ⟨a, ha⟩
        simp only [hj, Option.isSome_some])
      (Ordinal.omega0 : Ordinal.{v}) le_rfl
    obtain ⟨e, hinj, horder, hinit⟩ := transport_initial_index
      (P := σ.PaddingSlot) (ell := ell σ) (ell_bounds σ).1 e0 he0inj he0init
    exact ⟨e, hinj, fun h => horder (he0order (addressLex h)), hinit⟩
  let slotIndex (σ : CodeShape A) := Classical.choose (indices σ)
  have slotIndex_spec (σ : CodeShape A) := Classical.choose_spec (indices σ)
  let values (code : Code A I.Node) : (ell code.shape).ToType → I.Node :=
    Function.extend (slotIndex code.shape)
      (fun a : code.shape.PaddingSlot => code.parameterAt a.1) (fun _ => I.root)
  let pack (code : Code A I.Node) : ShortTuple.{u, u + 1} I.Node :=
    ⟨ell code.shape, (ell_bounds code.shape).2, values code⟩
  refine ⟨generalized_shape_count A,
    ell, slotIndex, values, pack, ell_bounds,
    (by
      dsimp [ell]
      exact generalized_shape_length_injective A), slotIndex_spec, ?_, ?_⟩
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

end Paper.CrossUniversePadding
