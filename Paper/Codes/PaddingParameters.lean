import Paper.Codes.ShapePadding

/-! Supporting lemmas for the projection argument of paper Lemma 4.20,
printed p. 34. These declarations have no additional mathematical hypotheses. -/

namespace Paper.PaddingParameters

universe u v w

/-- A finite code shape has finitely many valid parameter paths. -/
theorem finite_path_slots {A : CodeAlphabet.{v}} (s : FiniteCodeShape A) :
    Finite {p : List Nat // FiniteCodeShape.HasSlot s p} := by
  induction s with
  | slot =>
      let : Subsingleton {p : List Nat // FiniteCodeShape.HasSlot (.slot : FiniteCodeShape A) p} :=
        ⟨fun p q ↦ by
          apply Subtype.ext
          rcases p with ⟨p, hp⟩
          rcases q with ⟨q, hq⟩
          cases p with
          | nil =>
              cases q with
              | nil => rfl
              | cons j q => simp [FiniteCodeShape.HasSlot] at hq
          | cons i p => simp [FiniteCodeShape.HasSlot] at hp⟩
      exact Finite.of_injective (fun p ↦ ()) (fun p q _ ↦ Subsingleton.elim _ _)
  | @app n sym inputs ih =>
      let (i : Fin n) : Finite {p : List Nat // FiniteCodeShape.HasSlot (inputs i) p} := ih i
      let (i : Fin n) : Fintype {p : List Nat // FiniteCodeShape.HasSlot (inputs i) p} :=
        Fintype.ofFinite _
      let : Fintype (Sigma fun i : Fin n ↦
          {p : List Nat // FiniteCodeShape.HasSlot (inputs i) p}) := inferInstance
      let encode : {p : List Nat // FiniteCodeShape.HasSlot (.app sym inputs) p} →
          Sigma fun i : Fin n ↦
            {p : List Nat // FiniteCodeShape.HasSlot (inputs i) p} := fun p ↦ by
        rcases p with ⟨p, hp⟩
        cases p with
        | nil =>
            simp [FiniteCodeShape.HasSlot] at hp
        | cons i path =>
            have h : ∃ hi : i < n, FiniteCodeShape.HasSlot (inputs ⟨i, hi⟩) path := by
              simpa [FiniteCodeShape.HasSlot] using hp
            let hi : i < n := h.choose
            exact ⟨⟨i, hi⟩, ⟨path, h.choose_spec⟩⟩
      apply Finite.of_injective encode
      intro p q h
      apply Subtype.ext
      rcases p with ⟨p, hp⟩
      rcases q with ⟨q, hq⟩
      cases p with
      | nil => simp [FiniteCodeShape.HasSlot] at hp
      | cons i path =>
          cases q with
          | nil => simp [FiniteCodeShape.HasSlot] at hq
          | cons j path' =>
              dsimp [encode] at h
              have hijFin : (⟨i, _⟩ : Fin n) = ⟨j, _⟩ := congrArg Sigma.fst h
              have hij0 : i = j := congrArg Fin.val hijFin
              subst j
              have hpath : path = path' := congrArg (fun z => z.2.1) h
              simp [hpath]

/-- A finite code shape has finitely many canonical parameter addresses. -/
theorem finite_padding_slots {A : CodeAlphabet.{v}} (s : FiniteCodeShape A) :
    Finite (CodeShape.finite s).PaddingSlot := by
  let : Finite {p : List Nat // FiniteCodeShape.HasSlot s p} := finite_path_slots s
  let encode : (CodeShape.finite s).PaddingSlot →
      {p : List Nat // FiniteCodeShape.HasSlot s p} := fun a ↦ by
    rcases a with ⟨⟨n, b, path⟩, ha⟩
    cases b with
    | false =>
        have h : n = 0 ∧ FiniteCodeShape.HasSlot s path := by
          simpa [CodeShape.HasSlot] using ha
        exact ⟨path, h.2⟩
    | true =>
        simp [CodeShape.HasSlot] at ha
  apply Finite.of_injective encode
  intro a b h
  rcases a with ⟨⟨n, ba, pa⟩, ha⟩
  rcases b with ⟨⟨n', bb, pb⟩, hb⟩
  cases ba <;> cases bb
  · have ha' : n = 0 ∧ FiniteCodeShape.HasSlot s pa := by
      simpa [CodeShape.HasSlot] using ha
    have hb' : n' = 0 ∧ FiniteCodeShape.HasSlot s pb := by
      simpa [CodeShape.HasSlot] using hb
    dsimp [encode] at h
    have hp : pa = pb := congrArg Subtype.val h
    have hn : n = 0 := ha'.1
    have hn' : n' = 0 := hb'.1
    subst n
    subst n'
    subst pb
    rfl
  · simp [CodeShape.HasSlot] at hb
  · simp [CodeShape.HasSlot] at ha
  · simp [CodeShape.HasSlot] at ha

/-- An invalid finite-shape path has no parameter value. -/
theorem finite_parameterAt_none {A : CodeAlphabet.{v}} {J : Type (u + 1)}
    (s : FiniteCodeShape A) (params : s.ParameterList J) (path : List Nat)
    (ha : ¬ s.HasSlot path) : FiniteCodeShape.parameterAt s params path = none := by
  induction s generalizing path with
  | slot =>
      cases path with
      | nil => simp [FiniteCodeShape.HasSlot] at ha
      | cons i path => simp [FiniteCodeShape.parameterAt]
  | @app n sym inputs ih =>
      cases path with
      | nil => simp [FiniteCodeShape.parameterAt]
      | cons i path =>
          by_cases hi : i < n
          · simp only [FiniteCodeShape.parameterAt, hi]
            apply ih ⟨i, hi⟩ (params ⟨i, hi⟩) path
            intro hs
            apply ha
            simp [FiniteCodeShape.HasSlot, hi, hs]
          · simp [FiniteCodeShape.parameterAt, hi]

/-- An invalid shape address has no parameter value. -/
theorem shape_parameterAt_none {A : CodeAlphabet.{v}} {J : Type (u + 1)}
    (shape : CodeShape A) (params : shape.ParameterList J) (a : CodeShape.Address)
    (ha : ¬ shape.HasSlot a) : CodeShape.parameterAt shape params a = none := by
  cases shape with
  | finite s =>
      rcases a with ⟨n,b,path⟩
      cases b
      · by_cases hn : n = 0
        · subst n
          simp only [CodeShape.parameterAt]
          exact finite_parameterAt_none s params path
            (by simpa [CodeShape.HasSlot] using ha)
        · simp [CodeShape.parameterAt, hn]
      · simp [CodeShape.parameterAt]
  | countable s =>
      rcases a with ⟨n,b,path⟩
      cases b
      · exact finite_parameterAt_none (s.pairs n).1 (params n).1 path
          (by simpa [CodeShape.HasSlot, CountableCodeShape.parameterAt] using ha)
      · exact finite_parameterAt_none (s.pairs n).2 (params n).2 path
          (by simpa [CodeShape.HasSlot, CountableCodeShape.parameterAt] using ha)

/-- Invalid code addresses select the tree root. -/
theorem code_parameterAt_root {L : Set (Ordinal.{u})}
    {I : Tree L} {A : CodeAlphabet.{v}} (code : Code A I.Node)
    (a : CodeShape.Address) (ha : ¬ code.shape.HasSlot a) :
    code.parameterAt a = I.root := by
  unfold Code.parameterAt
  rw [shape_parameterAt_none code.shape code.parameterList a ha]

end Paper.PaddingParameters
