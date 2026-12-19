import Paper.Codes.Similarity
import Paper.Tree.TypeRestriction

/-! Finite alphabet extension and extraction of wrapped finite-code tuples.
Source: the subcode-selection argument in Lemma 7.17, pp. 54–55. -/

namespace Paper.IntervalFiniteCoding
universe u v

/-- The three new symbols have arities one, one and two. -/
abbrev freshArity (s : Fin 3) : Nat := if s = 2 then 2 else 1

/-- Adjoin exactly the three symbols required by Lemma 7.17. -/
abbrev alphabet (X : CodeAlphabet.{u}) : CodeAlphabet.{u} where
  Symbol := X.Symbol ⊕ Fin 3
  countable_symbol := inferInstance
  arity := fun | .inl x => X.arity x | .inr s => freshArity s

/-- Include a finite code in the extended alphabet. -/
def mapFinite {X : CodeAlphabet.{u}} {J : Type v} : FiniteCode X J → FiniteCode (alphabet X) J
  | .var j => .var j
  | .func s ts => .func ⟨Sum.inl s.val, by exact s.property⟩ (fun i ↦ mapFinite (ts i))

/-- Include a shape in the extended alphabet. -/
def mapShape {X : CodeAlphabet.{u}} : FiniteCodeShape X → FiniteCodeShape (alphabet X)
  | .slot => .slot
  | .app s ts => .app ⟨Sum.inl s.val, s.property⟩ (fun i ↦ mapShape (ts i))

/-- Including a finite code includes its shape. -/
theorem mapFinite_shape {X : CodeAlphabet.{u}} {J : Type v} (t : FiniteCode X J) :
    (mapFinite t).shape = mapShape t.shape := by
  induction t with
  | var => rfl
  | @func l s ts ih =>
    simp only [mapFinite, FiniteCode.shape, mapShape]
    congr 1
    funext i
    exact ih i

/-- Inclusion of shapes is injective. -/
theorem mapShape_inj {X : CodeAlphabet.{u}} {s t : FiniteCodeShape X}
    (h : mapShape s = mapShape t) : s = t := by
  induction s generalizing t with
  | slot =>
    cases t with
    | slot => rfl
    | app => cases h
  | @app n s xs ih =>
    cases t with
    | slot => cases h
    | @app m t ys =>
      injection h with hnm hs hxy
      subst m
      have hsY : (⟨Sum.inl s.val, s.property⟩ : (alphabet X).language.Functions n) =
          ⟨Sum.inl t.val, t.property⟩ := eq_of_heq hs
      have hsInt : (Sum.inl s.val : X.Symbol ⊕ Fin 3) = Sum.inl t.val :=
        congrArg Subtype.val hsY
      have hsval : s.val = t.val := by injection hsInt
      have hs' : s = t := Subtype.ext hsval
      have hmap : (fun i ↦ mapShape (xs i)) = (fun i ↦ mapShape (ys i)) := eq_of_heq hxy
      have hxy' : xs = ys := by
        funext i
        exact ih i (congrFun hmap i)
      cases hs'
      cases hxy'
      rfl

/-- Inclusion leaves every finite parameter path unchanged. -/
theorem mapFinite_parameterAt {L : Set (Ordinal.{u})} {I : Tree L}
    {X : CodeAlphabet.{v}} (t : FiniteCode X I.Node) (path : List Nat) :
    FiniteCodeShape.parameterAt (mapFinite t).shape (mapFinite t).parameterList path =
      FiniteCodeShape.parameterAt t.shape t.parameterList path := by
  induction t generalizing path with
  | var j => cases path <;> rfl
  | @func l s ts ih =>
    cases path with
    | nil =>
      simp only [mapFinite, FiniteCode.shape, FiniteCode.parameterList]
      erw [FiniteCodeShape.parameterAt.eq_2, FiniteCodeShape.parameterAt.eq_2]
    | cons i rest =>
      simp only [mapFinite, FiniteCode.shape, FiniteCode.parameterList]
      erw [FiniteCodeShape.parameterAt.eq_2, FiniteCodeShape.parameterAt.eq_2]
      dsimp only
      split
      · exact ih _ _
      · rfl

/-- A fresh-symbol wrapper around a finite ordered tuple of old codes. -/
def wrap {X : CodeAlphabet.{u}} {J : Type v} (s : Fin 3)
    (args : Fin (freshArity s) → FiniteCode X J) : Code (alphabet X) J :=
  .finite (.app (Sum.inr s) (fun i ↦ mapFinite (args i)))

/-- Wrapper shapes determine their fresh symbol. -/
theorem wrap_symbol {X : CodeAlphabet.{u}} {J : Type v}
    {s t : Fin 3} (a : Fin (freshArity s) → FiniteCode X J)
    (b : Fin (freshArity t) → FiniteCode X J)
    (h : (wrap s a).shape = (wrap t b).shape) : s = t := by
  injection h with h
  injection h with hn hs
  have hs' : (Sum.inr s : X.Symbol ⊕ Fin 3) = Sum.inr t :=
    (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hn])).mp hs
  exact Sum.inr.inj hs'

/-- The parameter path in a selected child is obtained by prefixing its index. -/
theorem wrap_parameterAt {L : Set (Ordinal.{u})} {I : Tree L}
    {X : CodeAlphabet.{v}} (s : Fin 3)
    (args : Fin (freshArity s) → FiniteCode X I.Node) (i : Fin (freshArity s))
    (a : CodeShape.Address) :
    (wrap s args).parameterAt (a.1, a.2.1, i.val :: a.2.2) =
      (Code.finite (args i)).parameterAt a := by
  rcases a with ⟨n, b, path⟩
  cases b
  · by_cases hn : n = 0
    · subst n
      simp only [wrap, Code.parameterAt, CodeShape.parameterAt, Code.shape,
        Code.parameterList, FiniteCode.app, FiniteCode.shape, FiniteCode.parameterList]
      erw [FiniteCodeShape.parameterAt.eq_2]
      simp only [i.isLt, ↓reduceDIte]
      erw [mapFinite_parameterAt]
      rfl
    · simp [wrap, Code.parameterAt, CodeShape.parameterAt, Code.shape, hn]
  · rfl

/-- Selecting any children, with repetition allowed, preserves tuple similarity. -/
theorem similar_extract {L : Set (Ordinal.{u})} {I : Tree L}
    {X : CodeAlphabet.{v}} {n m : Nat} (s : Fin n → Fin 3)
    (a b : (i : Fin n) → Fin (freshArity (s i)) → FiniteCode X I.Node)
    (h : CodeTupleSimilarFin (fun i ↦ wrap (s i) (a i))
      (fun i ↦ wrap (s i) (b i)))
    (pick : Fin m → Fin n) (child : (j : Fin m) → Fin (freshArity (s (pick j)))) :
    CodeTupleSimilarFin (fun j ↦ Code.finite (a (pick j) (child j)))
      (fun j ↦ Code.finite (b (pick j) (child j))) := by
  constructor
  · intro j
    have hs := h.1 (pick j)
    injection hs with hs
    injection hs with hn hsym hargs
    have he : (fun i ↦ mapShape (a (pick j) i).shape) =
        (fun i ↦ mapShape (b (pick j) i).shape) := by
      have heq := hargs
      change (fun i ↦ (mapFinite (a (pick j) i)).shape) =
        (fun i ↦ (mapFinite (b (pick j) i)).shape) at heq
      simpa only [mapFinite_shape] using heq
    exact congrArg CodeShape.finite (mapShape_inj (congrFun he (child j)))
  · let select (p : Fin m × CodeShape.Address) : Fin n × CodeShape.Address :=
      (pick p.1, p.2.1, p.2.2.1, (child p.1).val :: p.2.2.2)
    have hp := (Tree.qftp_restrictions I).2 I
      (fun p : Empty ↦ p.elim) (fun p : Empty ↦ p.elim)
      (Code.jointParameterValues (fun i ↦ wrap (s i) (a i)))
      (Code.jointParameterValues (fun i ↦ wrap (s i) (b i))) select h.2
    have hx : (Code.jointParameterValues (fun i ↦ wrap (s i) (a i))) ∘ select =
        Code.jointParameterValues (fun j ↦ Code.finite (a (pick j) (child j))) := by
      funext p
      rw [Function.comp_apply, Code.jointParameterValues.eq_1,
        Code.jointParameterValues.eq_1]
      exact wrap_parameterAt _ _ _ _
    have hy : (Code.jointParameterValues (fun i ↦ wrap (s i) (b i))) ∘ select =
        Code.jointParameterValues (fun j ↦ Code.finite (b (pick j) (child j))) := by
      funext p
      rw [Function.comp_apply, Code.jointParameterValues.eq_1,
        Code.jointParameterValues.eq_1]
      exact wrap_parameterAt _ _ _ _
    rw [hx, hy] at hp
    exact hp

end Paper.IntervalFiniteCoding
