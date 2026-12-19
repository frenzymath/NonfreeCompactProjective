import Paper.Tree.QuantifierFreeType

/-! # Transport of tree nodes along an embedding of labels

Source: Definitions 3.3 and 3.5, pp. 11–12, of
`literature/nonfree_tree_algebra_lecture.pdf`. The coordinatewise transport below
spells out invariance of the displayed tree language under an order embedding.
-/

namespace Paper

universe u v

variable {L M : Set (Ordinal.{u})}

/-- Apply a label embedding to each coordinate, retaining the node constructor. -/
def RawNode.mapLabels (f : Scalar L ↪o Scalar M) : RawNode L → RawNode M
  | .root => .root
  | .terminal ts a => .terminal (ts.map (fun t ↦ t.trans f)) (f a)
  | .branch ts => .branch (fun i ↦ (ts i).trans f)

/-- The corresponding transport of an optional tagged entry. -/
def RawEntry.mapLabels (f : Scalar L ↪o Scalar M) : RawEntry L → RawEntry M :=
  Option.map (Sum.map (fun t ↦ t.trans f) f)

/-- Triple transport is injective, by evaluation at each of the three coordinates. -/
theorem Triple.mapLabels_injective (f : Scalar L ↪o Scalar M) :
    Function.Injective (fun t : Triple L ↦ t.trans f) := by
  intro a b h
  apply RelEmbedding.ext
  intro i
  exact f.injective (congrArg (fun t : Triple M ↦ t i) h)

/-- Entry transport is injective, including the missing-entry marker and the tags. -/
theorem RawEntry.mapLabels_injective (f : Scalar L ↪o Scalar M) :
    Function.Injective (RawEntry.mapLabels f) :=
  Option.map_injective (Sum.map_injective.mpr ⟨Triple.mapLabels_injective f, f.injective⟩)

/-- Node transport is injective: use list and function extensionality in its two nonroot cases. -/
theorem RawNode.mapLabels_injective (f : Scalar L ↪o Scalar M) :
    Function.Injective (RawNode.mapLabels f) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [mapLabels, RawNode.terminal.injEq, RawNode.branch.injEq, reduceCtorEq] at h ⊢
  · obtain ⟨h₁, h₂⟩ := h
    exact ⟨(List.map_injective_iff.mpr (Triple.mapLabels_injective f)) h₁,
      f.injective h₂⟩
  · funext i
    exact Triple.mapLabels_injective f (congrFun h i)

/-- Transport retains lengths, since it retains constructors and list lengths. -/
theorem RawNode.length_mapLabels (f : Scalar L ↪o Scalar M) (a : RawNode L) :
    (a.mapLabels f).length = a.length := by
  cases a <;> simp [mapLabels, length]

/-- Looking up an entry commutes with transport. -/
theorem RawNode.entry_mapLabels (f : Scalar L ↪o Scalar M) (a : RawNode L) (i : ℕ) :
    (a.mapLabels f).entry i = RawEntry.mapLabels f (a.entry i) := by
  cases a with
  | root => rfl
  | branch ts => rfl
  | terminal ts a =>
      simp only [mapLabels, entry, List.length_map]
      split <;> simp_all [RawEntry.mapLabels]

/-- Transport commutes with every total restriction, also at missing and scalar positions. -/
theorem RawNode.restrict_mapLabels (f : Scalar L ↪o Scalar M) (a : RawNode L)
    (i : ℕ) (m : Fin 3) :
    (a.mapLabels f).restrict i m = (a.restrict i m).mapLabels f := by
  cases a with
  | root => rfl
  | terminal ts a =>
      simp only [mapLabels, restrict, List.length_map]
      split <;> simp_all [List.map_take]
  | branch ts => simp [mapLabels, restrict, List.map_ofFn, Function.comp_def]

/-- Prefix transport is entrywise list transport. -/
theorem RawNode.rawPrefix_mapLabels (f : Scalar L ↪o Scalar M) (a : RawNode L) (i : ℕ) :
    (a.mapLabels f).rawPrefix i = (a.rawPrefix i).map (RawEntry.mapLabels f) := by
  cases a <;> simp [mapLabels, rawPrefix, RawEntry.mapLabels, List.map_take,
    List.map_ofFn, List.map_map, Function.comp_def]

/-- Prefix equality is preserved and reflected. -/
theorem RawNode.rawPrefix_mapLabels_eq_iff (f : Scalar L ↪o Scalar M)
    (a b : RawNode L) (i : ℕ) :
    (a.mapLabels f).rawPrefix i = (b.mapLabels f).rawPrefix i ↔
      a.rawPrefix i = b.rawPrefix i := by
  rw [rawPrefix_mapLabels, rawPrefix_mapLabels]
  exact (List.map_injective_iff.mpr (RawEntry.mapLabels_injective f)).eq_iff

/-- Actual triples are preserved and reflected by entry transport. -/
theorem RawEntry.mapLabels_hasTriple (f : Scalar L ↪o Scalar M) (x : RawEntry L) :
    (∃ t, RawEntry.mapLabels f x = some (Sum.inl t)) ↔
      ∃ t, x = some (Sum.inl t) := by
  cases x with
  | none => simp [mapLabels]
  | some x => cases x <;> simp [mapLabels]

/-- The ordered scalar-pair test is preserved and reflected by entry transport. -/
theorem RawEntry.mapLabels_scalarLess (f : Scalar L ↪o Scalar M) (x y : RawEntry L) :
    (∃ a b, RawEntry.mapLabels f x = some (Sum.inr a) ∧
      RawEntry.mapLabels f y = some (Sum.inr b) ∧ a < b) ↔
    ∃ a b, x = some (Sum.inr a) ∧ y = some (Sum.inr b) ∧ a < b := by
  cases x with
  | none => simp [mapLabels]
  | some x =>
      cases x <;> cases y with
      | none => simp [mapLabels]
      | some y => cases y <;> simp [mapLabels]

/-- A node map induced by a label embedding preserves every quantifier-free type.

Source: Definitions 3.3, 3.5 and 3.6, pp. 11–14. Transport fixes the root,
commutes with restrictions, and preserves lengths and entry tags. Its injectivity
reflects equality and prefix equality; the order embedding reflects scalar order.
Thus every interpreted relation is preserved and reflected. Package these facts
as a first-order embedding and use quantifier-free realization invariance.
-/
theorem Tree.qftp_mapLabels {I : Tree L} {J : Tree M}
    (f : Scalar L ↪o Scalar M) (e : I.Node → J.Node)
    (he : ∀ x, (e x).val = x.val.mapLabels f) {ι : Type v} (a : ι → I.Node) :
    Tree.qftp a = Tree.qftp (e ∘ a) := by
  have hinj : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    apply RawNode.mapLabels_injective f
    simpa only [← he] using congrArg Subtype.val h
  have hroot : e I.root = J.root := by
    apply Subtype.ext
    rw [he]
    rfl
  have hres (x : I.Node) (i : ℕ) (m : Fin 3) :
      e (x.restrict i m) = (e x).restrict i m := by
    apply Subtype.ext
    simpa only [he, Tree.Node.restrict] using (RawNode.restrict_mapLabels f x.val i m).symm
  have hlen (x : I.Node) : (e x).length = x.length := by
    change (e x).val.length = x.val.length
    rw [he, RawNode.length_mapLabels]
  have hent (x : I.Node) (i : ℕ) :
      (e x).entry i = RawEntry.mapLabels f (x.entry i) := by
    change (e x).val.entry i = _
    rw [he, RawNode.entry_mapLabels]
  have hpref (x y : I.Node) (i : ℕ) :
      (e x).rawPrefix i = (e y).rawPrefix i ↔ x.rawPrefix i = y.rawPrefix i := by
    change (e x).val.rawPrefix i = (e y).val.rawPrefix i ↔ _
    rw [he, he, RawNode.rawPrefix_mapLabels_eq_iff]
  let emb : Tree.language.Embedding I.Node J.Node :=
    { toFun := e
      inj' := hinj
      map_fun' := by
        intro n s xs
        cases s with
        | root => exact hroot
        | restrict i m => exact hres (xs 0) i m
      map_rel' := by
        intro n r xs
        cases r with
        | finiteLevel n => exact congrArg (· = (n : Ordinal.{u})) (hlen (xs 0)) |>.to_iff
        | omegaLevel => exact congrArg (· = Ordinal.omega0) (hlen (xs 0)) |>.to_iff
        | initialSegment =>
            change Tree.Node.IsInitialSegment (e (xs 0)) (e (xs 1)) ↔
              Tree.Node.IsInitialSegment (xs 0) (xs 1)
            simp only [Tree.Node.IsInitialSegment, hlen, hent,
              (RawEntry.mapLabels_injective f).eq_iff]
        | equalPrefix i => exact hpref (xs 0) (xs 1) i
        | siblingLess =>
            change Tree.Node.SiblingLess (e (xs 0)) (e (xs 1)) ↔
              Tree.Node.SiblingLess (xs 0) (xs 1)
            simp only [Tree.Node.SiblingLess, hlen, hpref, hent,
              RawEntry.mapLabels_scalarLess]
        | successor i m =>
            change Tree.Node.IsSuccessor i m (e (xs 0)) (e (xs 1)) ↔
              Tree.Node.IsSuccessor i m (xs 0) (xs 1)
            simp only [Tree.Node.IsSuccessor, hent, RawEntry.mapLabels_hasTriple,
              ← hres, hinj.eq_iff] }
  ext φ
  change φ.val.Realize (Sum.elim a Empty.elim) ↔
    φ.val.Realize (Sum.elim (e ∘ a) Empty.elim)
  have hempty : emb ∘ (default : Fin 0 → I.Node) = (default : Fin 0 → J.Node) :=
    Subsingleton.elim _ _
  have hnames : emb ∘ Sum.elim a Empty.elim = Sum.elim (e ∘ a) Empty.elim := by
    funext x
    cases x with
    | inl x => rfl
    | inr x => exact x.elim
  simpa only [FirstOrder.Language.Formula.Realize, hempty, hnames] using
    (φ.property.realize_embedding emb (v := Sum.elim a Empty.elim) (xs := default)).symm

end Paper
