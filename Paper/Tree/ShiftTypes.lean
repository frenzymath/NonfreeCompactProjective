import Paper.Tree.LabelEmbedding
import Paper.Tree.PrefixEntryExt
import Paper.Tree.ShiftRestriction

/-!
# Quantifier-free types under the literal first-coordinate shift

Source: Definition 4.11, pp. 26–27, and the copied-factor comparison in the
proof of Proposition 7.14, p. 52, of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.TaggedSum

universe u v

/-- The fixed-tag shift is injective, including the common root.
Source: Definition 4.11, pp. 26–27. Cancel the block embedding at coordinate
zero and the inclusion at later coordinates, separately in each raw-node form. -/
theorem shift_injective (lam : Ordinal.{u}) (H : Set (Ordinal.{u})) (xi : H) :
    Function.Injective (shift lam H xi) := by
  intro a b h
  cases a with
  | root =>
    cases b with
    | root => rfl
    | terminal us b => cases us <;> simp_all [shift]
    | branch f => simp_all [shift]
  | terminal ts a =>
    cases b with
    | root => cases ts <;> simp_all [shift]
    | branch f => cases ts <;> simp_all [shift]
    | terminal us b =>
      cases ts with
      | nil =>
        cases us with
        | nil =>
          have hab := (RawNode.terminal.inj h).2
          exact congrArg (RawNode.terminal []) ((blockEmbedding lam H xi).injective hab)
        | cons t us => simp_all [shift]
      | cons t ts =>
        cases us with
        | nil => simp_all [shift]
        | cons s us =>
          have hh := RawNode.terminal.inj h
          have ht := Triple.mapLabels_injective (blockEmbedding lam H xi)
            (List.cons.inj hh.1).1
          have hts := (List.map_injective_iff.mpr
            (Triple.mapLabels_injective (inclusion lam H))) (List.cons.inj hh.1).2
          have hab := (inclusion lam H).injective hh.2
          subst s
          subst us
          subst b
          rfl
  | branch f =>
    cases b with
    | root => simp_all [shift]
    | terminal us b => cases us <;> simp_all [shift]
    | branch g =>
      apply congrArg RawNode.branch
      funext i
      have hi := congrFun (RawNode.branch.inj h) i
      by_cases hi0 : i = 0
      · exact Triple.mapLabels_injective (blockEmbedding lam H xi)
          (by simpa only [shift, hi0, ite_true] using hi)
      · exact Triple.mapLabels_injective (inclusion lam H)
          (by simpa only [shift, hi0, ite_false] using hi)

/-- At a given position, shift uses the block embedding at zero and the
unchanged-label inclusion at every positive position.
Source: the coordinate formula of Definition 4.11, pp. 26–27. -/
theorem entry_shift (lam : Ordinal.{u}) (H : Set (Ordinal.{u})) (xi : H)
    (a : RawNode (Set.Iio lam)) (i : ℕ) :
    (shift lam H xi a).entry i =
      RawEntry.mapLabels (if i = 0 then blockEmbedding lam H xi else inclusion lam H)
        (a.entry i) := by
  cases a with
  | root => simp [shift, RawNode.entry, RawEntry.mapLabels]
  | branch f =>
    by_cases hi : i = 0 <;> simp [shift, RawNode.entry, RawEntry.mapLabels, hi]
  | terminal ts a =>
    cases ts with
    | nil =>
      by_cases hi : i = 0 <;> simp [shift, RawNode.entry, RawEntry.mapLabels, hi]
    | cons t ts =>
      cases i with
      | zero => simp [shift, RawNode.entry, RawEntry.mapLabels]
      | succ i =>
        by_cases hi : i < ts.length
        · simp [shift, RawNode.entry, RawEntry.mapLabels, hi]
        · by_cases he : i = ts.length <;>
            simp [shift, RawNode.entry, RawEntry.mapLabels, hi, he]

/-- The literal shift preserves and reflects finite raw-prefix equality.
Source: Definition 4.11, pp. 26–27. Use entrywise prefix extensionality and
injectivity of the appropriate label embedding at each position. -/
theorem rawPrefix_shift_eq_iff (lam : Ordinal.{u}) (H : Set (Ordinal.{u})) (xi : H)
    (a b : RawNode (Set.Iio lam)) (i : ℕ) :
    (shift lam H xi a).rawPrefix i = (shift lam H xi b).rawPrefix i ↔
      a.rawPrefix i = b.rawPrefix i := by
  simp only [RawNode.rawPrefix_eq_iff, entry_shift,
    (RawEntry.mapLabels_injective _).eq_iff]

/-- A literal fixed-tag shift preserves every quantifier-free tree type.

Source: Definition 4.11, pp. 26–27, and Proposition 7.14, p. 52.
The shift fixes the root, is injective and commutes with total restrictions.
Lengths are unchanged. At each position the corresponding order embedding
preserves and reflects tagged entries and scalar order; hence all predicates
of the tree language are preserved and reflected. Package these facts as a
first-order embedding and use invariance of quantifier-free realization. -/
theorem qftp_shift (lam : Ordinal.{u}) (H : Set (Ordinal.{u})) (xi : H)
    {I : Tree (Set.Iio lam)} {J : Tree (labels lam H)}
    (e : I.Node → J.Node) (he : ∀ x, (e x).val = shift lam H xi x.val)
    {ι : Type v} (a : ι → I.Node) :
    Tree.qftp a = Tree.qftp (e ∘ a) := by
  have hinj : Function.Injective e := by
    intro x y h
    exact Subtype.ext (shift_injective lam H xi
      ((he x).symm.trans ((congrArg Subtype.val h).trans (he y))))
  have hroot : e I.root = J.root := Subtype.ext ((he I.root).trans rfl)
  have hres (x : I.Node) (i : ℕ) (m : Fin 3) :
      e (x.restrict i m) = (e x).restrict i m := by
    apply Subtype.ext
    simpa only [he, Tree.Node.restrict] using (restrict_shift lam H xi x.val i m).symm
  have hlen (x : I.Node) : (e x).length = x.length := by
    change (e x).val.length = x.val.length
    rw [he]
    cases x.val with
    | root => rfl
    | terminal ts a => cases ts <;> simp [shift, RawNode.length]
    | branch f => rfl
  let f (i : ℕ) := if i = 0 then blockEmbedding lam H xi else inclusion lam H
  have hent (x : I.Node) (i : ℕ) :
      (e x).entry i = RawEntry.mapLabels (f i) (x.entry i) := by
    change (e x).val.entry i = _
    rw [he, entry_shift]
  have hpref (x y : I.Node) (i : ℕ) :
      (e x).rawPrefix i = (e y).rawPrefix i ↔ x.rawPrefix i = y.rawPrefix i := by
    change (e x).val.rawPrefix i = (e y).val.rawPrefix i ↔ _
    rw [he, he, rawPrefix_shift_eq_iff]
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
              (RawEntry.mapLabels_injective _).eq_iff]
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

end Paper.TaggedSum
