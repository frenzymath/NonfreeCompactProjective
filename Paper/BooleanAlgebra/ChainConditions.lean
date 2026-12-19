import Paper.BooleanAlgebra.RectangleTest
import Paper.BooleanAlgebra.CCCCompatiblePair
import Paper.BooleanAlgebra.KnasterSubfamily
import Paper.BooleanAlgebra.DirectProduct
import Paper.BooleanAlgebra.CCCTransfer

/-!
# Chain conditions at a successor stage

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 7.2 and its proof, p. 44.

Countable Boolean coproducts preserve Knaster, a binary coproduct of a ccc algebra and a
Knaster algebra is ccc, and finite direct products preserve ccc. Coproducts use the canonical
maps and `IsBooleanCoproduct` of Definition 2.16. Direct products use exactly Mathlib's
coordinatewise Boolean operations, as in Definition 2.6.

Part (4), transfer of ccc from a dense Boolean subalgebra, is already the proved theorem
`Paper.BooleanAlgebra.isCCC_of_dense_subalgebra` in the imported `CCCTransfer` module.
Its `IsDenseSubalgebra A` hypothesis is definitionally `IsOrderDense (A : Set C)`, so it
is exactly the assertion here, with no completeness or nontriviality assumption.
-/

universe u v w

namespace Paper

/-- Lemma 7.2(1), p. 44 of `literature/nonfree_tree_algebra_lecture.pdf`: a coproduct of
countably many nontrivial Knaster Boolean algebras is Knaster.

The factor index type can be finite or empty. The coproduct carrier is arbitrary, and
neither nontriviality of that carrier nor injectivity of its factor maps is assumed.
Both follow from the rectangle test when needed. Families in `IsKnaster` may repeat values.

Proof: Let an uncountable indexed family of positive elements of `H` be given. By Lemma
2.17 choose a positive rectangle below each element. There are only countably many finite
subsets of the countable factor index type. If each fiber of the rectangle-support map were
countable, their countable union would make the index type countable. Thus one fixed finite
support occurs at uncountably many indices; restrict to those indices. The rectangle test
shows that every supported entry is positive.

Process the finitely many supported factors in turn. The Knaster property of the current
factor supplies an uncountable subset of the current indices with pairwise positive meets
in that coordinate. Restrict to it and continue, preserving the earlier coordinate
conditions. Repetitions cause no difficulty because `IsKnaster` is stated for indexed
families without an injectivity hypothesis. Equivalently, one may retain an uncountable
fiber of a repeated value, or, if all fibers are countable, choose representatives of the
uncountably many distinct values. Families in different universes can first be restricted
to an omega-one-indexed subfamily and lifted to the factor's universe, which is the
universe convention of the existing `IsKnaster` predicate.

After all supported factors have been processed, the retained index set is uncountable.
The meet of two retained rectangles is the rectangle on the same support whose entries are
the coordinatewise meets: factor maps preserve meets, and finite meets commute. Each
entry is positive, so the rectangle test makes that meet positive. Since each rectangle
is below its original element, the corresponding original meet is positive as well.
This is the required uncountable pairwise compatible subfamily. With empty support the
rectangle is the unit, so the same argument requires no thinning by coordinates.
-/
theorem isKnaster_of_countable_coproduct {ι : Type u} [Countable ι]
    {B : ι → Type v} [∀ i, BooleanAlgebra (B i)] [∀ i, Nontrivial (B i)]
    {H : Type w} [BooleanAlgebra H]
    (inclusion : ∀ i, BoundedLatticeHom (B i) H)
    (hcoproduct : IsBooleanCoproduct B inclusion) (hB : ∀ i, IsKnaster (B i)) :
    IsKnaster H := by
  classical
  let rtest := rectangleTest inclusion hcoproduct
  intro I hI b hb
  choose F bf hrect hle using fun x : I ↦ rtest.2.2 (b x) (hb x)
  have hfix : ∃ F0 : Finset ι, ¬ {x : I | F x = F0}.Countable := by
    by_cases hex : ∃ F0 : Finset ι, ¬ {x : I | F x = F0}.Countable
    · exact hex
    · exfalso
      apply hI
      have hall : ∀ F0 : Finset ι, {x : I | F x = F0}.Countable := by
        intro F0
        by_contra h
        apply hex
        exact ⟨F0, h⟩
      have hcount : (Set.univ : Set I).Countable := by
        apply (Set.countable_iUnion hall).mono
        intro x hx
        refine Set.mem_iUnion.2 ⟨F x, ?_⟩
        exact rfl
      exact Set.countable_univ_iff.mp hcount
  obtain ⟨F0, hF0⟩ := hfix
  let S : Set I := {x | F x = F0}
  let entryRaw : ∀ x : S, ∀ j : ι, B j := fun x j ↦
    if hj : j ∈ F0 then
      bf x.1 ⟨j, by rw [x.2]; exact hj⟩
    else ⊥
  have entry_pos : ∀ (x : S) (j : ι), j ∈ F0 → entryRaw x j ≠ ⊥ := by
    intro x j hj
    dsimp [entryRaw]
    rw [dite_eq_left hj]
    have hcrit := (rtest.1 (F x.1) (bf x.1)).mp (hrect x.1)
    exact hcrit ⟨j, by rw [x.2]; exact hj⟩
  have thin : ∀ (K : Finset ι), K ⊆ F0 →
      ∃ (J : Type w) (q : J → S), ¬ Countable J ∧ Function.Injective q ∧
        ∀ (j : ι), j ∈ K →
          Pairwise (fun x y : J ↦ entryRaw (q x) j ⊓ entryRaw (q y) j ≠ ⊥) := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
        intro hsub
        refine ⟨S, (fun x ↦ x), ?_, Function.injective_id, ?_⟩
        · simpa [S] using hF0
        · intro j hj
          simp at hj
    | @insert a K ha ih =>
        intro hsub
        obtain ⟨J, q, hJ, hq, hprior⟩ := ih (fun j hj ↦ hsub (by simp [hj]))
        have haF0 : a ∈ F0 := hsub (by simp)
        let f : J → B a := fun x ↦ entryRaw (q x) a
        have hfpos : ∀ x, f x ≠ ⊥ := by
          intro x
          exact entry_pos (q x) a haF0
        obtain ⟨T, hTunc, hTpair⟩ := IsKnaster.uncountable_subfamily (hB a) f hfpos hJ
        refine ⟨T, (fun x ↦ q x.1), hTunc, ?_, ?_⟩
        · intro x y hxy
          exact Subtype.ext (hq hxy)
        · intro j hj
          have hj' : j = a ∨ j ∈ K := by simpa [Finset.mem_insert] using hj
          rcases hj' with rfl | hjK
          · intro x y hxy
            have hxy' : (x : J) ≠ (y : J) := by
              intro he
              apply hxy
              exact Subtype.ext he
            simpa [f] using hTpair x.2 y.2 hxy'
          · intro x y hxy
            apply hprior j hjK
            intro he
            apply hxy
            exact Subtype.ext he
  obtain ⟨J, q, hJ, hq, hcoord⟩ := thin F0 (by intro j hj; exact hj)
  let entry : ∀ x : S, ∀ j : F0, B j.1 := fun x j ↦
    bf x.1 ⟨j.1, by rw [x.2]; exact j.2⟩
  have hcoord' : ∀ (x y : J), x ≠ y →
      ∀ j : F0, entry (q x) j ⊓ entry (q y) j ≠ ⊥ := by
    intro x y hxy j
    have hp := (hcoord j.1 j.2) hxy
    simpa [entry, entryRaw, dite_eq_left j.2] using hp
  let rect_transport : ∀ (F G : Finset ι) (hFG : F = G)
      (c : ∀ i : F, B i.1),
      booleanRectangle inclusion G
          (fun j ↦ c ⟨j.1, hFG.symm ▸ j.2⟩) =
        booleanRectangle inclusion F c := by
    intro F G hFG c
    subst G
    rfl
  let A : Set I := (fun x : S ↦ (x : I)) '' Set.range q
  have hAunc : ¬ A.Countable := by
    intro hAc
    have hrange : (Set.range q).Countable := by
      apply Set.countable_of_injective_of_countable_image
        (s := Set.range q) (f := fun x : S ↦ (x : I))
      · intro x hx y hy hxy
        exact Subtype.ext hxy
      · exact hAc
    have hJc : Countable J := by
      apply Set.countable_univ_iff.mp
      apply Set.countable_of_injective_of_countable_image
        (s := (Set.univ : Set J)) (f := q)
      · intro x hx y hy hxy
        exact hq hxy
      · simpa only [Set.image_univ] using hrange
    exact hJ hJc
  refine ⟨A, hAunc, ?_⟩
  intro i hi j hj hij
  rcases hi with ⟨x, ⟨x', rfl⟩, rfl⟩
  rcases hj with ⟨y, ⟨y', rfl⟩, rfl⟩
  have hxy : x' ≠ y' := by
    intro he
    apply hij
    exact congrArg (fun z : S ↦ (z : I)) (congrArg q he)
  have hrectpos : booleanRectangle inclusion F0
      (fun k ↦ entry (q x') k ⊓ entry (q y') k) ≠ ⊥ :=
    (rtest.1 F0 _).2 (hcoord' x' y' hxy)
  have hrectx_eq : booleanRectangle inclusion F0 (entry (q x')) =
      booleanRectangle inclusion (F (q x').1) (bf (q x').1) := by
    simpa [entry] using rect_transport (F (q x').1) F0 (q x').2 (bf (q x').1)
  have hrecty_eq : booleanRectangle inclusion F0 (entry (q y')) =
      booleanRectangle inclusion (F (q y').1) (bf (q y').1) := by
    simpa [entry] using rect_transport (F (q y').1) F0 (q y').2 (bf (q y').1)
  have hbelowx : booleanRectangle inclusion F0
      (fun k ↦ entry (q x') k ⊓ entry (q y') k) ≤ b (q x').1 := by
    apply le_trans ?_ (hrectx_eq ▸ hle (q x').1)
    apply Finset.le_inf
    intro k hk
    have hk' : k ∈ F0.attach := Finset.mem_attach F0 k
    apply le_trans (Finset.inf_le hk')
    rw [map_inf]
    exact inf_le_left
  have hbelowy : booleanRectangle inclusion F0
      (fun k ↦ entry (q x') k ⊓ entry (q y') k) ≤ b (q y').1 := by
    apply le_trans ?_ (hrecty_eq ▸ hle (q y').1)
    apply Finset.le_inf
    intro k hk
    have hk' : k ∈ F0.attach := Finset.mem_attach F0 k
    apply le_trans (Finset.inf_le hk')
    rw [map_inf]
    exact inf_le_right
  have hxypos : b (q x').1 ⊓ b (q y').1 ≠ (⊥ : H) := by
    intro hz
    apply hrectpos
    exact bot_unique (hz ▸ le_inf hbelowx hbelowy)
  exact hxypos

/-- Lemma 7.2(2), p. 44 of `literature/nonfree_tree_algebra_lecture.pdf`: the binary
coproduct of a nontrivial ccc algebra and a nontrivial Knaster algebra is ccc.

The Boolean family names the old factor `B false = L` and the new factor `B true = G`.
This is the same two-factor convention used by `insertionFactor` in Definition 7.1.
No Knaster assumption on the old factor and no completeness assumption are imposed.

Proof: Suppose an uncountable positive pairwise disjoint set in `H` were given and index
it by its elements. By the rectangle test, choose a positive rectangle below each element.
Every support is contained in the two-element set of factors; insert the unit as the entry
of a missing factor. The rectangle is therefore `inclusion false l` meet `inclusion true g`
with both `l` and `g` positive. Pass to an omega-one-indexed subfamily if necessary to match
the factor's universe in the existing Knaster predicate.

Knaster in `B true` gives an uncountable subfamily with pairwise positive meets of the
`g` entries. There are two distinct indices in that subfamily with positive meet of their
`l` entries: if two `l` entries coincide, they already give such a pair; otherwise all
entries are distinct, and absence of a compatible pair would give an uncountable positive
antichain in `B false`, contradicting ccc. For this pair, the meet of the two rectangles
has positive entries in both factors. The rectangle test makes it positive, so the meet
of the original elements above them is positive too, contradicting disjointness.
Thus no uncountable positive antichain exists, which is `IsCCC H`.
-/
theorem isCCC_of_ccc_knaster_coproduct {B : Bool → Type v}
    [∀ i, BooleanAlgebra (B i)] [∀ i, Nontrivial (B i)]
    {H : Type w} [BooleanAlgebra H]
    (inclusion : ∀ i, BoundedLatticeHom (B i) H)
    (hcoproduct : IsBooleanCoproduct B inclusion)
    (hL : BooleanAlgebra.IsCCC (B false)) (hG : IsKnaster (B true)) :
    BooleanAlgebra.IsCCC H := by
  classical
  let rtest := rectangleTest inclusion hcoproduct
  intro s hs hpair
  by_contra hsc
  choose F bf hrect hle using fun x : s ↦
    rtest.2.2 x.1 (hs x.1 x.2)
  have hfix : ∃ F0 : Finset Bool, ¬ {x : s | F x = F0}.Countable := by
    by_cases hex : ∃ F0 : Finset Bool, ¬ {x : s | F x = F0}.Countable
    · exact hex
    · exfalso
      apply hsc
      have hall : ∀ F0 : Finset Bool, {x : s | F x = F0}.Countable := by
        intro F0
        by_contra h
        apply hex
        exact ⟨F0, h⟩
      have hcount : (Set.univ : Set s).Countable := by
        apply (Set.countable_iUnion hall).mono
        intro x hx
        refine Set.mem_iUnion.2 ⟨F x, ?_⟩
        exact rfl
      exact Set.countable_univ_iff.mp hcount |>.to_set
  obtain ⟨F0, hF0⟩ := hfix
  let S : Set s := {x | F x = F0}
  let entry : ∀ x : S, ∀ j : F0, B j.1 := fun x j ↦
    bf x.1 ⟨j.1, by rw [x.2]; exact j.2⟩
  have entry_pos : ∀ x : S, ∀ j : F0, entry x j ≠ ⊥ := by
    intro x j
    have hcrit := (rtest.1 (F x.1) (bf x.1)).mp (hrect x.1)
    exact hcrit ⟨j.1, by rw [x.2]; exact j.2⟩
  have impossible_pair : ∀ (x y : S), x ≠ y →
      (∀ j : F0, entry x j ⊓ entry y j ≠ ⊥) → False := by
    intro x y hxy hentries
    have hcombpos : booleanRectangle inclusion F0
        (fun j ↦ entry x j ⊓ entry y j) ≠ ⊥ :=
      (rtest.1 F0 _).2 hentries
    have rect_transport : ∀ (F G : Finset Bool) (hFG : F = G)
        (b : ∀ i : F, B i.1),
        booleanRectangle inclusion G
            (fun j ↦ b ⟨j.1, hFG.symm ▸ j.2⟩) =
          booleanRectangle inclusion F b := by
      intro F G hFG b
      subst G
      rfl
    have hrectx_eq : booleanRectangle inclusion F0 (entry x) =
        booleanRectangle inclusion (F x.1) (bf x.1) := by
      simpa [entry] using rect_transport (F x.1) F0 x.2 (bf x.1)
    have hrecty_eq : booleanRectangle inclusion F0 (entry y) =
        booleanRectangle inclusion (F y.1) (bf y.1) := by
      simpa [entry] using rect_transport (F y.1) F0 y.2 (bf y.1)
    have hbelowx : booleanRectangle inclusion F0
        (fun j ↦ entry x j ⊓ entry y j) ≤ (x.1 : H) := by
      apply le_trans ?_ (hrectx_eq ▸ hle x.1)
      apply Finset.le_inf
      intro j hj
      have hj' : j ∈ F0.attach := Finset.mem_attach F0 j
      apply le_trans (Finset.inf_le hj')
      rw [map_inf]
      exact inf_le_left
    have hbelowy : booleanRectangle inclusion F0
        (fun j ↦ entry x j ⊓ entry y j) ≤ (y.1 : H) := by
      apply le_trans ?_ (hrecty_eq ▸ hle y.1)
      apply Finset.le_inf
      intro j hj
      have hj' : j ∈ F0.attach := Finset.mem_attach F0 j
      apply le_trans (Finset.inf_le hj')
      rw [map_inf]
      exact inf_le_right
    have hxypos : (x.1 : H) ⊓ (y.1 : H) ≠ (⊥ : H) := by
      intro hz
      apply hcombpos
      exact bot_unique (hz ▸ le_inf hbelowx hbelowy)
    have hneH : (x.1 : H) ≠ (y.1 : H) := by
      intro he
      apply hxy
      exact Subtype.ext (Subtype.ext he)
    have hd := hpair x.1.2 y.1.2 hneH
    exact hxypos (disjoint_iff.mp hd)
  have get_pair : ∀ {J : Type w}, ¬ Countable J → ∃ x y : J, x ≠ y := by
    intro J hJ
    have : Uncountable J := ⟨hJ⟩
    exact exists_pair_ne J
  by_cases htrue : true ∈ F0
  · let g : S → B true := fun x ↦ entry x ⟨true, htrue⟩
    obtain ⟨T, hTunc, hTpair⟩ := IsKnaster.uncountable_subfamily hG g
      (fun x ↦ entry_pos x ⟨true, htrue⟩) hF0
    by_cases hfalse : false ∈ F0
    · let l : T → B false := fun x ↦ entry x.1 ⟨false, hfalse⟩
      obtain ⟨x, y, hxy, hLxy⟩ := BooleanAlgebra.IsCCC.exists_compatible_pair hL l
        (fun x ↦ entry_pos x.1 ⟨false, hfalse⟩) hTunc
      have hgxy := hTpair x.2 y.2 (by
        intro he
        apply hxy
        exact Subtype.ext he)
      apply impossible_pair x.1 y.1
      · intro he
        apply hxy
        exact Subtype.ext he
      · intro j
        cases j with
        | mk val hmem =>
          cases val with
          | false => exact hLxy
          | true => exact hgxy
    · obtain ⟨x, y, hxy⟩ := get_pair hTunc
      have hgxy := hTpair x.2 y.2 (by
        intro he
        apply hxy
        exact Subtype.ext he)
      apply impossible_pair x.1 y.1
      · intro he
        apply hxy
        exact Subtype.ext he
      · intro j
        cases j with
        | mk val hmem =>
          cases val with
          | false => exact (hfalse hmem).elim
          | true => exact hgxy
  · by_cases hfalse : false ∈ F0
    · let l : S → B false := fun x ↦ entry x ⟨false, hfalse⟩
      obtain ⟨x, y, hxy, hLxy⟩ := BooleanAlgebra.IsCCC.exists_compatible_pair hL l
        (fun x ↦ entry_pos x ⟨false, hfalse⟩) hF0
      apply impossible_pair x y hxy
      intro j
      cases j with
      | mk val hmem =>
        cases val with
        | false => exact hLxy
        | true => exact (htrue hmem).elim
    · obtain ⟨x, y, hxy⟩ := get_pair hF0
      apply impossible_pair x y hxy
      intro j
      cases j with
      | mk val hmem =>
        cases val with
        | false => exact (hfalse hmem).elim
        | true => exact (htrue hmem).elim

/-- Lemma 7.2(3), p. 44 of `literature/nonfree_tree_algebra_lecture.pdf`: a finite
dependent direct product of ccc Boolean algebras is ccc.

The product is the full type of tuples with coordinatewise operations. No nontriviality
of the factors and no nonempty-index hypothesis are required.

Proof: Suppose a positive pairwise disjoint set of tuples were uncountable and index it
injectively by its members. Each tuple has a nonzero coordinate, since otherwise it would
be the bottom tuple. Choose one such coordinate for each index. Finitely many fibers cover
all indices, so some coordinate is positive at uncountably many indices. In that fiber,
two equal coordinate values already have positive meet. If all coordinate values are
distinct and no pair has positive meet, they instead form an uncountable positive
antichain in the chosen factor, contradicting its ccc property. Thus two distinct tuples
have positive meet at that coordinate, hence positive tuple meet, contradicting their
disjointness. The original antichain is therefore countable. For an empty index type
there are no positive tuples at all; the product is the one-element Boolean algebra.
-/
theorem isCCC_finite_pi {ι : Type u} [Finite ι] {B : ι → Type v}
    [∀ i, BooleanAlgebra (B i)] (hB : ∀ i, BooleanAlgebra.IsCCC (B i)) :
    BooleanAlgebra.IsCCC (∀ i, B i) := by
  classical
  intro s hs hpair
  let choose : s → ι := fun x ↦ Classical.choose (show ∃ i, x.1 i ≠ ⊥ from by
    by_contra h
    apply hs x.1 x.2
    funext i
    exact not_ne_iff.mp (fun hi ↦ h ⟨i, hi⟩))
  have hchoose : ∀ x : s, x.1 (choose x) ≠ ⊥ := by
    intro x
    exact Classical.choose_spec (show ∃ i, x.1 i ≠ ⊥ from by
      by_contra h
      apply hs x.1 x.2
      funext i
      exact not_ne_iff.mp (fun hi ↦ h ⟨i, hi⟩))
  by_contra hsc
  have hfiber : ∃ i : ι, ¬ {x : s | choose x = i}.Countable := by
    by_contra hall
    push Not at hall
    have hsub : (Set.univ : Set s) ⊆ ⋃ i : ι, {x : s | choose x = i} := by
      intro x hx
      exact Set.mem_iUnion.2 ⟨choose x, rfl⟩
    have hcount : (Set.univ : Set s).Countable :=
      (Set.countable_iUnion hall).mono hsub
    exact hsc (Set.countable_univ_iff.mp hcount).to_set
  obtain ⟨i, hi⟩ := hfiber
  have hpos : ∀ x : {x : s // choose x = i}, x.1.1 i ≠ ⊥ := by
    intro x
    have hp := hchoose x.1
    rw [x.2] at hp
    exact hp
  obtain ⟨x, y, hxy, hmeet⟩ := (hB i).exists_compatible_pair
    (fun x : {x : s // choose x = i} ↦ x.1.1 i) hpos hi
  have hne : x.1.1 ≠ y.1.1 := by
    intro he
    apply hxy
    exact Subtype.ext (Subtype.ext he)
  have hd := hpair x.1.2 y.1.2 hne
  exact hmeet (congrFun (disjoint_iff.mp hd) i)

/-- The binary direct-product form of Lemma 7.2(3), p. 44 of
`literature/nonfree_tree_algebra_lecture.pdf`, for use with the product in Definition 7.1.

Proof: In an uncountable positive pairwise disjoint set of pairs, every pair has a nonzero
first or second coordinate. At least one of these two coordinate-positivity subsets is
uncountable, since a union of two countable sets is countable. Within that subset, two
equal coordinate values have positive meet; if all coordinate values are distinct, ccc
of the coordinate algebra forces a pair with positive meet as well. Their pair meet is
then positive, contrary to disjointness. Hence every positive antichain of pairs is
countable. A trivial factor contributes no positive values in its coordinate and does
not affect this argument; if both factors are trivial there are no positive pairs.
-/
theorem isCCC_prod {L : Type u} {G : Type v} [BooleanAlgebra L] [BooleanAlgebra G]
    (hL : BooleanAlgebra.IsCCC L) (hG : BooleanAlgebra.IsCCC G) :
    BooleanAlgebra.IsCCC (L × G) := by
  classical
  intro s hs hpair
  by_contra hsc
  let sl : Set s := {x | x.1.1 ≠ (⊥ : L)}
  let sg : Set s := {x | x.1.2 ≠ (⊥ : G)}
  have hcover : (Set.univ : Set s) ⊆ sl ∪ sg := by
    intro x hx
    by_cases hl : x.1.1 ≠ (⊥ : L)
    · exact Or.inl hl
    · apply Or.inr
      intro hg
      apply hs x.1 x.2
      exact Prod.ext (not_ne_iff.mp hl) hg
  have hsplit : ¬ sl.Countable ∨ ¬ sg.Countable := by
    by_contra hc
    push Not at hc
    have hcount : (Set.univ : Set s).Countable := (hc.1.union hc.2).mono hcover
    exact hsc (Set.countable_univ_iff.mp hcount).to_set
  rcases hsplit with hl | hg
  · obtain ⟨x, y, hxy, hmeet⟩ := hL.exists_compatible_pair
      (fun x : sl ↦ x.1.1.1) (fun x ↦ x.2) hl
    have hne : x.1.1 ≠ y.1.1 := by
      intro he
      apply hxy
      exact Subtype.ext (Subtype.ext he)
    have hd := hpair x.1.2 y.1.2 hne
    exact hmeet (congrArg Prod.fst (disjoint_iff.mp hd))
  · obtain ⟨x, y, hxy, hmeet⟩ := hG.exists_compatible_pair
      (fun x : sg ↦ x.1.1.2) (fun x ↦ x.2) hg
    have hne : x.1.1 ≠ y.1.1 := by
      intro he
      apply hxy
      exact Subtype.ext (Subtype.ext he)
    have hd := hpair x.1.2 y.1.2 hne
    exact hmeet (congrArg Prod.snd (disjoint_iff.mp hd))

end Paper
