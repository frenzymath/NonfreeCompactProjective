import Paper.Tree.PrefixEntry

/-!
# Prefix equality is entrywise equality below the cutoff, including missing

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Prefix equality is entrywise equality below the cutoff, including missing
entries of shorter nodes. Source: Definition 3.5, p. 12.

Proof: applying optional list lookup to equal prefixes gives equal tagged entries;
optional-map injectivity removes the extra list-lookup wrapper. Conversely list
extensionality follows from the entry equalities below the cutoff and the common
absence of entries at every index beyond it. -/
theorem RawNode.rawPrefix_eq_iff {L : Set (Ordinal.{u})} (v w : RawNode L) (i : ℕ) :
    v.rawPrefix i = w.rawPrefix i ↔ ∀ j < i, v.entry j = w.entry j := by
  constructor
  · intro h j hj
    have he := congrArg (fun l : List (RawEntry L) ↦ l[j]?) h
    rw [getElem?_rawPrefix, getElem?_rawPrefix, ite_eq_left hj, ite_eq_left hj] at he
    exact Option.map_injective (Option.some_injective _) he
  · intro h
    apply List.ext_getElem?
    intro j
    rw [getElem?_rawPrefix, getElem?_rawPrefix]
    by_cases hj : j < i
    · rw [ite_eq_left hj, ite_eq_left hj, h j hj]
    · rw [ite_eq_right hj, ite_eq_right hj]

end Paper
