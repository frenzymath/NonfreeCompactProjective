import Paper.Tree.SiblingCutRecord

/-!
# A case label and a parameter padded by any default recover the optional name

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

/-- A case label and a parameter padded by any default recover the optional name.
Source: the slot-reading convention for the three cases in Lemma 4.14, p. 29.

Proof: case two has no name, while cases zero and one each have a name. Equal
case labels therefore make both options absent or both present. In the latter
case, equality of their defaulted values is equality of the present names. -/
theorem SiblingCutRecord.option_eq_of_getD_eq
    {L : Set (Ordinal.{u})} {I : Tree L} {K : Set I.Node}
    {r r' : I.Node} {c : Fin 3} {p p' : Option K} {q q' : K}
    (h : SiblingCutRecord K r c p) (h' : SiblingCutRecord K r' c p')
    (hp : p.getD q = p'.getD q') : p = p' := by
  rcases h with ⟨hc, hr, he⟩ | ⟨hc, hr, d, he, hd⟩ | ⟨hc, he, hr, hd⟩
  · rcases h' with ⟨hc', hr', he'⟩ | ⟨hc', hr', d', he', hd'⟩ | ⟨hc', he', hd'⟩
    · rw [he, he'] at hp ⊢
      exact congrArg some hp
    · rw [he, he'] at hp ⊢
      exact congrArg some hp
    · omega
  · rcases h' with ⟨hc', hr', he'⟩ | ⟨hc', hr', d', he', hd'⟩ | ⟨hc', he', hd'⟩
    · rw [he, he'] at hp ⊢
      exact congrArg some hp
    · rw [he, he'] at hp ⊢
      exact congrArg some hp
    · omega
  · rcases h' with ⟨hc', hr', he'⟩ | ⟨hc', hr', d', he', hd'⟩ | ⟨hc', he', hd'⟩
    · omega
    · omega
    · exact he.trans he'.symm

end Paper.Tree
