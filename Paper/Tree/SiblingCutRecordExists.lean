import Paper.Tree.SiblingCutRecord
import Paper.Tree.CutOrderRecordExists
import Paper.Tree.SiblingFromTerminal

/-!
# Every positive finite node has a three-case sibling record over an arbitrary

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

/-- Every positive finite node has a three-case sibling record over an arbitrary
set of nodes. Source: Lemma 4.14, p. 29, “The record at the first exit”.

Proof: display the node as a terminal with triple list ts and final scalar a.
Let A be the set of final scalars b for which the terminal (ts,b) is a cut node.
Apply the well-order cut-record theorem to A and a. Map its optional scalar
parameter to the corresponding terminal cut node. Case zero names the original
node. In case one, scalar minimality says each larger cut sibling is the named
one or lies strictly above it. In case two, a larger cut sibling would provide
a larger member of A, contradicting the scalar case-two property. -/
theorem exists_siblingCutRecord {L : Set (Ordinal.{u})} {I : Tree L}
    (K : Set I.Node) (r : I.Node) (n : ℕ) (hr : r.length = (n + 1 : ℕ)) :
    ∃ c : Fin 3, ∃ p : Option K, SiblingCutRecord K r c p := by
  classical
  obtain ⟨ts, a, _, hra⟩ := r.terminal_of_length n hr
  let A : Set (Scalar L) := {b | ∃ h : RawNode.terminal ts b ∈ I,
    (⟨RawNode.terminal ts b, h⟩ : I.Node) ∈ K}
  let f (b : A) : K := ⟨⟨.terminal ts b.val, b.property.choose⟩, b.property.choose_spec⟩
  obtain ⟨c, p, hp⟩ := Paper.exists_cutOrderRecord A a
  refine ⟨c, p.map f, ?_⟩
  rcases hp with ⟨hc, ha, hp⟩ | ⟨hc, ha, d, hp, had, hmin⟩ | ⟨hc, hp, ha, hmax⟩
  · have hrK : r ∈ K := by
      obtain ⟨h, hh⟩ := ha
      have he : r = ⟨.terminal ts a, h⟩ := Subtype.ext hra
      exact he ▸ hh
    refine Or.inl ⟨hc, hrK, ?_⟩
    rw [hp, Option.map_some]
    congr 1
    exact Subtype.ext (Subtype.ext hra.symm)
  · have hrK : r ∉ K := by
      intro h
      apply ha
      refine ⟨hra ▸ r.property, ?_⟩
      convert h using 1
      exact Subtype.ext hra.symm
    refine Or.inr (Or.inl ⟨hc, hrK, f d, ?_, ?_, ?_⟩)
    · rw [hp, Option.map_some]
    · exact (Node.siblingLess_terminal_iff hra rfl).mpr ⟨rfl, had⟩
    · intro y hy
      obtain ⟨b, hyb, hab⟩ := r.siblingLess_from_terminal hra hy
      have hb : b ∈ A := ⟨hyb ▸ y.val.property, by
        convert y.property using 1
        exact Subtype.ext hyb.symm⟩
      rcases (hmin ⟨b, hb⟩ hab).eq_or_lt with h | h
      · left
        apply Subtype.ext
        exact Subtype.ext (hyb.trans (congrArg (RawNode.terminal ts) h.symm))
      · right
        exact (Node.siblingLess_terminal_iff rfl hyb).mpr ⟨rfl, h⟩
  · have hrK : r ∉ K := by
      intro h
      exact ha ⟨hra ▸ r.property, by
        convert h using 1
        exact Subtype.ext hra.symm⟩
    refine Or.inr (Or.inr ⟨hc, by rw [hp]; rfl, hrK, ?_⟩)
    intro y hy
    obtain ⟨b, hyb, hab⟩ := r.siblingLess_from_terminal hra hy
    apply hmax ⟨b, hyb ▸ y.val.property, ?_⟩ hab
    convert y.property using 1
    exact Subtype.ext hyb.symm

end Paper.Tree
