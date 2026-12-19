import Paper.Tree.AtomicType
import Paper.Tree.RestrictionTestData
import Paper.Tree.RestrictionComposition
import Paper.Tree.RestrictionShape

/-!
# Singleton types from primitive tests on single restrictions

Source: restriction normalization after Definition 3.6, p. 13; Proposition 3.7,
p. 14; and the atomic checks in Lemma 4.14, pp. 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

/-- Agreement on pure and mixed primitive tests of single restrictions gives equality
of singleton types over any restriction-closed set containing the root.
Source: Definition 3.6, Proposition 3.7, and Lemma 4.14, pp. 13–14 and 29–30.

Proof: relate each cut node to itself and every normalized value of `w` to the
corresponding value of `w'`. Restriction composition makes this relation closed under
restrictions, while the root and parameters relate to themselves. Induction on terms
therefore relates their evaluations. Related nodes have equal lengths by the restriction
length formula. The pure and mixed hypotheses preserve the four primitive tests;
tests on two cut nodes are unchanged. A successor test is equality with one restriction
and inequality with its input, so it is preserved too. All atomic formulas consequently
agree, and Proposition 3.7 gives equality of the quantifier-free truth records. -/
theorem qftpOver_singleton_eq_of_restriction_tests
    {L : Set (Ordinal.{u})} {I : Tree L} (K : Set I.Node)
    (hroot : I.root ∈ K)
    (hclosed : ∀ y ∈ K, ∀ (i : ℕ) (m : Fin 3), y.restrict i m ∈ K)
    (w w' : I.Node) (hlen : w.length = w'.length)
    (hpure : ∀ s t : RestrictionIndex, ∀ test : PrimitiveTest,
      test.Holds (w.restrictionValue s) (w.restrictionValue t) ↔
        test.Holds (w'.restrictionValue s) (w'.restrictionValue t))
    (hmixed : ∀ s : RestrictionIndex, ∀ y ∈ K, ∀ test : PrimitiveTest,
      (test.Holds (w.restrictionValue s) y ↔
        test.Holds (w'.restrictionValue s) y) ∧
      (test.Holds y (w.restrictionValue s) ↔
        test.Holds y (w'.restrictionValue s))) :
    qftpOver (fun _ : Unit ↦ w) K = qftpOver (fun _ : Unit ↦ w') K := by
  let R : I.Node → I.Node → Prop := fun x x' ↦
    (x = x' ∧ x ∈ K) ∨ ∃ s : RestrictionIndex,
      x = w.restrictionValue s ∧ x' = w'.restrictionValue s
  have hrestrict {x x' : I.Node} (h : R x x') (i : ℕ) (m : Fin 3) :
      R (x.restrict i m) (x'.restrict i m) := by
    rcases h with ⟨rfl, hx⟩ | ⟨s, rfl, rfl⟩
    · exact Or.inl ⟨rfl, hclosed x hx i m⟩
    · cases s with
      | none => exact Or.inr ⟨some (i, m), rfl, rfl⟩
      | some p =>
          rcases p with ⟨j, n⟩
          change R ((w.restrict j n).restrict i m) ((w'.restrict j n).restrict i m)
          rw [(restriction_composition I).1, (restriction_composition I).1]
          split
          · exact Or.inr ⟨some (i, m), rfl, rfl⟩
          · exact Or.inr ⟨some (j, n), rfl, rfl⟩
  have hlength {x x' : I.Node} (h : R x x') : x.length = x'.length := by
    rcases h with ⟨rfl, _⟩ | ⟨s, rfl, rfl⟩
    · rfl
    · cases s with
      | none => exact hlen
      | some p => simp only [Node.restrictionValue, Node.restrict_length, hlen]
  have htest {x x' y y' : I.Node} (hx : R x x') (hy : R y y')
      (test : PrimitiveTest) : test.Holds x y ↔ test.Holds x' y' := by
    rcases hx with ⟨rfl, hx⟩ | ⟨s, rfl, rfl⟩ <;>
      rcases hy with ⟨rfl, hy⟩ | ⟨t, rfl, rfl⟩
    · rfl
    · exact (hmixed t x hx test).2
    · exact (hmixed s y hy test).1
    · exact hpure s t test
  have hequal {x x' y y' : I.Node} (hx : R x x') (hy : R y y') :
      x = y ↔ x' = y' := htest hx hy .equal
  let a : Unit ⊕ K → I.Node := Sum.elim (fun _ ↦ w) Subtype.val
  let a' : Unit ⊕ K → I.Node := Sum.elim (fun _ ↦ w') Subtype.val
  have hterm (t : language.Term ((Unit ⊕ K) ⊕ Fin 0)) :
      R (t.realize (Sum.elim a default)) (t.realize (Sum.elim a' default)) := by
    induction t with
    | var z =>
        rcases z with (z | z)
        · cases z with
          | inl z => exact Or.inr ⟨none, rfl, rfl⟩
          | inr y => exact Or.inl ⟨rfl, y.property⟩
        · exact Fin.elim0 z
    | func f ts ih =>
        cases f with
        | root => exact Or.inl ⟨rfl, hroot⟩
        | restrict i m => exact hrestrict (ih 0) i m
  apply (qftpOver_eq_iff_atomic K _ _).mpr
  rintro ⟨φ, hqf⟩ hφ
  cases hφ with
  | equal t₁ t₂ => exact hequal (hterm t₁) (hterm t₂)
  | rel r ts =>
      cases r with
      | finiteLevel n => exact (hlength (hterm (ts 0))).congr_left
      | omegaLevel => exact (hlength (hterm (ts 0))).congr_left
      | initialSegment => exact htest (hterm (ts 0)) (hterm (ts 1)) .initialSegment
      | equalPrefix i => exact htest (hterm (ts 0)) (hterm (ts 1)) (.equalPrefix i)
      | siblingLess => exact htest (hterm (ts 0)) (hterm (ts 1)) .siblingLess
      | successor i m =>
          change Node.IsSuccessor i m _ _ ↔ Node.IsSuccessor i m _ _
          rw [Node.isSuccessor_iff, Node.isSuccessor_iff]
          exact and_congr (hequal (hterm (ts 0)) (hrestrict (hterm (ts 1)) i m))
            (not_congr (hequal (hterm (ts 0)) (hterm (ts 1))))

end Paper.Tree
