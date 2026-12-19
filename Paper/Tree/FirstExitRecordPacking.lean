import Paper.Tree.FirstExitMixedRecovery
import Paper.Tree.SiblingCutRecordExists
import Paper.Tree.SiblingRecordOptionRecovery
import Mathlib.Tactic.FinCases

/-!
# For a restriction-closed set containing the root, a first-exit record has

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

/-- For a restriction-closed set containing the root, a first-exit record has
three case labels and at most 3k+3 cut-node parameters, and determines all mixed
primitive tests once the starting length and exit level are fixed.
Source: Lemma 4.14, pp. 29–30, with a fixed-length padding of the source list.

Proof: choose the three sibling records at each exit; first-exit shape guarantees
that the exit nodes are finite of length k+1. List the k earlier restrictions
with choice zero, then those with choice one, then those with choice two, followed
by the three optional exit parameters, padding an absent parameter with the root.
There are exactly 3k+3 entries. This counting record does not need the extra q:
equality of earlier restrictions already recovers the common prefix before k.
Equality of exit levels makes the three initial blocks have equal lengths, so
list cancellation recovers all earlier names and the three padded parameters.
Equality of the case labels identifies which optional parameters are absent,
therefore recovers the optional parameters themselves. Apply the mixed-test
recovery theorem. Padding only repeats an existing cut node and changes no test. -/
theorem firstExit_mixed_record {L : Set (Ordinal.{u})} {I : Tree L}
    (K : Set I.Node) (hroot : I.root ∈ K)
    (hclosed : ∀ y ∈ K, ∀ (i : ℕ) (m : Fin 3), y.restrict i m ∈ K)
    (k : {w : I.Node // w ∉ K} → ℕ)
    (hk : ∀ w, (∃ m : Fin 3, w.val.restrict (k w) m ∉ K) ∧
      ∀ i < k w, ∀ m : Fin 3, w.val.restrict i m ∈ K) :
    ∃ cases : {w : I.Node // w ∉ K} → Fin 3 × Fin 3 × Fin 3,
      ∃ params : {w : I.Node // w ∉ K} → List K,
        (∀ w, (params w).length ≤ 3 * k w + 3) ∧
        ∀ w w', w.val.length = w'.val.length → k w = k w' →
          cases w = cases w' → params w = params w' →
          ∀ s : RestrictionIndex, ∀ y ∈ K, ∀ test : PrimitiveTest,
            (test.Holds (w.val.restrictionValue s) y ↔
              test.Holds (w'.val.restrictionValue s) y) ∧
            (test.Holds y (w.val.restrictionValue s) ↔
              test.Holds y (w'.val.restrictionValue s)) := by
  classical
  let O := {w : I.Node // w ∉ K}
  have hex (w : O) (m : Fin 3) :
      ∃ c : Fin 3, ∃ p : Option K, SiblingCutRecord K (w.val.restrict (k w) m) c p := by
    have hshape := firstExit_shape K hroot w.val w.property (k w) (hk w).2
    exact exists_siblingCutRecord K _ (k w) (hshape.2.2 m)
  choose c p hrec using hex
  let rootK : K := ⟨I.root, hroot⟩
  let d (w : O) (m : Fin 3) : K := (p w m).getD rootK
  let earlier (w : O) (m : Fin 3) : List K :=
    List.ofFn (fun i : Fin (k w) ↦ ⟨w.val.restrict i.val m, (hk w).2 i.val i.isLt m⟩)
  let cases (w : O) := (c w 0, c w 1, c w 2)
  let params (w : O) :=
    earlier w 0 ++ (earlier w 1 ++ (earlier w 2 ++ [d w 0, d w 1, d w 2]))
  refine ⟨cases, params, ?_, ?_⟩
  · intro w
    simp only [params, earlier, List.length_append, List.length_ofFn,
      List.length_cons, List.length_nil]
    omega
  · intro w w' hlen hkeq hc hp
    have hcases : ∀ m : Fin 3, c w m = c w' m := by
      have hh := Prod.mk.inj hc
      intro m
      fin_cases m
      · exact hh.1
      · exact (Prod.mk.inj hh.2).1
      · exact (Prod.mk.inj hh.2).2
    have helength (m m' : Fin 3) : (earlier w m).length = (earlier w' m').length := by
      simp only [earlier, List.length_ofFn, hkeq]
    have hb0 := List.append_inj hp (helength 0 0)
    have hb1 := List.append_inj hb0.2 (helength 1 1)
    have hb2 := List.append_inj hb1.2 (helength 2 2)
    have hd : ∀ m : Fin 3, d w m = d w' m := by
      have hh := List.cons.inj hb2.2
      intro m
      fin_cases m
      · exact hh.1
      · exact (List.cons.inj hh.2).1
      · exact (List.cons.inj (List.cons.inj hh.2).2).1
    have hblock : ∀ m : Fin 3, earlier w m = earlier w' m := by
      intro m
      fin_cases m
      · exact hb0.1
      · exact hb1.1
      · exact hb2.1
    have hearlier : ∀ i < k w, ∀ m : Fin 3, w.val.restrict i m = w'.val.restrict i m := by
      intro i hi m
      have hi' : i < k w' := hkeq ▸ hi
      have hh := congrArg (fun xs : List K ↦ xs[i]?) (hblock m)
      simp only [earlier, List.getElem?_ofFn, dite_eq_left hi, dite_eq_left hi'] at hh
      exact congrArg Subtype.val (Option.some.inj hh)
    have hparams : ∀ m : Fin 3, p w m = p w' m := by
      intro m
      apply SiblingCutRecord.option_eq_of_getD_eq (hrec w m)
        (hcases m ▸ hrec w' m)
      exact hd m
    apply firstExit_mixed_tests_of_records K hroot hclosed w.val w'.val w.property
      w'.property hlen (k w) (hk w) (by simpa only [hkeq] using hk w') hearlier
      (c w) (p w) (hrec w)
    intro m
    rw [hkeq, hcases m, hparams m]
    exact hrec w' m

end Paper.Tree
