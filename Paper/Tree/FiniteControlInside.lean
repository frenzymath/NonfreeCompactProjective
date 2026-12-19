import Paper.Tree.QuantifierFreeType

/-!
# Naming the fixed first node controls its joint type

Source: the inside-node case of Lemma 4.14, page 29, and the relabeling argument in
Lemma 3.8, page 14, of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u v

/-- Equality of types over the singleton list naming `w` implies equality of joint types
with first entry `w`. Source: Lemma 4.14, page 29, inside-node case.

Proof: For each joint quantifier-free formula, replace its first slot by parameter zero
of the singleton list and send each other slot to its original tuple name. There are no
parameter names in the joint formula. Mathlib relabeling preserves quantifier-freeness
and its realization is evaluation under the composed assignment. Both composed
assignments are the desired joint assignments. Equality of the types over `[w]` gives
agreement on this relabeled formula. Extensionality over all joint formulas proves the
claim, with no finiteness, nonemptiness or distinctness assumption on the tuple names.
-/
theorem qftpOverList_singleton_controls {L : Set (Ordinal.{u})} {I : Tree L}
    {ι : Type v} (w : I.Node) (a a' : ι → I.Node)
    (h : qftpOverList a [w] = qftpOverList a' [w]) :
    qftp (Sum.elim (fun _ : Unit ↦ w) a) =
      qftp (Sum.elim (fun _ : Unit ↦ w) a') := by
  ext φ
  let names : (Unit ⊕ ι) ⊕ Empty → ι ⊕ Fin 1
    | .inl (.inl _) => .inr 0
    | .inl (.inr i) => .inl i
    | .inr e => e.elim
  let ψ : QFFormula ι (Fin 1) :=
    ⟨φ.val.relabel names, φ.property.relabel (Sum.inl ∘ names)⟩
  have hψ : ψ ∈ qftpOverList a [w] ↔ ψ ∈ qftpOverList a' [w] := by rw [h]
  change (φ.val.relabel names).Realize (Sum.elim a [w].get) ↔
    (φ.val.relabel names).Realize (Sum.elim a' [w].get) at hψ
  rw [FirstOrder.Language.Formula.realize_relabel,
    FirstOrder.Language.Formula.realize_relabel] at hψ
  have ha : Sum.elim a [w].get ∘ names =
      Sum.elim (Sum.elim (fun _ : Unit ↦ w) a) (fun e : Empty ↦ e.elim) := by
    funext x
    rcases x with ((x | x) | x)
    · cases x
      rfl
    · rfl
    · cases x
  have ha' : Sum.elim a' [w].get ∘ names =
      Sum.elim (Sum.elim (fun _ : Unit ↦ w) a') (fun e : Empty ↦ e.elim) := by
    funext x
    rcases x with ((x | x) | x)
    · cases x
      rfl
    · rfl
    · cases x
  simpa only [ha, ha', qftp, qftpWith, Set.mem_ofPred_eq] using hψ

end Paper.Tree
