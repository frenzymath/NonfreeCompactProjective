import Paper.BooleanAlgebra.RelabelComposition
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Finite old and new slots in a Boolean expression

Source: Definition 2.15, p. 8, and Definition 7.11, pp. 49–50, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u v

/-- A Boolean term in two kinds of symbols uses finitely many ordered slots of each kind.

Source: Definition 2.15, p. 8, and the finite description in Definition 7.11, p. 49.
Proof: a symbol uses one slot of its kind, a constant uses no slots, complement retains
its slots, and a binary constructor concatenates the two old lists and the two new lists.
Renaming the finite slots recovers the original term. Repetitions and empty lists are allowed.
-/
theorem BooleanTerm.exists_finSum_relabel {S : Type u} {T : Type v}
    (t : BooleanTerm (S ⊕ T)) :
    ∃ (r s : ℕ) (old : Fin r → S) (new : Fin s → T)
      (q : BooleanTerm (Fin r ⊕ Fin s)), q.relabel (Sum.map old new) = t := by
  induction t with
  | symbol a =>
    cases a with
    | inl a => exact ⟨1, 0, fun _ ↦ a, Fin.elim0, .symbol (.inl 0), rfl⟩
    | inr a => exact ⟨0, 1, Fin.elim0, fun _ ↦ a, .symbol (.inr 0), rfl⟩
  | bot => exact ⟨0, 0, Fin.elim0, Fin.elim0, .bot, rfl⟩
  | top => exact ⟨0, 0, Fin.elim0, Fin.elim0, .top, rfl⟩
  | compl t ht =>
    obtain ⟨r, s, a, b, q, hq⟩ := ht
    exact ⟨r, s, a, b, .compl q, congrArg BooleanTerm.compl hq⟩
  | inf t t' ht ht' =>
    obtain ⟨r, s, a, b, q, hq⟩ := ht
    obtain ⟨r', s', a', b', q', hq'⟩ := ht'
    let left : Fin r ⊕ Fin s → Fin (r + r') ⊕ Fin (s + s') :=
      Sum.map (Fin.castAdd r') (Fin.castAdd s')
    let right : Fin r' ⊕ Fin s' → Fin (r + r') ⊕ Fin (s + s') :=
      Sum.map (Fin.natAdd r) (Fin.natAdd s)
    have hl : Sum.map (Fin.append a a') (Fin.append b b') ∘ left = Sum.map a b := by
      funext i
      cases i <;> simp [left]
    have hr : Sum.map (Fin.append a a') (Fin.append b b') ∘ right = Sum.map a' b' := by
      funext i
      cases i <;> simp [right]
    refine ⟨r + r', s + s', Fin.append a a', Fin.append b b',
      .inf (q.relabel left) (q'.relabel right), ?_⟩
    simp only [relabel, relabel_relabel, hl, hr, hq, hq']
  | sup t t' ht ht' =>
    obtain ⟨r, s, a, b, q, hq⟩ := ht
    obtain ⟨r', s', a', b', q', hq'⟩ := ht'
    let left : Fin r ⊕ Fin s → Fin (r + r') ⊕ Fin (s + s') :=
      Sum.map (Fin.castAdd r') (Fin.castAdd s')
    let right : Fin r' ⊕ Fin s' → Fin (r + r') ⊕ Fin (s + s') :=
      Sum.map (Fin.natAdd r) (Fin.natAdd s)
    have hl : Sum.map (Fin.append a a') (Fin.append b b') ∘ left = Sum.map a b := by
      funext i
      cases i <;> simp [left]
    have hr : Sum.map (Fin.append a a') (Fin.append b b') ∘ right = Sum.map a' b' := by
      funext i
      cases i <;> simp [right]
    refine ⟨r + r', s + s', Fin.append a a', Fin.append b b',
      .sup (q.relabel left) (q'.relabel right), ?_⟩
    simp only [relabel, relabel_relabel, hl, hr, hq, hq']

end Paper
