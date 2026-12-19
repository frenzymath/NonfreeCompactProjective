import Paper.Codes.StageDescriptionComparison
import Paper.Codes.InsertionSimilarity
import Paper.BooleanAlgebra.FiniteTerms
import Paper.BooleanAlgebra.TermSubstitution

/-! # Common expansion of mixed successor tuples

Source: the last-stage substitution and old-entry paragraphs of
Proposition 7.14, p. 52, using Definition 7.11, pp. 49–50, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.StageCodeAssignment

universe u x y

variable {F : TestFamily.{u}} {C : InsertionChain F}
  {H₀ H : Set (Ordinal.{u})}
  {hH₀ : H₀ ⊆ Set.Iio (Cardinals.lam.{u}).ord}
  {hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord}
  {A : CodeAlphabet.{x}} {ζ δ : InsertionChainIndex F} {hζδ : ζ ≤ δ}
  {initialCode : (C.stage ζ).dense → FiniteCode A (stationaryTaggedSum H₀ hH₀).Node}
  {includeNode : (stationaryTaggedSum H₀ hH₀).Node → (stationaryTaggedSum H hH).Node}
  {P : StageCodeParameters.{u, u + 1, y} C (stationaryTaggedSum H hH).Node}

/-- An explicit common insertion term for a pair of tested successor tuples.

Source: Proposition 7.14, p. 52. The record contains syntax, actual inputs,
code similarity and value equations only. It asserts no transfer of Boolean
equations. The piece block includes one occurrence for each new slot, so
repeated piece labels retain their positions.
-/
structure PairedSuccessorExpansion
    (assignment : StageCodeAssignment C P A includeNode ζ δ hζδ initialCode)
    (α κ : F.Index) (hζα : ζ ≤ (α : InsertionChainIndex F))
    (hαδ : InsertionChainIndex.succ F α ≤ δ)
    (hζκ : ζ ≤ (κ : InsertionChainIndex F))
    (hκδ : InsertionChainIndex.succ F κ ≤ δ)
    {n : ℕ}
    (a : Fin n → (C.stage (InsertionChainIndex.succ F α)).dense)
    (b : Fin n → (C.stage (InsertionChainIndex.succ F κ)).dense)
    (t : FiniteBooleanTerm n) where
  /-- Number of old slots after substitution. -/
  oldCount : ℕ
  /-- Number of generator slots after substitution. -/
  newCount : ℕ
  /-- The same expanded syntax on the two sides. -/
  term : BooleanTerm (Fin oldCount ⊕ Fin newCount)
  /-- First predecessor tuple. -/
  old : Fin oldCount → (C.stage (α : InsertionChainIndex F)).dense
  /-- Second predecessor tuple. -/
  old' : Fin oldCount → (C.stage (κ : InsertionChainIndex F)).dense
  /-- Actual piece labels in the first insertion. -/
  label : Fin newCount → (C.successor α).parameters.labels
  /-- Actual piece labels in the second insertion. -/
  label' : Fin newCount → (C.successor κ).parameters.labels
  /-- Shared ordered copy labels. -/
  copy : Fin newCount → ℕ
  /-- First generator names. -/
  node : Fin newCount → P.Node α
  /-- Second generator names. -/
  node' : Fin newCount → P.Node κ
  /-- The recorded natural-number labels match slot by slot. -/
  label_eq : ∀ j, (label j).val = (label' j).val
  /-- All old inputs and all used pieces retain their joint similarity. -/
  old_similar : CodeTupleSimilarFin
    (fun i ↦ Code.finite (assignment.code (α : InsertionChainIndex F)
      hζα ((Order.le_succ _).trans hαδ)
      (Fin.append old (fun j ↦ P.pieceDense α (label j)) i)))
    (fun i ↦ Code.finite (assignment.code (κ : InsertionChainIndex F)
      hζκ ((Order.le_succ _).trans hκδ)
      (Fin.append old' (fun j ↦ P.pieceDense κ (label' j)) i)))
  /-- The joint tagged generator types also match. -/
  node_types : Tree.qftp (fun j ↦ P.taggedNode α (node j)) =
    Tree.qftp (fun j ↦ P.taggedNode κ (node' j))
  /-- Substitution evaluates to the original first tested value. -/
  value_eq : (StageCodeDescription.mk oldCount newCount term old label copy node).value =
    (t.eval a).val
  /-- Substitution evaluates to the original second tested value. -/
  value_eq' : (StageCodeDescription.mk oldCount newCount term old' label' copy node').value =
    (t.eval b).val

/-- Similar successor tuples with a common old/new partition admit an
explicit common insertion expansion.

Source: Proposition 7.14, p. 52, first two paragraphs of the induction step,
using Definition 7.11, pp. 49–50, and Lemma 3.8, p. 14.

Proof: choose predecessor preimages at the old slots. At every other slot
choose the assignment's recorded description. The common partition permits
the same branch on both sides. Retention identifies the codes of old inputs
with the given successor codes. The successor-code equations identify each
new code with its insertion application. Equality of outer symbols recovers
equal old/new arities, the Boolean term and the ordered natural piece/copy
pairs. Transport the second description along these syntax equalities.
Concatenate the old inputs of all descriptions and the retained preimages;
concatenate the new generator inputs in the same slot order. Substitute each
description term, renamed into these common concatenated blocks, into `t`.
For a retained slot substitute its old variable. This constructs the common
term and matching labels and copies.

Append one used piece for every new slot. Each such piece occurs in its
description's sorted distinct-piece list: choose the index of its natural
label, which exists by membership in the image defining `stageCodePieces`.
The selected piece equals the original labeled piece by subtype extensionality.
For an old retained input use the original full-code address. For old inputs
and pieces in a description use the corresponding application-child address.
Prefix every parameter address with that child address, or leave it unchanged
at retained inputs. The same selections work on both sides, by the recovered
syntax. Shape injectivity and joint type restriction give `old_similar`, with
all repeated occurrences retained; invalid addresses remain root padding.
Select the new generator argument addresses to obtain `node_types` by the
same type restriction. Finally evaluation commutes with renaming and
substitution. The description-value equations and the adjacent old-map
equation identify these evaluations with the tested successor values, while
dense-subalgebra inclusion preserves the Boolean operations. This proves
both value equations and all fields of the displayed expansion record.
-/
theorem exists_paired_successor_expansion
    (assignment : StageCodeAssignment C P A includeNode ζ δ hζδ initialCode)
    (α κ : F.Index) (hζα : ζ ≤ (α : InsertionChainIndex F))
    (hαδ : InsertionChainIndex.succ F α ≤ δ)
    (hζκ : ζ ≤ (κ : InsertionChainIndex F))
    (hκδ : InsertionChainIndex.succ F κ ≤ δ)
    {n : ℕ}
    (a : Fin n → (C.stage (InsertionChainIndex.succ F α)).dense)
    (b : Fin n → (C.stage (InsertionChainIndex.succ F κ)).dense)
    (hsim : CodeTupleSimilarFin
      (fun i ↦ Code.finite (assignment.code (InsertionChainIndex.succ F α)
        (hζα.trans (Order.le_succ _)) hαδ (a i)))
      (fun i ↦ Code.finite (assignment.code (InsertionChainIndex.succ F κ)
        (hζκ.trans (Order.le_succ _)) hκδ (b i))))
    (hmatch : ∀ i, (∃ z : (C.stage (α : InsertionChainIndex F)).dense,
        C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F)) z = a i) ↔
      ∃ z : (C.stage (κ : InsertionChainIndex F)).dense,
        C.codeDenseMap (Order.le_succ (κ : InsertionChainIndex F)) z = b i)
    (t : FiniteBooleanTerm n) :
    Nonempty (PairedSuccessorExpansion assignment α κ hζα hαδ hζκ hκδ a b t) := by
  set_option backward.isDefEq.respectTransparency false in
    classical
    -- Use one finite index type for both sides of each concatenated block.
    let hOldA : ∀ i, Prop := fun i ↦ ∃ z : (C.stage (α : InsertionChainIndex F)).dense,
        C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F)) z = a i
    let hOldB : ∀ i, Prop := fun i ↦ ∃ z : (C.stage (κ : InsertionChainIndex F)).dense,
        C.codeDenseMap (Order.le_succ (κ : InsertionChainIndex F)) z = b i
    have hOldIff (i : Fin n) : hOldA i ↔ hOldB i := hmatch i
    have codeShape_eq (i : Fin n) (hi : ¬ hOldA i) (hj : ¬ hOldB i) :
        (StageCodeDescription.code (assignment.description α hζα hαδ (a i) hi)
          (assignment.code (α : InsertionChainIndex F) hζα ((Order.le_succ _).trans hαδ))).shape =
        (StageCodeDescription.code (assignment.description κ hζκ hκδ (b i) hj)
          (assignment.code (κ : InsertionChainIndex F) hζκ ((Order.le_succ _).trans hκδ))).shape := by
      rw [← assignment.successor_code α hζα hαδ (a i) hi,
        ← assignment.successor_code κ hζκ hκδ (b i) hj]
      have hs := hsim.1 i
      exact CodeShape.finite.inj hs
    have symbol_eq (i : Fin n) (hi : ¬ hOldA i) (hj : ¬ hOldB i) :
        StageCodeSymbol.insertion (A := A)
          (assignment.description α hζα hαδ (a i) hi).oldCount
          (assignment.description α hζα hαδ (a i) hi).newCount
          (assignment.description α hζα hαδ (a i) hi).term
          (assignment.description α hζα hαδ (a i) hi).pairs =
        StageCodeSymbol.insertion (A := A)
          (assignment.description κ hζκ hκδ (b i) hj).oldCount
          (assignment.description κ hζκ hκδ (b i) hj).newCount
          (assignment.description κ hζκ hκδ (b i) hj).term
          (assignment.description κ hζκ hκδ (b i) hj).pairs := by
      apply stageCodeInsertion_symbol_eq_of_shape_eq
      exact codeShape_eq i hi hj
    have data_eq (i : Fin n) (hi : ¬ hOldA i) (hj : ¬ hOldB i) :
        (assignment.description α hζα hαδ (a i) hi).oldCount =
          (assignment.description κ hζκ hκδ (b i) hj).oldCount ∧
        (assignment.description α hζα hαδ (a i) hi).newCount =
          (assignment.description κ hζκ hκδ (b i) hj).newCount ∧
        (assignment.description α hζα hαδ (a i) hi).term ≍
          (assignment.description κ hζκ hκδ (b i) hj).term ∧
        (assignment.description α hζα hαδ (a i) hi).pairs ≍
          (assignment.description κ hζκ hκδ (b i) hj).pairs := by
      exact StageCodeSymbol.insertion.inj (symbol_eq i hi hj)
    let emptyA : StageCodeDescription P α :=
      { oldCount := 0, newCount := 0, term := .top,
        old := Fin.elim0, label := Fin.elim0, copy := Fin.elim0, node := Fin.elim0 }
    let emptyB : StageCodeDescription P κ :=
      { oldCount := 0, newCount := 0, term := .top,
        old := Fin.elim0, label := Fin.elim0, copy := Fin.elim0, node := Fin.elim0 }
    let descA : ∀ i, StageCodeDescription P α := fun i ↦
      if h : hOldA i then emptyA else assignment.description α hζα hαδ (a i) h
    let descB : ∀ i, StageCodeDescription P κ := fun i ↦
      if h : hOldB i then emptyB else assignment.description κ hζκ hκδ (b i) h
    let rA : Fin n → ℕ := fun i ↦ if h : hOldA i then 0 else (descA i).oldCount
    let sA : Fin n → ℕ := fun i ↦ if h : hOldA i then 0 else (descA i).newCount
    let rB : Fin n → ℕ := fun i ↦ if h : hOldB i then 0 else (descB i).oldCount
    let sB : Fin n → ℕ := fun i ↦ if h : hOldB i then 0 else (descB i).newCount
    have hdesc_data (i : Fin n) (hi : ¬ hOldA i) :
        rA i = rB i ∧ sA i = sB i ∧
        (descA i).term ≍ (descB i).term ∧ (descA i).pairs ≍ (descB i).pairs := by
      have hj : ¬ hOldB i := fun hj ↦ hi ((hOldIff i).mpr hj)
      have hdeq := data_eq i hi hj
      have hda : descA i = assignment.description α hζα hαδ (a i) hi := by simp [descA, hi]
      have hdb : descB i = assignment.description κ hζκ hκδ (b i) hj := by simp [descB, hj]
      have hra : rA i = (assignment.description α hζα hαδ (a i) hi).oldCount := by
        simp [rA, descA, hi]
      have hrb : rB i = (assignment.description κ hζκ hκδ (b i) hj).oldCount := by
        simp [rB, descB, hj]
      have hsa : sA i = (assignment.description α hζα hαδ (a i) hi).newCount := by
        simp [sA, descA, hi]
      have hsb : sB i = (assignment.description κ hζκ hκδ (b i) hj).newCount := by
        simp [sB, descB, hj]
      rw [hda, hdb]
      rw [hra, hrb, hsa, hsb]
      exact hdeq
    have rA_eq (i : Fin n) (hi : ¬ hOldA i) :
        rA i = (assignment.description α hζα hαδ (a i) hi).oldCount := by
      simp [rA, descA, hi]
    have rB_eq (i : Fin n) (hi : ¬ hOldB i) :
        rB i = (assignment.description κ hζκ hκδ (b i) hi).oldCount := by
      simp [rB, descB, hi]
    have rA_desc_eq (i : Fin n) (hi : ¬ hOldA i) : rA i = (descA i).oldCount := by
      simp [rA, hi]
    have sA_desc_eq (i : Fin n) (hi : ¬ hOldA i) : sA i = (descA i).newCount := by
      simp [sA, hi]
    have rB_desc_eq (i : Fin n) (hi : ¬ hOldB i) : rB i = (descB i).oldCount := by
      simp [rB, hi]
    have sB_desc_eq (i : Fin n) (hi : ¬ hOldB i) : sB i = (descB i).newCount := by
      simp [sB, hi]
    -- Retained preimages and description inputs stay distinct, including repetitions.
    let OldIdx := {i : Fin n // hOldA i} ⊕ (Σ i : Fin n, Fin (rA i))
    let NewIdx := Σ i : Fin n, Fin (sA i)
    let oldEquiv : OldIdx ≃ Fin (Fintype.card OldIdx) := Fintype.equivFin OldIdx
    let newEquiv : NewIdx ≃ Fin (Fintype.card NewIdx) := Fintype.equivFin NewIdx
    let oldEmb (i : Fin n) (hi : hOldA i) : Fin (Fintype.card OldIdx) := oldEquiv (.inl ⟨i, hi⟩)
    let descOldEmb (i : Fin n) (j : Fin (rA i)) : Fin (Fintype.card OldIdx) := oldEquiv (.inr ⟨i,j⟩)
    let newEmb (i : Fin n) (j : Fin (sA i)) : Fin (Fintype.card NewIdx) := newEquiv ⟨i,j⟩
    let termI : ∀ i, BooleanTerm (Fin (Fintype.card OldIdx) ⊕ Fin (Fintype.card NewIdx)) := fun i ↦
      if hi : hOldA i then
        .symbol (Sum.inl (oldEmb i hi))
      else
        (descA i).term.relabel (Sum.map
          (fun j ↦ descOldEmb i (Fin.cast (rA_desc_eq i hi).symm j))
          (fun j ↦ newEmb i (Fin.cast (sA_desc_eq i hi).symm j)))
    let expandedTerm : BooleanTerm (Fin (Fintype.card OldIdx) ⊕ Fin (Fintype.card NewIdx)) :=
      t.substitute termI
    let oldValA : Fin (Fintype.card OldIdx) → (C.stage (α : InsertionChainIndex F)).dense := fun k ↦
      match oldEquiv.symm k with
      | .inl i => Classical.choose i.property
      | .inr ij =>
        let i := ij.1
        let j := ij.2
        have hi : ¬ hOldA i := by
          intro hh
          have : rA i = 0 := by simp [rA, hh]
          have hz : rA ij.1 = 0 := by simpa only [i] using this
          have hlt : (j : ℕ) < 0 := hz ▸ j.isLt
          exact Nat.not_lt_zero _ hlt
        (assignment.description α hζα hαδ (a i) hi).old (Fin.cast (rA_eq i hi) j)
    let oldValB : Fin (Fintype.card OldIdx) → (C.stage (κ : InsertionChainIndex F)).dense := fun k ↦
      match oldEquiv.symm k with
      | .inl i => Classical.choose ((hOldIff i.val).mp i.property)
      | .inr ij =>
        let i := ij.1
        let j := ij.2
        have hi : ¬ hOldA i := by
          intro hh
          have : rA i = 0 := by simp [rA, hh]
          have hz : rA ij.1 = 0 := by simpa only [i] using this
          have hlt : (j : ℕ) < 0 := hz ▸ j.isLt
          exact Nat.not_lt_zero _ hlt
        have hj : ¬ hOldB i := by intro hb; exact hi ((hOldIff i).mpr hb)
        have hr : rA ij.1 = rB ij.1 := by simpa only [i] using (hdesc_data ij.1 hi).1
        (assignment.description κ hζκ hκδ (b i) hj).old (Fin.cast (hr.trans (rB_eq i hj)) j)
    let labelA : Fin (Fintype.card NewIdx) → (C.successor α).parameters.labels := fun k ↦
      let ij := newEquiv.symm k
      let i := ij.1
      let j := ij.2
      have hi : ¬ hOldA i := by
        intro hh
        have hz : sA ij.1 = 0 := by simpa only [i] using (show sA i = 0 by simp [sA, hh])
        have hlt : (j : ℕ) < 0 := hz ▸ j.isLt
        exact Nat.not_lt_zero _ hlt
      (descA i).label (Fin.cast (by simpa only [i] using (sA_desc_eq ij.1 hi)) j)
    let labelB : Fin (Fintype.card NewIdx) → (C.successor κ).parameters.labels := fun k ↦
      let ij := newEquiv.symm k
      let i := ij.1
      let j := ij.2
      have hi : ¬ hOldA i := by
        intro hh
        have hz : sA ij.1 = 0 := by simpa only [i] using (show sA i = 0 by simp [sA, hh])
        have hlt : (j : ℕ) < 0 := hz ▸ j.isLt
        exact Nat.not_lt_zero _ hlt
      have hj : ¬ hOldB i := by intro hb; exact hi ((hOldIff i).mpr hb)
      have hs : sA ij.1 = sB ij.1 := by simpa only [i] using (hdesc_data ij.1 hi).2.1
      (descB i).label (Fin.cast (hs.trans (sB_desc_eq i hj)) j)
    let copyA : Fin (Fintype.card NewIdx) → ℕ := fun k ↦
      let ij := newEquiv.symm k; let i := ij.1; let j := ij.2
      have hi : ¬ hOldA i := by
        intro hh
        have hz : sA i = 0 := by simp [sA, hh]
        have hlt : (j : ℕ) < 0 := hz ▸ j.isLt
        exact Nat.not_lt_zero _ hlt
      (descA i).copy (Fin.cast (by simpa only [i] using (sA_desc_eq ij.1 hi)) j)
    let nodeA : Fin (Fintype.card NewIdx) → P.Node α := fun k ↦
      let ij := newEquiv.symm k; let i := ij.1; let j := ij.2
      have hi : ¬ hOldA i := by
        intro hh
        have hz : sA i = 0 := by simp [sA, hh]
        have hlt : (j : ℕ) < 0 := hz ▸ j.isLt
        exact Nat.not_lt_zero _ hlt
      (descA i).node (Fin.cast (by simpa only [i] using (sA_desc_eq ij.1 hi)) j)
    let nodeB : Fin (Fintype.card NewIdx) → P.Node κ := fun k ↦
      let ij := newEquiv.symm k; let i := ij.1; let j := ij.2
      have hi : ¬ hOldA i := by
        intro hh
        have hz : sA i = 0 := by simp [sA, hh]
        have hlt : (j : ℕ) < 0 := hz ▸ j.isLt
        exact Nat.not_lt_zero _ hlt
      have hj : ¬ hOldB i := by intro hb; exact hi ((hOldIff i).mpr hb)
      have hs : sA ij.1 = sB ij.1 := by simpa only [i] using (hdesc_data ij.1 hi).2.1
      (descB i).node (Fin.cast (hs.trans (sB_desc_eq i hj)) j)
    let copy : Fin (Fintype.card NewIdx) → ℕ := copyA
    let term : BooleanTerm (Fin (Fintype.card OldIdx) ⊕ Fin (Fintype.card NewIdx)) := expandedTerm
    have heq_apply_nat {m n : ℕ} {X : Type} {f : Fin m → X} {g : Fin n → X}
        (h : m = n) (hh : f ≍ g) (j : Fin m) : f j = g (Fin.cast h j) := by
      cases h
      cases hh
      rfl
    have heq_apply_shape {m n : ℕ} {X : Type x} {f : Fin m → X} {g : Fin n → X}
        (h : m = n) (hh : f ≍ g) (j : Fin m) : f j = g (Fin.cast h j) := by
      cases h
      cases hh
      rfl
    have pieces_eq {m n : ℕ} {f : Fin m → ℕ × ℕ} {g : Fin n → ℕ × ℕ}
        (h : m = n) (hh : f ≍ g) : stageCodePieces f = stageCodePieces g := by
      cases h
      exact congrArg stageCodePieces (eq_of_heq hh)
    have list_get_cast {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂)
        (i : Fin l₁.length) : l₂.get (Fin.cast (congrArg List.length h) i) = l₁.get i := by
      cases h
      rfl
    have desc_old_cast {β : F.Index} (D E : StageCodeDescription P β) (h : D = E)
        (j : Fin D.oldCount) :
        D.old j = E.old (Fin.cast (congrArg StageCodeDescription.oldCount h) j) := by
      cases h
      rfl
    let transport : ∀ {S T : InsertionStage.{u}} (h : S = T),
        BoundedLatticeHom S.Carrier T.Carrier := fun {S T} h ↦ by
      subst T
      exact BoundedLatticeHom.id _
    have transport_old {S T : InsertionStage.{u}} {β : F.Index}
        {oldMap : BoundedLatticeHom S.Carrier T.Carrier}
        (step : InsertionChainStep S T β oldMap) (z : S.Carrier) :
        transport step.stage_eq.symm ((booleanInsertion step.parameters).old z) = oldMap z := by
      have hc {S T U : InsertionStage.{u}} (h : T = U)
          (f : BoundedLatticeHom S.Carrier U.Carrier)
          (g : BoundedLatticeHom S.Carrier T.Carrier)
          (heq : g = h ▸ f) (z : S.Carrier) :
          transport h.symm (f z) = g z := by
        subst U
        subst g
        rfl
      exact hc step.stage_eq _ _ step.old_eq z
    have value_eq_eval {α : F.Index} (D : StageCodeDescription P α) :
        D.value = D.term.eval (Sum.elim
          (fun i ↦ C.embedding (Order.le_succ (α : InsertionChainIndex F)) (D.old i).val)
          (fun j ↦ transport (C.successor α).stage_eq.symm
            ((booleanInsertion (C.successor α).parameters).old
              ((C.successor α).parameters.pieces (D.label j)) ⊓
              (booleanInsertion (C.successor α).parameters).inserted
                (F.copyInclusion α (D.copy j) (P.generator α (D.node j)))))) := by
      have hc {S T : InsertionStage.{u}} (h : S = T) (z : S.Carrier) :
          (h ▸ z : T.Carrier) = (transport h) z := by
        subst T
        rfl
      rw [StageCodeDescription.value, hc, BooleanTerm.eval_hom]
      congr 1
      funext j
      cases j with
      | inl i => exact transport_old (C.successor α) _
      | inr j => rfl
    -- Every used label occurs in its description's sorted distinct-piece list.
    let pieceIndexA : ∀ k : Fin (Fintype.card NewIdx),
        Fin (stageCodePieces (descA (newEquiv.symm k).1).pairs).length := fun k ↦ by
      let ij := newEquiv.symm k
      let i := ij.1
      let j := ij.2
      have hi : ¬ hOldA i := by
        intro hh
        have hz : sA i = 0 := by simp [sA, hh]
        have hjlt : (j : ℕ) < sA i := by
          change (j : ℕ) < sA ij.1
          exact j.isLt
        have hlt : (j : ℕ) < 0 := hz ▸ hjlt
        exact Nat.not_lt_zero _ hlt
      let hj : Fin (descA i).newCount := Fin.cast (sA_desc_eq i hi) j
      have hmem : (labelA k).val ∈ stageCodePieces (descA i).pairs := by
        simp only [stageCodePieces, Finset.mem_sort, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨hj, ?_⟩
        change ((descA i).label hj).val = (labelA k).val
        dsimp [descA]
      exact ⟨List.idxOf (labelA k).val (stageCodePieces (descA i).pairs),
        List.idxOf_lt_length_of_mem hmem⟩
    have pieceIndexA_spec (k : Fin (Fintype.card NewIdx)) :
        (stageCodePieces (descA (newEquiv.symm k).1).pairs).get (pieceIndexA k) =
          (labelA k).val := by
      let ij := newEquiv.symm k
      let i := ij.1
      have hi : ¬ hOldA i := by
        intro hh
        have hz : sA i = 0 := by simp [sA, hh]
        have hjlt : (ij.2 : ℕ) < sA i := by
          change (ij.2 : ℕ) < sA ij.1
          exact ij.2.isLt
        have hlt : (ij.2 : ℕ) < 0 := hz ▸ hjlt
        exact Nat.not_lt_zero _ hlt
      have hmem : (labelA k).val ∈ stageCodePieces (descA i).pairs := by
        simp only [stageCodePieces, Finset.mem_sort, Finset.mem_image, Finset.mem_univ, true_and]
        let hj : Fin (descA i).newCount := Fin.cast (sA_desc_eq i hi) ij.2
        refine ⟨hj, ?_⟩
        change ((descA i).label hj).val = (labelA k).val
        dsimp [descA]
      exact List.idxOf_get (List.idxOf_lt_length_of_mem hmem)
    let origA : Fin n → Code (stageCodeAlphabet A) (stationaryTaggedSum H hH).Node := fun i ↦
      Code.finite (assignment.code (InsertionChainIndex.succ F α)
        (hζα.trans (Order.le_succ _)) hαδ (a i))
    let origB : Fin n → Code (stageCodeAlphabet A) (stationaryTaggedSum H hH).Node := fun i ↦
      Code.finite (assignment.code (InsertionChainIndex.succ F κ)
        (hζκ.trans (Order.le_succ _)) hκδ (b i))
    let outA : Fin (Fintype.card OldIdx + Fintype.card NewIdx) →
        Code (stageCodeAlphabet A) (stationaryTaggedSum H hH).Node := fun k ↦
      Code.finite (assignment.code (α : InsertionChainIndex F)
        hζα ((Order.le_succ _).trans hαδ)
        (Fin.append oldValA (fun j ↦ P.pieceDense α (labelA j)) k))
    let outB : Fin (Fintype.card OldIdx + Fintype.card NewIdx) →
        Code (stageCodeAlphabet A) (stationaryTaggedSum H hH).Node := fun k ↦
      Code.finite (assignment.code (κ : InsertionChainIndex F)
        hζκ ((Order.le_succ _).trans hκδ)
        (Fin.append oldValB (fun j ↦ P.pieceDense κ (labelB j)) k))
    have hmixed {m q : ℕ} {oa ob : Fin q → Code (stageCodeAlphabet A) (stationaryTaggedSum H hH).Node}
        (hh : CodeTupleSimilarFin oa ob)
        {ca cb : Fin m → Code (stageCodeAlphabet A) (stationaryTaggedSum H hH).Node}
        (sel : Fin m × CodeShape.Address → Fin q × CodeShape.Address)
        (hshape : ∀ i, (ca i).shape = (cb i).shape)
        (ha : Code.jointParameterValues ca = Code.jointParameterValues oa ∘ sel)
        (hb : Code.jointParameterValues cb = Code.jointParameterValues ob ∘ sel) :
        CodeTupleSimilarFin ca cb := by
      exact ⟨hshape, by rw [ha, hb]; exact hh.qftp_selected_parameters sel⟩
    have hnewA (i : Fin n) (j : Fin (sA i)) : ¬ hOldA i := by
      intro hh
      have hz : sA i = 0 := by simp [sA, hh]
      have hj := j.isLt
      omega
    have labelA_at (i : Fin n) (j : Fin (sA i)) :
        labelA (newEmb i j) =
          (descA i).label (Fin.cast (sA_desc_eq i (hnewA i j)) j) := by
      change (fun ij : NewIdx ↦ (descA ij.1).label
        (Fin.cast (sA_desc_eq ij.1 (hnewA ij.1 ij.2)) ij.2))
        (newEquiv.symm (newEquiv ⟨i, j⟩)) = _
      rw [Equiv.symm_apply_apply]
    have copyA_at (i : Fin n) (j : Fin (sA i)) :
        copyA (newEmb i j) =
          (descA i).copy (Fin.cast (sA_desc_eq i (hnewA i j)) j) := by
      change (fun ij : NewIdx ↦ (descA ij.1).copy
        (Fin.cast (sA_desc_eq ij.1 (hnewA ij.1 ij.2)) ij.2))
        (newEquiv.symm (newEquiv ⟨i, j⟩)) = _
      rw [Equiv.symm_apply_apply]
    have nodeA_at (i : Fin n) (j : Fin (sA i)) :
        nodeA (newEmb i j) =
          (descA i).node (Fin.cast (sA_desc_eq i (hnewA i j)) j) := by
      change (fun ij : NewIdx ↦ (descA ij.1).node
        (Fin.cast (sA_desc_eq ij.1 (hnewA ij.1 ij.2)) ij.2))
        (newEquiv.symm (newEquiv ⟨i, j⟩)) = _
      rw [Equiv.symm_apply_apply]
    have hnewB (i : Fin n) (j : Fin (sA i)) : ¬ hOldB i := by
      intro hb
      exact hnewA i j ((hOldIff i).mpr hb)
    have labelB_at (i : Fin n) (j : Fin (sA i)) :
        labelB (newEmb i j) = (descB i).label (Fin.cast
          ((hdesc_data i (hnewA i j)).2.1.trans (sB_desc_eq i (hnewB i j))) j) := by
      change (fun ij : NewIdx ↦ (descB ij.1).label (Fin.cast
        ((hdesc_data ij.1 (hnewA ij.1 ij.2)).2.1.trans
          (sB_desc_eq ij.1 (hnewB ij.1 ij.2))) ij.2))
        (newEquiv.symm (newEquiv ⟨i, j⟩)) = _
      rw [Equiv.symm_apply_apply]
    have nodeB_at (i : Fin n) (j : Fin (sA i)) :
        nodeB (newEmb i j) = (descB i).node (Fin.cast
          ((hdesc_data i (hnewA i j)).2.1.trans (sB_desc_eq i (hnewB i j))) j) := by
      change (fun ij : NewIdx ↦ (descB ij.1).node (Fin.cast
        ((hdesc_data ij.1 (hnewA ij.1 ij.2)).2.1.trans
          (sB_desc_eq ij.1 (hnewB ij.1 ij.2))) ij.2))
        (newEquiv.symm (newEquiv ⟨i, j⟩)) = _
      rw [Equiv.symm_apply_apply]
    have eval_match {r s r' s' : ℕ} {B : Type u} [BooleanAlgebra B]
        {ta : BooleanTerm (Fin r ⊕ Fin s)} {tb : BooleanTerm (Fin r' ⊕ Fin s')}
        (hr : r = r') (hs : s = s') (ht : ta ≍ tb)
        (ea : Fin r ⊕ Fin s → B) (eb : Fin r' ⊕ Fin s' → B)
        (he : ∀ j, ea j = eb (Sum.map (Fin.cast hr) (Fin.cast hs) j)) :
        ta.eval ea = tb.eval eb := by
      cases hr
      cases hs
      cases ht
      congr 1
      funext j
      simpa using he j
    have oldParam {β : F.Index} (D : StageCodeDescription P β)
        (ca : (C.stage (β : InsertionChainIndex F)).dense →
          FiniteCode (stageCodeAlphabet A) (stationaryTaggedSum H hH).Node)
        (j : Fin D.oldCount) (q : CodeShape.Address) :
        (Code.finite (D.code ca)).parameterAt (q.1, q.2.1, (1 + j.val) :: q.2.2) =
          (Code.finite (ca (D.old j))).parameterAt q := by
      let inputs := Fin.append
        (fun _ : Fin 1 ↦ FiniteCode.node (A := stageCodeAlphabet A) (P.marker β))
        (Fin.append (fun z ↦ ca (D.old z))
          (Fin.append (fun z ↦ ca (D.piece z))
            (fun z ↦ FiniteCode.node (P.taggedNode β (D.node z)))))
      simpa [StageCodeDescription.code, stageCodeInsertion, inputs] using
        FiniteCode.app_parameterAt (A := stageCodeAlphabet A)
          (.insertion D.oldCount D.newCount D.term D.pairs) inputs
          (Fin.natAdd 1 (Fin.castAdd ((stageCodePieces D.pairs).length + D.newCount) j)) q
    have pieceParam {β : F.Index} (D : StageCodeDescription P β)
        (ca : (C.stage (β : InsertionChainIndex F)).dense →
          FiniteCode (stageCodeAlphabet A) (stationaryTaggedSum H hH).Node)
        (j : Fin (stageCodePieces D.pairs).length) (q : CodeShape.Address) :
        (Code.finite (D.code ca)).parameterAt
            (q.1, q.2.1, (1 + (D.oldCount + j.val)) :: q.2.2) =
          (Code.finite (ca (D.piece j))).parameterAt q := by
      let inputs := Fin.append
        (fun _ : Fin 1 ↦ FiniteCode.node (A := stageCodeAlphabet A) (P.marker β))
        (Fin.append (fun z ↦ ca (D.old z))
          (Fin.append (fun z ↦ ca (D.piece z))
            (fun z ↦ FiniteCode.node (P.taggedNode β (D.node z)))))
      simpa [StageCodeDescription.code, stageCodeInsertion, inputs] using
        FiniteCode.app_parameterAt (A := stageCodeAlphabet A)
          (.insertion D.oldCount D.newCount D.term D.pairs) inputs
          (Fin.natAdd 1 (Fin.natAdd D.oldCount (Fin.castAdd D.newCount j))) q
    have pieceA_eq (j : Fin (Fintype.card NewIdx)) :
        (descA (newEquiv.symm j).1).piece (pieceIndexA j) = P.pieceDense α (labelA j) := by
      have hl : (descA (newEquiv.symm j).1).pieceLabel (pieceIndexA j) = labelA j := by
        apply Subtype.ext
        exact pieceIndexA_spec j
      apply Subtype.ext
      exact congrArg (C.successor α).parameters.pieces hl
    have nodeParam {β : F.Index} (D : StageCodeDescription P β)
        (ca : (C.stage (β : InsertionChainIndex F)).dense →
          FiniteCode (stageCodeAlphabet A) (stationaryTaggedSum H hH).Node)
        (j : Fin D.newCount) :
        (Code.finite (D.code ca)).parameterAt
            (0, false, [1 + (D.oldCount + ((stageCodePieces D.pairs).length + j.val))]) =
          P.taggedNode β (D.node j) := by
      let inputs := Fin.append
        (fun _ : Fin 1 ↦ FiniteCode.node (A := stageCodeAlphabet A) (P.marker β))
        (Fin.append (fun z ↦ ca (D.old z))
          (Fin.append (fun z ↦ ca (D.piece z))
            (fun z ↦ FiniteCode.node (P.taggedNode β (D.node z)))))
      have hn : (Code.finite (FiniteCode.node (A := stageCodeAlphabet A)
          (P.taggedNode β (D.node j)))).parameterAt (0, false, []) =
          P.taggedNode β (D.node j) := rfl
      simpa [StageCodeDescription.code, stageCodeInsertion, inputs, hn] using
        FiniteCode.app_parameterAt (A := stageCodeAlphabet A)
          (.insertion D.oldCount D.newCount D.term D.pairs) inputs
          (Fin.natAdd 1 (Fin.natAdd D.oldCount
            (Fin.natAdd (stageCodePieces D.pairs).length j))) (0, false, [])
    -- Select full retained codes or prefix the old/piece child address.
    let sel : (Fin (Fintype.card OldIdx + Fintype.card NewIdx) × CodeShape.Address) →
        Fin n × CodeShape.Address := fun p ↦
      Fin.addCases
        (fun k q ↦ match oldEquiv.symm k with
          | .inl i => (i.1, q)
          | .inr ij =>
            let i := ij.1
            let j := ij.2
            let hi : ¬ hOldA i := by
              intro hh
              have hz : rA i = 0 := by simp [rA, hh]
              have hz' : rA ij.1 = 0 := by simpa only [i] using hz
              have hj := j.isLt
              omega
            let d := descA i
            have hr : rA ij.1 = d.oldCount := by simpa [i, d] using (rA_desc_eq i hi)
            let child : Fin (1 + (d.oldCount + ((stageCodePieces d.pairs).length + d.newCount))) :=
              Fin.natAdd 1 (Fin.castAdd ((stageCodePieces d.pairs).length + d.newCount)
                (Fin.cast hr j))
            (i, (q.1, q.2.1, child.val :: q.2.2)))
        (fun k q ↦
          let ij := newEquiv.symm k
          let i := ij.1
          let j := ij.2
          let hi := hnewA i j
          let d := descA i
          let child : Fin (1 + (d.oldCount + ((stageCodePieces d.pairs).length + d.newCount))) :=
            Fin.natAdd 1 (Fin.natAdd d.oldCount
              (Fin.castAdd d.newCount (pieceIndexA k)))
          (i, (q.1, q.2.1, child.val :: q.2.2))) p.1 p.2
    let result : PairedSuccessorExpansion assignment α κ hζα hαδ hζκ hκδ a b t :=
      { oldCount := Fintype.card OldIdx, newCount := Fintype.card NewIdx,
        term := term, old := oldValA, old' := oldValB, label := labelA, label' := labelB,
        copy := copy, node := nodeA, node' := nodeB, label_eq := by
          intro k
          let ij := newEquiv.symm k
          let i := ij.1
          let j := ij.2
          have hi : ¬ hOldA i := by
            intro hh
            have hz : sA i = 0 := by simp [sA, hh]
            have hjlt : (j : ℕ) < sA i := by
              change (j : ℕ) < sA ij.1
              exact j.isLt
            omega
          have hj : ¬ hOldB i := by intro hb; exact hi ((hOldIff i).mpr hb)
          have hsAB : sA i = sB i := (hdesc_data i hi).2.1
          have hcount : (descA i).newCount = (descB i).newCount :=
            (sA_desc_eq i hi).symm.trans (hsAB.trans (sB_desc_eq i hj))
          let jA : Fin (descA i).newCount := Fin.cast (sA_desc_eq i hi) j
          let jB : Fin (descB i).newCount := Fin.cast (hsAB.trans (sB_desc_eq i hj)) j
          have hp := heq_apply_nat hcount (hdesc_data i hi).2.2.2 jA
          change ((descA i).label jA).val = ((descB i).label jB).val
          have hjcast : Fin.cast hcount jA = jB := by dsimp [jA, jB]
          rw [← hjcast]
          exact congrArg Prod.fst hp
        , old_similar := by
          apply hmixed hsim sel
          · intro k
            refine Fin.addCases (motive := fun k ↦ (outA k).shape = (outB k).shape) ?_ ?_ k
            · intro j
              cases hh : oldEquiv.symm j with
              | inl i =>
                have hpreA := Classical.choose_spec i.property
                have hpreB := Classical.choose_spec ((hOldIff i.val).mp i.property)
                have hca : assignment.code (InsertionChainIndex.succ F α)
                    (hζα.trans (Order.le_succ _)) hαδ (a i.val) =
                    assignment.code (α : InsertionChainIndex F) hζα
                      ((Order.le_succ _).trans hαδ) (Classical.choose i.property) := by
                  exact (congrArg (fun z ↦ assignment.code (InsertionChainIndex.succ F α)
                    (hζα.trans (Order.le_succ _)) hαδ z) hpreA.symm).trans
                    (assignment.retain α (InsertionChainIndex.succ F α)
                      hζα (Order.le_succ _) hαδ (Classical.choose i.property))
                have hcb : assignment.code (InsertionChainIndex.succ F κ)
                    (hζκ.trans (Order.le_succ _)) hκδ (b i.val) =
                    assignment.code (κ : InsertionChainIndex F) hζκ
                      ((Order.le_succ _).trans hκδ)
                      (Classical.choose ((hOldIff i.val).mp i.property)) := by
                  exact (congrArg (fun z ↦ assignment.code (InsertionChainIndex.succ F κ)
                    (hζκ.trans (Order.le_succ _)) hκδ z) hpreB.symm).trans
                    (assignment.retain κ (InsertionChainIndex.succ F κ)
                      hζκ (Order.le_succ _) hκδ
                      (Classical.choose ((hOldIff i.val).mp i.property)))
                simpa [outA, outB, oldValA, oldValB, hh, oldEquiv, Fin.append_left,
                  hca, hcb] using hsim.1 i.val
              | inr ij =>
                let i := ij.1
                let j0 := ij.2
                have hi : ¬ hOldA i := by
                  intro hh
                  have hz : rA i = 0 := by simp [rA, hh]
                  have hz' : rA ij.1 = 0 := by simpa only [i] using hz
                  have hj := j0.isLt
                  omega
                have hj : ¬ hOldB i := by intro hb; exact hi ((hOldIff i).mpr hb)
                have hparent := codeShape_eq i hi hj
                simp only [StageCodeDescription.code, stageCodeInsertion, FiniteCode.app,
                  FiniteCode.shape, FiniteCodeShape.app.injEq] at hparent
                let ja : Fin (assignment.description α hζα hαδ (a i) hi).oldCount :=
                  Fin.cast (rA_eq i hi) j0
                let hcount : (assignment.description α hζα hαδ (a i) hi).oldCount =
                    (assignment.description κ hζκ hκδ (b i) hj).oldCount := data_eq i hi hj |>.1
                let jb : Fin (assignment.description κ hζκ hκδ (b i) hj).oldCount :=
                  Fin.cast hcount ja
                have hplen : (stageCodePieces
                      (assignment.description α hζα hαδ (a i) hi).pairs).length =
                    (stageCodePieces
                      (assignment.description κ hζκ hκδ (b i) hj).pairs).length :=
                  by
                    exact congrArg List.length (pieces_eq (data_eq i hi hj).2.1
                      (data_eq i hi hj).2.2.2)
                have hidx : Fin.cast hparent.1 (Fin.natAdd 1 (Fin.castAdd
                      ((stageCodePieces (assignment.description α hζα hαδ (a i) hi).pairs).length +
                        (assignment.description α hζα hαδ (a i) hi).newCount) ja)) =
                    Fin.natAdd 1 (Fin.castAdd
                      ((stageCodePieces (assignment.description κ hζκ hκδ (b i) hj).pairs).length +
                        (assignment.description κ hζκ hκδ (b i) hj).newCount) jb) := by
                  apply Fin.ext
                  simp [Fin.cast, Fin.natAdd, Fin.castAdd, jb]
                have hc := heq_apply_shape
                  (X := FiniteCodeShape (A := stageCodeAlphabet A)) hparent.1 hparent.2.2
                  (Fin.natAdd 1 (Fin.castAdd
                    ((stageCodePieces (assignment.description α hζα hαδ (a i) hi).pairs).length +
                      (assignment.description α hζα hαδ (a i) hi).newCount) ja))
                have hchild :
                    (assignment.code (α : InsertionChainIndex F) hζα
                      ((Order.le_succ _).trans hαδ)
                      ((assignment.description α hζα hαδ (a i) hi).old ja)).shape =
                    (assignment.code (κ : InsertionChainIndex F) hζκ
                      ((Order.le_succ _).trans hκδ)
                      ((assignment.description κ hζκ hκδ (b i) hj).old jb)).shape := by
                  rw [hidx] at hc
                  simpa [StageCodeDescription.code, stageCodeInsertion, FiniteCode.app] using hc
                convert congrArg CodeShape.finite hchild using 1 <;>
                  simp [Code.shape, outA, outB, Fin.append_left, oldValA, oldValB, hh, oldEquiv,
                    i, j0, ja, jb]
            · intro j
              let ij := newEquiv.symm j
              let i := ij.1
              let j0 := ij.2
              have hi : ¬ hOldA i := hnewA i j0
              have hj : ¬ hOldB i := by intro hb; exact hi ((hOldIff i).mpr hb)
              let dA := descA ij.1
              let dB := descB ij.1
              have hnew : dA.newCount = dB.newCount :=
                (sA_desc_eq i hi).symm.trans ((hdesc_data i hi).2.1.trans (sB_desc_eq i hj))
              have hold : dA.oldCount = dB.oldCount :=
                (rA_desc_eq i hi).symm.trans ((hdesc_data i hi).1.trans (rB_desc_eq i hj))
              have hpair := (hdesc_data i hi).2.2.2
              have hpieces : stageCodePieces dA.pairs = stageCodePieces dB.pairs :=
                pieces_eq hnew hpair
              have hplen : (stageCodePieces dA.pairs).length =
                  (stageCodePieces dB.pairs).length := congrArg List.length hpieces
              let jA : Fin dA.newCount := by
                simpa [dA] using (Fin.cast (sA_desc_eq i hi) j0)
              let jB : Fin dB.newCount := by
                simpa [dB] using (Fin.cast ((hdesc_data i hi).2.1.trans (sB_desc_eq i hj)) j0)
              let qA : Fin (stageCodePieces dA.pairs).length := pieceIndexA j
              let qB : Fin (stageCodePieces dB.pairs).length := Fin.cast hplen qA
              have hget : (stageCodePieces dB.pairs).get qB =
                  (stageCodePieces dA.pairs).get qA := by
                exact list_get_cast hpieces qA
              have hlabelAB : (labelA j).val = (labelB j).val := by
                have hcast : Fin.cast hnew jA = jB := by
                  apply Fin.ext
                  rfl
                have hcore : (dA.label jA).val = (dB.label jB).val := by
                  rw [← hcast]
                  exact congrArg Prod.fst (heq_apply_nat hnew hpair jA)
                simpa [labelA, labelB, ij, i, dA, dB, jA, jB] using hcore
              have hpieceA : dA.piece qA = P.pieceDense α (labelA j) := by
                have hl : dA.pieceLabel qA = labelA j := by
                  apply Subtype.ext
                  change (stageCodePieces dA.pairs).get qA = (labelA j).val
                  simpa [dA, qA, ij] using pieceIndexA_spec j
                apply Subtype.ext
                dsimp [StageCodeDescription.piece, StageCodeDescription.pieceLabel,
                  StageCodeParameters.pieceDense]
                exact congrArg (fun z ↦ (C.successor α).parameters.pieces z) hl
              have hpieceB : dB.piece qB = P.pieceDense κ (labelB j) := by
                have hl : dB.pieceLabel qB = labelB j := by
                  apply Subtype.ext
                  change (stageCodePieces dB.pairs).get qB = (labelB j).val
                  calc
                    _ = (stageCodePieces dA.pairs).get qA := hget
                    _ = (labelA j).val := by
                      simpa [dA, qA, ij] using pieceIndexA_spec j
                    _ = (labelB j).val := hlabelAB
                apply Subtype.ext
                dsimp [StageCodeDescription.piece, StageCodeDescription.pieceLabel,
                  StageCodeParameters.pieceDense]
                exact congrArg (fun z ↦ (C.successor κ).parameters.pieces z) hl
              have hparent0 := codeShape_eq i hi hj
              have hi' : ¬ hOldA ij.1 := by simpa [i] using hi
              have hj' : ¬ hOldB ij.1 := by simpa [i] using hj
              have hparent : (dA.code (assignment.code (α : InsertionChainIndex F)
                  hζα ((Order.le_succ _).trans hαδ))).shape =
                  (dB.code (assignment.code (κ : InsertionChainIndex F)
                    hζκ ((Order.le_succ _).trans hκδ))).shape := by
                simpa [dA, dB, descA, descB, hi', hj', ij, i] using hparent0
              simp only [StageCodeDescription.code, stageCodeInsertion, FiniteCode.app,
                FiniteCode.shape, FiniteCodeShape.app.injEq] at hparent
              let childA : Fin (1 + ((descA i).oldCount +
                  ((stageCodePieces (descA i).pairs).length + (descA i).newCount))) :=
                Fin.natAdd 1 (Fin.natAdd dA.oldCount (Fin.castAdd dA.newCount qA))
              let childB : Fin (1 + ((descB i).oldCount +
                  ((stageCodePieces (descB i).pairs).length + (descB i).newCount))) :=
                Fin.natAdd 1 (Fin.natAdd dB.oldCount (Fin.castAdd dB.newCount qB))
              have hidx : Fin.cast hparent.1 childA = childB := by
                apply Fin.ext
                simp [childA, childB, Fin.cast, Fin.natAdd, Fin.castAdd, qB, hold]
              have hc := heq_apply_shape (X := FiniteCodeShape (A := stageCodeAlphabet A))
                hparent.1 hparent.2.2 childA
              rw [hidx] at hc
              have hchild :
                  (assignment.code (α : InsertionChainIndex F) hζα
                    ((Order.le_succ _).trans hαδ) (dA.piece qA)).shape =
                  (assignment.code (κ : InsertionChainIndex F) hζκ
                    ((Order.le_succ _).trans hκδ) (dB.piece qB)).shape := by
                simpa [dA, dB, childA, childB, StageCodeDescription.code,
                  stageCodeInsertion, FiniteCode.app] using hc
              convert congrArg CodeShape.finite hchild using 1 <;>
                simp [Code.shape, outA, outB, Fin.append_right, ij,
                  newEquiv, dA, dB, qA, qB, hpieceA, hpieceB]
          · funext p
            rcases p with ⟨k, q⟩
            refine Fin.addCases ?_ ?_ k
            · intro j
              cases hh : oldEquiv.symm j with
              | inl i =>
                have hpre := Classical.choose_spec i.property
                have hcode : assignment.code (InsertionChainIndex.succ F α)
                      (hζα.trans (Order.le_succ _)) hαδ (a i.val) =
                    assignment.code (α : InsertionChainIndex F) hζα
                      ((Order.le_succ _).trans hαδ) (Classical.choose i.property) := by
                  exact (congrArg (fun z ↦ assignment.code (InsertionChainIndex.succ F α)
                    (hζα.trans (Order.le_succ _)) hαδ z) hpre.symm).trans
                    (assignment.retain α (InsertionChainIndex.succ F α) hζα
                      (Order.le_succ _) hαδ (Classical.choose i.property))
                simp [Code.jointParameterValues, sel, hh, oldEquiv,
                  oldValA, hcode]
              | inr ij =>
                let i0 := ij.1
                let j0 := ij.2
                have hi : ¬ hOldA i0 := by
                  intro hi0
                  have hz : rA i0 = 0 := by simp [rA, hi0]
                  have : (j0 : ℕ) < rA i0 := j0.isLt
                  omega
                have hd := assignment.successor_code α hζα hαδ (a i0) hi
                have hcode : assignment.code (InsertionChainIndex.succ F α)
                      (hζα.trans (Order.le_succ _)) hαδ (a i0) =
                    (descA i0).code (assignment.code (α : InsertionChainIndex F)
                      hζα ((Order.le_succ _).trans hαδ)) := by
                  simpa [descA, hi] using hd
                have hr : rA i0 = (descA i0).oldCount := rA_desc_eq i0 hi
                let child : Fin ((descA i0).oldCount) := Fin.cast hr j0
                have hdesc : descA i0 = assignment.description α hζα hαδ (a i0) hi := by
                  simp [descA, hi]
                have holdval : (descA i0).old child =
                    (assignment.description α hζα hαδ (a i0) hi).old
                      (Fin.cast (rA_eq i0 hi) j0) := by
                  convert desc_old_cast (descA i0)
                    (assignment.description α hζα hαδ (a i0) hi) hdesc child using 1
                  congr 1
                have hc := oldParam (descA i0) (assignment.code (α : InsertionChainIndex F)
                  hζα ((Order.le_succ _).trans hαδ)) child q
                convert hc.symm using 1 <;>
                  simp [Code.jointParameterValues, sel, hh, oldEquiv,
                    oldValA, child, i0, j0, hdesc, holdval,
                    Fin.append_left, hcode]
            · intro j
              let ij := newEquiv.symm j
              let i0 := ij.1
              let j0 := ij.2
              have hi : ¬ hOldA i0 := hnewA i0 j0
              have hd := assignment.successor_code α hζα hαδ (a i0) hi
              have hcode : assignment.code (InsertionChainIndex.succ F α)
                    (hζα.trans (Order.le_succ _)) hαδ (a i0) =
                  (descA i0).code (assignment.code (α : InsertionChainIndex F)
                    hζα ((Order.le_succ _).trans hαδ)) := by
                simpa [descA, hi] using hd
              let child : Fin (stageCodePieces (descA i0).pairs).length := pieceIndexA j
              have hc := pieceParam (descA i0) (assignment.code (α : InsertionChainIndex F)
                hζα ((Order.le_succ _).trans hαδ)) child q
              rw [show (descA i0).piece child = P.pieceDense α (labelA j) from pieceA_eq j] at hc
              simpa [Code.jointParameterValues, outA, origA, sel, newEquiv,
                oldValA, child, i0, j0, ij, Fin.append_right, hcode] using hc.symm
          · funext p
            rcases p with ⟨k, q⟩
            refine Fin.addCases ?_ ?_ k
            · intro j
              cases hh : oldEquiv.symm j with
              | inl i =>
                have hpre := Classical.choose_spec ((hOldIff i.val).mp i.property)
                have hcode : assignment.code (InsertionChainIndex.succ F κ)
                      (hζκ.trans (Order.le_succ _)) hκδ (b i.val) =
                    assignment.code (κ : InsertionChainIndex F) hζκ
                      ((Order.le_succ _).trans hκδ)
                      (Classical.choose ((hOldIff i.val).mp i.property)) := by
                  exact (congrArg (fun z ↦ assignment.code (InsertionChainIndex.succ F κ)
                    (hζκ.trans (Order.le_succ _)) hκδ z) hpre.symm).trans
                    (assignment.retain κ (InsertionChainIndex.succ F κ) hζκ
                      (Order.le_succ _) hκδ
                      (Classical.choose ((hOldIff i.val).mp i.property)))
                simp [Code.jointParameterValues, sel, hh, oldEquiv,
                  oldValB, hcode]
              | inr ij =>
                let i0 := ij.1
                let j0 := ij.2
                have hi : ¬ hOldB i0 := by
                  intro hi0
                  have hz : rB i0 = 0 := by simp [rB, hi0]
                  have ha := (hOldIff i0).mpr hi0
                  have hza : rA i0 = 0 := by simp [rA, ha]
                  have : (j0 : ℕ) < rA i0 := j0.isLt
                  omega
                have hiA : ¬ hOldA i0 := by intro ha; exact hi ((hOldIff i0).mp ha)
                have hrAB : rA i0 = rB i0 := (hdesc_data i0 hiA).1
                let jB0 : Fin (rB i0) := Fin.cast hrAB j0
                have hd := assignment.successor_code κ hζκ hκδ (b i0) hi
                let child : Fin (assignment.description κ hζκ hκδ (b i0) hi).oldCount :=
                  Fin.cast (hrAB.trans (rB_eq i0 hi)) j0
                have hc := oldParam (assignment.description κ hζκ hκδ (b i0) hi)
                  (assignment.code (κ : InsertionChainIndex F)
                    hζκ ((Order.le_succ _).trans hκδ)) child q
                convert hc.symm using 1 <;>
                  simp [Code.jointParameterValues, sel, hh, oldEquiv,
                    oldValB, child, i0, j0, hd]
            · intro j
              let ij := newEquiv.symm j
              let i0 := ij.1
              let j0 := ij.2
              have hi : ¬ hOldB i0 := by
                intro hi0
                exact hnewA i0 j0 ((hOldIff i0).mpr hi0)
              have hd := assignment.successor_code κ hζκ hκδ (b i0) hi
              have hcode : assignment.code (InsertionChainIndex.succ F κ)
                    (hζκ.trans (Order.le_succ _)) hκδ (b i0) =
                  (descB i0).code (assignment.code (κ : InsertionChainIndex F)
                    hζκ ((Order.le_succ _).trans hκδ)) := by
                simpa [descB, hi] using hd
              have hnew : (descA i0).newCount = (descB i0).newCount := by
                exact (sA_desc_eq i0 (hnewA i0 j0)).symm.trans
                  ((hdesc_data i0 (hnewA i0 j0)).2.1.trans (sB_desc_eq i0 hi))
              have hpair := (hdesc_data i0 (hnewA i0 j0)).2.2.2
              have hpieces := pieces_eq hnew hpair
              let childA : Fin (stageCodePieces (descA i0).pairs).length := pieceIndexA j
              let childB : Fin (stageCodePieces (descB i0).pairs).length :=
                Fin.cast (congrArg List.length hpieces) childA
              have hpieceB : (descB i0).piece childB = P.pieceDense κ (labelB j) := by
                have hget := list_get_cast hpieces childA
                have hlabel : (labelA j).val = (labelB j).val := by
                  have ha := (hdesc_data i0 (hnewA i0 j0)).2.1
                  let hja : Fin (descA i0).newCount := Fin.cast (sA_desc_eq i0 (hnewA i0 j0)) j0
                  let hjb : Fin (descB i0).newCount := Fin.cast (ha.trans (sB_desc_eq i0 hi)) j0
                  have hcast : Fin.cast hnew hja = hjb := by apply Fin.ext; rfl
                  have hc : ((descA i0).label hja).val = ((descB i0).label hjb).val := by
                    rw [← hcast]
                    exact congrArg Prod.fst (heq_apply_nat hnew hpair hja)
                  simpa [labelA, labelB, ij, i0, hja, hjb] using hc
                have hl : (descB i0).pieceLabel childB = labelB j := by
                  apply Subtype.ext
                  change (stageCodePieces (descB i0).pairs).get childB = (labelB j).val
                  calc
                    _ = (stageCodePieces (descA i0).pairs).get childA := hget
                    _ = (labelA j).val := by simpa [childA, i0, ij] using pieceIndexA_spec j
                    _ = (labelB j).val := hlabel
                apply Subtype.ext
                exact congrArg (C.successor κ).parameters.pieces hl
              have hc := pieceParam (descB i0) (assignment.code (κ : InsertionChainIndex F)
                hζκ ((Order.le_succ _).trans hκδ)) childB q
              have hold : (descA i0).oldCount =
                  (assignment.description κ hζκ hκδ (b i0) hi).oldCount :=
                (rA_desc_eq i0 (hnewA i0 j0)).symm.trans
                  ((hdesc_data i0 (hnewA i0 j0)).1.trans (rB_eq i0 hi))
              dsimp [i0, ij, newEquiv] at hold
              convert hc.symm using 1 <;>
                simp [Code.jointParameterValues, sel, newEquiv,
                  oldValB, childA, childB, i0, ij, descB, hi,
                  hpieceB, hcode, hold]
        , node_types := by
            let select : Fin (Fintype.card NewIdx) → Fin n × CodeShape.Address := fun k ↦
              let ij := newEquiv.symm k
              let d := descA ij.1
              (ij.1, 0, false, [1 + (d.oldCount + ((stageCodePieces d.pairs).length + ij.2.val))])
            have hp := hsim.qftp_selected_parameters select
            have ha : (fun k ↦ P.taggedNode α (nodeA k)) =
                (fun k ↦ (origA (select k).1).parameterAt (select k).2) := by
              funext k
              let ij := newEquiv.symm k
              let i0 := ij.1
              have hi := hnewA i0 ij.2
              have hd := assignment.successor_code α hζα hαδ (a i0) hi
              have hcode : assignment.code (InsertionChainIndex.succ F α)
                    (hζα.trans (Order.le_succ _)) hαδ (a i0) =
                  (descA i0).code (assignment.code (α : InsertionChainIndex F)
                    hζα ((Order.le_succ _).trans hαδ)) := by
                simpa [descA, hi] using hd
              have hn := nodeParam (descA i0) (assignment.code (α : InsertionChainIndex F)
                hζα ((Order.le_succ _).trans hαδ)) (Fin.cast (sA_desc_eq i0 hi) ij.2)
              simpa [origA, select, hcode, nodeA, i0, ij] using hn.symm
            have hb : (fun k ↦ P.taggedNode κ (nodeB k)) =
                (fun k ↦ (origB (select k).1).parameterAt (select k).2) := by
              funext k
              let ij := newEquiv.symm k
              let i0 := ij.1
              have hiA := hnewA i0 ij.2
              have hi : ¬ hOldB i0 := by intro hb; exact hiA ((hOldIff i0).mpr hb)
              have hd := assignment.successor_code κ hζκ hκδ (b i0) hi
              have hcode : assignment.code (InsertionChainIndex.succ F κ)
                    (hζκ.trans (Order.le_succ _)) hκδ (b i0) =
                  (descB i0).code (assignment.code (κ : InsertionChainIndex F)
                    hζκ ((Order.le_succ _).trans hκδ)) := by
                simpa [descB, hi] using hd
              have hold : (descA i0).oldCount = (descB i0).oldCount :=
                (rA_desc_eq i0 hiA).symm.trans ((hdesc_data i0 hiA).1.trans (rB_desc_eq i0 hi))
              have hnew : (descA i0).newCount = (descB i0).newCount :=
                (sA_desc_eq i0 hiA).symm.trans
                  ((hdesc_data i0 hiA).2.1.trans (sB_desc_eq i0 hi))
              have hplen := congrArg List.length (pieces_eq hnew (hdesc_data i0 hiA).2.2.2)
              let jB : Fin (descB i0).newCount :=
                Fin.cast ((hdesc_data i0 hiA).2.1.trans (sB_desc_eq i0 hi)) ij.2
              have hn := nodeParam (descB i0) (assignment.code (κ : InsertionChainIndex F)
                hζκ ((Order.le_succ _).trans hκδ)) jB
              dsimp [i0, ij] at hold hplen
              simpa [origB, select, hcode, nodeB, i0, ij, jB, hold, hplen] using hn.symm
            rw [ha, hb]
            exact hp
          , value_eq := by
            rw [value_eq_eval]
            let env := Sum.elim
              (fun j ↦ C.embedding (Order.le_succ (α : InsertionChainIndex F)) (oldValA j).val)
              (fun j ↦ transport (C.successor α).stage_eq.symm
                ((booleanInsertion (C.successor α).parameters).old
                  ((C.successor α).parameters.pieces (labelA j)) ⊓
                  (booleanInsertion (C.successor α).parameters).inserted
                    (F.copyInclusion α (copy j) (P.generator α (nodeA j)))))
            change expandedTerm.eval env = (t.eval a).val
            rw [show expandedTerm = t.substitute termI from rfl, BooleanTerm.eval_substitute]
            have heval (i : Fin n) : (termI i).eval env = (a i).val := by
              by_cases hi : hOldA i
              · have hpre := congrArg Subtype.val (Classical.choose_spec hi)
                simpa [termI, hi, BooleanTerm.eval, Sum.elim, env, oldEmb, oldValA, oldEquiv,
                  InsertionChain.codeDenseMap] using hpre
              · simp only [termI, dite_eq_right hi, BooleanTerm.eval_relabel]
                have hv := value_eq_eval (descA i)
                have hd : (descA i).value = (a i).val := by
                  simpa [descA, hi] using assignment.description_value α hζα hαδ (a i) hi
                rw [← hd, hv]
                congr 1
                funext j
                cases j with
                | inl j =>
                  simp [env, Sum.elim, descOldEmb, oldValA, oldEquiv, descA, hi]
                  have hd : descA i = assignment.description α hζα hαδ (a i) hi := by simp [descA, hi]
                  have hold := desc_old_cast (descA i)
                    (assignment.description α hζα hαδ (a i) hi) hd j
                  convert congrArg (fun z ↦ C.embedding
                    (Order.le_succ (α : InsertionChainIndex F)) z.val) hold.symm using 1
                | inr j =>
                  simp only [env, Function.comp_apply, Sum.map_inr, Sum.elim_inr]
                  rw [labelA_at, show copy = copyA from rfl, copyA_at, nodeA_at]
                  simp only [Fin.cast_cast, Fin.cast_refl]
                  rfl
            rw [show (fun i ↦ (termI i).eval env) = (fun i ↦ (a i).val) from funext heval]
            exact (t.eval_hom (C.stage (InsertionChainIndex.succ F α)).dense.subtype a).symm
          , value_eq' := by
            rw [value_eq_eval]
            let env := Sum.elim
              (fun j ↦ C.embedding (Order.le_succ (κ : InsertionChainIndex F)) (oldValB j).val)
              (fun j ↦ transport (C.successor κ).stage_eq.symm
                ((booleanInsertion (C.successor κ).parameters).old
                  ((C.successor κ).parameters.pieces (labelB j)) ⊓
                  (booleanInsertion (C.successor κ).parameters).inserted
                    (F.copyInclusion κ (copy j) (P.generator κ (nodeB j)))))
            change expandedTerm.eval env = (t.eval b).val
            rw [show expandedTerm = t.substitute termI from rfl, BooleanTerm.eval_substitute]
            have heval (i : Fin n) : (termI i).eval env = (b i).val := by
              by_cases hi : hOldA i
              · have hpre := congrArg Subtype.val (Classical.choose_spec ((hOldIff i).mp hi))
                simpa [termI, hi, BooleanTerm.eval, Sum.elim, env, oldEmb, oldValB, oldEquiv,
                  InsertionChain.codeDenseMap] using hpre
              · have hj : ¬ hOldB i := by intro hb; exact hi ((hOldIff i).mpr hb)
                simp only [termI, dite_eq_right hi, BooleanTerm.eval_relabel]
                have hv := value_eq_eval (descB i)
                have hd : (descB i).value = (b i).val := by
                  simpa [descB, hj] using assignment.description_value κ hζκ hκδ (b i) hj
                rw [← hd, hv]
                have hr : (descA i).oldCount = (descB i).oldCount :=
                  (rA_desc_eq i hi).symm.trans ((hdesc_data i hi).1.trans (rB_desc_eq i hj))
                have hs : (descA i).newCount = (descB i).newCount :=
                  (sA_desc_eq i hi).symm.trans ((hdesc_data i hi).2.1.trans (sB_desc_eq i hj))
                apply eval_match hr hs (hdesc_data i hi).2.2.1
                intro j
                cases j with
                | inl j =>
                  simp [env, Sum.elim, descOldEmb, oldValB, oldEquiv]
                  have hd : descB i = assignment.description κ hζκ hκδ (b i) hj := by simp [descB, hj]
                  have hold := desc_old_cast (descB i)
                    (assignment.description κ hζκ hκδ (b i) hj) hd (Fin.cast hr j)
                  convert congrArg (fun z ↦ C.embedding
                    (Order.le_succ (κ : InsertionChainIndex F)) z.val) hold.symm using 1; congr 3
                | inr j =>
                  simp only [env, Function.comp_apply, Sum.map_inr, Sum.elim_inr]
                  rw [labelB_at, show copy = copyA from rfl, copyA_at, nodeB_at]
                  have hp := heq_apply_nat hs (hdesc_data i hi).2.2.2 j
                  have hcopy : (descA i).copy j = (descB i).copy (Fin.cast hs j) :=
                    congrArg Prod.snd hp
                  simp only [Fin.cast_cast, Fin.cast_refl]
                  simp [hcopy]
            rw [show (fun i ↦ (termI i).eval env) = (fun i ↦ (b i).val) from funext heval]
            exact (t.eval_hom (C.stage (InsertionChainIndex.succ F κ)).dense.subtype b).symm }
    exact ⟨result⟩

end Paper.StageCodeAssignment
