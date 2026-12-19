import Paper.BooleanAlgebra.CompletionData
import Paper.BooleanAlgebra.CompletionTheorem
import Paper.BooleanAlgebra.CodeRepresentation
import Paper.BooleanAlgebra.DenseCCCJoins
import Paper.BooleanAlgebra.FiniteCellEquation
import Paper.BooleanAlgebra.FiniteJoinDistribution
import Paper.Codes.FiniteComponent

/-!
# Codes for a Boolean completion

Source: Lemma 7.15 (Codes for the completion), p. 53 of
`literature/nonfree_tree_algebra_lecture.pdf`.

The theorem below states the completion extension of an ordinary finite-code
representation.  The `Code.countable` constructor is the separate outer
`Sup` constructor from Definition 3.18, so no new node parameter or alphabet
symbol is introduced for an element outside the dense algebra.
-/

universe u v w x

namespace Paper

/-- A ccc Boolean algebra with an ordinary representation by finite codes has
an ordinary representation on every supplied completion, extending the old
codes along the specified dense embedding.

Source: Lemma 7.15, p. 53 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof from the source, recorded in eight steps.  (1) Work with the supplied
completion and use injectivity of its Boolean embedding to identify the old
algebra with its image; keep the original finite code assignment fixed.  (2)
For each completion element outside that image, choose a maximal pairwise
disjoint family of positive old elements below it, and independently one below
its complement.  The old ccc makes both families countable.  If the join of the
first family were strictly below the element, order density would give a
positive old element below the remainder and disjoint from every chosen member,
contradicting maximality; hence the two joins are the element and its
complement.  Enumerate both families by `Nat`, padding finite or empty ones by
zero.  (3) Keep the old code on old elements and give every new element the
countable `Code` whose ordered pair at index `n` consists of the old codes of
the two selected elements.  The existing `Code.countable` constructor is the
separate outer `Sup` form, so the old alphabet, tree and finite codes are
unchanged.

(4) For a finite tuple and a sign list, form its signed cell.  Old positions
keep their signed factors.  A positive new position selects an element from its
first list and a negative new position from its second list.  For each finite
choice of indices, take the meet of the unchanged signed old factors and the
selected old elements.  (5) Finite distributivity over the countable joins
expresses the original cell as the join of all these old finite meets; with no
new positions the only choice is the empty choice.  A join is zero exactly when
every summand is zero, and the completion embedding preserves and reflects
zero, so the cell has been reduced to old-algebra zero tests.

(6) Compare two tuples with similar completion codes.  Equality of outer
shapes identifies the same old and new positions, the same side of every
ordered pair, and the same available indices.  For each index choice, the
selected finite codes are corresponding subcodes of the original code tuples;
their ordered parameter lists, including repetitions and comparisons across
blocks, therefore have the same quantifier-free tree type.  (7) Each resulting
old meet is the value of one Boolean term on the corresponding raw old inputs:
use the fixed signs on unchanged old entries, including their old
complements, and positive signs on selected list entries.  The original
ordinary representation transfers the zero test in both directions.  Thus every
corresponding signed cell vanishes together, including the case with no new
positions.  (8) Expand any Boolean equation into the signed cells on which its
two sides differ.  The cells are disjoint and join to one, and the same cells
vanish on both tuples, so the equation holds on one tuple exactly when it holds
on the other.  This is the ordinary-representation condition.  The construction
also covers empty tuples, repeated entries, finite or empty families through
zero padding, and negative old factors complemented inside the old algebra.
-/
theorem completion_code_representation
    {L : Set (Ordinal.{u})} {I : Tree L}
    {Acode : CodeAlphabet.{v}} {B : Type w} [BooleanAlgebra B]
    (c : CodeRepresentation.Assignment I Acode B)
    (hfinite : ∀ b : B, (c b).IsFinite)
    (hordinary : CodeRepresentation.IsOrdinary c)
    (hccc : BooleanAlgebra.IsCCC B)
    (C : BooleanCompletionData.{w, x} B) :
    ∃ cHat : CodeRepresentation.Assignment I Acode C.Carrier,
      CodeRepresentation.IsOrdinary cHat ∧
        (∀ b : B, cHat (C.embedding b) = c b) := by
  classical
  let A : BooleanSubalgebra C.Carrier := (⊤ : BooleanSubalgebra B).map C.embedding
  have hA : Paper.IsDenseSubalgebra A := by
    intro z hz
    obtain ⟨_, ⟨b, rfl⟩, hpos, hle⟩ := C.orderDense z hz
    refine ⟨C.embedding b, ?_, hpos, hle⟩
    exact BooleanSubalgebra.mem_map.mpr ⟨b, by simp, rfl⟩
  let pre : A → B := fun a =>
    if ha : ∃ b : B, C.embedding b = (a : C.Carrier) then Classical.choose ha else ⊥
  have hpre_spec (a : A) : C.embedding (pre a) = (a : C.Carrier) := by
    have ha : ∃ b : B, C.embedding b = (a : C.Carrier) := by
      rcases BooleanSubalgebra.mem_map.mp a.property with ⟨b, _, hb⟩
      exact ⟨b, hb⟩
    simp only [pre, dite_eq_left ha]
    exact Classical.choose_spec ha
  have hpre_inj : Function.Injective pre := by
    intro a a' haa'
    apply Subtype.ext
    exact (hpre_spec a).symm.trans ((congrArg C.embedding haa').trans (hpre_spec a'))
  have hcccA : BooleanAlgebra.IsCCC A := by
    intro s hs hpair
    let vals : Set B := pre '' s
    have hvals_pos : ∀ b ∈ vals, b ≠ (⊥ : B) := by
      rintro b ⟨a, ha, rfl⟩ hb
      apply hs a ha
      apply Subtype.ext
      have hh := congrArg C.embedding hb
      exact (hpre_spec a).symm.trans (by simpa using hh)
    have hvals_pair : vals.PairwiseDisjoint id := by
      rintro b ⟨a, ha, rfl⟩ b' ⟨a', ha', rfl⟩ haa'
      have haa : a ≠ a' := by
        intro he
        apply haa'
        rw [he]
      have hd := hpair.disjoint_of_ne ha ha' haa
      have hd' : Disjoint (a : C.Carrier) (a' : C.Carrier) := by
        rw [disjoint_iff]
        have hh := disjoint_iff.mp hd
        have hh' := congrArg (fun z : A => (z : C.Carrier)) hh
        simpa using hh'
      change Disjoint (pre a) (pre a')
      rw [disjoint_iff]
      apply C.embedding_injective
      simp only [map_inf, map_bot, hpre_spec]
      exact disjoint_iff.mp hd'
    have hcount : vals.Countable := hccc vals hvals_pos hvals_pair
    exact Set.countable_of_injective_of_countable_image hpre_inj.injOn hcount
  have hcomplete : ∀ S : Set C.Carrier, ∃ y : C.Carrier, IsLUB S y := by
    intro S
    exact ⟨sSup S, isLUB_sSup S⟩
  have hjoin := (Paper.BooleanAlgebra.ccc_and_countable_joins_of_dense_subalgebra A hA hcccA).2 hcomplete
  let oldOf : C.Carrier → B := fun z =>
    if hz : ∃ b : B, C.embedding b = z then Classical.choose hz else ⊥
  have oldOf_spec {b : B} : oldOf (C.embedding b) = b := by
    have hz : ∃ b' : B, C.embedding b' = C.embedding b := ⟨b, rfl⟩
    simp only [oldOf, dite_eq_left hz]
    exact C.embedding_injective (Classical.choose_spec hz)
  have oldOf_mem_spec {z : C.Carrier} (hz : z ∈ (A : Set C.Carrier)) :
      C.embedding (oldOf z) = z := by
    rcases BooleanSubalgebra.mem_map.mp hz with ⟨b, _, hb⟩
    have hz' : ∃ b' : B, C.embedding b' = z := ⟨b, hb⟩
    simp only [oldOf, dite_eq_left hz']
    exact Classical.choose_spec hz'
  let aSeq : C.Carrier → ℕ → A := fun z => Classical.choose ((hjoin z).2)
  have aSeq_spec (z : C.Carrier) :
      (∀ n, (aSeq z n : C.Carrier) ≤ z) ∧
        Pairwise (fun m n ↦ Disjoint (aSeq z m : C.Carrier) (aSeq z n : C.Carrier)) ∧
        IsLUB (Set.range (fun n ↦ (aSeq z n : C.Carrier))) z := by
    exact Classical.choose_spec ((hjoin z).2)
  have aSeq_iSup (z : C.Carrier) : (⨆ n, (aSeq z n : C.Carrier)) = z := by
    exact (isLUB_iSup (f := fun n ↦ (aSeq z n : C.Carrier))).unique (aSeq_spec z).2.2
  let p : C.Carrier → ℕ → B := fun z n => oldOf (aSeq z n)
  let q : C.Carrier → ℕ → B := fun z n => oldOf (aSeq (zᶜ) n)
  have hp_embed (z : C.Carrier) (n : ℕ) : C.embedding (p z n) = (aSeq z n : C.Carrier) := by
    exact oldOf_mem_spec (aSeq z n).property
  have hq_embed (z : C.Carrier) (n : ℕ) : C.embedding (q z n) = (aSeq (zᶜ) n : C.Carrier) := by
    exact oldOf_mem_spec (aSeq (zᶜ) n).property
  have hp_iSup (z : C.Carrier) : (⨆ n, C.embedding (p z n)) = z := by
    simpa only [hp_embed] using aSeq_iSup z
  have hq_iSup (z : C.Carrier) : (⨆ n, C.embedding (q z n)) = zᶜ := by
    simpa only [hq_embed] using aSeq_iSup zᶜ
  have finite_code (b : B) : ∃ d : FiniteCode Acode I.Node, Code.finite d = c b := by
    cases hc : c b with
    | finite d => exact ⟨d, rfl⟩
    | countable d =>
      have hh := hfinite b
      rw [hc] at hh
      exact hh.elim
  let cfin (b : B) : FiniteCode Acode I.Node := Classical.choose (finite_code b)
  have cfin_spec (b : B) : Code.finite (cfin b) = c b := Classical.choose_spec (finite_code b)
  let cHat : CodeRepresentation.Assignment I Acode C.Carrier := fun z =>
    if hz : ∃ b : B, C.embedding b = z then
      c (oldOf z)
    else
      Code.countable { pairs := fun n => (cfin (p z n), cfin (q z n)) }
  have cHat_ext (b : B) : cHat (C.embedding b) = c b := by
    simp [cHat, oldOf_spec]
  let old (z : C.Carrier) : Prop := ∃ b : B, C.embedding b = z
  let pick (z : C.Carrier) (e : Bool) (k : Nat) : B :=
    if old z then oldOf z else if e then p z k else q z k
  let sign (z : C.Carrier) (e : Bool) : Bool := if old z then e else true
  have old_embed (z : C.Carrier) (hz : old z) : C.embedding (oldOf z) = z := by
    rcases hz with ⟨b, hb⟩
    have hz' : ∃ b' : B, C.embedding b' = z := ⟨b, hb⟩
    simp only [oldOf, dite_eq_left hz']
    exact Classical.choose_spec hz'
  have pick_code (z : C.Carrier) (e : Bool) (k : Nat) :
      c (pick z e k) = Code.finiteComponent (cHat z) (!e) k := by
    by_cases hz : old z
    · simp only [pick, ite_eq_left hz]
      change c (oldOf z) = Code.finiteComponent (if hz' : old z then c (oldOf z) else _) (!e) k
      rw [dite_eq_left hz, ← cfin_spec (oldOf z)]
      rfl
    · change c (if old z then oldOf z else if e then p z k else q z k) =
        Code.finiteComponent (if hz' : old z then c (oldOf z) else _) (!e) k
      rw [ite_eq_right hz, dite_eq_right hz]
      cases e <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ite_false, ite_true, Code.finiteComponent, cfin_spec]
  have factor (z : C.Carrier) (e : Bool) :
      (if e then z else zᶜ) =
        ⨆ k, C.embedding (if sign z e then pick z e k else (pick z e k)ᶜ) := by
    by_cases hz : old z
    · simp only [sign, ite_eq_left hz, pick]
      cases e <;> simp [map_compl', old_embed z hz]
    · simp only [sign, ite_eq_right hz, pick, ite_true]
      cases e <;> simp [hp_iSup, hq_iSup]
  have cell_expansion {n : Nat} (z : Fin n → C.Carrier) (ε : Fin n → Bool) :
      finiteSignedCell z ε =
        ⨆ g : ∀ i : Fin n, i ∈ (Finset.univ : Finset (Fin n)) → Nat,
          C.embedding (finiteSignedCell (fun i => pick (z i) (ε i) (g i (Finset.mem_univ i)))
            (fun i => sign (z i) (ε i))) := by
    unfold finiteSignedCell
    simp_rw [factor]
    rw [finset_inf_iSup_nat]
    apply iSup_congr
    intro g
    rw [map_finset_inf]
    change _ = Finset.univ.inf (fun i => C.embedding
      (if sign (z i) (ε i) = true then
        pick (z i) (ε i) (g i (Finset.mem_univ i)) else
        (pick (z i) (ε i) (g i (Finset.mem_univ i)))ᶜ))
    convert (Finset.inf_attach (Finset.univ : Finset (Fin n))
      (fun i => C.embedding (if sign (z i) (ε i) = true then
        pick (z i) (ε i) (g i (Finset.mem_univ i)) else
        (pick (z i) (ε i) (g i (Finset.mem_univ i)))ᶜ))) using 1
  refine ⟨cHat, ?_, cHat_ext⟩
  intro n x y hxy t t'
  have hold (i : Fin n) : old (x i) ↔ old (y i) := by
    have hs := hxy.1 i
    by_cases hx : old (x i) <;> by_cases hy : old (y i)
    · simp [hx, hy]
    · change (if h : old (x i) then c (oldOf (x i)) else _).shape =
        (if h : old (y i) then c (oldOf (y i)) else _).shape at hs
      rw [dite_eq_left hx, dite_eq_right hy, ← cfin_spec (oldOf (x i))] at hs
      cases hs
    · change (if h : old (x i) then c (oldOf (x i)) else _).shape =
        (if h : old (y i) then c (oldOf (y i)) else _).shape at hs
      rw [dite_eq_right hx, dite_eq_left hy, ← cfin_spec (oldOf (y i))] at hs
      cases hs
    · simp [hx, hy]
  have hsign (ε : Fin n → Bool) :
      (fun i => sign (x i) (ε i)) = (fun i => sign (y i) (ε i)) := by
    funext i
    simp only [sign]
    rw [hold i]
  have hcell (ε : Fin n → Bool) : finiteSignedCell x ε = ⊥ ↔ finiteSignedCell y ε = ⊥ := by
    rw [cell_expansion x ε, cell_expansion y ε, iSup_eq_bot, iSup_eq_bot]
    apply forall_congr'
    intro g
    have hsim := Code.finiteComponent_similar (fun i => cHat (x i)) (fun i => cHat (y i)) hxy
      (fun i => !(ε i)) (fun i => g i (Finset.mem_univ i))
    simp_rw [← pick_code] at hsim
    have ho := hordinary _ _ hsim (finiteCellTerm (fun i => sign (x i) (ε i))) .bot
    simp only [finiteCellTerm_eval, BooleanTerm.eval] at ho
    rw [hsign ε] at ho
    constructor
    · intro h
      rw [hsign ε] at h
      have hz : finiteSignedCell (fun i => pick (x i) (ε i) (g i (Finset.mem_univ i)))
          (fun i => sign (y i) (ε i)) = (⊥ : B) := C.embedding_injective (by simpa using h)
      simpa only [map_bot] using congrArg C.embedding (ho.mp hz)
    · intro h
      have hz : finiteSignedCell (fun i => pick (y i) (ε i) (g i (Finset.mem_univ i)))
          (fun i => sign (y i) (ε i)) = (⊥ : B) := C.embedding_injective (by simpa using h)
      simpa only [map_bot, hsign ε] using congrArg C.embedding (ho.mpr hz)
  rw [finiteEquation_iff_cells_zero x t t', finiteEquation_iff_cells_zero y t t']
  exact forall_congr' fun ε => imp_congr_right fun _ => hcell ε

end Paper
