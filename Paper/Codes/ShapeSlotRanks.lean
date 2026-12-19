import Paper.Order.FinitePrefix
import Paper.Codes.Similarity
import Mathlib.Data.List.Lex
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Reading-order ranks of parameter slots

Source: Definition 3.19 and the discussion after Definition 3.20, pp. 18-19,
and the proof of Lemma 4.20, p. 34, of
`literature/nonfree_tree_algebra_lecture.pdf`.
A finite path is ranked by summing the numbers of slots in preceding children.
A countable address also sums the sizes of preceding pairs and, on the right
side, the left member. Actual parameter addresses have strictly increasing
ranks in the naturals. Collapsing this order embedding fills the gaps and gives
an initial segment; it fits into every ordinal at least omega.
-/

namespace Paper.ShapeSlotRank
universe u v
open FinitePrefix
open scoped BigOperators

/-- The number of slots in a finite shape, counting repeated occurrences. -/
def fslotCount {A : CodeAlphabet.{u}} : FiniteCodeShape A → Nat
  | .slot => 1
  | .app _ inputs => ∑ i, fslotCount (inputs i)

/-- The number of preceding slots on a valid finite path; zero on invalid paths. -/
def fpathRank {A : CodeAlphabet.{u}} :
    (shape : FiniteCodeShape A) → List Nat → Nat
  | .slot, [] => 0
  | .slot, _ :: _ => 0
  | .app _ _, [] => 0
  | .app (n := n) _ inputs, i :: path =>
      if h : i < n then
        finPrefix (fun j : Fin n => fslotCount (inputs j)) ⟨i, h⟩ +
          fpathRank (inputs ⟨i, h⟩) path
      else 0

/-- The total slot count of the pairs with index strictly below `n`. -/
def cprefix {A : CodeAlphabet.{u}} (shape : CountableCodeShape A) (n : Nat) : Nat :=
  ∑ k ∈ Finset.range n, (
    fslotCount (shape.pairs k).1 + fslotCount (shape.pairs k).2)

/-- The slot count of both members of the pair at `n`. -/
def cblock {A : CodeAlphabet.{u}} (shape : CountableCodeShape A) (n : Nat) : Nat :=
  fslotCount (shape.pairs n).1 + fslotCount (shape.pairs n).2

/-- A later pair begins after every slot of an earlier pair. -/
lemma cprefix_add_block_le {A : CodeAlphabet.{u}}
    (shape : CountableCodeShape A) {n m : Nat} (h : n < m) :
    cprefix shape n + cblock shape n ≤ cprefix shape m := by
  have hsum :
      (∑ k ∈ Finset.range (n + 1), cblock shape k) ≤
        ∑ k ∈ Finset.range m, cblock shape k := by
    apply Finset.sum_le_sum_of_subset
    exact Finset.range_subset_range.mpr (Nat.succ_le_of_lt h)
  simpa [cprefix, cblock, Finset.sum_range_succ] using hsum

/-- The reading-order natural rank of a valid address; invalid addresses are ignored. -/
def acode {A : CodeAlphabet.{u}} : CodeShape A → CodeShape.Address → Nat
  | .finite shape, (n, false, path) => if n = 0 then fpathRank shape path else 0
  | .finite _, (_, true, _) => 0
  | .countable shape, (n, false, path) =>
      cprefix shape n + fpathRank (shape.pairs n).1 path
  | .countable shape, (n, true, path) =>
      cprefix shape n + fslotCount (shape.pairs n).1 +
        fpathRank (shape.pairs n).2 path

/-- Every actual finite parameter has rank strictly below the finite slot count. -/
lemma fpathRank_lt {A : CodeAlphabet.{u}} {J : Type v} :
    ∀ (shape : FiniteCodeShape A) (params : shape.ParameterList J) (path : List Nat),
      (FiniteCodeShape.parameterAt shape params path).isSome →
        fpathRank shape path < fslotCount shape := by
  intro shape
  induction shape with
  | slot =>
      intro params path h
      cases path with
      | nil => simp [fpathRank, fslotCount]
      | cons _ _ => simp [FiniteCodeShape.parameterAt] at h
  | @app n s inputs ih =>
      intro params path h
      cases path with
      | nil => simp [FiniteCodeShape.parameterAt] at h
      | cons i path =>
          by_cases hi : i < n
          · simp only [FiniteCodeShape.parameterAt, dite_eq_left hi] at h
            simp only [fpathRank, dite_eq_left hi]
            have hsub := ih ⟨i, hi⟩ (params ⟨i, hi⟩) path h
            have hsum := fin_sum_prefix_add_le
              (fun j : Fin n => fslotCount (inputs j)) ⟨i, hi⟩
            change
              finPrefix (fun j : Fin n => fslotCount (inputs j)) ⟨i, hi⟩ +
                fpathRank (inputs ⟨i, hi⟩) path <
                ∑ j : Fin n, fslotCount (inputs j)
            change finPrefix (fun j : Fin n => fslotCount (inputs j)) ⟨i, hi⟩ +
                fslotCount (inputs ⟨i, hi⟩) ≤ _ at hsum
            omega
          · simp [FiniteCodeShape.parameterAt, hi] at h

/-- The natural ranks of actual finite parameters respect path lexicographic order. -/
lemma fpathRank_strict {A : CodeAlphabet.{u}} {J : Type v} :
    ∀ (shape : FiniteCodeShape A) (params : shape.ParameterList J) (p q : List Nat),
      (FiniteCodeShape.parameterAt shape params p).isSome →
      (FiniteCodeShape.parameterAt shape params q).isSome →
      List.Lex (· < ·) p q →
      fpathRank shape p < fpathRank shape q := by
  intro shape
  induction shape with
  | slot =>
      intro params p q hp hq hrel
      cases p <;> cases q <;> simp [FiniteCodeShape.parameterAt] at hp hq hrel
  | @app n s inputs ih =>
      intro params p q hp hq hrel
      cases p with
      | nil => simp [FiniteCodeShape.parameterAt] at hp
      | cons i p =>
          cases q with
          | nil => simp [FiniteCodeShape.parameterAt] at hq
          | cons j q =>
              by_cases hi : i < n
              · by_cases hj : j < n
                · simp only [FiniteCodeShape.parameterAt, dite_eq_left hi] at hp
                  simp only [FiniteCodeShape.parameterAt, dite_eq_left hj] at hq
                  have hpi := fpathRank_lt (inputs ⟨i, hi⟩) (params ⟨i, hi⟩) p hp
                  simp only [fpathRank, dite_eq_left hi, dite_eq_left hj]
                  cases hrel with
                  | rel hij =>
                    have hpref := fin_prefix_le_prefix
                      (fun k : Fin n => fslotCount (inputs k)) ⟨i, hi⟩ ⟨j, hj⟩ hij
                    omega
                  | cons hrel =>
                    exact Nat.add_lt_add_left
                      (ih ⟨i, hi⟩ (params ⟨i, hi⟩) p q hp hq hrel) _
                · simp [FiniteCodeShape.parameterAt, hj] at hq
              · simp [FiniteCodeShape.parameterAt, hi] at hp

/-- Actual parameter addresses have increasing natural ranks in reading order. -/
lemma acode_strict {A : CodeAlphabet.{u}} {σ : CodeShape A}
    {J : Type v} (params : σ.ParameterList J) {a b : CodeShape.Address}
    (ha : (CodeShape.parameterAt σ params a).isSome)
    (hb : (CodeShape.parameterAt σ params b).isSome)
    (h : a.1 < b.1 ∨ (a.1 = b.1 ∧
      (a.2.1 = false ∧ b.2.1 = true ∨
        (a.2.1 = b.2.1 ∧ List.Lex (· < ·) a.2.2 b.2.2)))) :
    acode σ a < acode σ b := by
  cases σ with
  | finite shape =>
      rcases a with ⟨n, ba, pa⟩
      rcases b with ⟨n', bb, pb⟩
      dsimp only at h
      cases ba <;> cases bb
      · by_cases hna : n = 0
        · by_cases hnb : n' = 0
          · subst n n'
            simp only [CodeShape.parameterAt] at ha hb
            simp only [acode]
            rcases h with h | ⟨_, h⟩
            · omega
            · simp at h
              exact fpathRank_strict shape params pa pb ha hb h
          · simp [CodeShape.parameterAt, hnb] at hb
        · simp [CodeShape.parameterAt, hna] at ha
      · simp [CodeShape.parameterAt] at hb
      · simp [CodeShape.parameterAt] at ha
      · simp [CodeShape.parameterAt] at ha
  | countable shape =>
      rcases a with ⟨n, ba, pa⟩
      rcases b with ⟨n', bb, pb⟩
      dsimp only at h
      cases ba <;> cases bb
      · simp only [CodeShape.parameterAt, CountableCodeShape.parameterAt] at ha hb
        rcases h with hnn | ⟨hnn, hpath⟩
        · have hleft := fpathRank_lt (shape.pairs n).1 (params n).1 pa ha
          have hblock : fpathRank (shape.pairs n).1 pa < cblock shape n := by
            dsimp [cblock]
            omega
          have hcp := cprefix_add_block_le shape hnn
          simp only [acode]
          omega
        · have hn : n = n' := hnn
          subst n'
          simp only [acode]
          simp at hpath
          exact Nat.add_lt_add_left
            (fpathRank_strict (shape.pairs n).1 (params n).1 pa pb ha hb hpath) _
      · simp only [CodeShape.parameterAt, CountableCodeShape.parameterAt] at ha hb
        rcases h with hnn | ⟨hnn, hpath⟩
        · have hleft := fpathRank_lt (shape.pairs n).1 (params n).1 pa ha
          have hblock : fpathRank (shape.pairs n).1 pa < cblock shape n := by
            dsimp [cblock]
            omega
          have hcp := cprefix_add_block_le shape hnn
          simp only [acode]
          omega
        · subst n'
          simp only [acode]
          simp at hpath
          have hleft := fpathRank_lt (shape.pairs n).1 (params n).1 pa ha
          have hright := fpathRank_lt (shape.pairs n).2 (params n).2 pb hb
          omega
      · simp only [CodeShape.parameterAt, CountableCodeShape.parameterAt] at ha hb
        rcases h with hnn | ⟨hnn, hpath⟩
        · have hright := fpathRank_lt (shape.pairs n).2 (params n).2 pa ha
          have hblock : fslotCount (shape.pairs n).1 + fpathRank (shape.pairs n).2 pa <
              cblock shape n := by
            dsimp [cblock]
            omega
          have hcp := cprefix_add_block_le shape hnn
          simp only [acode]
          omega
        · subst n'
          simp only [acode]
          simp at hpath
      · simp only [CodeShape.parameterAt, CountableCodeShape.parameterAt] at ha hb
        rcases h with hnn | ⟨hnn, hpath⟩
        · have hright := fpathRank_lt (shape.pairs n).2 (params n).2 pa ha
          have hblock : fslotCount (shape.pairs n).1 + fpathRank (shape.pairs n).2 pa <
              cblock shape n := by
            dsimp [cblock]
            omega
          have hcp := cprefix_add_block_le shape hnn
          simp only [acode]
          omega
        · have hn : n = n' := hnn
          subst n'
          simp only [acode]
          simp at hpath
          exact Nat.add_lt_add_left
              (fpathRank_strict (shape.pairs n).2 (params n).2 pa pb ha hb hpath) _

/-- The lexicographic order of sequence number, side, and finite-tree path. -/
def AddressLex (a b : CodeShape.Address) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧
    (a.2.1 = false ∧ b.2.1 = true ∨
      (a.2.1 = b.2.1 ∧ List.Lex (· < ·) a.2.2 b.2.2)))

/-- Every two canonical addresses are equal or comparable in reading order. -/
lemma addressLex_trichotomy (a b : CodeShape.Address) :
    AddressLex a b ∨ a = b ∨ AddressLex b a := by
  rcases a with ⟨n, ba, pa⟩
  rcases b with ⟨m, bb, pb⟩
  rcases lt_trichotomy n m with h | rfl | h
  · exact Or.inl (Or.inl h)
  · by_cases hba : ba = bb
    · subst bb
      rcases trichotomous_of (List.Lex (· < ·)) pa pb with hp | rfl | hp
      · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨rfl, hp⟩⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, hp⟩⟩))
    · cases ba <;> cases bb <;> simp_all [AddressLex]
  · exact Or.inr (Or.inr (Or.inl h))

/-- Any set of actual parameter addresses has order type at most omega. Its
order embedding in an ordinal at least omega can be chosen with initial range.
Source: the address enumeration in the proof of paper Lemma 4.20. The proof
ranks a slot by the number of slots in preceding finite subtrees, collapses the
resulting embedding in the naturals, and composes with the ordinal inclusion. -/
theorem exists_initialSlotIndex {A : CodeAlphabet.{u}} {J : Type v}
    (σ : CodeShape A) (params : σ.ParameterList J) (valid : CodeShape.Address → Prop)
    (hvalid : ∀ a, valid a → (CodeShape.parameterAt σ params a).isSome)
    (o : Ordinal.{u}) (ho : Ordinal.omega0 ≤ o) :
    ∃ e : {a // valid a} → o.ToType,
      Function.Injective e ∧
      (∀ {a b}, AddressLex a.1 b.1 → e a < e b) ∧
      (∀ {i j}, i < j → j ∈ Set.range e → i ∈ Set.range e) := by
  have hstrict {a b : {a // valid a}} (h : AddressLex a.1 b.1) :
      acode σ a.1 < acode σ b.1 :=
    acode_strict params (hvalid a.1 a.2) (hvalid b.1 b.2) h
  have hinj : Function.Injective (fun a : {a // valid a} => acode σ a.1) := by
    intro a b hab
    rcases addressLex_trichotomy a.1 b.1 with h | h | h
    · exact ((Nat.ne_of_lt (hstrict h)) hab).elim
    · exact Subtype.ext h
    · exact ((Nat.ne_of_lt (hstrict h)) hab.symm).elim
  let rank : (fun a b : {a // valid a} => AddressLex a.1 b.1) ↪r
      (fun i j : Nat => i < j) :=
    { toEmbedding := ⟨fun a => acode σ a.1, hinj⟩
      map_rel_iff' := by
        intro a b
        constructor
        · intro hab
          rcases addressLex_trichotomy a.1 b.1 with h | h | h
          · exact h
          · exact (Nat.ne_of_lt hab (congrArg (acode σ) h)).elim
          · exact (Nat.not_lt_of_ge (Nat.le_of_lt (hstrict h)) hab).elim
        · exact hstrict }
  have hem : Nonempty (InitialSeg (fun i j : Nat => i < j)
      (fun i j : o.ToType => i < j)) := by
    apply Ordinal.lift_type_le.{0, u, 0}.mp
    simpa only [Ordinal.type_nat_lt, Ordinal.type_toType, Ordinal.lift_omega0,
      Ordinal.lift_id, Ordinal.lift_id'] using ho
  let e := rank.collapse.trans (Classical.choice hem)
  refine ⟨e, e.injective, ?_, ?_⟩
  · intro a b hab
    exact e.map_rel_iff'.mpr hab
  · intro i j hij hj
    obtain ⟨a, rfl⟩ := hj
    exact e.mem_range_of_rel' a i hij

end Paper.ShapeSlotRank
