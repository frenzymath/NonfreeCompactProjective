import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.BooleanSubalgebra
import Mathlib.Order.Hom.BoundedLattice
import Paper.BooleanAlgebra.CCC
import Paper.BooleanAlgebra.CompletionData
import Paper.BooleanAlgebra.CompletionTheorem
import Paper.BooleanAlgebra.Coproduct
import Paper.BooleanAlgebra.Insertion
import Paper.BooleanAlgebra.Interval
import Paper.BooleanAlgebra.Kernel
import Paper.BooleanAlgebra.Knaster
import Paper.BooleanAlgebra.OrderDensity
import Paper.BooleanAlgebra.Sikorski
import Paper.BooleanAlgebra.TwoValuedPoints

/-!
# Extending a homomorphism across one insertion

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 8.8, p. 61.

The statement uses the complete insertion datum of Definition 7.1.  Its
`element` is the element `u` below which the factor is inserted, while `b` is
specified separately by `u = complement b`.  The old map and the lift are
bounded lattice homomorphisms, so their preservation of the relative or whole
algebra units is part of the type.
-/

namespace Paper.BooleanAlgebra

universe u v

/-- Lemma 8.8 (Extending the map at one insertion), p. 61.

Let `p` be the data of one insertion of a nontrivial Knaster Boolean algebra
`G` into a complete ccc Boolean algebra `C`, with insertion element `u` and
old dense subalgebra included in `p`.  Suppose `b = complement u` is killed by
a Boolean homomorphism `q : C → Q`, where `Q` is a nontrivial complete Boolean
algebra, and let `iota : G → Q` be another Boolean homomorphism.  Then the
chosen insertion `booleanInsertion p` admits a Boolean homomorphism `qplus`
extending `q` along its old-stage map and a Boolean homomorphism `g` from `G`
whose composite with `qplus` is `iota`.

Proof (the proof is postponed to stage 3).  Put `u = complement b`.  Since
`q` preserves complements and `q(b) = 0`, one has `q(u) = 1`; nontriviality
of `Q` then gives `u > 0`, while `b = 0` is still allowed.  In the positive
branch of Definition 7.1 write `L = C restricted to u`, `R = C restricted to
b`, `K = L * G`, and let `j : K → Khat` be the selected completion
embedding.  The old algebra is `R × Khat`, and the old map sends `c` to the
pair with coordinates `c meet b` and `j` of the old-factor image of `c meet
u`.

Restrict `q` to `L`.  The restriction is unital because `q(u) = 1`, and it
preserves the relative complement since
`q(u meet complement c) = q(u) meet complement(q(c))`.  The coproduct
universal property therefore gives `F : K → Q` extending this restriction
and `iota`.  On the product subalgebra of `R × Khat` consisting of pairs
`(r, j(z))`, define the map to `Q` by `F(z)`.  Injectivity of `j` makes this
well defined, and its value on every old element is `q(c)`.  Theorem 6.11
extends this homomorphism from that Boolean subalgebra to a homomorphism
`qplus` on all of the insertion, so `qplus` agrees with `q` on the old map.

Choose, by Lemma 2.13, a two-valued homomorphism `epsilon : G → Bool` with
`epsilon(1) = 1`.  Define the first coordinate of `g` to be `b` when
`epsilon` is true and `0` otherwise, and use the completed inserted factor
for its second coordinate.  These two coordinate maps are unital for the
relative interval below `b` and the completed factor, so their product is a
unital Boolean homomorphism into the whole product.  The first coordinate is
below the old image of `b`, which `qplus` sends to zero, while the second
coordinate is sent to `iota`; hence `qplus` composed with `g` is `iota`.
When `b = 0`, the first interval is trivial and the same product has
`g(1) = 1` in the whole insertion. -/
theorem insertionExtension {C G : Type u} {Q : Type v}
    [CompleteBooleanAlgebra C] [BooleanAlgebra G] [CompleteBooleanAlgebra Q]
    [Nontrivial Q]
    (p : BooleanInsertionParameters C G)
    (b : C) (hbe : p.element = bᶜ)
    (q : BoundedLatticeHom C Q) (iota : BoundedLatticeHom G Q)
    (hqb : q b = ⊥) :
    ∃ (qplus : BoundedLatticeHom (booleanInsertion p).Carrier Q)
      (g : BoundedLatticeHom G (booleanInsertion p).Carrier),
      qplus.comp (booleanInsertion p).old = q ∧ qplus.comp g = iota := by
  classical
  have hqb' : q b = (⊥ : Q) := hqb
  have hq_u : q p.element = (⊤ : Q) := by
    rw [hbe, map_compl', hqb']
    exact compl_bot
  have hne : p.element ≠ (⊥ : C) := by
    intro he
    have : (⊤ : Q) = ⊥ := by simpa [he] using hq_u
    exact bot_ne_top this.symm
  have hpos : (⊥ : C) < p.element := bot_lt_iff_ne_bot.mpr hne
  let K := insertionCoproduct C G p.element
  have hUniversal :
      ∀ (fac : ∀ i, BoundedLatticeHom (insertionFactor C G p.element i) Q),
        ∃ F : BoundedLatticeHom K.Carrier Q,
          ∀ i, F.comp (K.inclusion i) = fac i := by
    intro fac
    let gen : Sigma (insertionFactor C G p.element) → K.Carrier :=
      K.presentation.generator
    have hgen : ∀ y : K.Carrier, ∃ t : BooleanTerm (Sigma (insertionFactor C G p.element)),
        t.eval gen = y := by
      intro y
      apply (mem_closure_range_iff_exists_booleanTerm gen y).mp
      apply K.presentation.generates
        (BooleanSubalgebra.closure (Set.range gen) : Set K.Carrier)
      · intro s
        exact BooleanSubalgebra.subset_closure ⟨s, rfl⟩
      · exact BooleanSubalgebra.bot_mem
      · intro a ha
        exact BooleanSubalgebra.compl_mem ha
      · intro a b ha hb
        exact BooleanSubalgebra.inf_mem ha hb
      · intro a b ha hb
        exact BooleanSubalgebra.sup_mem ha hb
    choose term hterm using hgen
    let d : Sigma (insertionFactor C G p.element) → Q := fun s => fac s.1 s.2
    have hd : ∀ e ∈ K.presentation.relations, e.Satisfies d := by
      intro e he
      rw [K.presentation_relations] at he
      rcases he with h | h | h | h | h
      · rcases h with ⟨i, rfl⟩
        simp [BooleanEquation.Satisfies, BooleanTerm.eval, d]
      · rcases h with ⟨i, rfl⟩
        simp [BooleanEquation.Satisfies, BooleanTerm.eval, d]
      · rcases h with ⟨i, b', rfl⟩
        simp [BooleanEquation.Satisfies, BooleanTerm.eval, d, map_compl']
      · rcases h with ⟨i, b', c', rfl⟩
        simp [BooleanEquation.Satisfies, BooleanTerm.eval, d]
      · rcases h with ⟨i, b', c', rfl⟩
        simp [BooleanEquation.Satisfies, BooleanTerm.eval, d]
    have term_congr (t₁ t₂ : BooleanTerm (Sigma (insertionFactor C G p.element)))
        (ht : t₁.eval gen = t₂.eval gen) : t₁.eval d = t₂.eval d := by
      by_contra hne'
      obtain ⟨sep, hsep⟩ := existsTwoValuedHomSeparating Q hne'
      let dBool : Sigma (insertionFactor C G p.element) → Bool := fun s => sep (d s)
      have hdBool : ∀ e ∈ K.presentation.relations, e.Satisfies dBool := by
        intro e he
        change e.lhs.eval dBool = e.rhs.eval dBool
        rw [← e.lhs.eval_hom sep d, ← e.rhs.eval_hom sep d]
        exact congrArg sep (hd e he)
      let eBool : ULift.{u, 0} Bool ≃ Bool := Equiv.ulift
      letI : BooleanAlgebra (ULift.{u, 0} Bool) := eBool.booleanAlgebra
      let downBool : BoundedLatticeHom (ULift.{u, 0} Bool) Bool :=
        { toFun := eBool
          map_sup' := by intro a b; rfl
          map_inf' := by intro a b; rfl
          map_top' := by rfl
          map_bot' := by rfl }
      let dBoolU : Sigma (insertionFactor C G p.element) → ULift.{u, 0} Bool :=
        fun s => eBool.symm (dBool s)
      have hdBoolU : ∀ e ∈ K.presentation.relations, e.Satisfies dBoolU := by
        intro e he
        have h := hdBool e he
        change e.lhs.eval dBool = e.rhs.eval dBool at h
        change e.lhs.eval dBoolU = e.rhs.eval dBoolU
        apply eBool.injective
        have hleft := e.lhs.eval_hom downBool dBoolU
        have hright := e.rhs.eval_hom downBool dBoolU
        change eBool (e.lhs.eval dBoolU) = e.lhs.eval (fun s => eBool (dBoolU s)) at hleft
        change eBool (e.rhs.eval dBoolU) = e.rhs.eval (fun s => eBool (dBoolU s)) at hright
        calc
          eBool (e.lhs.eval dBoolU) = e.lhs.eval dBool := by
            simpa [dBoolU] using hleft
          _ = e.rhs.eval dBool := h
          _ = eBool (e.rhs.eval dBoolU) := by
            simpa [dBoolU] using hright.symm
      let H : BoundedLatticeHom K.Carrier (ULift.{u, 0} Bool) :=
        K.presentation.extend dBoolU hdBoolU
      have htermH : t₁.eval dBool = t₂.eval dBool := by
        have hh := congrArg H ht
        have hh₁ := t₁.eval_hom H gen
        have hh₂ := t₂.eval_hom H gen
        have hh' := congrArg downBool hh
        have hh'' :
            downBool (t₁.eval (fun s => H (gen s))) =
              downBool (t₂.eval (fun s => H (gen s))) := by
          calc
            downBool (t₁.eval (fun s => H (gen s))) = downBool (H (t₁.eval gen)) := by
              exact congrArg downBool hh₁.symm
            _ = downBool (H (t₂.eval gen)) := hh'
            _ = downBool (t₂.eval (fun s => H (gen s))) := by
              exact congrArg downBool hh₂
        have hd₁ := t₁.eval_hom downBool dBoolU
        have hd₂ := t₂.eval_hom downBool dBoolU
        change eBool (t₁.eval dBoolU) = t₁.eval (fun s => eBool (dBoolU s)) at hd₁
        change eBool (t₂.eval dBoolU) = t₂.eval (fun s => eBool (dBoolU s)) at hd₂
        have hHgen : (fun s => H (gen s)) = dBoolU := by
          funext s
          exact K.presentation.extend_generator dBoolU hdBoolU s
        rw [hHgen] at hh''
        calc
          t₁.eval dBool = eBool (t₁.eval dBoolU) := by
            symm
            simpa [dBoolU, downBool] using hd₁
          _ = downBool (t₁.eval dBoolU) := rfl
          _ = downBool (t₂.eval dBoolU) := hh''
          _ = eBool (t₂.eval dBoolU) := rfl
          _ = t₂.eval dBool := by
            simpa [dBoolU, downBool] using hd₂
      apply hsep
      calc
        sep (t₁.eval d) = t₁.eval dBool := t₁.eval_hom sep d
        _ = t₂.eval dBool := htermH
        _ = sep (t₂.eval d) := (t₂.eval_hom sep d).symm
    let F : BoundedLatticeHom K.Carrier Q :=
      { toFun := fun y => (term y).eval d
        map_sup' := by
          intro x y
          have h := term_congr (term (x ⊔ y)) (.sup (term x) (term y)) (by
            simp [hterm, BooleanTerm.eval])
          simpa [BooleanTerm.eval] using h
        map_inf' := by
          intro x y
          have h := term_congr (term (x ⊓ y)) (.inf (term x) (term y)) (by
            simp [hterm, BooleanTerm.eval])
          simpa [BooleanTerm.eval] using h
        map_top' := by
          have h := term_congr (term ⊤) .top (by simp [hterm, BooleanTerm.eval])
          simpa [BooleanTerm.eval] using h
        map_bot' := by
          have h := term_congr (term ⊥) .bot (by simp [hterm, BooleanTerm.eval])
          simpa [BooleanTerm.eval] using h }
    have F_gen (s : Sigma (insertionFactor C G p.element)) :
        F (gen s) = d s := by
      have h := term_congr (term (gen s)) (.symbol s) (by simp [hterm, BooleanTerm.eval])
      change (term (gen s)).eval d = d s
      simpa [BooleanTerm.eval] using h
    refine ⟨F, ?_⟩
    intro i
    apply BoundedLatticeHom.ext
    intro x
    change F (K.inclusion i x) = fac i x
    rw [← K.presentation_generator i x]
    exact F_gen ⟨i, x⟩
  let qU : BoundedLatticeHom (BooleanInterval p.element) Q :=
    { toFun := fun a => q a
      map_sup' := by
        intro a c
        change q ((a : C) ⊔ (c : C)) = q a ⊔ q c
        exact map_sup q (a : C) (c : C)
      map_inf' := by
        intro a c
        change q ((a : C) ⊓ (c : C)) = q a ⊓ q c
        exact map_inf q (a : C) (c : C)
      map_top' := by
        change q p.element = ⊤
        exact hq_u
      map_bot' := by simp }
  let J := insertionCompletion C G p.element
  let factors : ∀ i, BoundedLatticeHom (insertionFactor C G p.element i) Q :=
    fun i => match i with
      | false => qU
      | true => iota
  obtain ⟨F, hF⟩ := hUniversal factors
  have hFL : F.comp (K.inclusion false) = qU := by
    simpa [factors] using hF false
  have hFG : F.comp (K.inclusion true) = iota := by
    simpa [factors] using hF true
  let E : BoundedLatticeHom
      (BooleanInterval p.elementᶜ × K.Carrier)
      (positiveInsertionCarrier C G p.element) :=
    { toFun := fun z => (z.1, J.embedding z.2)
      map_sup' := by
        intro x y
        exact Prod.ext rfl (map_sup J.embedding x.2 y.2)
      map_inf' := by
        intro x y
        exact Prod.ext rfl (map_inf J.embedding x.2 y.2)
      map_top' := by
        exact Prod.ext rfl (map_top J.embedding)
      map_bot' := by
        exact Prod.ext rfl (map_bot J.embedding) }
  have hE : Function.Injective E := by
    intro x y hxy
    apply Prod.ext
    · have hfst := congrArg Prod.fst hxy
      change x.1 = y.1 at hfst
      exact hfst
    · apply J.embedding_injective
      have hsnd := congrArg Prod.snd hxy
      change J.embedding x.2 = J.embedding y.2 at hsnd
      exact hsnd
  let S : BooleanSubalgebra (positiveInsertionCarrier C G p.element) :=
    (⊤ : BooleanSubalgebra (BooleanInterval p.elementᶜ × K.Carrier)).map E
  have hpre : ∀ s : S, ∃ x : BooleanInterval p.elementᶜ × K.Carrier, E x = s := by
    intro s
    rcases s.property with ⟨x, _, hxs⟩
    exact ⟨x, hxs⟩
  choose preimage preimage_spec using hpre
  have hpre_sup (s t : S) : preimage (s ⊔ t) = preimage s ⊔ preimage t := by
    apply hE
    calc
      E (preimage (s ⊔ t)) = (s ⊔ t : positiveInsertionCarrier C G p.element) :=
        preimage_spec (s ⊔ t)
      _ = E (preimage s) ⊔ E (preimage t) := by
        rw [preimage_spec s, preimage_spec t]
      _ = E (preimage s ⊔ preimage t) := (map_sup E _ _).symm
  have hpre_inf (s t : S) : preimage (s ⊓ t) = preimage s ⊓ preimage t := by
    apply hE
    calc
      E (preimage (s ⊓ t)) = (s ⊓ t : positiveInsertionCarrier C G p.element) :=
        preimage_spec (s ⊓ t)
      _ = E (preimage s) ⊓ E (preimage t) := by
        rw [preimage_spec s, preimage_spec t]
      _ = E (preimage s ⊓ preimage t) := (map_inf E _ _).symm
  have hpre_top : preimage (⊤ : S) = ⊤ := by
    apply hE
    calc
      E (preimage (⊤ : S)) = (⊤ : positiveInsertionCarrier C G p.element) :=
        preimage_spec (⊤ : S)
      _ = E ⊤ := (map_top E).symm
  have hpre_bot : preimage (⊥ : S) = ⊥ := by
    apply hE
    calc
      E (preimage (⊥ : S)) = (⊥ : positiveInsertionCarrier C G p.element) :=
        preimage_spec (⊥ : S)
      _ = E ⊥ := (map_bot E).symm
  let h : BoundedLatticeHom S Q :=
    { toFun := fun s => F (preimage s).2
      map_sup' := by
        intro s t
        rw [hpre_sup]
        change F ((preimage s).2 ⊔ (preimage t).2) = _
        exact map_sup F _ _
      map_inf' := by
        intro s t
        rw [hpre_inf]
        change F ((preimage s).2 ⊓ (preimage t).2) = _
        exact map_inf F _ _
      map_top' := by
        rw [hpre_top]
        change F (⊤ : K.Carrier) = ⊤
        exact map_top F
      map_bot' := by
        rw [hpre_bot]
        change F (⊥ : K.Carrier) = ⊥
        exact map_bot F }
  obtain ⟨qplus0, hqplusS⟩ := sikorskiExtension S h
  let oldPre (c : C) : BooleanInterval p.elementᶜ × K.Carrier :=
    (⟨c ⊓ p.elementᶜ, inf_le_right⟩,
      K.inclusion false ⟨c ⊓ p.element, inf_le_right⟩)
  have hE_old (c : C) :
      E (oldPre c) = positiveInsertionOld C G p.element c := by
    rfl
  have hold_mem (c : C) : positiveInsertionOld C G p.element c ∈ S := by
    rw [← hE_old c]
    exact BooleanSubalgebra.mem_map_of_mem E trivial
  have hpre_old (c : C) : preimage ⟨positiveInsertionOld C G p.element c, hold_mem c⟩ =
      oldPre c := by
    apply hE
    rw [preimage_spec, hE_old]
  have hq_old (c : C) : qplus0 (positiveInsertionOld C G p.element c) = q c := by
    have hs := hqplusS ⟨positiveInsertionOld C G p.element c, hold_mem c⟩
    change qplus0 (positiveInsertionOld C G p.element c) = h _ at hs
    rw [hs]
    change F (preimage ⟨positiveInsertionOld C G p.element c, hold_mem c⟩).2 = q c
    rw [hpre_old]
    change F (K.inclusion false ⟨c ⊓ p.element, inf_le_right⟩) = q c
    have hleft := DFunLike.congr_fun hFL
      (⟨c ⊓ p.element, inf_le_right⟩ : BooleanInterval p.element)
    change F (K.inclusion false ⟨c ⊓ p.element, inf_le_right⟩) =
      q (⟨c ⊓ p.element, inf_le_right⟩ : BooleanInterval p.element)
      at hleft
    rw [hleft]
    change q (c ⊓ p.element) = q c
    rw [map_inf, hq_u, inf_top_eq]
  letI : Nontrivial G := p.nontrivial
  obtain ⟨epsilon, hepsilon⟩ :=
    (twoValuedPoints G).2.2 (⊤ : G) (Ne.symm bot_ne_top)
  let twoToR : BoundedLatticeHom Bool (BooleanInterval p.elementᶜ) :=
    { toFun := fun z => if z then ⊤ else ⊥
      map_sup' := by
        intro x y
        cases x <;> cases y <;> simp
      map_inf' := by
        intro x y
        cases x <;> cases y <;> simp
      map_top' := by rfl
      map_bot' := by rfl }
  let t : BoundedLatticeHom G (BooleanInterval p.elementᶜ) := twoToR.comp epsilon
  let sG : BoundedLatticeHom G J.Carrier := J.embedding.comp (K.inclusion true)
  let g0 : BoundedLatticeHom G (positiveInsertionCarrier C G p.element) :=
    { toFun := fun e => (t e, sG e)
      map_sup' := by
        intro x y
        exact Prod.ext (map_sup t x y) (map_sup sG x y)
      map_inf' := by
        intro x y
        exact Prod.ext (map_inf t x y) (map_inf sG x y)
      map_top' := by
        exact Prod.ext (map_top t) (map_top sG)
      map_bot' := by
        exact Prod.ext (map_bot t) (map_bot sG) }
  let gPre (e : G) : BooleanInterval p.elementᶜ × K.Carrier :=
    (t e, K.inclusion true e)
  have hE_g (e : G) : E (gPre e) = g0 e := by
    rfl
  have hg_mem (e : G) : g0 e ∈ S := by
    rw [← hE_g e]
    exact BooleanSubalgebra.mem_map_of_mem E trivial
  have hpre_g (e : G) : preimage ⟨g0 e, hg_mem e⟩ = gPre e := by
    apply hE
    rw [preimage_spec, hE_g]
  have hq_g (e : G) : qplus0 (g0 e) = iota e := by
    have hs := hqplusS ⟨g0 e, hg_mem e⟩
    change qplus0 (g0 e) = h _ at hs
    rw [hs]
    change F (preimage ⟨g0 e, hg_mem e⟩).2 = iota e
    rw [hpre_g]
    change F (K.inclusion true e) = iota e
    exact DFunLike.congr_fun hFG e
  unfold booleanInsertion
  rw [dite_eq_right hne]
  dsimp
  refine ⟨qplus0, g0, ?_, ?_⟩
  · apply BoundedLatticeHom.ext
    intro c
    change qplus0 (positiveInsertionOld C G p.element c) = q c
    exact hq_old c
  · apply BoundedLatticeHom.ext
    intro e
    change qplus0 (g0 e) = iota e
    exact hq_g e

end Paper.BooleanAlgebra
