import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Hom.BoundedLattice
import Paper.BooleanAlgebra.CompletionData
import Paper.BooleanAlgebra.OrderDensity
import Paper.BooleanAlgebra.Regular
import Paper.BooleanAlgebra.Reduction
import Paper.BooleanAlgebra.Sikorski

/-!
# Extending regular embeddings to Boolean completions

Source: *A Nonfree Compact Projective Condensed Abelian Group*, Lemma 6.12,
pp. 39--40 of `literature/nonfree_tree_algebra_lecture.pdf`.

A regular Boolean embedding extends across arbitrary Boolean completions to an
injective Boolean homomorphism preserving all joins. The extension is determined
by its values on the dense old algebra, and extensions of successive regular
embeddings compose.
-/

namespace Paper.BooleanAlgebra

/-- A Boolean homomorphism between complete Boolean algebras is a join-preserving
embedding when it is injective and preserves the supremum of every set.

The finite Boolean operations are supplied by `BoundedLatticeHom`. The arbitrary-join
condition is the complete-embedding condition used in Lemma 6.12 and Definition 6.7
of `literature/nonfree_tree_algebra_lecture.pdf`.
-/
def IsJoinPreservingEmbedding {C D : Type*} [CompleteBooleanAlgebra C]
    [CompleteBooleanAlgebra D] (F : BoundedLatticeHom C D) : Prop :=
  Paper.IsBooleanEmbedding F ∧ ∀ S : Set C, F (sSup S) = sSup (F '' S)

/-- A join-preserving homomorphism between two completion carriers extends a Boolean
homomorphism `i` when it commutes with the specified completion embeddings.

The pointwise equation is the commuting square from Lemma 6.12 of
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 39--40.
-/
def IsCompletionExtension {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (i : BoundedLatticeHom A B) (CA : BooleanCompletionData A)
    (CB : BooleanCompletionData B)
    (F : BoundedLatticeHom CA.Carrier CB.Carrier) : Prop :=
  IsJoinPreservingEmbedding F ∧ ∀ a : A, F (CA.embedding a) = CB.embedding (i a)


private lemma rangePreimage_exists {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (i : BoundedLatticeHom A B) (L : BooleanSubalgebra B)
    (hL : L = BooleanSubalgebra.map i ⊤) (x : L) :
    ∃ a : A, i a = (x : B) := by
  have hx : (x : B) ∈ BooleanSubalgebra.map i (⊤ : BooleanSubalgebra A) := by
    rw [← hL]
    exact x.property
  rcases hx with ⟨a, ha, hax⟩
  exact ⟨a, hax⟩

private noncomputable def rangePreimage {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (i : BoundedLatticeHom A B) (L : BooleanSubalgebra B)
    (hL : L = BooleanSubalgebra.map i ⊤) (x : L) : A :=
  Classical.choose (rangePreimage_exists i L hL x)

private lemma rangePreimage_spec {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (i : BoundedLatticeHom A B) (L : BooleanSubalgebra B)
    (hL : L = BooleanSubalgebra.map i ⊤) (x : L) :
    i (rangePreimage i L hL x) = (x : B) :=
  Classical.choose_spec (rangePreimage_exists i L hL x)

private noncomputable def rangeInv {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (i : BoundedLatticeHom A B) (hi : Function.Injective i)
    (L : BooleanSubalgebra B) (hL : L = BooleanSubalgebra.map i ⊤) :
    BoundedLatticeHom L A := by
  let r : L → A := rangePreimage i L hL
  have hr (x : L) : i (r x) = (x : B) := rangePreimage_spec i L hL x
  exact {
    toFun := r
    map_bot' := by
      apply hi
      simpa using hr (⊥ : L)
    map_top' := by
      apply hi
      simpa using hr (⊤ : L)
    map_sup' := by
      intro x y
      apply hi
      rw [map_sup]
      rw [hr (x ⊔ y), hr x, hr y]
      rfl
    map_inf' := by
      intro x y
      apply hi
      rw [map_inf]
      rw [hr (x ⊓ y), hr x, hr y]
      rfl }

private lemma dense_sSup_of_completion {A : Type*} [BooleanAlgebra A]
    (C : BooleanCompletionData A) (x : C.Carrier) :
    x = sSup (C.embedding '' {a : A | C.embedding a ≤ x}) := by
  apply le_antisymm
  · by_contra hnot
    let t : C.Carrier := sSup (C.embedding '' {a : A | C.embedding a ≤ x})
    have hdiff : x \ t ≠ ⊥ := by
      intro hz
      apply hnot
      simpa [t] using sdiff_eq_bot_iff.mp hz
    obtain ⟨z, ⟨a, rfl⟩, hz, hzx⟩ := C.orderDense _ (bot_lt_iff_ne_bot.mpr hdiff)
    have haz : C.embedding a ≤ x := hzx.trans sdiff_le
    have hmem : C.embedding a ∈ C.embedding '' {a : A | C.embedding a ≤ x} :=
      ⟨a, haz, rfl⟩
    have hle : C.embedding a ≤ t := le_sSup hmem
    have hbot : C.embedding a ≤ ⊥ := by
      have heq : C.embedding a = ⊥ := le_bot_iff.mp ((le_inf hle hzx).trans (by simp))
      exact heq.le
    exact hz.ne' (le_bot_iff.mp hbot)
  · apply sSup_le
    rintro z ⟨a, ha, rfl⟩
    exact ha

private lemma regular_extension_exists {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (i : BoundedLatticeHom A B) (hi : IsRegularEmbedding i)
    (CA : BooleanCompletionData A) (CB : BooleanCompletionData B) :
    ∃ F : BoundedLatticeHom CA.Carrier CB.Carrier,
      IsJoinPreservingEmbedding F ∧
        ∀ a : A, F (CA.embedding a) = CB.embedding (i a) := by
  let LA : BooleanSubalgebra CA.Carrier := BooleanSubalgebra.map CA.embedding ⊤
  let rA : BoundedLatticeHom LA A := rangeInv CA.embedding CA.embedding_injective LA rfl
  let fLA : BoundedLatticeHom LA CB.Carrier := CB.embedding.comp (i.comp rA)
  obtain ⟨F, hF⟩ := sikorskiExtension LA fLA
  have hFold (a : A) : F (CA.embedding a) = CB.embedding (i a) := by
    let la : LA := ⟨CA.embedding a, BooleanSubalgebra.mem_map_of_mem CA.embedding (Set.mem_univ _)⟩
    have h := hF la
    change F (CA.embedding a) = _
    rw [show CA.embedding a = LA.subtype la from rfl]
    rw [h]
    have hra : rA la = a := by
      apply CA.embedding_injective
      exact rangePreimage_spec CA.embedding LA rfl la
    simp [fLA, hra]
  have hpos (x : CA.Carrier) (hx : ⊥ < x) : ⊥ < F x := by
    obtain ⟨z, ⟨a, rfl⟩, hz, hzx⟩ := CA.orderDense x hx
    have ha : a ≠ ⊥ := by
      intro ha
      apply (bot_lt_iff_ne_bot.mp hz)
      simp [ha]
    have hia : i a ≠ ⊥ := by
      intro hia
      apply ha
      apply hi.1
      simpa using hia
    have hza : CB.embedding (i a) ≠ ⊥ := by
      intro hza
      apply hia
      apply CB.embedding_injective
      simpa using hza
    apply lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hza)
    rw [← hFold a]
    exact OrderHomClass.mono F hzx
  have hinj : Function.Injective F := by
    intro x y hxy
    by_contra hxyF
    let d : CA.Carrier := x \ y ⊔ y \ x
    have hd : d ≠ ⊥ := by
      intro hd
      have h₁ : x \ y = ⊥ := (sup_eq_bot_iff.mp hd).1
      have h₂ : y \ x = ⊥ := (sup_eq_bot_iff.mp hd).2
      exact hxyF (le_antisymm (sdiff_eq_bot_iff.mp h₁) (sdiff_eq_bot_iff.mp h₂))
    have hFd : F d = ⊥ := by
      dsimp [d]
      rw [map_sup, map_sdiff', map_sdiff']
      simp [hxy]
    exact (bot_lt_iff_ne_bot.mp (hpos d (bot_lt_iff_ne_bot.mpr hd)))
      (by rw [hFd])
  have hLreg : IsRegularEmbedding (BooleanSubalgebra.map i ⊤).subtype := by
    let L : BooleanSubalgebra B := BooleanSubalgebra.map i ⊤
    let r : BoundedLatticeHom L A := rangeInv i hi.1 L rfl
    have hr (x : L) : i (r x) = (x : B) := rangePreimage_spec i L rfl x
    refine ⟨?_, ?_⟩
    · intro x y hxy
      exact Subtype.ext hxy
    · intro M hM
      let T : Set A := r '' M
      have hT_ant : IsAntichain T := by
        refine ⟨?_, ?_⟩
        · rintro a ⟨x, hx, rfl⟩ ha
          have hxpos := hM.1.1 x hx
          apply hxpos
          apply Subtype.ext
          change (x : B) = (⊥ : B)
          rw [← hr x, ha]
          simp
        · rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩ hab
          have hxy : x ≠ y := by
            intro h
            subst h
            exact hab rfl
          have hdis := disjoint_iff.mp (hM.1.2 hx hy hxy)
          apply disjoint_iff.mpr
          change r x ⊓ r y = ⊥
          apply hi.1
          rw [map_inf]
          rw [hr x, hr y]
          simpa using congrArg (fun z : L => (z : B)) hdis
      have hT_max : IsMaximalAntichain T := by
        refine ⟨hT_ant, ?_⟩
        intro a ha
        let xa : L := ⟨i a, BooleanSubalgebra.mem_map_of_mem i (show a ∈ (⊤ : BooleanSubalgebra A) from Set.mem_univ _)⟩
        have hxa : xa ≠ ⊥ := by
          intro hz
          apply ha
          apply hi.1
          simpa [xa] using congrArg (fun z : L => (z : B)) hz
        obtain ⟨x, hx, hcompat⟩ := hM.2 xa hxa
        refine ⟨r x, ⟨x, hx, rfl⟩, ?_⟩
        intro hz
        apply hcompat
        apply Subtype.ext
        change i a ⊓ (x : B) = (⊥ : B)
        rw [← hr x, ← map_inf, hz]
        simp
      have him := hi.2 T hT_max
      have hset : L.subtype '' M = i '' T := by
        ext b
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨r x, ⟨x, hx, rfl⟩, by simpa using hr x⟩
        · rintro ⟨a, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, by simpa using (hr x).symm⟩
      rw [hset]
      exact him
  have hjoin : ∀ S : Set CA.Carrier, F (sSup S) = sSup (F '' S) := by
    intro S
    apply le_antisymm
    · by_contra hnot
      have hdiff : F (sSup S) \ sSup (F '' S) ≠ ⊥ := by
        intro hzero
        apply hnot
        exact (sdiff_eq_bot_iff.mp hzero)
      obtain ⟨b, ⟨c, rfl⟩, hbc, hcb⟩ := CB.orderDense _ (bot_lt_iff_ne_bot.mpr hdiff)
      have hc : c ≠ ⊥ := by
        intro hc
        apply hbc.ne'
        simp [hc]
      let L : BooleanSubalgebra B := BooleanSubalgebra.map i ⊤
      let r : BoundedLatticeHom L A := rangeInv i hi.1 L rfl
      have hr (x : L) : i (r x) = (x : B) := rangePreimage_spec i L rfl x
      obtain ⟨aL, haL, hred⟩ := exists_reduction_of_regular L hLreg c (bot_lt_iff_ne_bot.mpr hc)
      have ha : r aL ≠ ⊥ := by
        intro ha
        apply haL.ne'
        apply Subtype.ext
        change (aL : B) = (⊥ : B)
        rw [← hr aL, ha]
        simp
      have hac : CA.embedding (r aL) ⊓ sSup S ≠ ⊥ := by
        have hLpos := hred aL haL (by rfl)
        have hmap : CB.embedding (i (r aL)) ⊓ F (sSup S) ≠ ⊥ := by
          intro hz
          apply hLpos.ne'
          apply CB.embedding_injective
          have hc_le : CB.embedding c ≤ F (sSup S) := le_trans hcb sdiff_le
          have hle : CB.embedding (i (r aL) ⊓ c) ≤
              CB.embedding (i (r aL)) ⊓ F (sSup S) := by
            rw [map_inf]
            exact inf_le_inf_left _ hc_le
          have hz0 : CB.embedding (i (r aL) ⊓ c) = ⊥ := le_bot_iff.mp (hle.trans_eq hz)
          simpa [hr aL] using hz0
        intro hz
        apply hmap
        rw [← hFold (r aL), ← map_inf]
        rw [hz, map_bot]
      have hax : ∃ s ∈ S, CA.embedding (r aL) ⊓ s ≠ ⊥ := by
        by_contra hnone
        apply hac
        rw [inf_sSup_eq]
        apply iSup_eq_bot.mpr
        intro s
        apply iSup_eq_bot.mpr
        intro hs
        by_contra hpos
        exact hnone ⟨s, hs, hpos⟩
      obtain ⟨s, hs, hsa⟩ := hax
      obtain ⟨d, ⟨a, rfl⟩, hd, hda⟩ := CA.orderDense _ (bot_lt_iff_ne_bot.mpr hsa)
      let dL : L := ⟨i a, BooleanSubalgebra.mem_map_of_mem i (Set.mem_univ _)⟩
      have hleA : a ≤ r aL := by
        have heq : CA.embedding a ⊓ CA.embedding (r aL) = CA.embedding a :=
          inf_eq_left.mpr (le_trans hda inf_le_left)
        have heq' : a ⊓ r aL = a := by
          apply CA.embedding_injective
          rw [map_inf]
          exact heq
        exact inf_eq_left.mp heq'
      have hdaL : dL ≤ aL := by
        change (dL : B) ≤ (aL : B)
        rw [show (dL : B) = i a from rfl, ← hr aL]
        apply OrderHomClass.mono i hleA
      have ha0 : a ≠ ⊥ := by
        intro ha0
        apply hd.ne'
        simp [ha0]
      have hdL : dL ≠ ⊥ := by
        intro hz
        apply ha0
        apply hi.1
        simpa [dL] using congrArg (fun z : L => (z : B)) hz
      have hdc := hred dL (bot_lt_iff_ne_bot.mpr hdL) hdaL
      have hdc' : CB.embedding (i a) ⊓ CB.embedding c ≠ ⊥ := by
        intro hz
        apply hdc.ne'
        apply CB.embedding_injective
        rw [map_inf]
        simpa [dL] using hz
      have hFy : CB.embedding (i a) ≤ sSup (F '' S) := by
        rw [← hFold a]
        exact le_trans (OrderHomClass.mono F (le_trans hda inf_le_right))
          (le_sSup ⟨s, hs, rfl⟩)
      have hle : CB.embedding (i a) ⊓ CB.embedding c ≤
          (sSup (F '' S)) ⊓ (F (sSup S) \ sSup (F '' S)) := by
        apply inf_le_inf
        · exact hFy
        · exact hcb
      apply hdc'
      exact le_bot_iff.mp (hle.trans (by simp))
    · exact sSup_le (fun z hz => by
        rcases hz with ⟨s, hs, rfl⟩
        exact OrderHomClass.mono F (le_sSup hs))
  exact ⟨F, ⟨hinj, hjoin⟩, hFold⟩

private lemma completion_extension_unique {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (i : BoundedLatticeHom A B) (CA : BooleanCompletionData A) (CB : BooleanCompletionData B)
    (F G : BoundedLatticeHom CA.Carrier CB.Carrier)
    (hF : IsCompletionExtension i CA CB F)
    (hG : IsCompletionExtension i CA CB G) : F = G := by
  rcases hF with ⟨hFjoin, hFold⟩
  rcases hG with ⟨hGjoin, hGold⟩
  ext x
  rw [dense_sSup_of_completion CA x, hFjoin.2 _, hGjoin.2 _]
  congr 1
  ext z
  constructor
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨CA.embedding a, ⟨a, ha, rfl⟩, by rw [hFold, hGold]⟩
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨CA.embedding a, ⟨a, ha, rfl⟩, by rw [hGold, hFold]⟩

private lemma completion_extension_comp {A B C : Type*} [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra C]
    (i : BoundedLatticeHom A B) (j : BoundedLatticeHom B C)
    (CA : BooleanCompletionData A) (CB : BooleanCompletionData B)
    (CC : BooleanCompletionData C)
    (F : BoundedLatticeHom CA.Carrier CB.Carrier)
    (G : BoundedLatticeHom CB.Carrier CC.Carrier)
    (hF : IsCompletionExtension i CA CB F)
    (hG : IsCompletionExtension j CB CC G) :
    IsCompletionExtension (j.comp i) CA CC (G.comp F) := by
  rcases hF with ⟨hFjoin, hFold⟩
  rcases hG with ⟨hGjoin, hGold⟩
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro x y hxy
      exact hFjoin.1 (hGjoin.1 hxy)
    · intro S
      change G (F (sSup S)) = _
      rw [hFjoin.2 S, hGjoin.2 (F '' S)]
      congr 1
      ext z
      constructor
      · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨F x, ⟨x, hx, rfl⟩, rfl⟩
  · intro a
    change G (F (CA.embedding a)) = CC.embedding (j (i a))
    rw [hFold a, hGold]


/-- A regular Boolean embedding has a unique join-preserving Boolean embedding between
any chosen completions, and extensions of successive regular embeddings compose.

Source: Lemma 6.12 and its proof in
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 39--40. For the first conjunct,
compose `i` with the specified embedding of `B` into its completion and apply
Sikorski's extension theorem to obtain a Boolean homomorphism on the completion of
`A`. Density of the completion embeddings and regularity show that this homomorphism
preserves positive elements; the symmetric-difference argument then makes it
injective. For a maximal antichain in the completion of `A`, choose by Zorn a maximal
disjoint family of old positive elements below its members. Density and maximality
make this family maximal in `A`, so regularity makes its image maximal in `B`; density
again makes it maximal in the completion of `B`, forcing the extension to preserve
arbitrary joins. Finally every completed element is the join of old elements below it,
so any such extension is uniquely determined by its restriction to `A`.

For the composition conjunct, the composite of the two chosen extensions is a
join-preserving Boolean extension of the composite on the old algebra. Applying the
same uniqueness statement to the composite regular embedding identifies it with any
other extension. Regular embeddings compose because the image of a maximal antichain
under the first map is maximal in the intermediate algebra and its image under the
second map is maximal in the final algebra.
-/
theorem regularEmbedding_completionExtension
    {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (i : BoundedLatticeHom A B) (hi : IsRegularEmbedding i) :
    (∀ (CA : BooleanCompletionData A) (CB : BooleanCompletionData B),
      ∃! F : BoundedLatticeHom CA.Carrier CB.Carrier,
        IsCompletionExtension i CA CB F) ∧
      (∀ {C : Type*} [BooleanAlgebra C]
        (j : BoundedLatticeHom B C) (hj : IsRegularEmbedding j)
        (CA : BooleanCompletionData A) (CB : BooleanCompletionData B)
        (CC : BooleanCompletionData C)
        (F : BoundedLatticeHom CA.Carrier CB.Carrier)
        (G : BoundedLatticeHom CB.Carrier CC.Carrier),
        IsCompletionExtension i CA CB F →
        IsCompletionExtension j CB CC G →
        IsCompletionExtension (j.comp i) CA CC (G.comp F) ∧
          ∀ H : BoundedLatticeHom CA.Carrier CC.Carrier,
            IsCompletionExtension (j.comp i) CA CC H → H = G.comp F) := by
  classical
  constructor
  · intro CA CB
    obtain ⟨F, hF, hFold⟩ := regular_extension_exists i hi CA CB
    refine ⟨F, ⟨hF, hFold⟩, ?_⟩
    intro G hG
    exact (completion_extension_unique i CA CB F G ⟨hF, hFold⟩ hG).symm
  · intro C _ j hj CA CB CC F G hF hG
    have _ := hj
    have hcomp := completion_extension_comp i j CA CB CC F G hF hG
    refine ⟨hcomp, ?_⟩
    intro H hH
    exact completion_extension_unique (j.comp i) CA CC H (G.comp F) hH hcomp

end Paper.BooleanAlgebra
