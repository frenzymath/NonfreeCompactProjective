import Paper.Topology.RetractClopenObstruction
import Targets.BooleanRetractionObstruction
import Paper.Topology.StoneDuality
import Paper.Topology.StoneCompleteness

/-!
# A retraction satisfying the topological obstruction

Source: Proposition 10.17 and its proof, page 74 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- There are nonempty extremally disconnected compact Hausdorff spaces with a retraction
satisfying both conditions of Definition 10.13.

Source: Proposition 10.17, `literature/nonfree_tree_algebra_lecture.pdf`, page 74.

Proof from the paper: take the nontrivial complete ccc Boolean algebras `D ⊆ B` and
retraction `p : B → D` supplied by Theorem 8.2. Put `S = Stone(B)` and `T = Stone(D)`.
By Proposition 9.2 these spaces are compact Hausdorff, the inclusion induces a continuous
map `r : S → T`, and `p` induces a continuous map `i : T → S`. Contravariant functoriality
and the retraction equation for `p` give `r ∘ i = id`. The spaces are nonempty: a nonzero
Boolean element belongs to an ultrafilter, by Lemma 2.13 as used in Stone duality. Since the
algebras are complete, Proposition 9.4 makes both spaces extremally disconnected.

For `b ∈ B`, the inverse image under `i` of the basic clopen `[b]` is `[p(b)]`. Thus `[b]`
misses `range i` exactly when `p(b) = 0`. Every nonempty basic clopen `[a]` contains a
nonempty `[b]` of this form: choose a positive kernel element `b ≤ a` by order density of
the kernel. As basic clopens form a basis, every nonempty open subset of `S` meets the
complement of `range i`. This proves density of that complement.

Finally, suppose nonempty clopens `C ⊆ S` and `V ⊆ T` with `C` disjoint from `range i`
admit a continuous surjection `C → V`. Stone duality writes `C = [b]` and `V = [d]` for
positive `b ∈ B` and `d ∈ D`. The disjointness gives `p(b) = 0`. Inverse image along the
surjection is an injective Boolean homomorphism from the clopen algebra of `V` into that
of `C`: injectivity follows by choosing a preimage of a point distinguishing two clopens.
The clopens of a clopen subspace are precisely the ambient clopens contained in it, so
these algebras identify with the relative Boolean algebras `D ↾ d` and `B ↾ b` by
Proposition 9.2. The resulting interval embedding contradicts Theorem 8.2. Hence no such
surjection exists, giving the remaining condition of Definition 10.13.
-/
theorem exists_retractClopenObstruction :
    ∃ (S T : Stonean.{u}) (i : C(T, S)) (r : C(S, T)),
      RetractClopenObstruction i r := by
  classical
  obtain ⟨B, instB, hB, _, D, hD, hcomplete, _, p, hp, hdense, hno⟩ :=
    exists_booleanRetractionObstruction.{u}
  have : Nontrivial B := hB
  have : Nontrivial D := hD
  let baD : BooleanAlgebra D := inferInstance
  let clD : CompleteLattice D :=
    { baD with
      sSup := fun A ↦ Classical.choose (hcomplete A)
      isLUB_sSup := fun A ↦ Classical.choose_spec (hcomplete A)
      sInf := fun A ↦ Classical.choose (hcomplete (lowerBounds A))
      isGLB_sInf := fun A ↦ isLUB_lowerBounds.mp
        (Classical.choose_spec (hcomplete (lowerBounds A))) }
  let : CompleteBooleanAlgebra D := { baD, clD with }
  obtain ⟨hcompactB, ht2B, _, ⟨eB, heB⟩, _, hmapsB, hintervalB⟩ := stoneDuality.{u, u} B
  obtain ⟨hcompactD, ht2D, _, ⟨eD, heD⟩, _, hmapsD, hintervalD⟩ := stoneDuality.{u, u} D
  have : CompactSpace (Stone B) := hcompactB
  have : T2Space (Stone B) := ht2B
  have : CompactSpace (Stone D) := hcompactD
  have : T2Space (Stone D) := ht2D
  have : ExtremallyDisconnected (Stone B) := (stoneCompleteness.{u, u, u}.1 B).2
  have : ExtremallyDisconnected (Stone D) := (stoneCompleteness.{u, u, u}.1 D).2
  let S : Stonean.{u} := Stonean.of (Stone B)
  let T : Stonean.{u} := Stonean.of (Stone D)
  obtain ⟨dualB, hdualB, _⟩ := hmapsB D
  obtain ⟨dualD, hdualD, _⟩ := hmapsD B
  let r : C(S, T) := dualB D.subtype
  let i : C(T, S) := dualD p
  have hposB (b : B) : (Stone.basic b).Nonempty ↔ ⊥ < b := by
    rw [← heB b, Set.nonempty_iff_ne_empty]
    constructor
    · intro h
      apply bot_lt_iff_ne_bot.mpr
      intro hb
      apply h
      simp [hb]
    · intro h he
      apply h.ne'
      apply eB.injective
      apply SetLike.coe_injective
      simpa only [map_bot, TopologicalSpace.Clopens.coe_bot] using he
  have hposD (d : D) : (Stone.basic d).Nonempty ↔ ⊥ < d := by
    rw [← heD d, Set.nonempty_iff_ne_empty]
    constructor
    · intro h
      apply bot_lt_iff_ne_bot.mpr
      intro hd
      apply h
      simp [hd]
    · intro h he
      apply h.ne'
      apply eD.injective
      apply SetLike.coe_injective
      simpa only [map_bot, TopologicalSpace.Clopens.coe_bot] using he
  have hemptyD : Stone.basic (⊥ : D) = ∅ := by
    rw [← heD, map_bot]
    rfl
  refine ⟨S, T, i, r, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hn
    have h : eB ⊤ = eB ⊥ := by
      apply SetLike.ext
      intro x
      exact (hn ⟨x⟩).elim
    exact top_ne_bot (eB.injective h)
  · by_contra hn
    have h : eD ⊤ = eD ⊥ := by
      apply SetLike.ext
      intro x
      exact (hn ⟨x⟩).elim
    exact top_ne_bot (eD.injective h)
  · intro t
    apply Subtype.ext
    apply Order.PFilter.ext
    ext d
    change d ∈ (dualB D.subtype (dualD p t)).val ↔ d ∈ t.val
    rw [hdualB, hdualD]
    change p (D.subtype d) ∈ t.val ↔ d ∈ t.val
    rw [hp d]
  · apply dense_iff_inter_open.mpr
    intro U hU hUne
    obtain ⟨x, hx⟩ := hUne
    obtain ⟨W, hW, hxW, hWU⟩ := exists_isClopen_mem_of_isOpen hU hx
    obtain ⟨a, ha⟩ := eB.surjective ⟨W, hW⟩
    have hWa : Stone.basic a = W := by
      rw [← heB, ha]
      rfl
    have hapos : ⊥ < a := (hposB a).mp ⟨x, hWa.symm ▸ hxW⟩
    obtain ⟨b, hbker, hbpos, hba⟩ := hdense a hapos
    obtain ⟨y, hy⟩ := (hposB b).mpr hbpos
    refine ⟨y, ?_, ?_⟩
    · apply hWU
      rw [← hWa]
      exact y.val.mem_of_le hba hy
    · rintro ⟨t, rfl⟩
      have hm : t ∈ Stone.basic (p b) := (hdualD p t b).mp hy
      rw [show p b = ⊥ from hbker, hemptyD] at hm
      exact hm
  · intro C V hC hCne hV hVne hdis f hsur
    obtain ⟨b, hb⟩ := eB.surjective ⟨C, hC⟩
    have hbset : Stone.basic b = C := by
      rw [← heB, hb]
      rfl
    obtain ⟨d, hd⟩ := eD.surjective ⟨V, hV⟩
    have hdset : Stone.basic d = V := by
      rw [← heD, hd]
      rfl
    subst C
    subst V
    have hker : p b = ⊥ := by
      by_contra hn
      obtain ⟨t, ht⟩ := (hposD (p b)).mpr (bot_lt_iff_ne_bot.mpr hn)
      have hm : i t ∈ Stone.basic b := (hdualD p t b).mpr ht
      exact Set.disjoint_left.mp hdis hm ⟨t, rfl⟩
    obtain ⟨eC, _⟩ := (hintervalB b).2
    obtain ⟨eV, _⟩ := (hintervalD d).2
    let g : C(Stone (BooleanInterval b), Stone (BooleanInterval d)) :=
      ⟨fun U ↦ eV.symm (f (eC U)),
        eV.symm.continuous.comp (f.continuous.comp eC.continuous)⟩
    have hg : Function.Surjective g :=
      eV.symm.surjective.comp (hsur.comp eC.surjective)
    obtain ⟨_, _, _, _, _, hmaps, _⟩ := stoneDuality.{u, u} (BooleanInterval b)
    obtain ⟨dual, _, hdual⟩ := hmaps (BooleanInterval d)
    let F : BoundedLatticeHom (BooleanInterval d) (BooleanInterval b) := dual.symm g
    have hF : Function.Injective F := (hdual F).1.mpr (by simpa [F] using hg)
    exact hno b ((hposB b).mp hCne) hker d ((hposD d).mp hVne) F hF

end Paper

