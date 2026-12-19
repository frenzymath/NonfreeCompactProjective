import Paper.Topology.StoneDuality
import Paper.Topology.ExtremallyDisconnected
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Completeness under Stone duality

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 9.4, pp. 64–65.

For a complete Boolean algebra, the basic clopen of an arbitrary join is the closure of
the union of the basic clopens. The corresponding Stone space is extremally disconnected.
Conversely, the clopen algebra of an extremally disconnected compact Hausdorff space
has every supremum and its Stone space is homeomorphic to the original space.

Completeness of the converse clopen algebra is expressed intrinsically: every subset
has a least upper bound in its existing inclusion order. By Definition 6.1 this is
completeness of the given Boolean algebra, with infima obtained by taking complements.
The index universe, algebra universe, and space universe are independent.
-/

open Set Topology TopologicalSpace
open scoped Topology

namespace Paper

universe u v w

/-- Proposition 9.4 (Completeness on the space side), pp. 64–65 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Let `c` be the join of the family `b`. Each basic set `[b i]` lies in the clopen
`[c]`, so the closure of their union lies in `[c]`. For the reverse inclusion, take a
point in `[c]` and a basic neighborhood `[d]` of that point. The point is in `[d ⊓ c]`,
so `d ⊓ c` is nonzero. Lemma 6.2 gives `d ⊓ c = ⨆ i, d ⊓ b i`. Consequently some
`d ⊓ b i` is nonzero: otherwise every term and hence their join would be zero.
Lemma 2.13 gives a point in `[d ⊓ b i]`, which is in both the neighborhood and the
union. Every basic neighborhood therefore meets the union, proving the closure formula.
Every open set is a union of basic clopens by Definition 9.1, and the formula makes its
closure a basic clopen. Hence the Stone space is extremally disconnected.

Conversely, fix an extremally disconnected compact Hausdorff space `X`. Given a point
`x` in an open set `V`, separate `x` from each point of the compact complement of `V`
by disjoint open neighborhoods. A finite selection of the neighborhoods of complement
points covers that complement. Intersect the corresponding neighborhoods of `x` to
obtain an open `W` containing `x` whose closure avoids that finite open cover, and thus
lies in `V`. Extremal disconnectedness makes this closure open as well as closed.
If the complement is empty, take `W` to be the whole space. Thus clopens form a basis.
For any set `S` of clopens, the closure of the union of their carriers is closed and is
open by extremal disconnectedness. This clopen contains each member of `S`; every other
clopen upper bound is closed and contains the union, so it contains its closure. It is
therefore a least upper bound of `S` in the original clopen inclusion order.

Finally apply the converse of Proposition 9.2: a point `x` corresponds to the ultrafilter
of clopens containing it. Compactness gives a point in the intersection of every such
ultrafilter, since all its finite intersections are nonempty. The clopen basis and
Hausdorff separation make that point unique. The correspondence matches clopen bases
and is a homeomorphism from `X` to the Stone space of its clopen algebra.

All families, including the empty family, are allowed. No nontriviality of the algebra
or nonemptiness of the space is assumed. -/
theorem stoneCompleteness :
    (∀ (C : Type u) [CompleteBooleanAlgebra C],
      (∀ (ι : Type v) (b : ι → C),
        Stone.basic (⨆ i, b i) = closure (⋃ i, Stone.basic (b i))) ∧
      ExtremallyDisconnected (Stone C)) ∧
    (∀ (X : Type w) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [ExtremallyDisconnected X],
      (∀ S : Set (TopologicalSpace.Clopens X),
        ∃ U : TopologicalSpace.Clopens X, IsLUB S U) ∧
      Nonempty (X ≃ₜ Stone (TopologicalSpace.Clopens X))) := by
  classical
  constructor
  · intro C hC
    letI := hC
    have hbasic_inter : ∀ x y : C,
        Stone.basic (x ⊓ y) = Stone.basic x ∩ Stone.basic y := by
      intro x y
      ext U
      simp [Stone.basic, Order.PFilter.inf_mem_iff]
    have hbasic_top : Stone.basic (⊤ : C) = (Set.univ : Set (Stone C)) := by
      ext U
      simp [Stone.basic]
    have hstone_basis :
        TopologicalSpace.IsTopologicalBasis (Set.range (Stone.basic (B := C))) := by
      have h := TopologicalSpace.isTopologicalBasis_of_subbasis_of_inter
        (t := Stone.instTopologicalSpace (B := C))
        (r := Set.range (Stone.basic (B := C))) (by rfl)
        (by
          rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
          exact ⟨b ⊓ c, hbasic_inter b c⟩)
      have heq : insert (Set.univ : Set (Stone C)) (Set.range (Stone.basic (B := C))) =
          Set.range (Stone.basic (B := C)) := by
        apply Set.Subset.antisymm
        · exact Set.insert_subset (by exact ⟨⊤, hbasic_top⟩) (Set.Subset.rfl)
        · exact Set.subset_insert _ _
      rwa [heq] at h
    have hbasic_clopen : ∀ b : C, IsClopen (Stone.basic b) := by
      intro b
      have hrepr : ∃ e : C ≃o TopologicalSpace.Clopens (Stone C),
          ∀ b : C, (e b : Set (Stone C)) = Stone.basic b :=
        (@stoneDuality.{u, 0} C inferInstance).2.2.2.1
      rcases hrepr with ⟨e, he⟩
      rw [← he b]
      exact (e b).isClopen
    have hformula : ∀ (ι : Type v) (b : ι → C),
        Stone.basic (⨆ i, b i) = closure (⋃ i, Stone.basic (b i)) := by
      intro ι b
      apply Set.Subset.antisymm
      · intro x hx
        rw [mem_closure_iff_nhds]
        intro t ht
        obtain ⟨s, ⟨d, rfl⟩, hxs, hst⟩ := hstone_basis.mem_nhds_iff.mp ht
        have hne : d ⊓ ⨆ i, b i ≠ (⊥ : C) := by
          intro hz
          have hmem : x ∈ Stone.basic (d ⊓ ⨆ i, b i) := by
            rw [hbasic_inter]
            exact ⟨hxs, hx⟩
          rw [hz] at hmem
          have hbotnot : (⊥ : C) ∉ x.1 := by
            intro hb
            apply x.2.toIsProper.ne_univ
            exact Set.eq_univ_of_forall (fun a => x.1.mem_of_le bot_le hb)
          exact hbotnot (by simpa [Stone.basic] using hmem)
        have hdistrib : d ⊓ ⨆ i, b i = ⨆ i, d ⊓ b i := inf_iSup_eq (a := d) (f := b)
        have hterm : ∃ i, d ⊓ b i ≠ (⊥ : C) := by
          by_contra hn
          have hall : ∀ i, d ⊓ b i = (⊥ : C) := by
            intro i
            by_contra hi
            exact hn ⟨i, hi⟩
          apply hne
          rw [hdistrib, iSup_eq_bot.mpr hall]
        rcases hterm with ⟨i, hi⟩
        have hbot : (⊥ : C) ∉ Order.PFilter.principal (d ⊓ b i) := by
          simpa [Order.PFilter.mem_principal] using hi
        obtain ⟨U, hU, hUm⟩ := (twoValuedPoints C).1 _ hbot
        let z : Stone C := ⟨U, hUm⟩
        have hzmem : d ⊓ b i ∈ U :=
          (Order.PFilter.principal_le_iff.mp hU)
        have hzparts : d ∈ U ∧ b i ∈ U := (Order.PFilter.inf_mem_iff.mp hzmem)
        refine ⟨z, ?_⟩
        exact ⟨hst hzparts.1, mem_iUnion_of_mem i hzparts.2⟩
      · apply closure_minimal
        · intro z hz
          rcases mem_iUnion.mp hz with ⟨i, hzi⟩
          simpa [Stone.basic] using z.1.mem_of_le (le_iSup b i) hzi
        · exact (hbasic_clopen _).isClosed
    refine ⟨hformula, ?_⟩
    refine ⟨?_⟩
    intro O hO
    let I : Type u := {b : C // Stone.basic b ⊆ O}
    have hOeq : O = ⋃ i : I, Stone.basic i.1 := by
      ext x
      constructor
      · intro hx
        obtain ⟨s, ⟨b, rfl⟩, hxs, hsub⟩ := hstone_basis.isOpen_iff.mp hO x hx
        exact mem_iUnion.mpr ⟨⟨b, hsub⟩, hxs⟩
      · intro hx
        rcases mem_iUnion.mp hx with ⟨i, hxi⟩
        exact i.2 hxi
    have hclosure : closure (⋃ i : I, Stone.basic i.1) =
        Stone.basic (⨆ i : I, i.1) := by
      apply Set.Subset.antisymm
      · apply closure_minimal
        · intro z hz
          rcases mem_iUnion.mp hz with ⟨i, hzi⟩
          simpa [Stone.basic] using z.1.mem_of_le (le_iSup (fun j : I => j.1) i) hzi
        · exact (hbasic_clopen _).isClosed
      · intro x hx
        rw [mem_closure_iff_nhds]
        intro t ht
        obtain ⟨s, ⟨d, rfl⟩, hxs, hst⟩ := hstone_basis.mem_nhds_iff.mp ht
        have hne : d ⊓ ⨆ i : I, i.1 ≠ (⊥ : C) := by
          intro hz
          have hmem : x ∈ Stone.basic (d ⊓ ⨆ i : I, i.1) := by
            rw [hbasic_inter]
            exact ⟨hxs, hx⟩
          rw [hz] at hmem
          have hbotnot : (⊥ : C) ∉ x.1 := by
            intro hb
            apply x.2.toIsProper.ne_univ
            exact Set.eq_univ_of_forall (fun a => x.1.mem_of_le bot_le hb)
          exact hbotnot (by simpa [Stone.basic] using hmem)
        have hdistrib : d ⊓ ⨆ i : I, i.1 = ⨆ i : I, d ⊓ i.1 :=
          inf_iSup_eq (a := d) (f := fun i : I => i.1)
        have hterm : ∃ i : I, d ⊓ i.1 ≠ (⊥ : C) := by
          by_contra hn
          have hall : ∀ i : I, d ⊓ i.1 = (⊥ : C) := by
            intro i
            by_contra hi
            exact hn ⟨i, hi⟩
          apply hne
          rw [hdistrib, iSup_eq_bot.mpr hall]
        rcases hterm with ⟨i, hi⟩
        have hbot : (⊥ : C) ∉ Order.PFilter.principal (d ⊓ i.1) := by
          simpa [Order.PFilter.mem_principal] using hi
        obtain ⟨U, hU, hUm⟩ := (twoValuedPoints C).1 _ hbot
        let z : Stone C := ⟨U, hUm⟩
        have hzmem : d ⊓ i.1 ∈ U := Order.PFilter.principal_le_iff.mp hU
        have hzparts : d ∈ U ∧ i.1 ∈ U := Order.PFilter.inf_mem_iff.mp hzmem
        refine ⟨z, ?_⟩
        exact ⟨hst hzparts.1, mem_iUnion_of_mem i hzparts.2⟩
    rw [hOeq, hclosure]
    exact (hbasic_clopen _).isOpen
  · intro X htop hcompact ht2 hED
    letI := htop
    letI := hcompact
    letI := ht2
    letI := hED
    have hLub : ∀ S : Set (TopologicalSpace.Clopens X),
        ∃ U : TopologicalSpace.Clopens X, IsLUB S U := by
      intro S
      let A : Set X := ⋃ c : S, (c.1 : Set X)
      have hAopen : IsOpen A := isOpen_iUnion fun c => c.1.isOpen
      have hAclopen : IsClopen (closure A) :=
        ⟨isClosed_closure, ExtremallyDisconnected.open_closure A hAopen⟩
      let U : TopologicalSpace.Clopens X := ⟨closure A, hAclopen⟩
      refine ⟨U, ?_⟩
      constructor
      · intro c hc
        change (c : Set X) ⊆ (U : Set X)
        intro x hx
        exact subset_closure (mem_iUnion.mpr ⟨⟨c, hc⟩, hx⟩)
      · intro V hV
        change (U : Set X) ⊆ (V : Set X)
        apply closure_minimal
        · rw [Set.iUnion_subset_iff]
          intro c
          change (c.1 : Set X) ⊆ (V : Set X)
          have hcV : c.1 ≤ V := hV c.2
          exact hcV
        · exact V.isClosed
    refine ⟨hLub, ?_⟩
    let PX : Profinite := Profinite.of X
    have hrep := (@stoneDuality.{w, w} (TopologicalSpace.Clopens X) inferInstance).2.2.2.2.1 PX
    rcases hrep with ⟨e, he⟩
    exact ⟨by simpa [PX] using e⟩

end Paper
