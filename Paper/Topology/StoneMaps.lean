import Paper.Topology.StoneRepresentation

/-!
# The correspondence on maps in Stone duality

Source: Proposition 9.2, pp. 63–64 of `literature/nonfree_tree_algebra_lecture.pdf`.
Inverse image on ultrafilters and on clopens gives mutually inverse maps between
Boolean homomorphisms and continuous maps, with both stated surjection correspondences.
-/

open Set TopologicalSpace Topology
open scoped Topology

namespace Paper.Stone

variable {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]

/-- Pullback of ultrafilters along a Boolean homomorphism (Proposition 9.2). -/
noncomputable def comap (f : BoundedLatticeHom A B) : Stone B → Stone A :=
  fun U ↦ ofHom ((character U).comp f)

/-- Pullback is inverse image of the underlying ultrafilter (Proposition 9.2). -/
@[simp] theorem mem_comap (f : BoundedLatticeHom A B) (U : Stone B) (a : A) :
    a ∈ (comap f U).val ↔ f a ∈ U.val := by
  rw [comap, mem_ofHom]
  exact (mem_character U (f a)).symm

/-- Pullback on basic clopens is the original Boolean homomorphism (Proposition 9.2). -/
@[simp] theorem preimage_comap_basic (f : BoundedLatticeHom A B) (a : A) :
    comap f ⁻¹' basic a = basic (f a) := by
  ext U
  exact mem_comap f U a

/-- Pullback of ultrafilters is continuous on the given bases (Proposition 9.2). -/
theorem continuous_comap (f : BoundedLatticeHom A B) : Continuous (comap f) := by
  change Continuous[_, generateFrom (range basic)] _
  rw [continuous_generateFrom_iff]
  rintro _ ⟨a, rfl⟩
  rw [preimage_comap_basic]
  exact isOpen_basic _

/-- The continuous map induced by a Boolean homomorphism (Proposition 9.2). -/
noncomputable def comapContinuous (f : BoundedLatticeHom A B) : C(Stone B, Stone A) :=
  ⟨comap f, continuous_comap f⟩

/-- Pullback of clopens is a Boolean homomorphism (Proposition 9.2). -/
def clopenComap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) : BoundedLatticeHom (Clopens Y) (Clopens X) where
  toFun c := ⟨g ⁻¹' c, c.isClopen.preimage g.continuous⟩
  map_bot' := Clopens.ext rfl
  map_top' := Clopens.ext rfl
  map_inf' _ _ := Clopens.ext rfl
  map_sup' _ _ := Clopens.ext rfl

/-- Conjugate pullback of clopens by the Boolean representations (Proposition 9.2). -/
noncomputable def dualHom (g : C(Stone B, Stone A)) : BoundedLatticeHom A B :=
  ((clopenOrderIso (B := B)).symm : BoundedLatticeHom (Clopens (Stone B)) B).comp
    ((clopenComap g).comp basicHom)

/-- The represented dual homomorphism acts by inverse image (Proposition 9.2). -/
theorem basic_dualHom (g : C(Stone B, Stone A)) (a : A) :
    basic (dualHom g a) = g ⁻¹' basic a := by
  change (clopenOrderIso ((clopenOrderIso (B := B)).symm
    (clopenComap g (basicHom a))) : Set (Stone B)) = _
  rw [OrderIso.apply_symm_apply]
  rfl

/-- Basic clopens distinguish Boolean elements (Proposition 9.2). -/
theorem basic_injective : Function.Injective (basic (B := B)) := by
  intro a b h
  exact (clopenOrderIso (B := B)).injective (Clopens.ext h)

/-- The two constructions on maps are inverse on homomorphisms (Proposition 9.2). -/
theorem dualHom_comap (f : BoundedLatticeHom A B) : dualHom (comapContinuous f) = f := by
  apply BoundedLatticeHom.ext
  intro a
  apply basic_injective
  rw [basic_dualHom]
  exact preimage_comap_basic f a

/-- The two constructions on maps are inverse on continuous maps (Proposition 9.2). -/
theorem comap_dualHom (g : C(Stone B, Stone A)) : comapContinuous (dualHom g) = g := by
  apply ContinuousMap.ext
  intro U
  apply ext
  intro a
  change a ∈ (comap (dualHom g) U).val ↔ a ∈ (g U).val
  rw [mem_comap]
  change U ∈ basic (dualHom g a) ↔ g U ∈ basic a
  rw [basic_dualHom]
  rfl

/-- The canonical equivalence of the hom-sets in Stone duality (Proposition 9.2). -/
noncomputable def homEquiv : BoundedLatticeHom A B ≃ C(Stone B, Stone A) where
  toFun := comapContinuous
  invFun := dualHom
  left_inv := dualHom_comap
  right_inv := comap_dualHom

/-- Embeddings of Boolean algebras correspond exactly to surjections of spaces
(Proposition 9.2).

Proof: if the closed range misses a point, choose a basic clopen neighborhood disjoint
from it. Its Boolean element maps to zero, contradicting injectivity. Conversely,
surjectivity makes pullback injective on subsets, and basic clopens distinguish elements. -/
theorem injective_iff_surjective_comap (f : BoundedLatticeHom A B) :
    Function.Injective f ↔ Function.Surjective (comap f) := by
  constructor
  · intro hf U
    by_contra hU
    have hc : IsClosed (range (comap f)) := (isCompact_range (continuous_comap f)).isClosed
    obtain ⟨_, ⟨a, rfl⟩, hUa, hdis⟩ :=
      isTopologicalBasis_basic.exists_subset_of_mem_open hU hc.isOpen_compl
    have hz : basic (f a) = basic (⊥ : B) := by
      rw [basic_bot]
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro V hV
      exact hdis ((mem_comap f V a).mpr hV) ⟨V, rfl⟩
    have ha : a = ⊥ := hf (by simpa using basic_injective hz)
    simp [ha] at hUa
  · intro hf a b hab
    apply basic_injective (B := A)
    ext U
    obtain ⟨V, rfl⟩ := hf U
    simp only [mem_basic, mem_comap, hab]

/-- Quotients of Boolean algebras correspond exactly to closed embeddings of spaces
(Proposition 9.2).

Proof: a surjective homomorphism makes pullback of ultrafilters injective; compactness
and Hausdorffness make it a closed embedding. Conversely, the images of `[b]` and its
complement under a closed embedding are disjoint closed sets. A clopen separating them
exists by compactness and a clopen basis. Representing that clopen by `[a]` gives `f a = b`. -/
theorem surjective_iff_isClosedEmbedding_comap (f : BoundedLatticeHom A B) :
    Function.Surjective f ↔ IsClosedEmbedding (comap f) := by
  constructor
  · intro hf
    apply (continuous_comap f).isClosedEmbedding
    intro U V h
    apply ext
    intro b
    obtain ⟨a, rfl⟩ := hf b
    rw [← mem_comap f U a, ← mem_comap f V a, h]
  · intro hf b
    have hZ : IsClosed (comap f '' basic b) :=
      hf.isClosedMap _ (isClopen_basic b).isClosed
    have hW : IsClosed (comap f '' (basic b)ᶜ) :=
      hf.isClosedMap _ (isClopen_basic b).compl.isClosed
    have hZW : comap f '' basic b ⊆ (comap f '' (basic b)ᶜ)ᶜ := by
      rintro _ ⟨U, hU, rfl⟩ ⟨V, hV, heq⟩
      exact hV (hf.injective heq ▸ hU)
    obtain ⟨C, hC, hZC, hCW⟩ := exists_clopen_of_closed_subset_open hZ hW.isOpen_compl hZW
    obtain ⟨a, ha⟩ := basicHom_surjective (B := A) (⟨C, hC⟩ : Clopens (Stone A))
    have haC : basic a = C := congrArg (fun c : Clopens (Stone A) ↦ (c : Set (Stone A))) ha
    have hpre : comap f ⁻¹' C = basic b := by
      ext U
      constructor
      · intro hU
        by_contra hn
        exact hCW hU ⟨U, hn, rfl⟩
      · intro hU
        exact hZC ⟨U, hU, rfl⟩
    refine ⟨a, basic_injective ?_⟩
    rw [← preimage_comap_basic, haC, hpre]

/-- The complete correspondence on maps in Proposition 9.2, pp. 63–64 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: pullback of ultrafilters is continuous, and conjugating pullback on clopens by
the Boolean representations is its inverse. An injective homomorphism has a surjective
map on points: otherwise a basic clopen disjoint from the closed image represents a
nonzero element mapped to zero. Conversely, a surjection makes pullback injective on
subsets. A surjective homomorphism gives an injective map on ultrafilters, hence a closed
embedding. Conversely, a closed embedding extends each clopen by separating the closed
images of it and its complement with an ambient clopen, so pullback on clopens is onto. -/
theorem mapCorrespondence (A B : Type*) [BooleanAlgebra A] [BooleanAlgebra B] :
    ∃ e : BoundedLatticeHom A B ≃ C(Stone B, Stone A),
      (∀ (f : BoundedLatticeHom A B) (U : Stone B) (a : A),
        a ∈ (e f U).val ↔ f a ∈ U.val) ∧
      (∀ f : BoundedLatticeHom A B,
        (Function.Injective f ↔ Function.Surjective (e f)) ∧
        (Function.Surjective f ↔ IsClosedEmbedding (e f))) :=
  ⟨homEquiv, mem_comap, fun f ↦
    ⟨injective_iff_surjective_comap f, surjective_iff_isClosedEmbedding_comap f⟩⟩

end Paper.Stone
