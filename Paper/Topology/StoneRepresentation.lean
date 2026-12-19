import Paper.Topology.Stone
import Mathlib.Topology.Compactness.Bases

/-!
# The Boolean representation by clopens

Source: Proposition 9.2, pp. 63–64 of `literature/nonfree_tree_algebra_lecture.pdf`.
Ultrafilter membership embeds the Stone space as the closed set of Boolean characters
in the compact product of copies of `Bool`. Basic clopens then represent every clopen.
-/

open Set TopologicalSpace Topology
open scoped Topology

namespace Paper.Stone

variable {B : Type*} [BooleanAlgebra B]

/-- Lemma 2.13 realizes every ultrafilter as a Boolean character. -/
theorem exists_character (U : Stone B) :
    ∃ f : BoundedLatticeHom B Bool, (U.val : Set B) = f ⁻¹' {true} :=
  ((twoValuedPoints B).2.1 _).mp ⟨U.val, U.property, rfl⟩

/-- The characteristic homomorphism of an ultrafilter (Proposition 9.2). -/
noncomputable def character (U : Stone B) : BoundedLatticeHom B Bool :=
  (exists_character U).choose

/-- Characteristic homomorphisms record membership (Lemma 2.13). -/
theorem mem_character (U : Stone B) (b : B) : b ∈ U.val ↔ character U b = true := by
  change b ∈ (U.val : Set B) ↔ _
  rw [(exists_character U).choose_spec]
  rfl

/-- Every Boolean character is represented by an ultrafilter (Lemma 2.13). -/
theorem exists_point (f : BoundedLatticeHom B Bool) :
    ∃ U : Stone B, ∀ b, b ∈ U.val ↔ f b = true := by
  obtain ⟨U, hU, h⟩ := ((twoValuedPoints B).2.1 (f ⁻¹' {true})).mpr ⟨f, rfl⟩
  exact ⟨⟨U, hU⟩, fun b ↦ by change b ∈ (U : Set B) ↔ _; rw [h]; rfl⟩

/-- The ultrafilter of a Boolean character (Lemma 2.13). -/
noncomputable def ofHom (f : BoundedLatticeHom B Bool) : Stone B :=
  (exists_point f).choose

/-- The ultrafilter of a character is its true fiber (Lemma 2.13). -/
@[simp] theorem mem_ofHom (f : BoundedLatticeHom B Bool) (b : B) :
    b ∈ (ofHom f).val ↔ f b = true := (exists_point f).choose_spec b

/-- Ultrafilters are determined by membership (Definition 9.1). -/
@[ext] theorem ext {U V : Stone B} (h : ∀ b, b ∈ U.val ↔ b ∈ V.val) : U = V :=
  Subtype.ext (SetLike.ext h)

/-- Basic membership is ultrafilter membership (Definition 9.1). -/
@[simp] theorem mem_basic (U : Stone B) (b : B) : U ∈ basic b ↔ b ∈ U.val := Iff.rfl

/-- The basic set of zero is empty (Proposition 9.2). -/
@[simp] theorem basic_bot : basic (⊥ : B) = ∅ := by
  ext U
  rw [mem_basic, mem_character]
  simp

/-- The basic set of the unit is the whole space (Proposition 9.2). -/
@[simp] theorem basic_top : basic (⊤ : B) = univ := by
  ext U
  simp

/-- Meets become intersections (Proposition 9.2). -/
@[simp] theorem basic_inf (a b : B) : basic (a ⊓ b) = basic a ∩ basic b := by
  ext U
  exact Order.PFilter.inf_mem_iff

/-- Joins become unions (Proposition 9.2). -/
@[simp] theorem basic_sup (a b : B) : basic (a ⊔ b) = basic a ∪ basic b := by
  ext U
  simp only [mem_basic, mem_character, map_sup, mem_union]
  cases character U a <;> cases character U b <;> decide

/-- Complements become set complements (Proposition 9.2). -/
@[simp] theorem basic_compl (b : B) : basic bᶜ = (basic b)ᶜ := by
  ext U
  simp [mem_character, map_compl']

/-- Basic sets are open in the generating topology (Definition 9.1). -/
theorem isOpen_basic (b : B) : IsOpen (basic b) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (mem_range_self b)

/-- The generators are clopen (Proposition 9.2). -/
theorem isClopen_basic (b : B) : IsClopen (basic b) :=
  ⟨by rw [← isOpen_compl_iff, ← basic_compl]; exact isOpen_basic _, isOpen_basic _⟩

/-- The indicated generators are a basis (Definition 9.1). -/
theorem isTopologicalBasis_basic : IsTopologicalBasis (range (basic (B := B))) where
  exists_subset_inter := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ U hU
    exact ⟨basic (a ⊓ b), mem_range_self _, by simpa using hU, by simp⟩
  sUnion_eq := by
    apply Set.eq_univ_of_forall
    intro U
    exact mem_sUnion.mpr ⟨basic ⊤, mem_range_self _, by simp⟩
  eq_generateFrom := rfl

/-- The coordinate character map is continuous (Proposition 9.2). -/
theorem continuous_character : Continuous (fun U : Stone B ↦ (character U : B → Bool)) := by
  apply continuous_pi
  intro b
  rw [continuous_bool_rng true]
  convert isClopen_basic b using 1
  ext U
  exact (mem_character U b).symm

/-- The topology is induced by membership characters (Proposition 9.2). -/
theorem isEmbedding_character :
    IsEmbedding (fun U : Stone B ↦ (character U : B → Bool)) where
  eq_induced := by
    apply le_antisymm continuous_character.le_induced
    apply le_generateFrom
    rintro _ ⟨b, rfl⟩
    have ho : IsOpen {f : B → Bool | f b = true} :=
      (isOpen_discrete ({true} : Set Bool)).preimage
        (show Continuous (fun f : B → Bool ↦ f b) from continuous_apply b)
    convert isOpen_induced ho using 1
    ext U
    exact mem_character U b
  injective := by
    intro U V h
    apply ext
    intro b
    rw [mem_character, mem_character]
    exact congrArg (· = true) (congrFun h b) |>.to_iff

/-- The image of the character embedding is closed (Proposition 9.2).

Proof: the image is exactly the functions preserving zero, unit, binary meet and
binary join. Each of these equations is closed in the product of discrete copies
of `Bool`. Lemma 2.13 supplies the ultrafilter for every function satisfying them. -/
theorem isClosed_range_character :
    IsClosed (range (fun U : Stone B ↦ (character U : B → Bool))) := by
  have heq : range (fun U : Stone B ↦ (character U : B → Bool)) =
      {f : B → Bool | f ⊥ = ⊥ ∧ f ⊤ = ⊤ ∧
        (∀ a b, f (a ⊓ b) = f a ⊓ f b) ∧ (∀ a b, f (a ⊔ b) = f a ⊔ f b)} := by
    ext f
    constructor
    · rintro ⟨U, rfl⟩
      exact ⟨map_bot _, map_top _, map_inf _, map_sup _⟩
    · rintro ⟨h0, h1, hi, hs⟩
      let g : BoundedLatticeHom B Bool :=
        { toFun := f, map_bot' := h0, map_top' := h1, map_inf' := hi, map_sup' := hs }
      obtain ⟨U, hU⟩ := exists_point g
      refine ⟨U, funext fun b ↦ ?_⟩
      have h := (mem_character U b).symm.trans (hU b)
      cases character U b <;> cases hfb : f b <;> simp_all [g]
  rw [heq]
  simp only [ofPred_and, ofPred_forall]
  have hc (b : B) : Continuous (fun f : B → Bool ↦ f b) := continuous_apply b
  apply IsClosed.inter (isClosed_eq (hc _) continuous_const)
  apply IsClosed.inter (isClosed_eq (hc _) continuous_const)
  apply IsClosed.inter
  · exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_eq (hc _)
        ((continuous_of_discreteTopology (f := fun p : Bool × Bool ↦ p.1 ⊓ p.2)).comp
          ((hc a).prodMk (hc b)))
  · exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_eq (hc _)
        ((continuous_of_discreteTopology (f := fun p : Bool × Bool ↦ p.1 ⊔ p.2)).comp
          ((hc a).prodMk (hc b)))

/-- Stone spaces are compact (Proposition 9.2). -/
instance instCompactSpace : CompactSpace (Stone B) :=
  (show IsClosedEmbedding (fun U : Stone B ↦ (character U : B → Bool)) from
    ⟨isEmbedding_character, isClosed_range_character⟩).compactSpace

/-- Stone spaces are Hausdorff (Proposition 9.2). -/
instance instT2Space : T2Space (Stone B) := isEmbedding_character.t2Space

/-- Stone spaces are totally disconnected (Proposition 9.2). -/
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (Stone B) :=
  isEmbedding_character.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- The Boolean homomorphism taking an element to its basic clopen (Proposition 9.2). -/
def basicHom : BoundedLatticeHom B (Clopens (Stone B)) where
  toFun b := ⟨basic b, isClopen_basic b⟩
  map_bot' := by apply Clopens.ext; exact basic_bot
  map_top' := by apply Clopens.ext; exact basic_top
  map_inf' a b := by apply Clopens.ext; exact basic_inf a b
  map_sup' a b := by apply Clopens.ext; exact basic_sup a b

/-- The representation reflects Boolean order (Proposition 9.2).

Proof: if `a ≰ b`, the nonzero element `a ⊓ bᶜ` has a two-valued point by Lemma 2.13.
Its ultrafilter belongs to `[a]` and not to `[b]`, contradicting inclusion. -/
theorem basic_subset_iff (a b : B) : basic a ⊆ basic b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hab
    have hn : a ⊓ bᶜ ≠ ⊥ := by
      intro hz
      have hz' : a \ b = ⊥ := by rw [_root_.sdiff_eq]; exact hz
      exact hab (sdiff_eq_bot_iff.mp hz')
    obtain ⟨f, hf⟩ := (twoValuedPoints B).2.2 _ hn
    obtain ⟨U, hU⟩ := exists_point f
    have hm : a ⊓ bᶜ ∈ U.val := (hU _).mpr hf
    have ha : U ∈ basic a := (Order.PFilter.inf_mem_iff.mp hm).1
    have hc : U ∈ basic bᶜ := (Order.PFilter.inf_mem_iff.mp hm).2
    rw [basic_compl] at hc
    exact hc (h ha)
  · intro h U hU
    exact Order.PFilter.mem_of_le h hU

/-- Every clopen is a basic clopen (Proposition 9.2).

Proof: a clopen is compact; its cover by contained basic opens therefore has a
finite subcover. A finite union of basic opens is the basic open of the finite join. -/
theorem basicHom_surjective : Function.Surjective (basicHom (B := B)) := by
  classical
  intro c
  obtain ⟨s, hs, heq⟩ := eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open
    basic isTopologicalBasis_basic (c : Set (Stone B)) c.isClosed.isCompact c.isOpen
  refine ⟨hs.toFinset.sup id, Clopens.ext ?_⟩
  change basic (hs.toFinset.sup id) = _
  rw [heq]
  have hf : ∀ t : Finset B, basic (t.sup id) = ⋃ i ∈ t, basic i := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih => simp [basic_sup, ih]
  simpa only [hs.mem_toFinset] using hf hs.toFinset

/-- The canonical Boolean representation is an order isomorphism (Proposition 9.2). -/
noncomputable def clopenOrderIso : B ≃o Clopens (Stone B) :=
  { Equiv.ofBijective basicHom
      ⟨fun a b h ↦ le_antisymm
        ((basic_subset_iff a b).mp (by
          change (basicHom a : Set (Stone B)) ⊆ (basicHom b : Set (Stone B))
          rw [h]))
        ((basic_subset_iff b a).mp (by
          change (basicHom b : Set (Stone B)) ⊆ (basicHom a : Set (Stone B))
          rw [h])),
        basicHom_surjective⟩ with
    map_rel_iff' := basic_subset_iff _ _ }

/-- The representation and Stone-space properties of Proposition 9.2, pp. 63–64 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: identify the ultrafilters with the closed space of Boolean characters in
`B → Bool`. The four homomorphism equations define a closed set, so Tychonoff compactness
and the character embedding give the three space properties. Clopen generation and
compactness make every clopen a finite union of basic clopens; Lemma 2.13 separates
Boolean elements, so the resulting Boolean homomorphism is an order isomorphism. -/
theorem representation (B : Type*) [BooleanAlgebra B] :
    CompactSpace (Stone B) ∧ T2Space (Stone B) ∧ TotallyDisconnectedSpace (Stone B) ∧
      ∃ e : B ≃o Clopens (Stone B), ∀ b, (e b : Set (Stone B)) = basic b :=
  ⟨inferInstance, inferInstance, inferInstance, clopenOrderIso, fun _ ↦ rfl⟩

end Paper.Stone
