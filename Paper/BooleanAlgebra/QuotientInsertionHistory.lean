import Paper.BooleanAlgebra.StageIndexing

/-!
# Local histories and the online kernel-selection rule

Source: Definition 8.7 and the successor paragraph of Theorem 8.2,
printed pp. 60--62 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v

namespace Paper

/-- The part of a stage diagram visible when choosing the insertion at `γ`.
Only stages at most `γ` occur. No future carrier or map is an input to a local rule.
The recursion supplies compatible diagrams; the selection rule itself needs no such laws. -/
structure QuotientInsertionHistory (F : TestFamily.{u}) (Q : Type v)
    [CompleteBooleanAlgebra Q] (γ : F.Index) where
  stage : Set.Iic (γ : InsertionChainIndex F) → InsertionStage.{u}
  embedding : ∀ {α β : Set.Iic (γ : InsertionChainIndex F)}, α ≤ β →
    BoundedLatticeHom (stage α).Carrier (stage β).Carrier
  size : ∀ α, Cardinal.mk (stage α).Carrier ≤ F.lam
  quotient : BoundedLatticeHom (stage ⟨(γ : InsertionChainIndex F), le_refl (γ : InsertionChainIndex F)⟩).Carrier Q

namespace QuotientInsertionHistory

variable {F : TestFamily.{u}} {Q : Type v} [CompleteBooleanAlgebra Q]
  {γ : F.Index}

/-- Elements outside all strictly earlier stage images in a local history. -/
def newElements (H : QuotientInsertionHistory F Q γ)
    (β : Set.Iic (γ : InsertionChainIndex F)) : Set (H.stage β).Carrier :=
  Set.univ \ ⋃ (α : Set.Iic (γ : InsertionChainIndex F)) (hα : α < β),
    Set.range (H.embedding hα.le)

/-- A birth stage and a new element at that stage, both already present at `γ`. -/
abbrev Candidate (H : QuotientInsertionHistory F Q γ) :=
  Σ β : Set.Iic γ, H.newElements ⟨β.val, WithTop.coe_le_coe.mpr β.property⟩

/-- The reserved turn of a candidate, computed from the local indexing rule. -/
noncomputable def turn (H : QuotientInsertionHistory F Q γ)
    (τ : (F.Index × F.Index) ↪ F.Index) (c : H.Candidate) : F.Index :=
  τ (c.1.val, indexStageSubset F.lam _ (H.size _) c.2)

/-- The candidate's image at the current stage. -/
def image (H : QuotientInsertionHistory F Q γ) (c : H.Candidate) :
    (H.stage ⟨(γ : InsertionChainIndex F), le_refl (γ : InsertionChainIndex F)⟩).Carrier :=
  H.embedding (show (⟨c.1.val, WithTop.coe_le_coe.mpr c.1.property⟩ :
    Set.Iic (γ : InsertionChainIndex F)) ≤ ⟨(γ : InsertionChainIndex F), le_refl (γ : InsertionChainIndex F)⟩ from
      WithTop.coe_le_coe.mpr c.1.property) c.2.val

/-- An injective reservation assigns distinct turns to distinct local candidates.

Source: Definition 8.7, p. 60. Equality of turns first identifies the birth stages and
local indices. At the identified birth stage, injectivity of `indexStageSubset` identifies
the elements. Subtype proof fields do not affect the candidate. -/
theorem turn_injective (H : QuotientInsertionHistory F Q γ)
    (τ : (F.Index × F.Index) ↪ F.Index) : Function.Injective (H.turn τ) := by
  rintro ⟨β, x⟩ ⟨β', x'⟩ h
  have hp := τ.injective h
  have hβ : β = β' := Subtype.ext (congrArg Prod.fst hp)
  subst β'
  have hx : x = x' := (indexStageSubset F.lam _ (H.size _)).injective
    (congrArg Prod.snd hp)
  subst x'
  rfl

/-- Select the positive kernel element assigned to this turn, or zero if none is assigned.
All stages and maps used here belong to the supplied local history. -/
noncomputable def kernelPoint (H : QuotientInsertionHistory F Q γ)
    (τ : (F.Index × F.Index) ↪ F.Index) : (H.stage ⟨(γ : InsertionChainIndex F), le_refl (γ : InsertionChainIndex F)⟩).Carrier := by
  classical
  exact if h : ∃ c : H.Candidate,
      H.turn τ c = γ ∧ ⊥ < H.image c ∧ H.quotient (H.image c) = ⊥ then
    H.image h.choose else ⊥

/-- The local rule always chooses an element killed by the current quotient.

Source: the successor paragraph of Theorem 8.2, pp. 61--62. In the active case this is
part of the chosen witness. Otherwise the point is zero, which every bounded hom kills. -/
theorem kernelPoint_killed (H : QuotientInsertionHistory F Q γ)
    (τ : (F.Index × F.Index) ↪ F.Index) : H.quotient (H.kernelPoint τ) = ⊥ := by
  classical
  unfold kernelPoint
  split_ifs with h
  · exact h.choose_spec.2.2
  · exact map_bot H.quotient

/-- A positive kernel candidate is exactly the point selected at its reserved turn.

Source: Definition 8.7 and the successor paragraph of Theorem 8.2, pp. 60--62. The
candidate witnesses the active branch. Injectivity of the reservation and of the local
index identifies the chosen witness with this candidate. -/
theorem kernelPoint_eq (H : QuotientInsertionHistory F Q γ)
    (τ : (F.Index × F.Index) ↪ F.Index) (c : H.Candidate)
    (hturn : H.turn τ c = γ) (hpos : ⊥ < H.image c)
    (hkill : H.quotient (H.image c) = ⊥) : H.kernelPoint τ = H.image c := by
  classical
  have hex : ∃ c : H.Candidate,
      H.turn τ c = γ ∧ ⊥ < H.image c ∧ H.quotient (H.image c) = ⊥ :=
    ⟨c, hturn, hpos, hkill⟩
  rw [kernelPoint, dite_eq_left hex]
  exact congrArg H.image (H.turn_injective τ ((Classical.choose_spec hex).1.trans hturn.symm))

end QuotientInsertionHistory

namespace InsertionChain

/-- Restrict a complete recorded chain to the data visible at the current proper stage. -/
def quotientHistory {F : TestFamily.{u}} (K : InsertionChain F)
    {Q : Type v} [CompleteBooleanAlgebra Q]
    (q : ∀ α, BoundedLatticeHom (K.stage α).Carrier Q)
    (hsize : ∀ β : F.Index, Cardinal.mk (K.stage (β : InsertionChainIndex F)).Carrier ≤ F.lam)
    (γ : F.Index) : QuotientInsertionHistory F Q γ where
  stage := fun α ↦ K.stage α.val
  embedding := fun h ↦ K.embedding h
  size := fun α ↦ by
    rcases WithTop.ne_top_iff_exists.mp ((ne_of_lt (lt_of_le_of_lt α.property (WithTop.coe_lt_top γ))))
      with ⟨β, hβ⟩
    exact hβ ▸ hsize β
  quotient := q γ

/-- Restricting the index set to a local history retains exactly the earlier images.

Source: Definition 8.7, p. 60. An index below `β ≤ γ` belongs to the restricted history.
Conversely every earlier restricted index is an earlier full index. The stage carriers
and the maps on those indices are unchanged by restriction. -/
theorem quotientHistory_newElements {F : TestFamily.{u}} (K : InsertionChain F)
    {Q : Type v} [CompleteBooleanAlgebra Q]
    (q : ∀ α, BoundedLatticeHom (K.stage α).Carrier Q)
    (hsize : ∀ β : F.Index, Cardinal.mk (K.stage (β : InsertionChainIndex F)).Carrier ≤ F.lam)
    {β γ : F.Index} (hβ : β ≤ γ) :
    (K.quotientHistory q hsize γ).newElements
      ⟨β, WithTop.coe_le_coe.mpr hβ⟩ = K.newElements β := by
  ext x
  constructor
  · intro hx
    refine ⟨Set.mem_univ _, ?_⟩
    intro hfull
    obtain ⟨α, hfull⟩ := Set.mem_iUnion.mp hfull
    obtain ⟨hα, y, hy⟩ := Set.mem_iUnion.mp hfull
    exact hx.2 (Set.mem_iUnion.mpr
      ⟨⟨α, hα.le.trans (WithTop.coe_le_coe.mpr hβ)⟩,
        Set.mem_iUnion.mpr ⟨hα, y, hy⟩⟩)
  · intro hx
    refine ⟨Set.mem_univ _, ?_⟩
    intro hlocal
    obtain ⟨α, hlocal⟩ := Set.mem_iUnion.mp hlocal
    obtain ⟨hα, y, hy⟩ := Set.mem_iUnion.mp hlocal
    exact hx.2 (Set.mem_iUnion.mpr ⟨α.val, Set.mem_iUnion.mpr ⟨hα, y, hy⟩⟩)

end InsertionChain
end Paper

namespace Paper.InsertionChain

/-- The online rule on a restricted history recognizes every positive kernel element at its
reserved turn.

Source: Definition 8.7 and the successor paragraph of Theorem 8.2, pp. 60--62. The lower
bound on the reservation puts the birth stage in the restricted history. Its new-element
set is unchanged by restriction. The index is unchanged too, because `indexStageSubset`
uses the same carrier, the same element, and propositionally irrelevant size proofs. The
candidate therefore has the prescribed turn and image, and `kernelPoint_eq` applies. -/
theorem quotientHistory_kernelPoint_eq {F : TestFamily.{u}} (K : InsertionChain F)
    {Q : Type v} [CompleteBooleanAlgebra Q]
    (q : ∀ α, BoundedLatticeHom (K.stage α).Carrier Q)
    (hsize : ∀ β : F.Index, Cardinal.mk (K.stage (β : InsertionChainIndex F)).Carrier ≤ F.lam)
    (τ : (F.Index × F.Index) ↪ F.Index) (hτ : ∀ β ξ : F.Index, β ≤ τ (β, ξ))
    (β : F.Index) (x : K.newElements β) :
    let ξ := indexStageSubset F.lam (K.newElements β) (hsize β) x
    let γ := τ (β, ξ)
    let y := K.embedding (WithTop.coe_le_coe.mpr (hτ β ξ)) x.val
    ⊥ < y → q (γ : InsertionChainIndex F) y = ⊥ →
      (K.quotientHistory q hsize γ).kernelPoint τ = y := by
  dsimp only
  let ξ := indexStageSubset F.lam (K.newElements β) (hsize β) x
  let γ := τ (β, ξ)
  let H := K.quotientHistory q hsize γ
  let xH : H.newElements ⟨β, WithTop.coe_le_coe.mpr (hτ β ξ)⟩ :=
    ⟨x.val, by
      rw [K.quotientHistory_newElements q hsize (hτ β ξ)]
      exact x.property⟩
  let c : H.Candidate := ⟨⟨β, hτ β ξ⟩, xH⟩
  have hturn : H.turn τ c = γ := rfl
  intro hpos hkill
  exact H.kernelPoint_eq τ c hturn hpos hkill

end Paper.InsertionChain
