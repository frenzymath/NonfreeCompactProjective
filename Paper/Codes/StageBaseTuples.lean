import Paper.Codes.BaseSimilarity
import Paper.Codes.StageOrigin
import Paper.BooleanAlgebra.CodeZeroTest

/-!
# The Base-tuple case of stage-code comparison

Source: Definition 7.11, printed pp. 49–50, and the zero-marked-stage case
of Proposition 7.14, p. 52, in `literature/nonfree_tree_algebra_lecture.pdf`.

Only the compared tuples need to come from the base. Other dense elements
and positive insertions elsewhere in the interval are allowed.
-/

namespace Paper

universe u v w x y

/-- Base and insertion codes have different outer symbols, so cannot have the
same shape. Source: Definition 7.11, pp. 49–50. Apply the outer-symbol projection
to a proposed shape equality and use disjointness of the alphabet constructors.
This includes insertions with no old or new inputs. -/
theorem stageCodeBase_shape_ne_insertion
    {A : CodeAlphabet.{x}} {J₀ : Type v} {J : Type w}
    (f : J₀ → J) (c : FiniteCode A J₀)
    {r s : ℕ} (term : BooleanTerm (Fin r ⊕ Fin s))
    (pairs : Fin s → ℕ × ℕ) (marker : J)
    (old : Fin r → FiniteCode (stageCodeAlphabet A) J)
    (pieces : Fin (stageCodePieces pairs).length → FiniteCode (stageCodeAlphabet A) J)
    (nodes : Fin s → J) :
    (stageCodeBase f c).shape ≠ (stageCodeInsertion term pairs marker old pieces nodes).shape := by
  intro h
  have hsymbol := congrArg
    (fun shape : FiniteCodeShape (stageCodeAlphabet A) ↦
      match shape with
      | .slot => none
      | .app symbol _ => some symbol.val) h
  simp [stageCodeBase, stageCodeInsertion, FiniteCode.app, FiniteCode.shape] at hsymbol
  cases Option.some.inj hsymbol

namespace StageCodeAssignment

/-- A dense element whose stage code has a Base shape is retained from the base.
Source: Definition 7.11 and Proposition 7.14's zero-marker case, pp. 49–52.
The origin dichotomy gives a base representative or a new successor description;
the latter has an insertion outer symbol, contradicting the Base shape. -/
theorem base_preimage_of_shape_eq
    {F : TestFamily.{u}} {C : InsertionChain F} {J : Type v}
    {P : StageCodeParameters.{u, v, w} C J} {A : CodeAlphabet.{x}} {J₀ : Type y}
    {includeNode : J₀ → J} {ζ δ : InsertionChainIndex F} {hζδ : ζ ≤ δ}
    {initialCode : (C.stage ζ).dense → FiniteCode A J₀}
    (assignment : StageCodeAssignment C P A includeNode ζ δ hζδ initialCode)
    (β : InsertionChainIndex F) (hζβ : ζ ≤ β) (hβδ : β ≤ δ)
    (a : (C.stage β).dense) (c : FiniteCode A J₀)
    (hshape : (assignment.code β hζβ hβδ a).shape = (stageCodeBase includeNode c).shape) :
    ∃ b : (C.stage ζ).dense, C.codeDenseMap hζβ b = a := by
  rcases assignment.origin β hζβ hβδ a with ⟨b, hb, _⟩ |
    ⟨α, hζα, hαβ, b, hnew, _, hcode⟩
  · exact ⟨b, hb⟩
  · rw [hcode] at hshape
    exact (stageCodeBase_shape_ne_insertion includeNode c _ _ _ _ _ _ hshape.symm).elim

/-- Equal stage-code shapes agree on whether the elements have base origins.
Source: Definition 7.11 and Proposition 7.14's zero-marker case, pp. 49–52.
A base preimage gives a Base-shaped code by retention. The previous theorem
then supplies a base preimage on the other side, in either direction. -/
theorem base_preimage_iff_of_shape_eq
    {F : TestFamily.{u}} {C : InsertionChain F} {J : Type v}
    {P : StageCodeParameters.{u, v, w} C J} {A : CodeAlphabet.{x}} {J₀ : Type y}
    {includeNode : J₀ → J} {ζ δ : InsertionChainIndex F} {hζδ : ζ ≤ δ}
    {initialCode : (C.stage ζ).dense → FiniteCode A J₀}
    (assignment : StageCodeAssignment C P A includeNode ζ δ hζδ initialCode)
    (β γ : InsertionChainIndex F) (hζβ : ζ ≤ β) (hβδ : β ≤ δ)
    (hζγ : ζ ≤ γ) (hγδ : γ ≤ δ)
    (a : (C.stage β).dense) (b : (C.stage γ).dense)
    (hshape : (assignment.code β hζβ hβδ a).shape =
      (assignment.code γ hζγ hγδ b).shape) :
    (∃ a₀ : (C.stage ζ).dense, C.codeDenseMap hζβ a₀ = a) ↔
      ∃ b₀ : (C.stage ζ).dense, C.codeDenseMap hζγ b₀ = b := by
  constructor
  · rintro ⟨a₀, rfl⟩
    apply assignment.base_preimage_of_shape_eq γ hζγ hγδ b (initialCode a₀)
    rw [← hshape, assignment.retain ζ β le_rfl hζβ hβδ, assignment.base_code]
  · rintro ⟨b₀, rfl⟩
    apply assignment.base_preimage_of_shape_eq β hζβ hβδ a (initialCode b₀)
    rw [hshape, assignment.retain ζ γ le_rfl hζγ hγδ, assignment.base_code]

/-- Similar tuples with base origins transfer all zero tests, even if the interval
also contains positive insertions. Only the first tuple needs base preimages.
Source: the zero-marker case of Proposition 7.14, p. 52. Equal shapes give base
origins for the second tuple. Retention and Base similarity reflection transfer
the comparison to the initial ordinary representation, and injective stage maps
preserve and reflect the resulting zero tests. The tuples may lie at different
stages, as needed after removing their respective last marked stages. -/
theorem zero_iff_of_base_preimages
    {F : TestFamily.{u}} {C : InsertionChain F}
    {L₀ : Set (Ordinal.{v})} {I₀ : Tree L₀}
    {L : Set (Ordinal.{w})} {I : Tree L} {A : CodeAlphabet.{x}}
    {P : StageCodeParameters.{u, w + 1, y} C I.Node}
    {includeNode : I₀.Node → I.Node}
    {ζ δ : InsertionChainIndex F} {hζδ : ζ ≤ δ}
    {initialCode : (C.stage ζ).dense → FiniteCode A I₀.Node}
    (assignment : StageCodeAssignment C P A includeNode ζ δ hζδ initialCode)
    (hinitial : CodeRepresentation.IsOrdinary
      (fun a : (C.stage ζ).dense ↦ Code.finite (initialCode a)))
    (hroot : includeNode I₀.root = I.root)
    (htypes : ∀ {n : ℕ} (a b : Fin n → I₀.Node),
      Tree.qftp (includeNode ∘ a) = Tree.qftp (includeNode ∘ b) →
        Tree.qftp a = Tree.qftp b)
    (β γ : InsertionChainIndex F) (hζβ : ζ ≤ β) (hβδ : β ≤ δ)
    (hζγ : ζ ≤ γ) (hγδ : γ ≤ δ)
    {n : ℕ} (a : Fin n → (C.stage β).dense) (b : Fin n → (C.stage γ).dense)
    (hsim : CodeTupleSimilarFin
      (fun i ↦ Code.finite (assignment.code β hζβ hβδ (a i)))
      (fun i ↦ Code.finite (assignment.code γ hζγ hγδ (b i))))
    (hbase : ∀ i, ∃ a₀ : (C.stage ζ).dense, C.codeDenseMap hζβ a₀ = a i)
    (t : FiniteBooleanTerm n) : t.eval a = ⊥ ↔ t.eval b = ⊥ := by
  classical
  have hb : ∀ i, ∃ b₀ : (C.stage ζ).dense, C.codeDenseMap hζγ b₀ = b i := by
    intro i
    apply (assignment.base_preimage_iff_of_shape_eq β γ hζβ hβδ hζγ hγδ
      (a i) (b i) (CodeShape.finite.inj (hsim.1 i))).mp
    exact hbase i
  choose a₀ ha using hbase
  choose b₀ hb using hb
  have hca : (fun i ↦ Code.finite (assignment.code β hζβ hβδ (a i))) =
      (fun i ↦ Code.finite (stageCodeBase includeNode (initialCode (a₀ i)))) := by
    funext i
    rw [← ha i, assignment.retain ζ β le_rfl hζβ hβδ, assignment.base_code]
  have hcb : (fun i ↦ Code.finite (assignment.code γ hζγ hγδ (b i))) =
      (fun i ↦ Code.finite (stageCodeBase includeNode (initialCode (b₀ i)))) := by
    funext i
    rw [← hb i, assignment.retain ζ γ le_rfl hζγ hγδ, assignment.base_code]
  rw [hca, hcb] at hsim
  have hsim₀ := stageCodeBase_similar_reflect includeNode hroot htypes _ _ hsim
  have hz := (CodeRepresentation.isOrdinary_iff_zero_tests
    (fun a : (C.stage ζ).dense ↦ Code.finite (initialCode a))).mp hinitial a₀ b₀ hsim₀ t
  have hza : t.eval a = ⊥ ↔ t.eval a₀ = ⊥ := by
    simpa only [ha] using C.codeDenseMap_eval_eq_bot_iff hζβ a₀ t
  have hzb : t.eval b = ⊥ ↔ t.eval b₀ = ⊥ := by
    simpa only [hb] using C.codeDenseMap_eval_eq_bot_iff hζγ b₀ t
  exact hza.trans (hz.trans hzb.symm)

end StageCodeAssignment

end Paper
