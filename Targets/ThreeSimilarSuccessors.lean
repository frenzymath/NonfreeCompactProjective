import Targets.ExternalParameters
import Paper.Codes.CrossUniversePadding
import Paper.Codes.PaddingParameters
import Paper.Codes.PaddingTransport
import Paper.Codes.SimilarityRecovery

/-!
# Three similar successors

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 4.20, printed
page 34, §4.6.

For the stationary tree `I_γ` and the tagged sum `J_γ` of the other trees,
this is the code-assignment conclusion used in Proposition 3.29.  The
alphabet is arbitrary countable, and only the codes assigned to infinite
nodes are required to be finite.  Similarity is the parameter-free relation
of Definition 3.20, expressed by `CodeTupleSimilarFin` on the two-element
code tuples.  The comparison with the zero-th restriction is the reference
comparison for all three successors, including the reflexive case `m = 0`.
-/

namespace Paper

universe u v

/--
Every code assignment on the tagged sum of the trees other than `γ`, finite
on infinite nodes of `I_γ`, has an infinite node and a level at which the
three pairs formed with the zero-th restriction are similar.

Source: Lemma 4.20 of `literature/nonfree_tree_algebra_lecture.pdf`, printed
page 34.  Proof: choose the injective ordinal length assignment and the root
padding from `CrossUniversePadding.exists_shape_padding_lift` and apply
`tree_family` with initial bound `γ` to the resulting short tuples.  At the branch supplied by `tree_family`,
the assigned code is finite, so its ordered parameter list is a finite fixed
external tuple.  Use `adjoin_fixed_external_parameters` with that tuple and
the matching padded restriction tuples supplied by `tree_family`; its
threshold is valid even when the external parameters are outside the limiting
cut.  At a level past the threshold, the three padded tuples have equal
length and equal type over the earlier cut.  Injectivity of the padding
lengths recovers the common shapes of the three restriction codes.  Select
from each padded tuple the positions belonging to those shapes (and retain
the fixed parameter positions of the branch code).  The selector hypotheses
of `recover_code_tuple_similarity`, together with the restriction lemma for
quantifier-free types, give equality of the joint parameter qftp records.
Thus the two-code tuples consisting of the branch code and each restriction
code are pairwise similar by Definition 3.20.  Repackage the supplied raw
branch as the corresponding infinite node of `stationaryTree γ`.
-/
theorem three_similar_successors
    (γ : (Cardinals.lam.{u}).ord.ToType)
    (A : CodeAlphabet.{v})
    (g : (stationaryTree γ).Node → Code A (omittedStationaryTree γ).Node)
    (hfinite : ∀ v : (stationaryTree γ).Node,
      v.length = Ordinal.omega0 → (g v).IsFinite) :
    ∃ (η : (stationaryTree γ).Node) (_ : η.length = Ordinal.omega0) (n : ℕ),
      ∀ m : Fin 3,
        CodeTupleSimilarFin
          (fun i : Fin 2 ↦
            if i = 0 then g η else g (Tree.Node.restrict η n 0))
          (fun i : Fin 2 ↦
            if i = 0 then g η else g (Tree.Node.restrict η n m)) := by
  classical
  have hpad0 := CrossUniversePadding.exists_shape_padding_lift A
        (TaggedSum.labels (Cardinals.lam.{u}).ord (omittedTags γ))
        (omittedStationaryTree γ)
  rcases hpad0 with ⟨_, ⟨ell, slotIndex, values, pack, hellBounds, hellInj,
      hslots, hpack, hvalues⟩⟩
  let f : (stationaryTree γ).Node → ShortTuple.{u, u + 1} (omittedStationaryTree γ).Node :=
    fun x ↦ pack (g x)
  obtain ⟨ηRaw, hηRaw, β, ν, δ, hstart, hchain, hsup, hδS, hbounds, htuple, hexhaust⟩ :=
    tree_family γ γ f
  let η : (stationaryTree γ).Node := ⟨RawNode.branch ηRaw, hηRaw⟩
  have hηlen : η.length = Ordinal.omega0 := by
    simp [η, Tree.Node.length, RawNode.length]
  have hηfin : ∃ c, g η = Code.finite c := by
    have hf := hfinite η hηlen
    cases hc : g η with
    | finite c => exact ⟨c, rfl⟩
    | countable c => simp [Code.IsFinite, hc] at hf
  obtain ⟨cη, hcη⟩ := hηfin
  let σ : CodeShape A := (g η).shape
  have hσfin : ∃ s : FiniteCodeShape A, σ = .finite s := by
    refine ⟨cη.shape, ?_⟩
    change (g η).shape = CodeShape.finite cη.shape
    rw [hcη]
    rfl
  obtain ⟨sη, hsη⟩ := hσfin
  have hfinSlots : Finite σ.PaddingSlot := by
    rw [hsη]
    exact PaddingParameters.finite_padding_slots sη
  let : Fintype σ.PaddingSlot := Fintype.ofFinite _
  let q : ℕ := Fintype.card σ.PaddingSlot
  let k : ℕ := q + 1
  let slotOf (i : Fin q) : σ.PaddingSlot := (Fintype.equivFin _).symm i
  let w : Fin k → (omittedStationaryTree γ).Node := fun i ↦
    if hi : i.val < q then
      values (g η) (slotIndex σ (slotOf ⟨i.val, hi⟩))
    else (omittedStationaryTree γ).root
  have hNspec : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (ρ : Ordinal.{u})
      (a a' : ρ.ToType → omittedTreeCut γ (δ : Ordinal.{u})),
      Tree.qftpOver (fun i ↦ (a i).val) (omittedTreeCut γ (β n)) =
        Tree.qftpOver (fun i ↦ (a' i).val) (omittedTreeCut γ (β n)) →
      Tree.qftp (Sum.elim w (fun i ↦ (a i).val)) =
        Tree.qftp (Sum.elim w (fun i ↦ (a' i).val)) := by
    exact adjoin_fixed_external_parameters γ γ f ηRaw hηRaw β ν δ
      ⟨hstart, hchain, hsup, hδS, hbounds, htuple, hexhaust⟩ k w
  obtain ⟨N, hN⟩ := hNspec
  let n := N
  obtain ⟨ρ, hρ, v, htv, hq, hvcut⟩ := htuple n
  have htuple' (m : Fin 3) :
      pack (g (Tree.Node.restrict η n m)) = ⟨ρ, hρ, v m⟩ := by
    simpa [f, η, n] using htv m
  have htype (m : Fin 3) :
      Tree.qftpOver (v m) (omittedTreeCut γ (β n)) =
        Tree.qftpOver (v 0) (omittedTreeCut γ (β n)) := hq m
  have hlenR (m : Fin 3) :
      ell (g (Tree.Node.restrict η n m)).shape = ρ := by
    obtain ⟨hh, hcode⟩ := hpack (g (Tree.Node.restrict η n m))
    exact congrArg ShortTuple.length (hcode.symm.trans (htuple' m))
  have hentryR (m : Fin 3) :
      HEq (values (g (Tree.Node.restrict η n m))) (v m) := by
    obtain ⟨hh, hcode⟩ := hpack (g (Tree.Node.restrict η n m))
    have hEq :
        (⟨ell (g (Tree.Node.restrict η n m)).shape, hh,
          values (g (Tree.Node.restrict η n m))⟩ :
            ShortTuple.{u, u + 1} (omittedStationaryTree γ).Node) =
          ⟨ρ, hρ, v m⟩ := hcode.symm.trans (htuple' m)
    exact PaddingTransport.shortTuple_entries_heq hEq
  have hβnextδ : β (n + 1) ≤ (δ : Ordinal.{u}) := by
    rw [hsup]
    exact le_csSup Ordinal.bddAbove_of_small ⟨n + 1, rfl⟩
  have hνδ : ν n < (δ : Ordinal.{u}) := (hchain n).2.trans_le hβnextδ
  have hcut (m : Fin 3) (i : ρ.ToType) :
      v m i ∈ omittedTreeCut γ (δ : Ordinal.{u}) := by
    intro z hz
    exact (mem_omittedTreeCut_iff γ (ν n) (v m i)).mp (hvcut m i) z hz |>.trans hνδ
  let av (m : Fin 3) : ρ.ToType → omittedTreeCut γ (δ : Ordinal.{u}) :=
    fun i ↦ ⟨v m i, hcut m i⟩
  have hqpad (m : Fin 3) :
      Tree.qftp (Sum.elim w (fun i ↦ v 0 i)) =
        Tree.qftp (Sum.elim w (fun i ↦ v m i)) := by
    have hh := hN n (by simp [n]) ρ (av 0) (av m) (by simpa [av] using (htype m).symm)
    simpa [av] using hh
  let r (m : Fin 3) : Code A (omittedStationaryTree γ).Node :=
    g (Tree.Node.restrict η n m)
  have hshape (m : Fin 3) : (r 0).shape = (r m).shape := by
    exact hellInj ((hlenR 0).trans (hlenR m).symm)
  let codes : Fin 2 → Code A (omittedStationaryTree γ).Node :=
    fun i ↦ if i = 0 then g η else r 0
  let codes' (m : Fin 3) : Fin 2 → Code A (omittedStationaryTree γ).Node :=
    fun i ↦ if i = 0 then g η else r m
  let castIndex (m : Fin 3)
      (i : (ell (r m).shape).ToType) : ρ.ToType :=
    cast (congrArg (fun o : Ordinal.{u} ↦ o.ToType) (hlenR m)) i
  let dummy : Fin k := ⟨q, by simp [k]⟩
  let extIndex (a : σ.PaddingSlot) : Fin k :=
    ⟨(Fintype.equivFin σ.PaddingSlot a).val,
      lt_trans (Fintype.equivFin σ.PaddingSlot a).isLt (Nat.lt_succ_self q)⟩
  let select (m : Fin 3) (p : Fin 2 × CodeShape.Address) : Fin k ⊕ ρ.ToType :=
    if h0 : p.1 = 0 then
      if hs : σ.HasSlot p.2 then
        Sum.inl (extIndex ⟨p.2, hs⟩)
      else Sum.inl dummy
    else
      if hs : (r 0).shape.HasSlot p.2 then
        Sum.inr (castIndex 0 (slotIndex (r 0).shape ⟨p.2, hs⟩))
      else Sum.inl dummy
  let padded : Fin k ⊕ ρ.ToType → (omittedStationaryTree γ).Node :=
    Sum.elim w (fun i ↦ v 0 i)
  let padded' (m : Fin 3) : Fin k ⊕ ρ.ToType → (omittedStationaryTree γ).Node :=
    Sum.elim w (fun i ↦ v m i)
  have hval (code : Code A (omittedStationaryTree γ).Node)
      (a : code.shape.PaddingSlot) :
      values code (slotIndex code.shape a) = code.parameterAt a.1 := by
    obtain ⟨j, hj, hvj⟩ := (hvalues code).1 a
    have hp : code.parameterAt a.1 = j := by
      unfold Code.parameterAt
      rw [hj]
    exact hvj.trans hp.symm
  have hentry_at (m : Fin 3) (i : (ell (r m).shape).ToType) :
      values (r m) i = v m (castIndex m i) := by
    have he := hentryR m
    exact congr_heq he (cast_heq (congrArg (fun o : Ordinal.{u} ↦ o.ToType) (hlenR m)) i).symm
  have hpad (m : Fin 3) (p : Fin 2 × CodeShape.Address) :
      padded (select m p) = (codes p.1).parameterAt p.2 ∧
        padded' m (select m p) = (codes' m p.1).parameterAt p.2 := by
    by_cases h0 : p.1 = 0
    · by_cases hs : σ.HasSlot p.2
      · let a : σ.PaddingSlot := ⟨p.2, hs⟩
        have hw : w (extIndex a) = values (g η) (slotIndex σ a) := by
          simp [w, extIndex, q, k, slotOf]
        have hv := hval (g η) a
        constructor <;> simpa [padded, padded', select, h0, hs, a, codes, codes', hw] using hv
      · have hw : w dummy = (omittedStationaryTree γ).root := by
          simp [w, dummy, q, k]
        have hv : (g η).parameterAt p.2 = (omittedStationaryTree γ).root :=
          PaddingParameters.code_parameterAt_root (g η) p.2 (by simpa [σ] using hs)
        constructor <;> simpa [padded, padded', select, h0, hs, codes, codes', hw] using hv.symm
    · by_cases hs : (r 0).shape.HasSlot p.2
      · let a0 : (r 0).shape.PaddingSlot := ⟨p.2, hs⟩
        have hleft := hval (r 0) a0
        have hleft' : values (r 0) (slotIndex (r 0).shape a0) =
            (r 0).parameterAt p.2 := by simpa [a0] using hleft
        have hright : (r m).shape.HasSlot p.2 := by
          rw [← hshape m]
          exact hs
        let am : (r m).shape.PaddingSlot := (hshape m) ▸ a0
        have hrightval := hval (r m) am
        have ha0 : (a0 : CodeShape.Address) = p.2 := rfl
        have ham : (am : CodeShape.Address) = p.2 := by
          calc
            (am : CodeShape.Address) = (a0 : CodeShape.Address) :=
              PaddingTransport.padding_address_transport (hshape m) a0
            _ = p.2 := ha0
        have hrightval' : values (r m) (slotIndex (r m).shape am) =
            (r m).parameterAt p.2 := by simpa [ham] using hrightval
        have hleftentry : values (r 0) (slotIndex (r 0).shape a0) =
            v 0 (castIndex 0 (slotIndex (r 0).shape a0)) := hentry_at 0 _
        have hrightentry : values (r m) (slotIndex (r m).shape am) =
            v m (castIndex m (slotIndex (r m).shape am)) := hentry_at m _
        have hcast :
            castIndex 0 (slotIndex (r 0).shape a0) =
              castIndex m (slotIndex (r m).shape am) := by
          exact PaddingTransport.cast_slot_transport ell slotIndex (hshape m) a0 (hlenR 0) (hlenR m)
        have hwleft : padded (select m p) =
            values (r 0) (slotIndex (r 0).shape a0) := by
          simp [padded, select, h0, hs, a0]
          rw [← hleftentry]
        have hwright : padded' m (select m p) =
            values (r m) (slotIndex (r m).shape am) := by
          simp [padded', select, h0, hs, a0, am]
          rw [hcast, ← hrightentry]
        constructor
        · rw [hwleft, hleft']
          simp [codes, h0]
        · rw [hwright, hrightval']
          simp [codes', h0]
      · have hw : w dummy = (omittedStationaryTree γ).root := by
          simp [w, dummy, q, k]
        have hleftroot := PaddingParameters.code_parameterAt_root (r 0) p.2 hs
        have hrightroot : (r m).parameterAt p.2 = (omittedStationaryTree γ).root :=
          PaddingParameters.code_parameterAt_root (r m) p.2 (by
            intro hm
            apply hs
            rw [hshape m]
            exact hm)
        constructor <;> simp [padded, padded', select, h0, hs, codes, codes', hw, hleftroot, hrightroot]
  have hsim (m : Fin 3) : CodeTupleSimilarFin (codes) (codes' m) := by
    apply recover_code_tuple_similarity ell codes (codes' m) padded (padded' m)
      (select m) hellInj
    · intro i
      fin_cases i
      · rfl
      · exact (hlenR 0).trans (hlenR m).symm
    · exact hpad m
    · exact hqpad m
  refine ⟨η, hηlen, n, ?_⟩
  intro m
  simpa [codes, codes', r] using hsim m

end Paper
