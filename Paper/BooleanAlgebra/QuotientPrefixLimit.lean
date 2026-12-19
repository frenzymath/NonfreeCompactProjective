import Paper.BooleanAlgebra.QuotientInsertionPrefix
import Paper.BooleanAlgebra.QuotientLimitStage

/-!
# Extending compatible quotient prefixes at a nonzero limit

Source: the limit construction after Lemma 7.10 and in Theorem 8.2, printed pp. 49 and 62
of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v

namespace Paper

/-- A compatible family of closed quotient prefixes extends through a nonzero limit,
including the final stage, without changing any earlier data.

Source: the limit construction after Lemma 7.10 and in Theorem 8.2, pp. 49 and 62.

Proof: for every `α < δ` take its stage and quotient from the endpoint of `P α`. Define the
map from `α` to `β` using `P β`, transporting its source along the stage equality furnished
by `hcompat`. Restriction equality identifies every smaller prefix with this diagram, so
identity, composition, density, ccc, complete embeddings, quotient compatibility, size,
and the earlier successor and limit clauses hold. Restrict each complete map to the dense
algebras using `regularEmbedding_dense_restriction`; injectivity of the dense subtype
identifies these with the canonical restrictions. The same injectivity proves their
identity and composition laws. At a limit of the lower-index subtype, the corresponding
ambient index is a nonzero limit: a predecessor in the ambient order would also belong
to this initial segment. Thus the old limit-union clause gives the continuity input.

Apply `exists_quotientLimitStage` to this diagram on `Set.Iio δ`. It is nonempty because
`δ` is a nonzero limit, and inherits a linear well-founded order. Its index cardinal is
at most `F.lam` by subtype inclusion and `InsertionChainIndex.cardinal_mk_le`. Its dense
cardinal bounds follow by subtype inclusion from the endpoint carrier bounds. Use
`F.uncountable.le` and `F.power_aleph0` for the cardinal assumptions. The theorem supplies
`T`, compatible complete cone maps, a quotient, the regular dense cone, size, and coverage.

Adjoin `T` at `δ` to the preceding diagram, use the cone maps into `δ`, and use the identity
there. The cone equations give all new composition and quotient equations. The dense cone
commuting squares give dense membership, and its coverage is exactly the new limit-union
clause. Retain all earlier insertion-step records and all factor lifts; no proper successor
is equal to this nonzero limit. All earlier histories agree under restriction, so every
local point equation persists. Keep the seed from stage zero, which is strictly below `δ`.
Finally restriction to any `α < δ` is exactly `P α`: stage, embedding, quotient and successor
data agree by `hcompat`, and the other fields are proofs. This construction applies equally
when `δ = top` and imposes no size or ccc condition on the external quotient target. -/
theorem exists_limitQuotientInsertionPrefix (F : TestFamily.{u})
    {Q : Type v} [CompleteBooleanAlgebra Q]
    (S : InsertionStage.{u}) (q0 : BoundedLatticeHom S.Carrier Q)
    (iota : ∀ γ : F.Index, BoundedLatticeHom (F.G γ) Q)
    (point : ∀ γ : F.Index, (H : QuotientInsertionHistory F Q γ) →
      (H.stage ⟨(γ : InsertionChainIndex F), le_refl (γ : InsertionChainIndex F)⟩).Carrier)
    (δ : InsertionChainIndex F) (hδ : Order.IsSuccLimit δ)
    (P : ∀ α, α < δ → QuotientInsertionPrefix F Q α)
    (hP : ∀ α hα, (P α hα).Follows S q0 iota point)
    (hcompat : ∀ α β (hα : α < δ) (hβ : β < δ) (hαβ : α < β),
      (P β hβ).restrict hαβ.le = P α hα) :
    ∃ P' : QuotientInsertionPrefix F Q δ,
      P'.Follows S q0 iota point ∧ ∀ α (hα : α < δ), P'.restrict hα.le = P α hα := by
  classical
  let I := Set.Iio δ
  let SS : I → InsertionStage := fun i ↦
    (P i.val i.property).stage ⟨i.val, show i.val ≤ i.val from le_rfl⟩
  let e : ∀ i k : I, i ≤ k → BoundedLatticeHom (SS i).Carrier (SS k).Carrier := by
    intro i k h
    by_cases heq : i = k
    · subst k
      exact BoundedLatticeHom.id _
    · have hlt : i.val < k.val := lt_of_le_of_ne h (by
        intro hval
        exact heq (Subtype.ext hval))
      have hp := hcompat i.val k.val i.property k.property hlt
      have hs0 : (P k.val k.property).stage ⟨i.val, show i.val ≤ k.val from hlt.le⟩ = SS i := by
        exact congrArg (fun R ↦ R.stage ⟨i.val, show i.val ≤ i.val from le_rfl⟩) hp
      have f := (P k.val k.property).embedding
        (α := ⟨i.val, show i.val ≤ k.val from hlt.le⟩)
        (β := ⟨k.val, show k.val ≤ k.val from le_rfl⟩) hlt.le
      exact hs0 ▸ f
  have hI_nonempty : Nonempty I := by
    obtain ⟨x, hx⟩ := not_isMin_iff.mp hδ.1
    exact ⟨⟨x, hx⟩⟩
  have hI_card : Cardinal.mk I ≤ F.lam := by
    exact (Cardinal.mk_subtype_le _).trans (InsertionChainIndex.cardinal_mk_le F)
  have hSS_dense : ∀ i : I, IsOrderDense ((SS i).dense : Set (SS i).Carrier) := by
    intro i
    exact (P i.val i.property).stage_dense ⟨i.val, show i.val ≤ i.val from le_rfl⟩
  have hSS_ccc : ∀ i : I, BooleanAlgebra.IsCCC (SS i).Carrier := by
    intro i
    exact (P i.val i.property).stage_ccc ⟨i.val, show i.val ≤ i.val from le_rfl⟩
  have hSS_eq (i k : I) (h : i ≤ k) :
      (P k.val k.property).stage ⟨i.val, show i.val ≤ k.val from h⟩ = SS i := by
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact congrArg (fun R ↦ R.stage ⟨i.val, show i.val ≤ i.val from le_rfl⟩)
        (hcompat i.val k.val i.property k.property hlt)
    · rfl
  have he : ∀ i k h, BooleanAlgebra.IsJoinPreservingEmbedding (e i k h) := by
    intro i k h
    by_cases heq : i = k
    · subst k
      simpa [e] using
        (show BooleanAlgebra.IsJoinPreservingEmbedding
          (BoundedLatticeHom.id (SS i).Carrier) from
          ⟨Function.injective_id, by intro s; simp⟩)
    · have hlt : i.val < k.val := lt_of_le_of_ne h (by
        intro hval
        exact heq (Subtype.ext hval))
      have hp := hcompat i.val k.val i.property k.property hlt
      have hs0 : (P k.val k.property).stage ⟨i.val, show i.val ≤ k.val from hlt.le⟩ = SS i := by
        exact congrArg (fun R ↦ R.stage ⟨i.val, show i.val ≤ i.val from le_rfl⟩) hp
      simp only [e, dite_eq_right heq]
      have hf := (P k.val k.property).embedding_complete
          (α := ⟨i.val, show i.val ≤ k.val from hlt.le⟩)
          (β := ⟨k.val, show k.val ≤ k.val from le_rfl⟩) hlt.le
      have tr {A B C : InsertionStage.{u}} (hh : A = B)
          (ff : BoundedLatticeHom A.Carrier C.Carrier)
          (hff : BooleanAlgebra.IsJoinPreservingEmbedding ff) :
          BooleanAlgebra.IsJoinPreservingEmbedding
            (hh ▸ ff : BoundedLatticeHom B.Carrier C.Carrier) := by
        cases hh
        exact hff
      exact tr hs0 _ hf
  have hemem : ∀ i k h a, a ∈ (SS i).dense → e i k h a ∈ (SS k).dense := by
    intro i k h a ha
    by_cases heq : i = k
    · subst k
      simpa [e] using ha
    · have hlt : i.val < k.val := lt_of_le_of_ne h (by
        intro hval
        exact heq (Subtype.ext hval))
      have hp := hcompat i.val k.val i.property k.property hlt
      have hs0 : (P k.val k.property).stage ⟨i.val, show i.val ≤ k.val from hlt.le⟩ = SS i := by
        exact congrArg (fun R ↦ R.stage ⟨i.val, show i.val ≤ i.val from le_rfl⟩) hp
      simp only [e, dite_eq_right heq]
      have tr {A B C : InsertionStage.{u}} (hh : A = B)
          (ff : BoundedLatticeHom A.Carrier C.Carrier)
          (hff : ∀ a, a ∈ A.dense → ff a ∈ C.dense) :
          ∀ b, b ∈ B.dense → (hh ▸ ff : BoundedLatticeHom B.Carrier C.Carrier) b ∈ C.dense := by
        cases hh
        exact hff
      exact tr hs0 _
        ((P k.val k.property).embedding_dense
          (α := ⟨i.val, show i.val ≤ k.val from hlt.le⟩)
          (β := ⟨k.val, show k.val ≤ k.val from le_rfl⟩) hlt.le) a ha
  let d : ∀ i k : I, i ≤ k → BoundedLatticeHom (SS i).dense (SS k).dense :=
    fun i k h ↦ Classical.choose (BooleanAlgebra.regularEmbedding_dense_restriction
      (SS i).dense (hSS_dense i) (SS k).dense (e i k h) (he i k h) (hemem i k h))
  have hd : ∀ i k h, (SS k).dense.subtype.comp (d i k h) =
      (e i k h).comp (SS i).dense.subtype := by
    intro i k h
    exact (Classical.choose_spec (BooleanAlgebra.regularEmbedding_dense_restriction
      (SS i).dense (hSS_dense i) (SS k).dense (e i k h) (he i k h) (hemem i k h))).1
  have hdreg : ∀ i k h, BooleanAlgebra.IsRegularEmbedding (d i k h) := by
    intro i k h
    exact (Classical.choose_spec (BooleanAlgebra.regularEmbedding_dense_restriction
      (SS i).dense (hSS_dense i) (SS k).dense (e i k h) (he i k h) (hemem i k h))).2
  have heid (i : I) : e i i le_rfl = BoundedLatticeHom.id (SS i).Carrier := by simp [e]
  have hdid (i : I) : d i i le_rfl = BoundedLatticeHom.id (SS i).dense := by
    apply BoundedLatticeHom.ext
    intro a
    apply Subtype.ext
    exact (DFunLike.congr_fun (hd i i le_rfl) a).trans
      (DFunLike.congr_fun (heid i) (a : (SS i).Carrier))
  have trcomp {F : TestFamily.{u}} {Q : Type v} [CompleteBooleanAlgebra Q]
    {i k l : InsertionChainIndex F} (hik : i ≤ k) (hkl : k ≤ l)
    (Pi : QuotientInsertionPrefix F Q i) (Pk : QuotientInsertionPrefix F Q k)
    (Pl : QuotientInsertionPrefix F Q l)
    (hki : Pk.restrict hik = Pi) (hlk : Pl.restrict hkl = Pk)
    (hli : Pl.restrict (hik.trans hkl) = Pi) :
    let si : Pk.stage ⟨i, hik⟩ = Pi.stage ⟨i, le_refl i⟩ :=
      congrArg (fun R ↦ R.stage ⟨i, le_refl i⟩) hki
    let sk : Pl.stage ⟨k, hkl⟩ = Pk.stage ⟨k, le_refl k⟩ :=
      congrArg (fun R ↦ R.stage ⟨k, le_refl k⟩) hlk
    let sl : Pl.stage ⟨i, hik.trans hkl⟩ = Pi.stage ⟨i, le_refl i⟩ :=
      congrArg (fun R ↦ R.stage ⟨i, le_refl i⟩) hli
    (sk ▸ Pl.embedding (α := ⟨k, hkl⟩) (β := ⟨l, le_refl l⟩) hkl).comp
      (si ▸ Pk.embedding (α := ⟨i, hik⟩) (β := ⟨k, le_refl k⟩) hik) =
    (sl ▸ Pl.embedding (α := ⟨i, hik.trans hkl⟩) (β := ⟨l, le_refl l⟩) (hik.trans hkl)) := by
      subst Pi
      subst Pk
      simp only [QuotientInsertionPrefix.restrict]
      exact (Pl.embedding_comp hik hkl).symm
  have hecomp : ∀ i k l (hik : i ≤ k) (hkl : k ≤ l),
      (e k l hkl).comp (e i k hik) = e i l (hik.trans hkl) := by
    intro i k l hik hkl
    by_cases hik_eq : i = k
    · subst k
      simp [e]
    · by_cases hkl_eq : k = l
      · subst l
        simp [e]
      · have hik_lt : i.val < k.val := lt_of_le_of_ne hik (by
          intro hval
          exact hik_eq (Subtype.ext hval))
        have hkl_lt : k.val < l.val := lt_of_le_of_ne hkl (by
          intro hval
          exact hkl_eq (Subtype.ext hval))
        have hil_eq : i ≠ l := ne_of_lt (show i < l from hik_lt.trans hkl_lt)
        simpa only [e, dite_eq_right hik_eq, dite_eq_right hkl_eq, dite_eq_right hil_eq] using
          trcomp hik hkl (P i.val i.property) (P k.val k.property)
            (P l.val l.property)
            (hcompat i.val k.val i.property k.property hik_lt)
            (hcompat k.val l.val k.property l.property hkl_lt)
            (hcompat i.val l.val i.property l.property (hik_lt.trans hkl_lt))
  have hdcomp : ∀ i k l (hik : i ≤ k) (hkl : k ≤ l),
      (d k l hkl).comp (d i k hik) = d i l (hik.trans hkl) := by
    intro i k l hik hkl
    apply BoundedLatticeHom.ext
    intro a
    apply (SS l).dense.subtype_injective
    change (SS l).dense.subtype (d k l hkl (d i k hik a)) =
      (SS l).dense.subtype (d i l (hik.trans hkl) a)
    calc
      _ = e k l hkl ((SS k).dense.subtype (d i k hik a)) :=
        DFunLike.congr_fun (hd k l hkl) _
      _ = e k l hkl (e i k hik ((SS i).dense.subtype a)) :=
        congrArg (e k l hkl) (DFunLike.congr_fun (hd i k hik) a)
      _ = e i l (hik.trans hkl) ((SS i).dense.subtype a) :=
        DFunLike.congr_fun (hecomp i k l hik hkl) _
      _ = _ := (DFunLike.congr_fun (hd i l (hik.trans hkl)) a).symm
  let q : ∀ i : I, BoundedLatticeHom (SS i).Carrier Q := fun i ↦
    (P i.val i.property).quotient ⟨i.val, show i.val ≤ i.val from le_rfl⟩
  have trq {F : TestFamily.{u}} {Q : Type v} [CompleteBooleanAlgebra Q]
      {i k : InsertionChainIndex F} (hik : i ≤ k)
      (Pi : QuotientInsertionPrefix F Q i) (Pk : QuotientInsertionPrefix F Q k)
      (hki : Pk.restrict hik = Pi) :
      let si : Pk.stage ⟨i, hik⟩ = Pi.stage ⟨i, le_refl i⟩ :=
        congrArg (fun R ↦ R.stage ⟨i, le_refl i⟩) hki
      let fi := si ▸ Pk.embedding (α := ⟨i, hik⟩) (β := ⟨k, le_refl k⟩) hik
      let qi := Pi.quotient ⟨i, le_refl i⟩
      let qk := Pk.quotient ⟨k, le_refl k⟩
      qk.comp fi = qi := by
    subst Pi
    simp only [QuotientInsertionPrefix.restrict]
    exact Pk.quotient_comp hik
  have hq : ∀ i k h, (q k).comp (e i k h) = q i := by
    intro i k h
    by_cases heq : i = k
    · subst k
      simp [q, e]
    · have hlt : i.val < k.val := lt_of_le_of_ne h (by
        intro hval
        exact heq (Subtype.ext hval))
      have hp := hcompat i.val k.val i.property k.property hlt
      have hs0 : (P k.val k.property).stage ⟨i.val, show i.val ≤ k.val from hlt.le⟩ = SS i := by
        exact congrArg (fun R ↦ R.stage ⟨i.val, show i.val ≤ i.val from le_rfl⟩) hp
      simp only [q, e, dite_eq_right heq]
      exact trq hlt.le (P i.val i.property) (P k.val k.property) hp
  have cast_mem {A B : InsertionStage.{u}} (h : A = B) (x : A.Carrier)
      (hx : x ∈ A.dense) : h ▸ x ∈ B.dense := by
    cases h
    exact hx
  have hcontinuous : ∀ i : I, Order.IsSuccLimit i →
      ∀ a : (SS i).dense, ∃ k, ∃ h : k < i, ∃ b, d k i h.le b = a := by
    intro i hi a
    have hiamb : Order.IsSuccLimit i.val := hi.subtypeVal (by
      intro x y hxy hy
      exact lt_of_le_of_lt hxy hy)
    obtain ⟨α, hα, x, hx, heq⟩ :=
      (P i.val i.property).limit_union
        ⟨i.val, show i.val ≤ i.val from le_rfl⟩ hiamb (a : (SS i).Carrier) a.property
    let k : I := ⟨α.val, (show α.val < i.val from hα).trans i.property⟩
    have hk : k < i := hα
    have hki : k.val < i.val := hα
    have hp := hcompat k.val i.val k.property i.property hki
    have hstage : (P i.val i.property).stage α =
        (P k.val k.property).stage ⟨k.val, show k.val ≤ k.val from le_rfl⟩ := by
      calc
        (P i.val i.property).stage α =
            (P i.val i.property).stage ⟨k.val, show k.val ≤ i.val from hα.le⟩ := rfl
        _ = (P k.val k.property).stage ⟨k.val, show k.val ≤ k.val from le_rfl⟩ := by
          exact congrArg (fun R ↦ R.stage ⟨k.val, show k.val ≤ k.val from le_rfl⟩) hp
    let b0 : ((P k.val k.property).stage ⟨k.val, show k.val ≤ k.val from le_rfl⟩).Carrier :=
      hstage ▸ x
    have hb0 : b0 ∈ ((P k.val k.property).stage
        ⟨k.val, show k.val ≤ k.val from le_rfl⟩).dense := by
      exact cast_mem hstage x hx
    let b : (SS k).dense := ⟨b0, by simpa [SS] using hb0⟩
    refine ⟨k, hk, b, ?_⟩
    apply Subtype.ext
    change (SS i).dense.subtype (d k i hk.le b) = (a : (SS i).Carrier)
    calc
      _ = e k i hk.le (b : (SS k).Carrier) := DFunLike.congr_fun (hd k i hk.le) b
      _ = _ := by
        have hki_ne : k ≠ i := ne_of_lt hk
        simp only [e, dite_eq_right hki_ne]
        have trapply {A B C : InsertionStage.{u}} (hh : A = B)
            (ff : BoundedLatticeHom A.Carrier C.Carrier) (x : A.Carrier) :
            (hh ▸ ff : BoundedLatticeHom B.Carrier C.Carrier) (hh ▸ x) = ff x := by
          cases hh
          rfl
        change (hstage ▸ (P i.val i.property).embedding
            (α := α) (β := ⟨i.val, show i.val ≤ i.val from le_rfl⟩) hα.le)
            (hstage ▸ x) = _
        exact (trapply hstage _ x).trans heq
    
  have hsize : ∀ i : I, Cardinal.mk (SS i).dense ≤ F.lam := by
    intro i
    exact (Cardinal.mk_subtype_le _).trans
      ((P i.val i.property).size ⟨i.val, show i.val ≤ i.val from le_rfl⟩)
  obtain ⟨T, E, r, hTccc, hTdense, hTsize, hE, hEcomp, hr, J, hJ, hJreg,
      hJcomp, hJcover⟩ :=
    exists_quotientLimitStage (I := I) SS hSS_dense hSS_ccc e he d hd hdreg hdid hdcomp
      hcontinuous q hq F.uncountable.le F.power_aleph0 hI_card hsize
  let stage : Set.Iic δ → InsertionStage.{u} := fun α ↦
    if hα : α.val < δ then SS ⟨α.val, hα⟩ else T
  have stage_old (α : Set.Iic δ) (hα : α.val < δ) :
      stage α = SS ⟨α.val, hα⟩ := by simp [stage, hα]
  have stage_new (α : Set.Iic δ) (hα : ¬ α.val < δ) : stage α = T := by simp [stage, hα]
  let castHom {A B A' B' : InsertionStage.{u}} (ha : A = A') (hb : B = B')
      (f : BoundedLatticeHom A.Carrier B.Carrier) :
      BoundedLatticeHom A'.Carrier B'.Carrier := by
    cases ha
    cases hb
    exact f
  have castJPE {A B A' B' : InsertionStage.{u}} (ha : A = A') (hb : B = B')
      (f : BoundedLatticeHom A.Carrier B.Carrier)
      (hf : BooleanAlgebra.IsJoinPreservingEmbedding f) :
      BooleanAlgebra.IsJoinPreservingEmbedding (castHom ha hb f) := by
    cases ha
    cases hb
    exact hf
  have castHom_id {A A' : InsertionStage.{u}} (ha : A = A') :
      castHom ha ha (BoundedLatticeHom.id A.Carrier) = BoundedLatticeHom.id A'.Carrier := by
    cases ha
    rfl
  have castHom_comp {A B C A' B' C' : InsertionStage.{u}}
      (ha : A = A') (hb : B = B') (hc : C = C')
      (f : BoundedLatticeHom A.Carrier B.Carrier)
      (g : BoundedLatticeHom B.Carrier C.Carrier) :
      (castHom hb hc g).comp (castHom ha hb f) = castHom ha hc (g.comp f) := by
    cases ha
    cases hb
    cases hc
    rfl
  let emb : ∀ {α β : Set.Iic δ}, α ≤ β →
      BoundedLatticeHom (stage α).Carrier (stage β).Carrier := by
    intro α β h
    by_cases hβ : β.val < δ
    · have hα : α.val < δ := lt_of_le_of_lt h hβ
      exact castHom (stage_old α hα).symm (stage_old β hβ).symm
        (e ⟨α.val, hα⟩ ⟨β.val, hβ⟩ h)
    · by_cases hα : α.val < δ
      · exact castHom (stage_old α hα).symm (stage_new β hβ).symm (E ⟨α.val, hα⟩)
      · exact castHom (stage_new α hα).symm (stage_new β hβ).symm (BoundedLatticeHom.id T.Carrier)
  have hstageccc (α : Set.Iic δ) : BooleanAlgebra.IsCCC (stage α).Carrier := by
    by_cases hα : α.val < δ
    · rw [stage_old α hα]
      exact hSS_ccc ⟨α.val, hα⟩
    · rw [stage_new α hα]
      exact hTccc
  have hstagedense (α : Set.Iic δ) : IsOrderDense ((stage α).dense : Set (stage α).Carrier) := by
    by_cases hα : α.val < δ
    · rw [stage_old α hα]
      exact hSS_dense ⟨α.val, hα⟩
    · rw [stage_new α hα]
      exact hTdense
  have hstagesize (α : Set.Iic δ) : Cardinal.mk (stage α).Carrier ≤ F.lam := by
    by_cases hα : α.val < δ
    · rw [stage_old α hα]
      exact (P α.val hα).size ⟨α.val, show α.val ≤ α.val from le_rfl⟩
    · rw [stage_new α hα]
      exact hTsize
  have hemb : ∀ {α β : Set.Iic δ} (h : α ≤ β),
      BooleanAlgebra.IsJoinPreservingEmbedding (emb h) := by
    intro α β h
    by_cases hβ : β.val < δ
    · have hα : α.val < δ := lt_of_le_of_lt h hβ
      simpa only [emb, dite_eq_left hβ] using
        castJPE (stage_old α hα).symm (stage_old β hβ).symm
          (e ⟨α.val, hα⟩ ⟨β.val, hβ⟩ h) (he ⟨α.val, hα⟩ ⟨β.val, hβ⟩ h)
    · by_cases hα : α.val < δ
      · simpa only [emb, dite_eq_right hβ, dite_eq_left hα] using
          castJPE (stage_old α hα).symm (stage_new β hβ).symm (E ⟨α.val, hα⟩)
            (hE ⟨α.val, hα⟩)
      · simpa only [emb, dite_eq_right hβ, dite_eq_right hα] using
          castJPE (stage_new α hα).symm (stage_new β hβ).symm
            (BoundedLatticeHom.id T.Carrier) ⟨Function.injective_id, by intro s; simp⟩
  have hembid (α : Set.Iic δ) : emb (le_refl α) = BoundedLatticeHom.id (stage α).Carrier := by
    by_cases hα : α.val < δ
    · simp only [emb, dite_eq_left hα]
      rw [heid]
      exact castHom_id (stage_old α hα).symm
    · simp only [emb, dite_eq_right hα]
      exact castHom_id (stage_new α hα).symm
  have hembcomp : ∀ {α β γ : Set.Iic δ} (hab : α ≤ β) (hbc : β ≤ γ),
      emb (hab.trans hbc) = (emb hbc).comp (emb hab) := by
    intro α β γ hab hbc
    by_cases hγ : γ.val < δ
    · have hβ : β.val < δ := lt_of_le_of_lt hbc hγ
      have hα : α.val < δ := lt_of_le_of_lt hab hβ
      simp only [emb, dite_eq_left hβ, dite_eq_left hγ]
      rw [castHom_comp, hecomp]
      rfl
    · by_cases hβ : β.val < δ
      · have hα : α.val < δ := lt_of_le_of_lt hab hβ
        simp only [emb, dite_eq_left hα, dite_eq_left hβ, dite_eq_right hγ]
        rw [castHom_comp, hEcomp]
      · by_cases hα : α.val < δ
        · simp only [emb, dite_eq_left hα, dite_eq_right hβ, dite_eq_right hγ]
          rw [castHom_comp]
          rfl
        · simp only [emb, dite_eq_right hα, dite_eq_right hβ, dite_eq_right hγ]
          rw [castHom_comp]
          rfl
  have cast_dense {A B A' B' : InsertionStage.{u}} (ha : A = A') (hb : B = B')
      (f : BoundedLatticeHom A.Carrier B.Carrier)
      (hf : ∀ a, a ∈ A.dense → f a ∈ B.dense) :
      ∀ a, a ∈ A'.dense → castHom ha hb f a ∈ B'.dense := by
    cases ha
    cases hb
    exact hf
  have hembdense : ∀ {α β : Set.Iic δ} (h : α ≤ β) a,
      a ∈ (stage α).dense → emb h a ∈ (stage β).dense := by
    intro α β h a ha
    by_cases hβ : β.val < δ
    · have hα : α.val < δ := lt_of_le_of_lt h hβ
      simpa only [emb, dite_eq_left hβ] using
        cast_dense (stage_old α hα).symm (stage_old β hβ).symm
          (e ⟨α.val, hα⟩ ⟨β.val, hβ⟩ h) (hemem _ _ h) a ha
    · by_cases hα : α.val < δ
      · simpa only [emb, dite_eq_right hβ, dite_eq_left hα] using
          cast_dense (stage_old α hα).symm (stage_new β hβ).symm (E ⟨α.val, hα⟩)
            (by
              intro x hx
              have hh := DFunLike.congr_fun (hJ ⟨α.val, hα⟩) ⟨x, hx⟩
              exact hh ▸ (J ⟨α.val, hα⟩ ⟨x, hx⟩).property) a ha
      · simpa only [emb, dite_eq_right hβ, dite_eq_right hα] using
          cast_dense (stage_new α hα).symm (stage_new β hβ).symm
            (BoundedLatticeHom.id T.Carrier) (fun a ha ↦ ha) a ha
  let castQ {A A' : InsertionStage.{u}} (ha : A = A')
      (f : BoundedLatticeHom A.Carrier Q) : BoundedLatticeHom A'.Carrier Q := by
    cases ha
    exact f
  have castQ_comp {A B A' B' : InsertionStage.{u}} (ha : A = A') (hb : B = B')
      (f : BoundedLatticeHom A.Carrier B.Carrier) (g : BoundedLatticeHom B.Carrier Q) :
      (castQ hb g).comp (castHom ha hb f) = castQ ha (g.comp f) := by
    cases ha
    cases hb
    rfl
  let quotient : ∀ α, BoundedLatticeHom (stage α).Carrier Q := fun α ↦
    if hα : α.val < δ then castQ (stage_old α hα).symm (q ⟨α.val, hα⟩)
    else castQ (stage_new α hα).symm r
  have hquotient : ∀ {α β : Set.Iic δ} (h : α ≤ β),
      (quotient β).comp (emb h) = quotient α := by
    intro α β h
    by_cases hβ : β.val < δ
    · have hα : α.val < δ := lt_of_le_of_lt h hβ
      simp only [quotient, emb, dite_eq_left hβ, dite_eq_left hα]
      rw [castQ_comp, hq]
    · by_cases hα : α.val < δ
      · simp only [quotient, emb, dite_eq_right hβ, dite_eq_left hα]
        rw [castQ_comp, hr]
      · simp only [quotient, emb, dite_eq_right hβ, dite_eq_right hα]
        rw [castQ_comp]
        rfl
  have hcompat_le (i k : I) (h : i ≤ k) :
      (P k.val k.property).restrict h = P i.val i.property := by
    rcases lt_or_eq_of_le h with hlt | heq
    · exact hcompat i.val k.val i.property k.property hlt
    · have hik : i = k := heq
      subst k
      exact QuotientInsertionPrefix.restrict_self _
  have trheq {A B C : InsertionStage.{u}} (hh : A = B)
      (ff : BoundedLatticeHom A.Carrier C.Carrier) :
      HEq (hh ▸ ff : BoundedLatticeHom B.Carrier C.Carrier) ff := by
    cases hh
    rfl
  have tr_id {A B : InsertionStage.{u}} (hh : A = B) :
      HEq (BoundedLatticeHom.id A.Carrier) (BoundedLatticeHom.id B.Carrier) := by
    cases hh
    rfl
  have restriction_embedding {i k : InsertionChainIndex F} (hik : i ≤ k)
      (Pi : QuotientInsertionPrefix F Q i) (Pk : QuotientInsertionPrefix F Q k)
      (hh : Pk.restrict hik = Pi) (a b : Set.Iic i) (hab : a ≤ b) :
      HEq (Pi.embedding hab)
        (Pk.embedding (α := ⟨a.val, a.property.trans hik⟩)
          (β := ⟨b.val, b.property.trans hik⟩) hab) := by
    subst Pi
    rfl
  have old_e (i k B : I) (hik : i ≤ k) (hkB : k ≤ B) :
      HEq (e i k hik)
        ((P B.val B.property).embedding
          (α := ⟨i.val, hik.trans hkB⟩) (β := ⟨k.val, hkB⟩) hik) := by
    by_cases heq : i = k
    · subst k
      rw [heid, (P B.val B.property).embedding_id]
      exact tr_id (hSS_eq i B hkB).symm
    · have hlt : i.val < k.val := lt_of_le_of_ne hik (by
        intro hh
        exact heq (Subtype.ext hh))
      simp only [e, dite_eq_right heq]
      exact (trheq _ _).trans (restriction_embedding hkB
        (P k.val k.property) (P B.val B.property) (hcompat_le k B hkB)
        ⟨i.val, hik⟩ ⟨k.val, show k.val ≤ k.val from le_rfl⟩ hik)
  have restriction_quotient {i k : InsertionChainIndex F} (hik : i ≤ k)
      (Pi : QuotientInsertionPrefix F Q i) (Pk : QuotientInsertionPrefix F Q k)
      (hh : Pk.restrict hik = Pi) (a : Set.Iic i) :
      HEq (Pi.quotient a) (Pk.quotient ⟨a.val, a.property.trans hik⟩) := by
    subst Pi
    rfl
  have castHom_heq {A B A' B' : InsertionStage.{u}} (ha : A = A') (hb : B = B')
      (f : BoundedLatticeHom A.Carrier B.Carrier) : HEq (castHom ha hb f) f := by
    cases ha
    cases hb
    rfl
  have castQ_heq {A A' : InsertionStage.{u}} (ha : A = A')
      (f : BoundedLatticeHom A.Carrier Q) : HEq (castQ ha f) f := by
    cases ha
    rfl
  let Data (β : InsertionChainIndex F) :=
    Σ st : Set.Iic β → InsertionStage.{u},
      (∀ a b : Set.Iic β, a ≤ b → BoundedLatticeHom (st a).Carrier (st b).Carrier) ×
      (∀ a, BoundedLatticeHom (st a).Carrier Q)
  let oldData (β : InsertionChainIndex F) (hβ : β < δ) : Data β :=
    ⟨(P β hβ).stage, (fun a b h ↦ (P β hβ).embedding (α := a) (β := b) h),
      (P β hβ).quotient⟩
  let newData (β : InsertionChainIndex F) (hβ : β ≤ δ) : Data β :=
    ⟨fun a ↦ stage ⟨a.val, a.property.trans hβ⟩,
      (fun a b h ↦ emb (α := ⟨a.val, a.property.trans hβ⟩)
        (β := ⟨b.val, b.property.trans hβ⟩) h),
      fun a ↦ quotient ⟨a.val, a.property.trans hβ⟩⟩
  have hdata (β : InsertionChainIndex F) (hβ : β < δ) :
      newData β hβ.le = oldData β hβ := by
    have hs : (newData β hβ.le).1 = (oldData β hβ).1 := by
      funext a
      exact (stage_old _ (lt_of_le_of_lt a.property hβ)).trans
        (hSS_eq ⟨a.val, lt_of_le_of_lt a.property hβ⟩ ⟨β, hβ⟩ a.property).symm
    have heq : HEq (newData β hβ.le).2.1 (oldData β hβ).2.1 := by
      apply Function.hfunext rfl
      intro a a' haa
      cases eq_of_heq haa
      apply Function.hfunext rfl
      intro b b' hbb
      cases eq_of_heq hbb
      apply Function.hfunext rfl
      intro h h' _
      change HEq (emb (α := ⟨a.val, a.property.trans hβ.le⟩)
        (β := ⟨b.val, b.property.trans hβ.le⟩) h) ((P β hβ).embedding h')
      have hb : b.val < δ := lt_of_le_of_lt b.property hβ
      simp only [emb, dite_eq_left hb]
      exact (castHom_heq _ _ _).trans
        (old_e ⟨a.val, lt_of_le_of_lt a.property hβ⟩ ⟨b.val, hb⟩ ⟨β, hβ⟩ h b.property)
    have hqe : HEq (newData β hβ.le).2.2 (oldData β hβ).2.2 := by
      apply Function.hfunext rfl
      intro a a' haa
      cases eq_of_heq haa
      change HEq (quotient ⟨a.val, a.property.trans hβ.le⟩) ((P β hβ).quotient a)
      have ha : a.val < δ := lt_of_le_of_lt a.property hβ
      simp only [quotient, dite_eq_left ha]
      exact (castQ_heq _ _).trans (restriction_quotient a.property
        (P a.val ha) (P β hβ) (hcompat_le ⟨a.val, ha⟩ ⟨β, hβ⟩ a.property)
        ⟨a.val, show a.val ≤ a.val from le_rfl⟩)
    have pair_heq {A C : Type u} {B D : Type (max u v)} {a : A} {b : B} {c : C} {d : D}
        (hac : HEq a c) (hbd : HEq b d) : HEq (a, b) (c, d) := by
      cases hac
      cases hbd
      rfl
    exact Sigma.ext hs (pair_heq heq hqe)
  let Step {β : InsertionChainIndex F} (D : Data β) (γ : F.Index)
      (hγ : InsertionChainIndex.succ F γ ≤ β) :=
    InsertionChainStep
      (D.1 ⟨γ, (Order.le_succ (γ : InsertionChainIndex F)).trans hγ⟩)
      (D.1 ⟨InsertionChainIndex.succ F γ, hγ⟩) γ
      (D.2.1 ⟨γ, (Order.le_succ (γ : InsertionChainIndex F)).trans hγ⟩
        ⟨InsertionChainIndex.succ F γ, hγ⟩ (Order.le_succ (γ : InsertionChainIndex F)))
  have hsucc_lt (γ : F.Index) (hγ : InsertionChainIndex.succ F γ ≤ δ) :
      InsertionChainIndex.succ F γ < δ := by
    apply lt_of_le_of_ne hγ
    intro hh
    have hh' := hδ
    rw [← hh] at hh'
    exact (not_isMax_iff.mpr ⟨⊤, WithTop.coe_lt_top γ⟩) hh'.isMax
  let successor : ∀ (γ : F.Index) (hγ : InsertionChainIndex.succ F γ ≤ δ),
      InsertionChainStep
        (stage ⟨γ, (Order.le_succ (γ : InsertionChainIndex F)).trans hγ⟩)
        (stage ⟨InsertionChainIndex.succ F γ, hγ⟩) γ
        (emb (Order.le_succ (γ : InsertionChainIndex F))) := by
    intro γ hγ
    change Step (newData (InsertionChainIndex.succ F γ) hγ) γ le_rfl
    exact Eq.mpr (congrArg (fun D ↦ Step D γ le_rfl)
      (hdata (InsertionChainIndex.succ F γ) (hsucc_lt γ hγ)))
      ((P (InsertionChainIndex.succ F γ) (hsucc_lt γ hγ)).successor γ le_rfl)
  let Cover {β : InsertionChainIndex F} (D : Data β) : Prop :=
    ∀ a : (D.1 ⟨β, show β ≤ β from le_rfl⟩).Carrier,
      a ∈ (D.1 ⟨β, show β ≤ β from le_rfl⟩).dense →
      ∃ (α : Set.Iic β) (hα : α.val < β) (x : (D.1 α).Carrier),
        x ∈ (D.1 α).dense ∧
        D.2.1 α ⟨β, show β ≤ β from le_rfl⟩ hα.le x = a
  have cover_old (β : InsertionChainIndex F) (hβ : β < δ)
      (hlim : Order.IsSuccLimit β) : Cover (newData β hβ.le) := by
    rw [hdata β hβ]
    exact (P β hβ).limit_union ⟨β, show β ≤ β from le_rfl⟩ hlim
  have cast_apply {A B A' B' : InsertionStage.{u}} (ha : A = A') (hb : B = B')
      (f : BoundedLatticeHom A.Carrier B.Carrier) (x : A.Carrier) :
      castHom ha hb f (ha ▸ x) = hb ▸ f x := by
    cases ha
    cases hb
    rfl
  have cast_cancel {A B : InsertionStage.{u}} (h : A = B) (a : A.Carrier) :
      (h.symm ▸ (h ▸ a) : A.Carrier) = a := by
    cases h
    rfl
  have cover_top : Cover (newData δ le_rfl) := by
    intro a ha
    let β : Set.Iic δ := ⟨δ, show δ ≤ δ from le_rfl⟩
    have hβ : ¬ β.val < δ := lt_irrefl δ
    let aT : T.Carrier := (stage_new β hβ) ▸ a
    have haT : aT ∈ T.dense := cast_mem (stage_new β hβ) a ha
    obtain ⟨i, b, hb⟩ := hJcover ⟨aT, haT⟩
    let α : Set.Iic δ := ⟨i.val, show i.val ≤ δ from i.property.le⟩
    let x : (stage α).Carrier := (stage_old α i.property).symm ▸ b.val
    have hx : x ∈ (stage α).dense :=
      cast_mem (stage_old α i.property).symm b.val b.property
    refine ⟨α, i.property, x, hx, ?_⟩
    change emb (α := α) (β := β) i.property.le x = a
    have hα : α.val < δ := i.property
    simp only [emb, dite_eq_right hβ, dite_eq_left hα]
    change castHom (stage_old α i.property).symm (stage_new β hβ).symm
      (E i) ((stage_old α i.property).symm ▸ b.val) = a
    rw [cast_apply]
    have hb' : E i b.val = aT :=
      (DFunLike.congr_fun (hJ i) b).symm.trans (congrArg Subtype.val hb)
    rw [hb']
    exact cast_cancel (stage_new β hβ) a
  have hlimit : ∀ (β : Set.Iic δ), Order.IsSuccLimit β.val →
      ∀ a : (stage β).Carrier, a ∈ (stage β).dense →
      ∃ (α : Set.Iic δ) (hα : α < β) (x : (stage α).Carrier),
        x ∈ (stage α).dense ∧ emb hα.le x = a := by
    intro β hlim a ha
    rcases lt_or_eq_of_le (show β.val ≤ δ from β.property) with hβ | hβ
    · obtain ⟨α, hα, x, hx, heq⟩ := cover_old β.val hβ hlim a ha
      exact ⟨⟨α.val, show α.val ≤ δ from α.property.trans β.property⟩, hα, x, hx, heq⟩
    · have hβ' : β = ⟨δ, show δ ≤ δ from le_rfl⟩ := Subtype.ext hβ
      subst β
      exact cover_top a ha
  let R : QuotientInsertionPrefix F Q δ :=
    { stage := stage
      stage_ccc := hstageccc
      stage_dense := hstagedense
      size := hstagesize
      embedding := emb
      embedding_complete := hemb
      embedding_id := hembid
      embedding_comp := hembcomp
      embedding_dense := hembdense
      quotient := quotient
      quotient_comp := hquotient
      successor := successor
      limit_union := hlimit }
  let core {β : InsertionChainIndex F} (A : QuotientInsertionPrefix F Q β) : Data β :=
    ⟨A.stage, (fun a b h ↦ A.embedding (α := a) (β := b) h), A.quotient⟩
  have prefix_ext {β : InsertionChainIndex F} (A B : QuotientInsertionPrefix F Q β)
      (hd : core A = core B) (hstep : HEq A.successor B.successor) : A = B := by
    cases A with
    | mk ast ac ad asz ae aec aei aeco aed aq aqc astep alu =>
      cases B with
      | mk bst bc bd bsz be bec bei beco bed bq bqc bstep blu =>
        dsimp only [core] at hd
        have hs := (Sigma.mk.inj hd).1
        cases hs
        have hp := eq_of_heq (Sigma.mk.inj hd).2
        have heq : @ae = @be := by
          funext a b h
          exact congrFun (congrFun (congrFun (congrArg Prod.fst hp) a) b) h
        cases heq
        have hqe := congrArg Prod.snd hp
        cases hqe
        cases eq_of_heq hstep
        rfl
  have restriction_successor {i k : InsertionChainIndex F} (hik : i ≤ k)
      (Pi : QuotientInsertionPrefix F Q i) (Pk : QuotientInsertionPrefix F Q k)
      (hh : Pk.restrict hik = Pi) (γ : F.Index)
      (hγ : InsertionChainIndex.succ F γ ≤ i) :
      HEq (Pi.successor γ hγ) (Pk.successor γ (hγ.trans hik)) := by
    subst Pi
    rfl
  have hrestrict (β : InsertionChainIndex F) (hβ : β < δ) :
      R.restrict hβ.le = P β hβ := by
    apply prefix_ext
    · exact hdata β hβ
    · apply Function.hfunext rfl
      intro γ γ' heq
      cases eq_of_heq heq
      apply Function.hfunext rfl
      intro hγ hγ' _
      change HEq (successor γ (hγ.trans hβ.le)) ((P β hβ).successor γ hγ')
      dsimp only [successor]
      exact (cast_heq _ _).trans (restriction_successor hγ
        (P (InsertionChainIndex.succ F γ) (hsucc_lt γ (hγ.trans hβ.le)))
        (P β hβ)
        (hcompat_le ⟨InsertionChainIndex.succ F γ, hsucc_lt γ (hγ.trans hβ.le)⟩
          ⟨β, hβ⟩ hγ) γ le_rfl)
  refine ⟨R, ?_, hrestrict⟩
  have hz : (InsertionChainIndex.zero F : InsertionChainIndex F) < δ := by
    obtain ⟨x, hx⟩ := not_isMin_iff.mp hδ.1
    exact lt_of_le_of_lt (InsertionChainIndex.zero_le F x) hx
  have hzF := hP (InsertionChainIndex.zero F) hz
  rw [← hrestrict (InsertionChainIndex.zero F) hz] at hzF
  refine ⟨hzF.1, hzF.2.1, ?_, ?_⟩
  · intro γ hγ
    have hsF := hP (InsertionChainIndex.succ F γ) (hsucc_lt γ hγ)
    rw [← hrestrict (InsertionChainIndex.succ F γ) (hsucc_lt γ hγ)] at hsF
    exact hsF.2.2.1 γ le_rfl
  · intro γ hγ
    have hsF := hP (InsertionChainIndex.succ F γ) (hsucc_lt γ hγ)
    rw [← hrestrict (InsertionChainIndex.succ F γ) (hsucc_lt γ hγ)] at hsF
    exact hsF.2.2.2 γ le_rfl

end Paper
