import Mathlib.SetTheory.Cardinal.Regular

/-!
# The cardinals used in the tree construction

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the parameter choices on page 23
and Lemma 4.5 (Cardinal bounds) on page 24.

The three cardinals are bound locally in the theorem: `c = 2 ^ ℵ₀`, `θ = 2 ^ c`,
and `lam = Order.succ θ`. The last operation is cardinal successor. Cardinal powers
and regularity are Mathlib's notions, with no extra hypotheses on the continuum.
-/

open scoped Cardinal

universe u

namespace Paper

/-- The successor cardinal of `2 ^ (2 ^ ℵ₀)` is regular, and both this successor and
`2 ^ (2 ^ ℵ₀)` are unchanged by taking their `c`-th or countable cardinal powers,
where `c = 2 ^ ℵ₀`.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 4.5, page 24, with the
parameter choices and infinite-cardinal product argument on page 23.

Proof: Cantor's theorem gives `ℵ₀ < c < θ`, and cardinal successor gives `θ < lam`.
Every ordinal below the initial ordinal of `lam` has cardinality at most `θ`.
All three cardinals are infinite, so each equals its square, and the initial ordinal
of `lam` is a limit ordinal.

The successor of the infinite cardinal `θ` is regular. In the paper's proof, a cofinal
set `U` in `lam` of size at most `θ` would express `lam` as the union of the initial
segments `α + 1` for `α ∈ U`. Each such segment is still below `lam` and has size at
most `θ`. The union would therefore have size at most `θ * θ = θ`, contradicting
the definition of `lam`. Since every cardinal below `lam` is at most `θ`, this rules
out every cofinal set of size less than `lam` and proves regularity.

A `c`-indexed family of subsets of a set `C` of size `c` corresponds bijectively to
the subset of `C × C` recording membership in each fibre. Thus
`θ ^ c = (2 ^ c) ^ c = 2 ^ (c * c) = 2 ^ c = θ`.

For any function from `C` to the initial ordinal of `lam`, its range has size at
most `c < lam`. Regularity bounds the range by an ordinal `b < lam`. The successor
`α = b + 1` is still below `lam`, so the function has all values below `α`.
For each fixed `α < lam`, there are at most `θ ^ c = θ` such functions: the initial
segment has size at most `θ`, and composing with an injection into a set of size `θ`
injects its function space into that larger function space. The union over the
`lam` possible bounds therefore has size at most `lam * θ ≤ lam * lam = lam`.
Constant functions give the opposite inequality, proving `lam ^ c = lam`.

Finally, for either `κ = θ` or `κ = lam`, constant functions give
`κ ≤ κ ^ ℵ₀`. Extend a function on a countable subset of a set of size `c` by the
value zero on all other positions. Restriction recovers it, so extension is injective
and `κ ^ ℵ₀ ≤ κ ^ c = κ`. Antisymmetry proves both countable-power identities.
All domains used for the constant injections are nonempty. No regularity of `θ`
and no continuum hypothesis is used.
-/
theorem cardinal_bounds :
    let c : Cardinal.{u} := 2 ^ ℵ₀
    let θ : Cardinal.{u} := 2 ^ c
    let lam : Cardinal.{u} := Order.succ θ
    lam.IsRegular ∧ θ ^ c = θ ∧ lam ^ c = lam ∧
      θ ^ ℵ₀ = θ ∧ lam ^ ℵ₀ = lam := by
  classical
  dsimp only
  let c : Cardinal.{u} := 2 ^ ℵ₀
  let θ : Cardinal.{u} := 2 ^ c
  let lam : Cardinal.{u} := Order.succ θ
  change lam.IsRegular ∧ θ ^ c = θ ∧ lam ^ c = lam ∧
    θ ^ ℵ₀ = θ ∧ lam ^ ℵ₀ = lam
  have hc : ℵ₀ ≤ c := (Cardinal.cantor ℵ₀).le
  have hθ : ℵ₀ ≤ θ := hc.trans (Cardinal.cantor c).le
  have hlam : ℵ₀ ≤ lam := hθ.trans (Order.le_succ θ)
  have hreg : lam.IsRegular := Cardinal.isRegular_succ hθ
  have hclt : c < lam := (Cardinal.cantor c).trans (Order.lt_succ θ)
  have hθpow : θ ^ c = θ := by
    change (2 ^ c) ^ c = 2 ^ c
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self hc]
  have hlampow : lam ^ c = lam := by
    let L := lam.ord.ToType
    let C := c.out
    let F : L → Set (C → L) := fun b ↦ {f | ∀ i, f i < b}
    have hL : Cardinal.mk L = lam := Cardinal.mk_ord_toType lam
    have hC : Cardinal.mk C = c := Cardinal.mk_out c
    have hcover : (⋃ b, F b) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro f
      let s : Ordinal.{u} := ⨆ i, (f i).toOrd.val
      have hs : s < lam.ord := Ordinal.iSup_lt_of_lt_cof
        (by simpa only [hC, hreg.cof_ord] using hclt) (fun i ↦ (f i).toOrd.prop)
      let b : L := Ordinal.ToType.mk ⟨s + 1, (Cardinal.isSuccLimit_ord hlam).add_one_lt hs⟩
      apply Set.mem_iUnion.mpr
      refine ⟨b, fun i ↦ ?_⟩
      apply (Ordinal.ToType.mk (o := lam.ord)).symm.lt_iff_lt.mp
      simp only [b, OrderIso.symm_apply_apply]
      exact (Ordinal.le_iSup (fun i ↦ (f i).toOrd.val) i).trans_lt (lt_add_one s)
    have hF (b : L) : Cardinal.mk (F b) ≤ θ := by
      have hb : Cardinal.mk (Set.Iio b) ≤ θ := by
        apply Order.le_of_lt_succ
        have hi := Cardinal.mk_Iio_lt b (by simp [L])
        simpa only [hL] using hi
      calc
        Cardinal.mk (F b) ≤ Cardinal.mk (C → Set.Iio b) :=
          Cardinal.mk_le_of_injective
            (f := fun (f : F b) (i : C) ↦ (⟨f.val i, f.prop i⟩ : Set.Iio b)) (by
              intro f g h
              apply Subtype.ext
              funext i
              exact congrArg Subtype.val (congrFun h i))
        _ = Cardinal.mk (Set.Iio b) ^ c := by rw [Cardinal.mk_arrow, hC]; simp
        _ ≤ θ ^ c := Cardinal.power_le_power_right hb
        _ = θ := hθpow
    apply le_antisymm
    · calc
        lam ^ c = Cardinal.mk (C → L) := by rw [Cardinal.mk_arrow, hC, hL]; simp
        _ = Cardinal.mk (⋃ b, F b) := by rw [hcover, Cardinal.mk_univ]
        _ ≤ Cardinal.mk L * ⨆ b, Cardinal.mk (F b) := Cardinal.mk_iUnion_le F
        _ ≤ lam * θ := mul_le_mul' hL.le (ciSup_le' hF)
        _ ≤ lam * lam := mul_le_mul' le_rfl (Order.le_succ θ)
        _ = lam := Cardinal.mul_eq_self hlam
    · exact Cardinal.self_le_power lam (Cardinal.one_le_aleph0.trans hc)
  refine ⟨hreg, hθpow, hlampow, ?_, ?_⟩
  · exact ((Cardinal.power_le_power_left (Cardinal.power_ne_zero c (by simp)) hc)
      |>.trans_eq hθpow).antisymm (Cardinal.self_le_power θ Cardinal.one_le_aleph0)
  · exact ((Cardinal.power_le_power_left hreg.ne_zero hc).trans_eq hlampow).antisymm
      (Cardinal.self_le_power lam Cardinal.one_le_aleph0)

end Paper
