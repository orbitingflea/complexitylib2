/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import Batteries.Data.Nat.Basic
public import CslibFrontier.Computability.WordRAM.AddressSpace
public import CslibFrontier.DataStructure.Memory.BitSlice
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Semantic Bit-Level Views and Footprints over `AddressSpaceStore`

Pure semantic bit-lens layer linking `Cslib.WordRAM.AddressSpace` and `AddressSpaceStore` to
`BitPackedArray.readBitSlice` and flat `Memory.Modifies` without changing the `AddressSpace`
instruction set or adding `DataStructure` imports under `Computability/WordRAM/AddressSpace/`.

An `AddressSpace` flattens little-endian into a `1`-bit `AddressSpace` via `AddressSpace.toBits`
(empty when `width = 0`), and a `BitLayout I K` assigns pairwise-disjoint `BitSpan`s across host
ports `I` to logical ports `K`, projecting any store via `AddressSpace.slice` (which truncates at
the host frontier, so `BitLayout.modifies_get` and `BitLayout.get_eq_of_disjoint` both require
every referenced host port to lie outside `F.resize`).

## Main definitions

* `Cslib.WordRAM.AddressSpace.ofMem`, `Cslib.WordRAM.AddressSpace.toBits`: zero-filled flat-memory
  view and little-endian `1`-bit flattening (empty at `width = 0`).
* `Cslib.WordRAM.AddressSpace.readBits`, `Cslib.WordRAM.AddressSpace.packWords`: little-endian
  `k`-bit slice extraction from `toBits` (via `Nat.ofBits`) and repacking into `w`-bit words.
* `ofMemStore`: single-port `AddressSpaceStore Unit` wrapping `AddressSpace.ofMem`.
* `StoreFootprint`, `StoreFootprint.only`: per-port writable bit sets plus resizable-port set, and
  the non-resizing footprint covering all bits of a chosen port set.
* `ModifiesStore`: bit-level framing relation preserving widths, non-resized frontiers, store
  boundedness, and untouched `toBits` entries.
* `BitSpan`, `BitSpan.bits`, `BitSpan.get`: contiguous host bit interval, its `Set.Ico` carrier,
  and its frontier-truncating `1`-bit slice projection.
* `BitLayout`, `BitLayout.get`, `BitLayout.lift`, `BitLayout.ofPrefix`: pairwise-disjoint family
  of `BitSpan`s, store projection, non-resizing footprint pushforward, and single-list contiguous
  prefix-sum constructor.

## Main results

* `ModifiesStore.mono`, `ModifiesStore.trans`, `ModifiesStore.toBits_eq`: footprint monotonicity,
  sequential composition, and exact `toBits` equality of untouched non-resized ports (without
  requiring store boundedness).
* `ModifiesStore.of_memory_modifies_bits`: lifts flat `Memory.Modifies` on
  `[sb, sb + packedWords tot 1 w)` and single-bit `readBitSlice` equality over the full padded
  window `o < packedWords tot 1 w * w` into `ModifiesStore` on `ofMemStore w fr`.
* `readBits_ofMem_eq_readBitSlice`, `readBitSlice_packWords`, `readBits_prepend_toBits`:
  agreement of `readBits` with in-frontier `readBitSlice` (for `k ≤ w`), round-trip reading from
  `packWords`, and reading across `AddressSpace.prependBank` of flattened bit streams.
* `BitSpan.readBits_get`, `BitSpan.get_eq_of_disjoint`: offset-shifting `readBits` and exact
  preservation of a single disjoint `BitSpan`.
* `BitLayout.ofPrefix_off_succ`: adjacent-span offset recurrence for `BitLayout.ofPrefix`.
* `BitLayout.modifies_get`, `BitLayout.modifies_get_of_bits`, `BitLayout.get_eq_of_disjoint`:
  restriction of `ModifiesStore`, direct lifting from single-bit `readBits` agreement on `ofMem`
  (without word-fit assumptions), and exact view preservation across disjoint, non-resized
  `BitLayout` projections.
* `BitLayout.readBitSlice_eq_of_modifies`, `BitLayout.readBitSlice_eq_of_modifies_of_fits`:
  recovery of in-frontier `readBitSlice` equality inside one span (for `k ≤ w` with no word-fit
  assumption, and for arbitrary `k` when the second backing word fits in `w` bits).
* `Cslib.WordRAM.AddressSpace.ofMem_bounded`: boundedness of `AddressSpace.ofMem w fr mem` when
  every cell strictly below `fr` fits in `w` bits.
-/

public section

namespace Cslib.WordRAM.AddressSpace

/-- View the first `fr` cells of a flat `w`-bit backing map `mem` as an `AddressSpace`,
zero-filling every cell at or above `fr`. -/
@[expose] def ofMem (w fr : ℕ) (mem : ℕ → ℕ) : AddressSpace :=
  ⟨w, fr, fun a => if a < fr then mem a else 0⟩

/-- `ofMem w fr mem` is bounded whenever every cell strictly below `fr` fits in `w` bits. -/
theorem ofMem_bounded {w fr : ℕ} {mem : ℕ → ℕ} (hm : ∀ a < fr, Fits w (mem a)) :
    (ofMem w fr mem).Bounded :=
  ⟨fun a (ha : a < fr) => Eq.mpr (congrArg (Fits w) (ite_eq_left ha)) (hm a ha),
    fun a (ha : fr ≤ a) => ite_eq_right (Nat.not_lt_of_ge ha)⟩

/-- Flatten an `AddressSpace` into a little-endian `1`-bit `AddressSpace` of frontier
`t.frontier * t.width` (empty when `t.width = 0`), zero-filling at or above the frontier. -/
@[expose] def toBits (t : AddressSpace) : AddressSpace :=
  ⟨1, t.frontier * t.width, fun i =>
    if i < t.frontier * t.width then (t.mem (i / t.width) >>> (i % t.width)) &&& 1 else 0⟩

/-- Read `k` consecutive little-endian bits starting at `off` from `t.toBits` (always `< 2 ^ k`,
and `0` when `k = 0` or `t.width = 0`). -/
@[expose] def readBits (t : AddressSpace) (off k : ℕ) : ℕ :=
  Nat.ofBits fun b : Fin k => decide (t.toBits.mem (off + b.val) = 1)

/-- Repack `t`'s flattened little-endian bit stream into `w`-bit words starting at bit `0`. -/
@[expose] def packWords (t : AddressSpace) (w a : ℕ) : ℕ :=
  t.readBits (a * w) w

end Cslib.WordRAM.AddressSpace

namespace Cslib.DataStructure.WordRAM.AddressSpace

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

private theorem toBits_bounded (t : Cslib.WordRAM.AddressSpace) : t.toBits.Bounded := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · dsimp only [Cslib.WordRAM.AddressSpace.toBits] at hi ⊢
    rw [ite_eq_left hi, Nat.and_one_is_mod]
    exact Nat.mod_lt _ Nat.two_pos
  · dsimp only [Cslib.WordRAM.AddressSpace.toBits] at hi ⊢
    exact ite_eq_right (Nat.not_lt_of_ge hi)

private theorem toBits_mem_of_width_one {t : Cslib.WordRAM.AddressSpace} (hw : t.width = 1)
    (hb : t.Bounded) (i : ℕ) : t.toBits.mem i = t.mem i := by
  dsimp only [Cslib.WordRAM.AddressSpace.toBits]
  rw [hw, Nat.mul_one, Nat.div_one, Nat.mod_one, Nat.shiftRight_zero, Nat.and_one_is_mod]
  by_cases hi : i < t.frontier
  · rw [ite_eq_left hi]
    have hf := hb.1 i hi
    rw [hw] at hf
    exact Nat.mod_eq_of_lt hf
  · rw [ite_eq_right hi, hb.2 i (Nat.le_of_not_lt hi)]

/-- Single-port `AddressSpaceStore Unit` wrapping `AddressSpace.ofMem w fr mem`. -/
abbrev ofMemStore (w fr : ℕ) (mem : ℕ → ℕ) : AddressSpaceStore Unit :=
  fun _ => .ofMem w fr mem

/-- Bit-level modification footprint over a store indexed by `I`: writable bit indices on each
port together with the set of ports permitted to change frontier. -/
structure StoreFootprint (I : Type*) where
  /-- Writable bit indices inside `(s t).toBits` for each port `t`. -/
  bits : I → Set ℕ
  /-- Ports permitted to change `frontier` (empty by default). -/
  resize : Set I := ∅

/-- Non-resizing footprint allowing writes to every bit of each port in `S` and no other port. -/
@[expose] def StoreFootprint.only {I : Type*} (S : Set I) : StoreFootprint I where
  bits t := Set.ofPred fun _ => t ∈ S
  resize := ∅

/-- Bit-level framing relation from `s` to `s'` under footprint `F`: every port keeps its width,
every port outside `F.resize` keeps its frontier, store boundedness is preserved, and every bit
outside `F.bits t` is unchanged in `toBits`. -/
structure ModifiesStore {I : Type*} (F : StoreFootprint I)
    (s s' : AddressSpaceStore I) : Prop where
  /-- Every port keeps its cell width. -/
  width_eq : ∀ t, (s' t).width = (s t).width
  /-- Every port outside `F.resize` keeps its frontier. -/
  frontier_eq : ∀ t, t ∉ F.resize → (s' t).frontier = (s t).frontier
  /-- Boundedness of the whole store is preserved. -/
  bounded : s.Bounded → s'.Bounded
  /-- Every bit outside `F.bits t` agrees after flattening with `toBits`. -/
  bit_eq : ∀ t i, i ∉ F.bits t → (s' t).toBits.mem i = (s t).toBits.mem i

/-- Widen a `ModifiesStore` footprint pointwise in writable bits and resizable ports. -/
theorem ModifiesStore.mono {I : Type*} {F G : StoreFootprint I} {s s' : AddressSpaceStore I}
    (h : ModifiesStore F s s') (hbits : ∀ t, F.bits t ⊆ G.bits t)
    (hres : F.resize ⊆ G.resize) : ModifiesStore G s s' where
  width_eq := h.width_eq
  frontier_eq t ht := h.frontier_eq t fun hm => ht (hres hm)
  bounded := h.bounded
  bit_eq t i hi := h.bit_eq t i fun hm => hi (hbits t hm)

/-- Compose two `ModifiesStore` transitions sharing the same footprint `F`. -/
theorem ModifiesStore.trans {I : Type*} {F : StoreFootprint I}
    {s₁ s₂ s₃ : AddressSpaceStore I}
    (h₁ : ModifiesStore F s₁ s₂) (h₂ : ModifiesStore F s₂ s₃) :
    ModifiesStore F s₁ s₃ where
  width_eq t := (h₂.width_eq t).trans (h₁.width_eq t)
  frontier_eq t ht := (h₂.frontier_eq t ht).trans (h₁.frontier_eq t ht)
  bounded hb := h₂.bounded (h₁.bounded hb)
  bit_eq t i hi := (h₂.bit_eq t i hi).trans (h₁.bit_eq t i hi)

/-- An untouched, non-resized port keeps the same flattened `toBits` view under `ModifiesStore`,
without requiring store boundedness. -/
theorem ModifiesStore.toBits_eq {I : Type*} {F : StoreFootprint I}
    {s s' : AddressSpaceStore I} (h : ModifiesStore F s s') {t : I}
    (hres : t ∉ F.resize) (hbits : ∀ i, i ∉ F.bits t) :
    (s' t).toBits = (s t).toBits := by
  refine Cslib.WordRAM.AddressSpace.ext rfl ?_ (funext fun i => h.bit_eq t i (hbits i))
  dsimp only [Cslib.WordRAM.AddressSpace.toBits]
  rw [h.frontier_eq t hres, h.width_eq t]

private theorem toBits_mem_eq_readBits_one (t : Cslib.WordRAM.AddressSpace) (i : ℕ) :
    t.toBits.mem i = t.readBits i 1 := by
  have hlt : t.toBits.mem i < 2 := (toBits_bounded t).mem_fits i
  refine Nat.eq_of_testBit_eq fun j => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Cslib.WordRAM.AddressSpace.readBits, Nat.testBit_ofBits_lt _ _ Nat.zero_lt_one,
      Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hlt]
    dsimp only
    rw [Nat.add_zero]
  · rw [Cslib.WordRAM.AddressSpace.readBits, Nat.testBit_ofBits_ge _ _ hj,
      Nat.testBit_lt_two_pow (hlt.trans_le
        ((Nat.pow_one 2).symm.le.trans (Nat.pow_le_pow_right Nat.two_pos hj)))]

/-- Reading `k ≤ w` in-frontier bits from `AddressSpace.ofMem w fr mem` agrees with `readBitSlice`
without assuming word boundedness. -/
theorem readBits_ofMem_eq_readBitSlice {w fr base wOff bOff k : ℕ} (mem : ℕ → ℕ)
    (hb : bOff < w) (hkw : k ≤ w) (hfr : (base + wOff) * w + bOff + k ≤ fr * w) :
    (Cslib.WordRAM.AddressSpace.ofMem w fr mem).readBits ((base + wOff) * w + bOff) k =
      readBitSlice base wOff bOff k w mem := by
  have hw : 0 < w := Nat.zero_lt_of_lt hb
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < k
  · rw [Cslib.WordRAM.AddressSpace.readBits, Nat.testBit_ofBits_lt _ _ hj,
      testBit_readBitSlice hb hkw mem hj]
    dsimp only
    set g := (base + wOff) * w + bOff + j
    have hglt : g < fr * w := by omega
    have ha : g / w < fr := (Nat.div_lt_iff_lt_mul hw).mpr hglt
    have hge : g = w * base + (wOff * w + bOff + j) := by
      dsimp only [g]
      rw [Nat.add_mul, Nat.mul_comm base w]
      omega
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
    dsimp only [Cslib.WordRAM.AddressSpace.toBits, Cslib.WordRAM.AddressSpace.ofMem]
    rw [ite_eq_left hglt, ite_eq_left ha, hge, Nat.mul_add_div hw, Nat.mul_add_mod,
      Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  · have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hj)
    rw [Cslib.WordRAM.AddressSpace.readBits, Nat.testBit_ofBits_ge _ _ (Nat.le_of_not_lt hj),
      Nat.testBit_lt_two_pow ((readBitSlice_lt _ _ _ _ _ _).trans_le hpow)]

/-- Reading `k ≤ w` bits via `readBitSlice` from `t.packWords w` recovers `t.readBits`. -/
theorem readBitSlice_packWords (t : Cslib.WordRAM.AddressSpace) {w base wOff bOff k : ℕ}
    (hb : bOff < w) (hkw : k ≤ w) :
    readBitSlice base wOff bOff k w (t.packWords w) =
      t.readBits ((base + wOff) * w + bOff) k := by
  have hw : 0 < w := Nat.zero_lt_of_lt hb
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < k
  · rw [testBit_readBitSlice hb hkw _ hj, Cslib.WordRAM.AddressSpace.packWords,
      Cslib.WordRAM.AddressSpace.readBits, Nat.testBit_ofBits_lt _ _ (Nat.mod_lt _ hw),
      Cslib.WordRAM.AddressSpace.readBits, Nat.testBit_ofBits_lt _ _ hj]
    dsimp only
    have hpos : (base + (wOff * w + bOff + j) / w) * w + (wOff * w + bOff + j) % w =
        (base + wOff) * w + bOff + j := by
      rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (_ / w) w, Nat.div_add_mod, Nat.add_mul]
      omega
    rw [hpos]
  · have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hj)
    rw [Nat.testBit_lt_two_pow ((readBitSlice_lt _ _ _ _ _ _).trans_le hpow),
      Cslib.WordRAM.AddressSpace.readBits, Nat.testBit_ofBits_ge _ _ (Nat.le_of_not_lt hj)]

/-- Reading inside the `r`-bit prefix or shifted suffix of `a.toBits` prepended to `b.toBits`
recovers `a.readBits` or `b.readBits`, respectively. -/
theorem readBits_prepend_toBits (a b : Cslib.WordRAM.AddressSpace) (r : ℕ) :
    let u := Cslib.WordRAM.AddressSpace.prependBank
      (fun i : Fin r => a.toBits.mem i.val) b.toBits
    (∀ {off k}, off + k ≤ r → u.readBits off k = a.readBits off k) ∧
    (∀ {off k}, r ≤ off → u.readBits off k = b.readBits (off - r) k) := by
  intro u
  have hbd : u.Bounded :=
    (toBits_bounded b).prependBank fun i => (toBits_bounded a).mem_fits i.val
  refine ⟨fun {off k} hle => ?_, fun {off k} hge => ?_⟩
  · dsimp only [Cslib.WordRAM.AddressSpace.readBits]
    refine congrArg Nat.ofBits (funext fun j => ?_)
    have hj := j.isLt
    rw [decide_eq_decide, toBits_mem_of_width_one rfl hbd]
    dsimp only [u, Cslib.WordRAM.AddressSpace.prependBank, Cslib.WordRAM.AddressSpace.prependMem]
    rw [dite_eq_left (by omega : off + j.val < r)]
  · dsimp only [Cslib.WordRAM.AddressSpace.readBits]
    refine congrArg Nat.ofBits (funext fun j => ?_)
    rw [decide_eq_decide, toBits_mem_of_width_one rfl hbd]
    dsimp only [u, Cslib.WordRAM.AddressSpace.prependBank, Cslib.WordRAM.AddressSpace.prependMem]
    rw [dite_eq_right (by omega : ¬ off + j.val < r),
      show off + j.val - r = off - r + j.val by omega]

private theorem readBitSlice_one {base wOff bOff w : ℕ} (hb : bOff < w) (mem : ℕ → ℕ) :
    readBitSlice base wOff bOff 1 w mem = (mem (base + wOff) >>> bOff) &&& 1 := by
  have hk0 : min 1 (w - bOff) = 1 := Nat.min_eq_left (by omega)
  dsimp only [readBitSlice]
  rw [hk0, show 2 ^ (1 - 1) - 1 = 0 from rfl, show 2 ^ 1 - 1 = 1 from rfl,
    Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero]

/-- Lift a flat `Memory.Modifies` bound on `[sb, sb + packedWords tot 1 w)` together with
single-bit `readBitSlice` preservation across the entire padded window
`o < packedWords tot 1 w * w` into `ModifiesStore` on `ofMemStore w fr`. Word boundedness of `s'`
is required only on in-frontier cells inside the modified interval. -/
theorem ModifiesStore.of_memory_modifies_bits {w fr sb tot : ℕ} {F : StoreFootprint Unit}
    {s s' : Memory.State}
    (hmod : Memory.Modifies (Set.Ico sb (sb + packedWords tot 1 w)) s s')
    (hfr : fr ≤ s.frontier)
    (hfits : ∀ a < fr, a ∈ Set.Ico sb (sb + packedWords tot 1 w) → Fits w (s'.mem a))
    (hbits : ∀ o < packedWords tot 1 w * w, sb * w + o ∉ F.bits () →
      readBitSlice sb (o / w) (o % w) 1 w s'.mem =
        readBitSlice sb (o / w) (o % w) 1 w s.mem) :
    ModifiesStore F (ofMemStore w fr s.mem) (ofMemStore w fr s'.mem) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun hb _ => ⟨fun a ha => ?_, fun a ha => ?_⟩,
    fun ⟨⟩ i hiF => ?_⟩
  · dsimp only [ofMemStore, Cslib.WordRAM.AddressSpace.ofMem] at ha ⊢
    rw [ite_eq_left ha]
    by_cases hmem : a ∈ Set.Ico sb (sb + packedWords tot 1 w)
    · exact hfits a ha hmem
    · have hs := (hb ()).1 a ha
      dsimp only [ofMemStore, Cslib.WordRAM.AddressSpace.ofMem] at hs
      rw [ite_eq_left ha] at hs
      rw [hmod.mem_eq_of_not_mem (ha.trans_le hfr) hmem]
      exact hs
  · dsimp only [ofMemStore, Cslib.WordRAM.AddressSpace.ofMem] at ha ⊢
    exact ite_eq_right (Nat.not_lt_of_ge ha)
  · dsimp only [ofMemStore, Cslib.WordRAM.AddressSpace.toBits, Cslib.WordRAM.AddressSpace.ofMem]
    by_cases hi : i < fr * w
    · have hw : 0 < w := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, Nat.mul_zero] at hi
        exact Nat.not_lt_zero i hi
      have ha : i / w < fr := by stride_omega
      rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left ha, ite_eq_left ha]
      by_cases hmem : i / w ∈ Set.Ico sb (sb + packedWords tot 1 w)
      · obtain ⟨hlo, hhi⟩ := hmem
        have hsb : sb * w ≤ i := (Nat.le_div_iff_mul_le hw).mp hlo
        have hend : i < (sb + packedWords tot 1 w) * w := (Nat.div_lt_iff_lt_mul hw).mp hhi
        rw [Nat.add_mul] at hend
        set o := i - sb * w
        have hio : i = sb * w + o := by omega
        have hdiv : i / w = sb + o / w := by
          rw [hio, Nat.mul_comm sb w, Nat.mul_add_div hw]
        have hrem : i % w = o % w := by
          rw [hio, Nat.mul_comm sb w, Nat.mul_add_mod]
        have h1 := hbits o (by omega) (hio ▸ hiF)
        rw [readBitSlice_one (Nat.mod_lt o hw), readBitSlice_one (Nat.mod_lt o hw)] at h1
        rw [hdiv, hrem]
        exact h1
      · rw [hmod.mem_eq_of_not_mem (ha.trans_le hfr) hmem]
    · rw [ite_eq_right hi, ite_eq_right hi]

/-- A contiguous bit interval `[off, off + len)` inside a single host port `port : I`. -/
structure BitSpan (I : Type*) where
  /-- Host port index. -/
  port : I
  /-- Starting bit offset inside `(s port).toBits`. -/
  off : ℕ
  /-- Logical bit length of the span. -/
  len : ℕ

/-- The half-open set of host bit indices `[p.off, p.off + p.len)` covered by `p`. -/
@[expose] def BitSpan.bits {I : Type*} (p : BitSpan I) : Set ℕ :=
  Set.Ico p.off (p.off + p.len)

/-- Project `p` from `s` as a `1`-bit `AddressSpace`, truncating at `(s p.port).toBits.frontier`
via `AddressSpace.slice`. -/
@[expose] def BitSpan.get {I : Type*} (p : BitSpan I) (s : AddressSpaceStore I) :
    Cslib.WordRAM.AddressSpace :=
  (s p.port).toBits.slice p.off p.len

/-- Reading an in-span range `[off, off + k)` from `p.get s` shifts the offset by `p.off` on
`s p.port`, even when `p` extends past the host frontier (both sides zero-fill). -/
theorem BitSpan.readBits_get {I : Type*} (p : BitSpan I) (s : AddressSpaceStore I)
    {off k : ℕ} (hle : off + k ≤ p.len) :
    (p.get s).readBits off k = (s p.port).readBits (p.off + off) k := by
  have hbd : (p.get s).Bounded := (toBits_bounded (s p.port)).slice _ _
  dsimp only [Cslib.WordRAM.AddressSpace.readBits]
  refine congrArg Nat.ofBits (funext fun j => ?_)
  have hj := j.isLt
  have hlt : off + j.val < p.len := by omega
  rw [toBits_mem_of_width_one rfl hbd]
  by_cases hfr : p.off + (off + j.val) < (s p.port).toBits.frontier
  · simp only [BitSpan.get, Cslib.WordRAM.AddressSpace.slice, hlt, hfr, and_self, ↓reduceIte,
      Nat.add_assoc]
  · simp only [BitSpan.get, Cslib.WordRAM.AddressSpace.slice, hfr, and_false, ↓reduceIte]
    rw [(toBits_bounded (s p.port)).zero_above (a := p.off + off + j.val) (by omega)]

/-- A family of pairwise-disjoint `BitSpan`s indexing logical ports `K` inside host ports `I`. -/
structure BitLayout (I K : Type*) where
  /-- Host bit span assigned to each logical port `k : K`. -/
  span : K → BitSpan I
  /-- Distinct logical ports placed on the same host port occupy disjoint bit intervals. -/
  disjoint : ∀ i j, i ≠ j → (span i).port = (span j).port →
    Disjoint (span i).bits (span j).bits

/-- Project a host store `s` through `V` into a `K`-indexed store of `1`-bit address spaces. -/
@[expose] def BitLayout.get {I K : Type*} (V : BitLayout I K) (s : AddressSpaceStore I) :
    AddressSpaceStore K :=
  fun k => (V.span k).get s

private theorem BitLayout.get_bounded {I K : Type*} (V : BitLayout I K) (s : AddressSpaceStore I) :
    (V.get s).Bounded :=
  fun k => (toBits_bounded (s (V.span k).port)).slice _ _

/-- Push a logical footprint `G` forward to a non-resizing host footprint along `V`, keeping only
in-bounds offsets `j < (V.span k).len`. -/
@[expose] def BitLayout.lift {I K : Type*} (V : BitLayout I K) (G : StoreFootprint K) :
    StoreFootprint I where
  bits t := { i | ∃ k j, (V.span k).port = t ∧ j < (V.span k).len ∧
    j ∈ G.bits k ∧ i = (V.span k).off + j }
  resize := ∅

private theorem ofPrefix_disjoint {I : Type*} {m : ℕ} (port : I) (start : ℕ)
    (lens : Fin m → ℕ) (i j : Fin m) (hij : i ≠ j) :
    Disjoint
      (BitSpan.bits ⟨port, start + ((List.ofFn lens).take i.val).sum, lens i⟩)
      (BitSpan.bits ⟨port, start + ((List.ofFn lens).take j.val).sum, lens j⟩) := by
  have hle : ∀ a b : Fin m, a.val < b.val →
      ((List.ofFn lens).take a.val).sum + lens a ≤ ((List.ofFn lens).take b.val).sum := by
    intro a b hab
    have hs := List.sum_take_succ (List.ofFn lens) a.val (a.isLt.trans_eq List.length_ofFn.symm)
    rw [List.getElem_ofFn] at hs
    exact hs.symm.le.trans (List.monotone_sum_take (List.ofFn lens) hab)
  refine Set.disjoint_left.mpr fun _ ⟨hxi0, hxi1⟩ ⟨hxj0, hxj1⟩ => ?_
  dsimp only at hxi0 hxi1 hxj0 hxj1
  rcases Nat.lt_or_gt_of_ne (fun he => hij (Fin.ext he)) with hlt | hgt
  · have h := hle i j hlt
    omega
  · have h := hle j i hgt
    omega

/-- Build a contiguous `BitLayout` of `m` spans on `port` starting at bit offset `start` from a
single length vector `lens : Fin m → ℕ`. -/
@[expose] def BitLayout.ofPrefix {I : Type*} {m : ℕ} (port : I) (start : ℕ)
    (lens : Fin m → ℕ) : BitLayout I (Fin m) where
  span i := ⟨port, start + ((List.ofFn lens).take i.val).sum, lens i⟩
  disjoint i j hij _ := by exact ofPrefix_disjoint port start lens i j hij

/-- Each span of `BitLayout.ofPrefix` begins immediately after the preceding span. -/
theorem BitLayout.ofPrefix_off_succ {I : Type*} {m : ℕ} (port : I) (start : ℕ)
    (lens : Fin m → ℕ) {i : ℕ} (hi : i + 1 < m) :
    ((BitLayout.ofPrefix port start lens).span ⟨i + 1, hi⟩).off =
      ((BitLayout.ofPrefix port start lens).span ⟨i, Nat.lt_of_succ_lt hi⟩).off +
        lens ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  dsimp only [BitLayout.ofPrefix]
  rw [List.sum_take_succ _ _ ((Nat.lt_of_succ_lt hi).trans_eq List.length_ofFn.symm),
    List.getElem_ofFn, Nat.add_assoc]

/-- Restrict a host `ModifiesStore` transition to `V.get` whenever no referenced host port lies in
`F.resize` and every modified bit inside a span of `V` lies in `V.lift G`. -/
theorem BitLayout.modifies_get {I K : Type*} (V : BitLayout I K)
    {F : StoreFootprint I} {G : StoreFootprint K} {s s' : AddressSpaceStore I}
    (h : ModifiesStore F s s')
    (hres : ∀ k, (V.span k).port ∉ F.resize)
    (hsub : ∀ k i, i ∈ (V.span k).bits → i ∈ F.bits (V.span k).port →
      i ∈ (V.lift G).bits (V.span k).port) :
    ModifiesStore ⟨G.bits, ∅⟩ (V.get s) (V.get s') := by
  have hfr (k : K) : (s' (V.span k).port).toBits.frontier =
      (s (V.span k).port).toBits.frontier := by
    dsimp only [Cslib.WordRAM.AddressSpace.toBits]
    rw [h.frontier_eq _ (hres k), h.width_eq _]
  refine ⟨fun _ => rfl, fun k _ => ?_, fun _ => V.get_bounded s', fun k j hj => ?_⟩
  · dsimp only [BitLayout.get, BitSpan.get, Cslib.WordRAM.AddressSpace.slice]
    rw [hfr k]
  · rw [toBits_mem_of_width_one rfl (V.get_bounded s' k),
      toBits_mem_of_width_one rfl (V.get_bounded s k)]
    dsimp only [BitLayout.get, BitSpan.get, Cslib.WordRAM.AddressSpace.slice]
    rw [hfr k]
    by_cases hin : j < (V.span k).len ∧ (V.span k).off + j < (s (V.span k).port).toBits.frontier
    · rw [ite_eq_left hin, ite_eq_left hin]
      refine h.bit_eq (V.span k).port ((V.span k).off + j) fun hiF => ?_
      have hmem : (V.span k).off + j ∈ (V.span k).bits :=
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hin.1 _⟩
      obtain ⟨k', j', hp, hj', hjG, heq⟩ := hsub k _ hmem hiF
      by_cases hkk : k = k'
      · subst hkk
        exact hj ((Nat.add_left_cancel heq).symm ▸ hjG)
      · exact Set.disjoint_left.mp (V.disjoint k k' hkk hp.symm) hmem
          ⟨(Nat.le_add_right _ _).trans (Nat.le_of_eq heq.symm),
            Nat.lt_of_le_of_lt (Nat.le_of_eq heq) (Nat.add_lt_add_left hj' _)⟩
    · rw [ite_eq_right hin, ite_eq_right hin]

/-- A projected store `V.get` is unchanged by `ModifiesStore F s s'` whenever no referenced host
port lies in `F.resize` and every span of `V` is disjoint from `F.bits` on its host port. -/
theorem BitLayout.get_eq_of_disjoint {I K : Type*} (V : BitLayout I K)
    {F : StoreFootprint I} {s s' : AddressSpaceStore I}
    (h : ModifiesStore F s s')
    (hres : ∀ k, (V.span k).port ∉ F.resize)
    (hdisj : ∀ k, Disjoint (V.span k).bits (F.bits (V.span k).port)) :
    V.get s' = V.get s := by
  have hm := V.modifies_get (G := ⟨fun _ => ∅, ∅⟩) h hres
    fun k _ hi hiF => (Set.disjoint_left.mp (hdisj k) hi hiF).elim
  funext k
  refine Cslib.WordRAM.AddressSpace.ext (hm.width_eq k)
    (hm.frontier_eq k (Set.notMem_empty k)) (funext fun j => ?_)
  rw [← toBits_mem_of_width_one rfl (V.get_bounded s' k),
    ← toBits_mem_of_width_one rfl (V.get_bounded s k)]
  exact hm.bit_eq k j (Set.notMem_empty j)

/-- A single `BitSpan` projection is unchanged by `ModifiesStore F s s'` when its host port is not
resized and its bit interval is disjoint from `F.bits p.port`. -/
theorem BitSpan.get_eq_of_disjoint {I : Type*} (p : BitSpan I)
    {F : StoreFootprint I} {s s' : AddressSpaceStore I}
    (h : ModifiesStore F s s') (hres : p.port ∉ F.resize)
    (hdisj : Disjoint p.bits (F.bits p.port)) :
    p.get s' = p.get s :=
  congrFun (BitLayout.get_eq_of_disjoint
    ⟨fun _ : Unit => p, fun _ _ hne => (hne rfl).elim⟩ h (fun _ => hres) (fun _ => hdisj)) ()

/-- Build `ModifiesStore ⟨G.bits, ∅⟩` directly on `V.get (ofMemStore w fr ·)` from single-bit
`readBits` agreement on every in-span, in-frontier bit outside `G`, without requiring `Fits w` on
either backing memory. -/
theorem BitLayout.modifies_get_of_bits {K : Type*} (V : BitLayout Unit K)
    (G : StoreFootprint K) {w fr : ℕ} {mem mem' : ℕ → ℕ}
    (hbits : ∀ (k : K) (j : ℕ), j < (V.span k).len →
      (V.span k).off + j < fr * w → j ∉ G.bits k →
      (Cslib.WordRAM.AddressSpace.ofMem w fr mem').readBits ((V.span k).off + j) 1 =
        (Cslib.WordRAM.AddressSpace.ofMem w fr mem).readBits ((V.span k).off + j) 1) :
    ModifiesStore ⟨G.bits, ∅⟩ (V.get (ofMemStore w fr mem)) (V.get (ofMemStore w fr mem')) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ => V.get_bounded _, fun k j hj => ?_⟩
  rw [toBits_mem_of_width_one rfl (V.get_bounded _ k),
    toBits_mem_of_width_one rfl (V.get_bounded _ k)]
  dsimp only [BitLayout.get, BitSpan.get, Cslib.WordRAM.AddressSpace.slice, ofMemStore]
  have hfr (u : ℕ → ℕ) : (Cslib.WordRAM.AddressSpace.ofMem w fr u).toBits.frontier = fr * w := rfl
  rw [hfr mem', hfr mem]
  by_cases hin : j < (V.span k).len ∧ (V.span k).off + j < fr * w
  · simp only [hin.1, hin.2, and_self, ↓reduceIte]
    rw [toBits_mem_eq_readBits_one, toBits_mem_eq_readBits_one]
    exact hbits k j hin.1 hin.2 hj
  · simp only [hin, ↓reduceIte]

/-- Recover equality of a `k ≤ w` in-frontier `readBitSlice` contained in a single span `V.span r`
from `ModifiesStore` on `V.get (ofMemStore w fr ·)`, without assuming word boundedness. -/
theorem BitLayout.readBitSlice_eq_of_modifies {K : Type*} (V : BitLayout Unit K)
    {F : StoreFootprint K} {w fr base wOff bOff k : ℕ} {mem mem' : ℕ → ℕ} (r : K)
    (hmod : ModifiesStore F (V.get (ofMemStore w fr mem)) (V.get (ofMemStore w fr mem')))
    (hb : bOff < w) (hkw : k ≤ w)
    (hlo : (V.span r).off ≤ (base + wOff) * w + bOff)
    (hhi : (base + wOff) * w + bOff + k ≤ (V.span r).off + (V.span r).len)
    (hfr : (base + wOff) * w + bOff + k ≤ fr * w)
    (hout : ∀ j < k, (base + wOff) * w + bOff + j - (V.span r).off ∉ F.bits r) :
    readBitSlice base wOff bOff k w mem' = readBitSlice base wOff bOff k w mem := by
  set d := (base + wOff) * w + bOff - (V.span r).off
  have hd : (base + wOff) * w + bOff = (V.span r).off + d := by omega
  have hget (u : ℕ → ℕ) :
      (Cslib.WordRAM.AddressSpace.ofMem w fr u).readBits ((V.span r).off + d) k =
        (V.get (ofMemStore w fr u) r).readBits d k :=
    (BitSpan.readBits_get (V.span r) (ofMemStore w fr u) (off := d) (k := k) (by omega)).symm
  rw [← readBits_ofMem_eq_readBitSlice mem' hb hkw hfr,
    ← readBits_ofMem_eq_readBitSlice mem hb hkw hfr, hd, hget mem', hget mem]
  dsimp only [Cslib.WordRAM.AddressSpace.readBits]
  refine congrArg Nat.ofBits (funext fun j => ?_)
  have hj : d + j.val = (base + wOff) * w + bOff + j.val - (V.span r).off := by omega
  rw [hmod.bit_eq r (d + j.val) (hj ▸ hout j.val j.isLt)]

private theorem readBitSlice_split_of_fits {base wOff bOff k w : ℕ} {mem : ℕ → ℕ}
    (hfit : Fits w (mem (base + wOff + 1))) :
    let k₀ := min k (w - bOff)
    let k₁ := min (k - k₀) w
    readBitSlice base wOff bOff k w mem =
      readBitSlice base wOff bOff k₀ w mem ^^^
        (readBitSlice base (wOff + 1) 0 k₁ w mem <<< k₀) := by
  intro k₀ k₁
  have hm0 : min k₀ (w - bOff) = k₀ := Nat.min_eq_left (Nat.min_le_right _ _)
  have hm1 : min k₁ (w - 0) = k₁ := by
    rw [Nat.sub_zero]
    exact Nat.min_eq_left (Nat.min_le_right _ _)
  have hhi : mem (base + wOff + 1) &&& (2 ^ (k - k₀) - 1) =
      mem (base + wOff + 1) &&& (2 ^ k₁ - 1) := by
    by_cases hle : k - k₀ ≤ w
    · rw [show k₁ = k - k₀ from Nat.min_eq_left hle]
    · rw [show k₁ = w from Nat.min_eq_right (Nat.le_of_not_le hle),
        Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hfit
          (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_le hle))),
        Nat.mod_eq_of_lt hfit]
  dsimp only [readBitSlice]
  rw [hm0, hm1, Nat.sub_self k₀, Nat.sub_self k₁, Nat.pow_zero, Nat.sub_self 1,
    Nat.and_zero, Nat.and_zero, Nat.zero_shiftLeft, Nat.zero_shiftLeft,
    Nat.xor_zero, Nat.xor_zero, Nat.shiftRight_zero, Nat.shiftRight_zero,
    ← Nat.add_assoc base wOff 1, hhi]

/-- Recover equality of an arbitrary-width in-frontier `readBitSlice` contained in `V.span r`
from `ModifiesStore` on `V.get (ofMemStore w fr ·)` when the second backing word fits in `w` bits
in both memories (since `readBitSlice` masks at most two consecutive words). -/
theorem BitLayout.readBitSlice_eq_of_modifies_of_fits {K : Type*} (V : BitLayout Unit K)
    {F : StoreFootprint K} {w fr base wOff bOff k : ℕ} {mem mem' : ℕ → ℕ} (r : K)
    (hmod : ModifiesStore F (V.get (ofMemStore w fr mem)) (V.get (ofMemStore w fr mem')))
    (hb : bOff < w)
    (hfit : Fits w (mem (base + wOff + 1))) (hfit' : Fits w (mem' (base + wOff + 1)))
    (hlo : (V.span r).off ≤ (base + wOff) * w + bOff)
    (hhi : (base + wOff) * w + bOff + k ≤ (V.span r).off + (V.span r).len)
    (hfr : (base + wOff) * w + bOff + k ≤ fr * w)
    (hout : ∀ j < k, (base + wOff) * w + bOff + j - (V.span r).off ∉ F.bits r) :
    readBitSlice base wOff bOff k w mem' = readBitSlice base wOff bOff k w mem := by
  by_cases hkw : k ≤ w
  · exact V.readBitSlice_eq_of_modifies r hmod hb hkw hlo hhi hfr hout
  · set k₀ := min k (w - bOff)
    set k₁ := min (k - k₀) w
    have hk0 : k₀ = w - bOff := Nat.min_eq_right (by omega)
    have hnext : (base + (wOff + 1)) * w + 0 = (base + wOff) * w + bOff + k₀ := by
      rw [← Nat.add_assoc, Nat.add_one_mul, Nat.add_zero]
      omega
    have heq0 := V.readBitSlice_eq_of_modifies r hmod hb (k := k₀) (by omega) hlo (by omega)
      (by omega) fun j hj => hout j (by omega)
    have heq1 := V.readBitSlice_eq_of_modifies r hmod (Nat.zero_lt_of_lt hb) (base := base)
      (wOff := wOff + 1) (k := k₁) (Nat.min_le_right _ _) (by omega) (by omega) (by omega)
      fun j hj => by
      rw [hnext, Nat.add_assoc]
      exact hout (k₀ + j) (by omega)
    rw [readBitSlice_split_of_fits hfit', readBitSlice_split_of_fits hfit]
    exact congr (congrArg (· ^^^ ·) heq0) (congrArg (· <<< k₀) heq1)

/-- Closed witness: `toBits` is empty at `w = 0`, and `BitLayout.get_eq_of_disjoint` preserves the
high nibble `[4, 8)` of an `8`-bit word when bit `0` flips from `0` to `1`. -/
private example :
    (Cslib.WordRAM.AddressSpace.ofMem 0 5 (fun _ => 0)).toBits.frontier = 0 ∧
    let V : BitLayout Unit Unit := ⟨fun _ => ⟨(), 4, 4⟩, fun _ _ h => (h rfl).elim⟩
    V.get (ofMemStore 8 1 (fun _ => 1)) = V.get (ofMemStore 8 1 (fun _ => 0)) := by
  refine ⟨rfl, BitLayout.get_eq_of_disjoint _ (F := ⟨fun _ => {0}, ∅⟩)
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => ⟨fun a ha => ?_, fun a ha => ?_⟩,
      fun _ i hi => ?_⟩
    (fun _ => Set.notMem_empty _)
    (fun _ => Set.disjoint_left.mpr fun _ ⟨hx, _⟩ h0 => by
      dsimp only at hx
      rw [Set.mem_singleton_iff] at h0
      omega)⟩
  · dsimp only [ofMemStore, Cslib.WordRAM.AddressSpace.ofMem] at ha ⊢
    rw [ite_eq_left ha]
    exact (by decide : 1 < 2 ^ 8)
  · dsimp only [ofMemStore, Cslib.WordRAM.AddressSpace.ofMem] at ha ⊢
    exact ite_eq_right (Nat.not_lt_of_ge ha)
  · dsimp only [ofMemStore, Cslib.WordRAM.AddressSpace.toBits, Cslib.WordRAM.AddressSpace.ofMem]
    by_cases h8 : i < 1 * 8
    · have ha : i / 8 < 1 := by omega
      have hne : i ≠ 0 := fun h0 => hi (Set.mem_singleton_iff.mpr h0)
      have h1 : 1 < 2 ^ (i % 8) :=
        Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right Nat.two_pos (by omega))
      rw [ite_eq_left h8, ite_eq_left h8, ite_eq_left ha, ite_eq_left ha,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1, Nat.zero_div]
    · rw [ite_eq_right h8, ite_eq_right h8]

end Cslib.DataStructure.WordRAM.AddressSpace

end
