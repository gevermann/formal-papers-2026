/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gunnar Evermann
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwen Zhou, "A Little Advice Suffices:
   Diffie-Hellman Is as Hard as Discrete Logarithm", arXiv:2611.22290 (v1),
   https://arxiv.org/abs/2611.22290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Tactic.Ring

/-!
# Black-Box Fields from Diffie–Hellman Oracles (`sec_prelim.tex`)

Formalizes the group/oracle setup and Lemma 2 (`lem:dh-bbf`,
`sec_prelim.tex:18–24`) of Yuwen Zhou (`arXiv:2611.22290v1`): a Diffie–Hellman
oracle for a cyclic group `G = ⟨g⟩` of prime order `p` implements a black-box
field isomorphic to `𝔽_p` (`ZMod p`), with addition, subtraction, and equality
given by group operations and equality, multiplication by one DH oracle call,
and inversion `a⁻¹ = a^(p-2)` by square-and-multiply in at most `2 ℓ` DH calls
(`ℓ = ⌈log₂ p⌉`).
-/

namespace Papers.arxiv_2611_22290

public section

/-- Bit-length parameter `ℓ = ⌈log₂ p⌉` (`sec_prelim.tex:4`). -/
@[expose] def bitLen (p : ℕ) : ℕ := Nat.clog 2 p

/-- A Diffie–Hellman oracle for a group `G` of prime order `p` with generator `g`
(`sec_prelim.tex:4–7`), mapping `(g^a, g^b)` to `g^(a * b)`. -/
structure DiffieHellmanOracle (G : Type*) [Group G] (g : G) (p : ℕ) where
  /-- Oracle map on pairs of group elements. -/
  dh : G → G → G
  /-- Correctness on all exponents `a, b : ℕ`: `dh (g^a) (g^b) = g^(a * b)`. -/
  dh_pow : ∀ a b : ℕ, dh (g ^ a) (g ^ b) = g ^ (a * b)

/-- A black-box field isomorphic to `𝔽_p` (`ZMod p`) with injective encoding
`s : ZMod p ↪ Enc` (`sec_prelim.tex:11–16`). -/
structure BlackBoxField (p : ℕ) [Fact p.Prime] (Enc : Type*) where
  /-- Injective encoding of field elements. -/
  encode : ZMod p ↪ Enc
  /-- Zero encoding `s(0)`. -/
  zeroEnc : Enc
  /-- One encoding `s(1)`. -/
  oneEnc : Enc
  /-- Addition oracle `s(a) ↦ s(b) ↦ s(a + b)`. -/
  addOp : Enc → Enc → Enc
  /-- Subtraction oracle `s(a) ↦ s(b) ↦ s(a - b)`. -/
  subOp : Enc → Enc → Enc
  /-- Multiplication oracle `s(a) ↦ s(b) ↦ s(a * b)`. -/
  mulOp : Enc → Enc → Enc
  /-- Inversion oracle `s(a) ↦ s(a⁻¹)` for `a ≠ 0`. -/
  invOp : Enc → Enc
  /-- Soundness of `zeroEnc`. -/
  zero_spec : zeroEnc = encode 0
  /-- Soundness of `oneEnc`. -/
  one_spec : oneEnc = encode 1
  /-- Soundness of `addOp`. -/
  add_spec : ∀ a b : ZMod p, addOp (encode a) (encode b) = encode (a + b)
  /-- Soundness of `subOp`. -/
  sub_spec : ∀ a b : ZMod p, subOp (encode a) (encode b) = encode (a - b)
  /-- Soundness of `mulOp`. -/
  mul_spec : ∀ a b : ZMod p, mulOp (encode a) (encode b) = encode (a * b)
  /-- Soundness of `invOp` on nonzero elements. -/
  inv_spec : ∀ a : ZMod p, a ≠ 0 → invOp (encode a) = encode a⁻¹

/-- Square-and-multiply exponentiation using a binary operation `mul` and identity
`one`, returning `(result, callCount)`. -/
def sqMulWithCount {α : Type*} (mul : α → α → α) (one : α) : α → ℕ → α × ℕ
  | _, 0 => (one, 0)
  | x, n + 1 =>
    let half := sqMulWithCount mul one x ((n + 1) / 2)
    let sq := mul half.fst half.fst
    if (n + 1) % 2 = 0 then (sq, half.snd + 1)
    else (mul x sq, half.snd + 2)
termination_by _ n => n

private lemma sqMulWithCount_fst_spec {G : Type*} [Group G] (g : G) (p : ℕ)
    (oracle : DiffieHellmanOracle G g p) (a : ℕ) :
    ∀ n : ℕ, (sqMulWithCount oracle.dh g (g ^ a) n).fst = g ^ (a ^ n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp [sqMulWithCount]
    · set k := m + 1
      have hhalf_lt : k / 2 < k := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      have ih_half := ih (k / 2) hhalf_lt
      unfold sqMulWithCount
      simp only []
      rw [ih_half, oracle.dh_pow, ← pow_add]
      split_ifs with heven <;> dsimp only
      · rw [← Nat.two_mul, show 2 * (k / 2) = k by omega]
      · rw [oracle.dh_pow, ← pow_succ', show k / 2 + k / 2 + 1 = k by omega]

private lemma sqMulWithCount_snd_le {α : Type*} (mul : α → α → α) (one : α) (x : α) :
    ∀ n : ℕ, (sqMulWithCount mul one x n).snd ≤ 2 * Nat.clog 2 (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp [sqMulWithCount]
    · set k := m + 1
      have hhalf_lt : k / 2 < k := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      have ih_half := ih (k / 2) hhalf_lt
      have hlog : Nat.clog 2 (k / 2 + 1) + 1 ≤ Nat.clog 2 (k + 1) := by
        have hpos : 1 < k + 1 := by omega
        rw [Nat.clog_of_one_lt (by norm_num) hpos]
        have hdiv : (k + 1 + 2 - 1) / 2 = k / 2 + 1 := by omega
        rw [hdiv]
      have ih' : (sqMulWithCount mul one x ((m + 1) / 2)).snd ≤
          2 * Nat.clog 2 (k / 2 + 1) := ih_half
      unfold sqMulWithCount
      simp only []
      split_ifs <;> dsimp only <;> omega

/-- Soundness of `sqMulWithCount` in any `BlackBoxField p Enc`. -/
lemma sqMulWithCount_fst_bbf {p : ℕ} [Fact p.Prime] {Enc : Type*}
    (bbf : BlackBoxField p Enc) (a : ZMod p) (n : ℕ) :
    (sqMulWithCount bbf.mulOp bbf.oneEnc (bbf.encode a) n).fst = bbf.encode (a ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp [sqMulWithCount, bbf.one_spec]
    · set k := m + 1
      have hhalf_lt : k / 2 < k := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      have ih_half := ih (k / 2) hhalf_lt
      unfold sqMulWithCount
      dsimp only [] at ih_half ⊢
      rw [ih_half, bbf.mul_spec, ← pow_add]
      split_ifs with heven
      · rw [← Nat.two_mul, show 2 * (k / 2) = k by omega]
      · rw [bbf.mul_spec, ← pow_succ', show k / 2 + k / 2 + 1 = k by omega]

/-- Exponentiation `s(a) ↦ s(a^(p-2))` via `sqMulWithCount`, returning the encoded
result and the number of DH oracle calls. -/
def dhInvWithCount {G : Type*} [Group G] (g : G) (p : ℕ)
    (oracle : DiffieHellmanOracle G g p) (x : G) : G × ℕ :=
  sqMulWithCount oracle.dh g x (p - 2)

/-- Explicit `BlackBoxField p G` induced by a Diffie–Hellman oracle on `(G, g)`
with `orderOf g = p`, via `s(a) = g^(a.val)` (`lem:dh-bbf`, `sec_prelim.tex:18–24`). -/
def dhBlackBoxField {G : Type*} [Group G] (g : G) (p : ℕ) [hp : Fact p.Prime]
    (hg : orderOf g = p) (oracle : DiffieHellmanOracle G g p) : BlackBoxField p G :=
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let s : ZMod p ↪ G :=
    { toFun := fun a ↦ g ^ a.val
      inj' := fun a b h ↦ by
        have hmod : a.val ≡ b.val [MOD orderOf g] := pow_eq_pow_iff_modEq.mp h
        rw [hg] at hmod
        have ha : a.val < p := ZMod.val_lt a
        have hb : b.val < p := ZMod.val_lt b
        have heq : a.val = b.val := by
          rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
        exact ZMod.val_injective p heq }
  have hpow_mod : ∀ n : ℕ, g ^ n = s (n : ZMod p) := by
    intro n
    change g ^ n = g ^ (n : ZMod p).val
    rw [ZMod.val_natCast]
    have hq : g ^ p = 1 := hg ▸ pow_orderOf_eq_one g
    conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hq, one_pow, one_mul]
  { encode := s
    zeroEnc := 1
    oneEnc := g
    addOp := (· * ·)
    subOp := fun x y ↦ x * y⁻¹
    mulOp := oracle.dh
    invOp := fun x ↦ (dhInvWithCount g p oracle x).fst
    zero_spec := by
      change 1 = g ^ (0 : ZMod p).val
      simp
    one_spec := by
      change g = g ^ (1 : ZMod p).val
      rw [ZMod.val_one, pow_one]
    add_spec := fun a b ↦ by
      change g ^ a.val * g ^ b.val = s (a + b)
      rw [← pow_add, hpow_mod, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    sub_spec := fun a b ↦ by
      change g ^ a.val * (g ^ b.val)⁻¹ = s (a - b)
      have hinv : (g ^ b.val)⁻¹ = g ^ (-b).val := by
        apply mul_eq_one_iff_inv_eq.mp
        rw [← pow_add, hpow_mod, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
          add_neg_cancel]
        simpa using (hpow_mod 0).symm.trans (pow_zero g)
      rw [hinv, ← pow_add, hpow_mod, Nat.cast_add, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ← sub_eq_add_neg]
    mul_spec := fun a b ↦ by
      change oracle.dh (g ^ a.val) (g ^ b.val) = s (a * b)
      rw [oracle.dh_pow, hpow_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    inv_spec := fun a ha ↦ by
      change (sqMulWithCount oracle.dh g (g ^ a.val) (p - 2)).fst = s a⁻¹
      rw [sqMulWithCount_fst_spec g p oracle a.val (p - 2), hpow_mod, Nat.cast_pow,
        ZMod.natCast_zmod_val]
      have hp2 : 2 ≤ p := hp.out.two_le
      have hfermat : a ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
      have hmul : a * a ^ (p - 2) = 1 := by
        rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, hfermat]
      congr 1
      exact eq_inv_of_mul_eq_one_right hmul }

lemma dhBlackBoxField_encode {G : Type*} [Group G] (g : G) (p : ℕ) [Fact p.Prime]
    (hg : orderOf g = p) (oracle : DiffieHellmanOracle G g p) (a : ZMod p) :
    (dhBlackBoxField g p hg oracle).encode a = g ^ a.val := by
  unfold dhBlackBoxField
  rfl

/-- **Lemma 2 (`lem:dh-bbf`, `sec_prelim.tex:18–24`)**:
Let `G` be a group with element `g` of prime order `p` (`orderOf g = p`),
and put `s(a) = g^(a.val)`. Then:
1. `s` is an injective encoding `ZMod p ↪ G`.
2. Addition, subtraction, and equality are the group operation, `x * y⁻¹`,
   and equality in `G`.
3. Multiplication is one call to `oracle.dh`.
4. Inversion `s(a⁻¹)` for `a ≠ 0` is computed by `dhInvWithCount g p oracle (s a)`
   in at most `2 * bitLen p` DH oracle calls. -/
theorem lem_dh_bbf {G : Type*} [Group G] (g : G) (p : ℕ) [hp : Fact p.Prime]
    (hg : orderOf g = p) (oracle : DiffieHellmanOracle G g p) :
    ∃ bbf : BlackBoxField p G,
      (∀ a : ZMod p, bbf.encode a = g ^ a.val) ∧
      (∀ x y : G, bbf.addOp x y = x * y) ∧
      (∀ x y : G, bbf.subOp x y = x * y⁻¹) ∧
      (∀ x y : G, bbf.mulOp x y = oracle.dh x y) ∧
      (∀ x : G, bbf.invOp x = (dhInvWithCount g p oracle x).fst) ∧
      (∀ x : G, (dhInvWithCount g p oracle x).snd ≤ 2 * bitLen p) := by
  refine ⟨dhBlackBoxField g p hg oracle,
    fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  intro x
  refine (sqMulWithCount_snd_le oracle.dh g x (p - 2)).trans ?_
  have hp2 : 2 ≤ p := hp.out.two_le
  have hle : p - 2 + 1 ≤ p := by omega
  exact Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 hle)

/-- Solving extraction for black-box fields isomorphic to `𝔽_p` reduces the
discrete logarithm problem in `(G, g)` of prime order `p` (`lem:dh-bbf` part 2). -/
theorem dlp_of_bbf_extraction {G : Type*} [Group G] (g : G) (p : ℕ) [hp : Fact p.Prime]
    (hg : orderOf g = p) (oracle : DiffieHellmanOracle G g p)
    (extract : (bbf : BlackBoxField p G) → G → ZMod p)
    (hextract : ∀ bbf (a : ZMod p), extract bbf (bbf.encode a) = a) :
    ∃ solve : G → ZMod p, ∀ a : ZMod p, solve (g ^ a.val) = a := by
  obtain ⟨bbf, henc, _⟩ := lem_dh_bbf g p hg oracle
  refine ⟨extract bbf, fun a ↦ ?_⟩
  rw [← henc a]
  exact hextract bbf a

end

end Papers.arxiv_2611_22290
