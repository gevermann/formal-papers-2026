module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, "Combinatorial results
   for semigroups of order-preserving mappings", arXiv:2611.15369 (v1),
   https://arxiv.org/abs/2611.15369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_15369.Section2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 2 (Products of Order-Preserving Maps, Theorem 2.5)

Expected rank of a product of `k` independently and uniformly chosen members of `𝒪_n`, from
Section 2 of Higgins, *Combinatorial results for semigroups of order-preserving mappings*:

- `compEval`, `orderPresProd`: `k`-fold composition `α_{k-1} ∘ ⋯ ∘ α_0` over `𝒪_n^k`.
- `countMiss`, `probMiss`: number and probability of products missing a fixed `m`-subset.
- `theorem_2_5`: for every `k ≥ 1`, `E(rank(α_k ∘ ⋯ ∘ α_1)) / n → 1 / (k + 1)` as `n → ∞`.
-/

public section

open Finset Filter Topology

namespace Papers.arxiv_2611_15369

/-! ### Products in `𝒪_n` and miss probabilities -/

/-- Composition `α (k-1) ∘ ⋯ ∘ α 0` of a `k`-tuple of maps `Fin n → Fin n`. -/
def compEval {n : ℕ} : ∀ {k : ℕ}, (Fin k → Fin n → Fin n) → Fin n → Fin n
  | 0, _, x => x
  | k + 1, α, x => α (Fin.last k) (compEval (Fin.init α) x)

/-- The `k`-fold product `𝒪_n^k` of order-preserving maps. -/
def orderPresProd (n k : ℕ) : Finset (Fin k → Fin n → Fin n) :=
  Fintype.piFinset fun _ ↦ orderPres n

theorem mem_orderPresProd {n k : ℕ} {α : Fin k → Fin n → Fin n} :
    α ∈ orderPresProd n k ↔ ∀ j, α j ∈ orderPres n := by
  simp [orderPresProd]

theorem card_orderPresProd (n k : ℕ) : #(orderPresProd n k) = #(orderPres n) ^ k := by
  simp [orderPresProd, Fintype.card_piFinset]

/-- Number of `f ∈ 𝒪_n` whose preimage of an `m`-element set has size `s`. -/
def preimageCount (n m s : ℕ) : ℕ :=
  (m + s - 1).choose s * (n - m + (n - s) - 1).choose (n - s)

theorem card_orderPres_preimage_eq {n m s : ℕ} (S : Finset (Fin n)) (hS : #S = m) (hs : s ≤ n) :
    #{f ∈ orderPres n | #{x : Fin n | f x ∈ S} = s} = preimageCount n m s := by
  have hsym_card :
      #{f ∈ orderPres n | #{x : Fin n | f x ∈ S} = s} =
        #{σ : Sym (Fin n) n | (σ.1.filter (· ∈ S)).card = s} := by
    refine card_nbij' valueSym symSort (fun f hf ↦ ?_) (fun σ hσ ↦ ?_)
      (fun f hf ↦ ?_) (fun σ _ ↦ valueSym_symSort σ)
    · simp only [mem_coe, mem_filter, mem_orderPres] at hf ⊢
      have hcard : ((valueSym f).1.filter (· ∈ S)).card = #{x : Fin n | f x ∈ S} :=
        card_valueSym_filter f S
      rw [hcard]
      exact ⟨mem_univ _, hf.2⟩
    · simp only [mem_coe, mem_filter, mem_univ, true_and, mem_orderPres] at hσ ⊢
      refine ⟨symSort_monotone σ, ?_⟩
      have hcard : #{x : Fin n | symSort σ x ∈ S} =
          ((valueSym (symSort σ)).1.filter (· ∈ S)).card :=
        (card_valueSym_filter (symSort σ) S).symm
      rw [hcard, valueSym_symSort]
      exact hσ
    · simp only [mem_coe, mem_filter, mem_orderPres] at hf
      exact symSort_valueSym hf.1
  rw [hsym_card, preimageCount]
  have h1 : Fintype.card {x : Fin n // x ∈ S} = m := by simp [hS]
  have h2 : Fintype.card {x : Fin n // x ∉ S} = n - m := by
    have hsum : #{x : Fin n | x ∈ S} + #{x : Fin n | x ∉ S} = n := by
      simpa [card_fin] using card_filter_add_card_filter_not (s := univ) (fun x : Fin n ↦ x ∈ S)
    have hs1 : #{x : Fin n | x ∈ S} = m := by
      simpa [filter_mem_eq_inter] using hS
    simp only [Fintype.card_subtype]
    omega
  rw [show (m + s - 1).choose s = Fintype.card (Sym {x : Fin n // x ∈ S} s) by
    rw [Sym.card_sym_eq_choose, h1],
    show (n - m + (n - s) - 1).choose (n - s) = Fintype.card (Sym {x : Fin n // x ∉ S} (n - s)) by
      rw [Sym.card_sym_eq_choose, h2],
    ← Fintype.card_prod, ← card_univ]
  symm
  refine card_bij
    (fun p _ ↦
      (⟨p.1.val.map Subtype.val + p.2.val.map Subtype.val, by
        simp only [Multiset.card_add, Multiset.card_map, p.1.prop, p.2.prop]
        omega⟩ : Sym (Fin n) n))
    (fun p _ ↦ ?_) (fun p1 _ p2 _ heq ↦ ?_) (fun σ hσ ↦ ?_)
  · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hfilt1 : (p.1.val.map Subtype.val).filter (· ∈ S) = p.1.val.map Subtype.val :=
      Multiset.filter_eq_self.mpr fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
        exact y.2
    have hfilt2 : (p.2.val.map Subtype.val).filter (· ∈ S) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
        exact y.2
    rw [Multiset.filter_add, hfilt1, hfilt2, add_zero, Multiset.card_map, p.1.prop]
  · have hval : p1.1.val.map Subtype.val + p1.2.val.map Subtype.val =
        p2.1.val.map Subtype.val + p2.2.val.map Subtype.val := congr_arg Subtype.val heq
    have hfilt1 : ∀ p : Sym {x : Fin n // x ∈ S} s × Sym {x : Fin n // x ∉ S} (n - s),
        (p.1.val.map Subtype.val + p.2.val.map Subtype.val).filter (· ∈ S) =
          p.1.val.map Subtype.val := fun p ↦ by
      rw [Multiset.filter_add,
        Multiset.filter_eq_self.mpr fun x hx ↦ by
          obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; exact y.2,
        Multiset.filter_eq_nil.mpr fun x hx ↦ by
          obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; exact y.2,
        add_zero]
    have hfilt2 : ∀ p : Sym {x : Fin n // x ∈ S} s × Sym {x : Fin n // x ∉ S} (n - s),
        (p.1.val.map Subtype.val + p.2.val.map Subtype.val).filter (· ∉ S) =
          p.2.val.map Subtype.val := fun p ↦ by
      rw [Multiset.filter_add,
        Multiset.filter_eq_nil.mpr fun x hx ↦ by
          obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; exact not_not.mpr y.2,
        Multiset.filter_eq_self.mpr fun x hx ↦ by
          obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; exact y.2,
        zero_add]
    have e1 := congr_arg (Multiset.filter (· ∈ S)) hval
    rw [hfilt1 p1, hfilt1 p2] at e1
    have e2 := congr_arg (Multiset.filter (· ∉ S)) hval
    rw [hfilt2 p1, hfilt2 p2] at e2
    exact Prod.ext
      (Subtype.ext (Multiset.map_injective Subtype.val_injective e1))
      (Subtype.ext (Multiset.map_injective Subtype.val_injective e2))
  · simp only [mem_filter, mem_univ, true_and] at hσ
    refine ⟨
      (⟨(σ.val.filter (· ∈ S)).pmap Subtype.mk (fun _ hx ↦ (Multiset.mem_filter.mp hx).2),
          by simpa using hσ⟩,
       ⟨(σ.val.filter (· ∉ S)).pmap Subtype.mk (fun _ hx ↦ (Multiset.mem_filter.mp hx).2),
          by
            have hadd := congr_arg Multiset.card (Multiset.filter_add_not (fun x ↦ x ∈ S) σ.val)
            rw [Multiset.card_add, σ.prop, hσ] at hadd
            simp only [Multiset.card_pmap]
            omega⟩),
      mem_univ _, ?_⟩
    apply Subtype.ext
    dsimp only
    have hm1 : Multiset.map Subtype.val
        ((σ.val.filter (· ∈ S)).pmap Subtype.mk (fun _ hx ↦ (Multiset.mem_filter.mp hx).2)) =
        σ.val.filter (· ∈ S) := by
      rw [Multiset.map_pmap, Multiset.pmap_eq_map]
      exact Multiset.map_id' _
    have hm2 : Multiset.map Subtype.val
        ((σ.val.filter (· ∉ S)).pmap Subtype.mk (fun _ hx ↦ (Multiset.mem_filter.mp hx).2)) =
        σ.val.filter (· ∉ S) := by
      rw [Multiset.map_pmap, Multiset.pmap_eq_map]
      exact Multiset.map_id' _
    rw [hm1, hm2, Multiset.filter_add_not]

/-- Recurrence for the number of `k`-tuples in `𝒪_n^k` whose image misses a fixed `m`-subset. -/
def countMiss (n : ℕ) : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | k + 1, m => ∑ s ∈ range (n + 1), preimageCount n m s * countMiss n k s

theorem card_orderPresProd_miss (n k m : ℕ) (S : Finset (Fin n)) (hS : #S = m) :
    #{α ∈ orderPresProd n k | ∀ x : Fin n, compEval α x ∉ S} = countMiss n k m := by
  induction k generalizing m S with
  | zero =>
    simp only [orderPresProd, countMiss, Fintype.piFinset_of_isEmpty, compEval]
    by_cases hm : m = 0
    · subst hm
      have hSe : S = ∅ := card_eq_zero.mp hS
      subst hSe
      simp
    · have hSne : S.Nonempty := card_pos.mp (by rw [hS]; omega)
      obtain ⟨y, hy⟩ := hSne
      have hne : ¬ (∀ f ∈ ({default} : Finset (Fin 0 → Fin n → Fin n)),
          ∀ x : Fin n, x ∉ S) := by
        push Not
        exact ⟨default, mem_singleton_self _, y, hy⟩
      have hfil : ({α ∈ ({default} : Finset (Fin 0 → Fin n → Fin n)) |
          ∀ x : Fin n, x ∉ S}) = ∅ := by
        ext α
        simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
        rintro rfl h
        exact h y hy
      simp [hm, hfil]
  | succ k ih =>
    rw [countMiss]
    let split : (Fin (k + 1) → Fin n → Fin n) → (Fin n → Fin n) × (Fin k → Fin n → Fin n) :=
      fun α ↦ (α (Fin.last k), Fin.init α)
    let join : (Fin n → Fin n) × (Fin k → Fin n → Fin n) → (Fin (k + 1) → Fin n → Fin n) :=
      fun p ↦ Fin.snoc p.2 p.1
    have hsplit :
        #{α ∈ orderPresProd n (k + 1) | ∀ x : Fin n, compEval α x ∉ S} =
          #{p ∈ orderPres n ×ˢ orderPresProd n k |
            ∀ x : Fin n, compEval p.2 x ∉ ({y : Fin n | p.1 y ∈ S} : Finset (Fin n))} := by
      refine card_nbij' split join (fun α hα ↦ ?_) (fun p hp ↦ ?_) (fun α _ ↦ ?_) (fun p _ ↦ ?_)
      · simp only [mem_coe, mem_filter, mem_orderPresProd, mem_product, split] at hα ⊢
        refine ⟨⟨hα.1 (Fin.last k), fun j ↦ hα.1 j.castSucc⟩, fun x hx ↦ ?_⟩
        exact hα.2 x hx.2
      · simp only [mem_coe, mem_filter, mem_product, mem_orderPresProd, join] at hp ⊢
        refine ⟨fun j ↦ ?_, fun x hmem ↦ ?_⟩
        · cases j using Fin.lastCases with
          | cast j => simp [Fin.snoc_castSucc, hp.1.2 j]
          | last => simp [Fin.snoc_last, hp.1.1]
        · have hcomp : compEval (Fin.snoc p.2 p.1) x = p.1 (compEval p.2 x) := by
            simp [compEval, Fin.init_snoc, Fin.snoc_last]
          rw [hcomp] at hmem
          exact hp.2 x ⟨mem_univ _, hmem⟩
      · funext j
        cases j using Fin.lastCases with
        | cast j => simp [split, join, Fin.snoc_castSucc, Fin.init_def]
        | last => simp [split, join, Fin.snoc_last]
      · ext1
        · simp [split, join, Fin.snoc_last]
        · funext j
          simp [split, join, Fin.init_def, Fin.snoc_castSucc]
    rw [hsplit]
    have hfib :
        #{p ∈ orderPres n ×ˢ orderPresProd n k |
            ∀ x : Fin n, compEval p.2 x ∉ ({y : Fin n | p.1 y ∈ S} : Finset (Fin n))} =
          ∑ f ∈ orderPres n,
            #{β ∈ orderPresProd n k |
              ∀ x : Fin n, compEval β x ∉ ({y : Fin n | f y ∈ S} : Finset (Fin n))} := by
      rw [← Finset.card_sigma]
      refine card_nbij'
        (fun p ↦ ⟨p.1, p.2⟩)
        (fun q ↦ (q.1, q.2))
        (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · simp only [mem_coe, mem_filter, mem_product, mem_sigma] at hp ⊢
        exact ⟨hp.1.1, hp.1.2, hp.2⟩
      · simp only [mem_coe, mem_sigma, mem_filter, mem_product] at hq ⊢
        exact ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩
    rw [hfib]
    have hcongr :
        ∑ f ∈ orderPres n,
          #{β ∈ orderPresProd n k |
            ∀ x : Fin n, compEval β x ∉ ({y : Fin n | f y ∈ S} : Finset (Fin n))} =
        ∑ f ∈ orderPres n, countMiss n k #{y : Fin n | f y ∈ S} := by
      refine sum_congr rfl fun f _ ↦ ih _ _ rfl
    rw [hcongr]
    have hmaps : ∀ f ∈ orderPres n, #{y : Fin n | f y ∈ S} ∈ range (n + 1) := fun f _ ↦ by
      rw [mem_range]
      exact Nat.lt_succ_of_le
        (by simpa [card_fin] using card_filter_le univ (fun y : Fin n ↦ f y ∈ S))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun f ↦ countMiss n k #{y : Fin n | f y ∈ S})]
    refine sum_congr rfl fun s hs ↦ ?_
    rw [mem_range] at hs
    rw [sum_congr rfl (fun f hf ↦ by rw [(mem_filter.mp hf).2]), sum_const, smul_eq_mul,
      card_orderPres_preimage_eq S hS (Nat.lt_succ_iff.mp hs)]

theorem sum_preimageCount_eq (n m : ℕ) (_hn : 1 ≤ n) (hm : m ≤ n) :
    ∑ s ∈ range (n + 1), preimageCount n m s = #(orderPres n) := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa [card_fin])
  have hmaps : ∀ f ∈ orderPres n, #{x : Fin n | f x ∈ S} ∈ range (n + 1) := fun f _ ↦ by
    rw [mem_range]
    exact Nat.lt_succ_of_le
      (by simpa [card_fin] using card_filter_le univ (fun x : Fin n ↦ f x ∈ S))
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hpart]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [mem_range] at hs
  exact (card_orderPres_preimage_eq S hS (Nat.lt_succ_iff.mp hs)).symm

theorem countMiss_le_card_orderPresProd (n k m : ℕ) (hm : m ≤ n) :
    countMiss n k m ≤ #(orderPres n) ^ k := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa [card_fin])
  rw [← card_orderPresProd_miss n k m S hS, ← card_orderPresProd]
  exact card_filter_le _ _

theorem sum_rank_orderPresProd (n k : ℕ) (hn : 1 ≤ n) :
    ∑ α ∈ orderPresProd n k, rank (@compEval n k α) =
      n * (#(orderPres n) ^ k - countMiss n k 1) := by
  have hrank : ∀ α : Fin k → Fin n → Fin n, rank (compEval α) =
      n - #{y : Fin n | ∀ x : Fin n, compEval α x ∉ ({y} : Finset (Fin n))} := by
    intro α
    have hsum : #{y : Fin n | y ∈ univ.image (compEval α)} +
        #{y : Fin n | y ∉ univ.image (compEval α)} = n := by
      simpa [card_fin] using card_filter_add_card_filter_not (s := univ)
        (fun y : Fin n ↦ y ∈ univ.image (compEval α))
    have h1 : #{y : Fin n | y ∈ univ.image (compEval α)} = rank (compEval α) := by
      simp [rank_eq_card_image]
    have h2 : #{y : Fin n | y ∉ univ.image (compEval α)} =
        #{y : Fin n | ∀ x : Fin n, compEval α x ∉ ({y} : Finset (Fin n))} := by
      congr 1; ext y; simp [mem_image]
    omega
  have hle : ∀ α ∈ orderPresProd n k,
      #{y : Fin n | ∀ x : Fin n, compEval α x ∉ ({y} : Finset (Fin n))} ≤ n := fun α _ ↦ by
    simpa [card_fin] using
      card_le_univ (univ.filter fun y : Fin n ↦ ∀ x : Fin n, compEval α x ∉ ({y} : Finset (Fin n)))
  have hswap :
      ∑ α ∈ orderPresProd n k,
          #{y : Fin n | ∀ x : Fin n, compEval α x ∉ ({y} : Finset (Fin n))} =
        n * countMiss n k 1 := by
    simp_rw [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    have hy : ∀ y : Fin n,
        ∑ α ∈ orderPresProd n k,
            (if ∀ x : Fin n, compEval α x ∉ ({y} : Finset (Fin n)) then 1 else 0) =
          countMiss n k 1 := fun y ↦ by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      exact card_orderPresProd_miss n k 1 {y} (card_singleton y)
    simp only [hy, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hsub : ∑ α ∈ orderPresProd n k, rank (compEval α) +
      ∑ α ∈ orderPresProd n k,
        #{y : Fin n | ∀ x : Fin n, compEval α x ∉ ({y} : Finset (Fin n))} =
      n * #(orderPres n) ^ k := by
    rw [← sum_add_distrib]
    have hcon : ∀ α ∈ orderPresProd n k,
        rank (compEval α) +
          #{y : Fin n | ∀ x : Fin n, compEval α x ∉ ({y} : Finset (Fin n))} = n := by
      intro α hα
      have := hle α hα
      rw [hrank α]
      omega
    rw [sum_congr rfl hcon, sum_const, smul_eq_mul, card_orderPresProd, mul_comm]
  have hcm : countMiss n k 1 ≤ #(orderPres n) ^ k :=
    countMiss_le_card_orderPresProd n k 1 hn
  rw [hswap] at hsub
  zify [hcm] at hsub ⊢
  linarith

/-! ### Asymptotics of `probMiss` and Theorem 2.5 -/

/-- Probability that the image of a random `k`-tuple in `𝒪_n^k` misses a fixed `m`-subset. -/
noncomputable def probMiss (n k m : ℕ) : ℝ :=
  (countMiss n k m : ℝ) / (#(orderPres n) : ℝ) ^ k

/-- Transition probability `P(#(α⁻¹(S)) = s)` for random `α ∈ 𝒪_n` and `#S = m`. -/
noncomputable def preimageProb (n m s : ℕ) : ℝ :=
  (preimageCount n m s : ℝ) / (#(orderPres n) : ℝ)

theorem probMiss_zero (n m : ℕ) : probMiss n 0 m = if m = 0 then 1 else 0 := by
  simp [probMiss, countMiss]

theorem probMiss_succ (n k m : ℕ) :
    probMiss n (k + 1) m = ∑ s ∈ range (n + 1), preimageProb n m s * probMiss n k s := by
  simp only [probMiss, preimageProb, countMiss, Nat.cast_sum, Nat.cast_mul, sum_div]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [pow_succ']
  ring

theorem probMiss_nonneg (n k m : ℕ) : 0 ≤ probMiss n k m := by
  unfold probMiss
  positivity

theorem probMiss_le_one (n k m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n) : probMiss n k m ≤ 1 := by
  unfold probMiss
  have hpos : (0 : ℝ) < (#(orderPres n) : ℝ) ^ k := by
    rw [result_1_2 n hn]
    exact pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) k
  rw [div_le_one hpos]
  exact_mod_cast countMiss_le_card_orderPresProd n k m hm

theorem sum_preimageProb_eq_one (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n) :
    ∑ s ∈ range (n + 1), preimageProb n m s = 1 := by
  simp only [preimageProb, ← sum_div, ← Nat.cast_sum, sum_preimageCount_eq n m hn hm]
  have hpos : (#(orderPres n) : ℝ) ≠ 0 := by
    rw [result_1_2 n hn]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  exact div_self hpos

/-- Negative-binomial partial sums `∑_{s=0}^S C(m + s - 1, s) x^s → (1 - x)⁻¹ ^ m`
for `0 ≤ x < 1` and `m ≥ 1`. -/
private theorem tendsto_sum_choose_neg_binom (m : ℕ) (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun S : ℕ ↦ ∑ s ∈ range (S + 1), ((m + s - 1).choose s : ℝ) * x ^ s)
      atTop (𝓝 ((1 - x)⁻¹ ^ m)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one,
      one_mul, pow_one]
    have hgeom : Tendsto (fun S : ℕ ↦ ∑ s ∈ range (S + 1), x ^ s) atTop (𝓝 (1 - x)⁻¹) := by
      have h := (hasSum_geometric_of_lt_one hx0 hx1).tendsto_sum_nat
      exact h.comp (tendsto_add_atTop_nat 1)
    exact hgeom
  | succ m hm ih =>
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.ne'
    have halg : ∀ S : ℕ,
        (1 - x) * (∑ s ∈ range (S + 1), ((m + 1 + s - 1).choose s : ℝ) * x ^ s) =
          (∑ s ∈ range (S + 1), ((m + s - 1).choose s : ℝ) * x ^ s) -
            ((m + S).choose S : ℝ) * x ^ (S + 1) := by
      intro S
      rw [sub_mul, one_mul, mul_sum]
      have hshift :
          ∑ s ∈ range (S + 1), x * (((m + 1 + s - 1).choose s : ℝ) * x ^ s) =
            ∑ s ∈ range S, ((m + s).choose s : ℝ) * x ^ (s + 1) +
              ((m + S).choose S : ℝ) * x ^ (S + 1) := by
        rw [sum_range_succ]
        congr 1
        · refine sum_congr rfl fun s _ ↦ ?_
          rw [show m + 1 + s - 1 = m + s by omega]
          ring
        · rw [show m + 1 + S - 1 = m + S by omega]
          ring
      rw [hshift, sum_range_succ' _ S, show m + 1 + 0 - 1 = m + 0 by omega, Nat.choose_zero_right,
        Nat.cast_one, pow_zero, mul_one]
      have hcomb :
          (∑ s ∈ range S, ((m + 1 + (s + 1) - 1).choose (s + 1) : ℝ) * x ^ (s + 1) + 1) -
            ∑ s ∈ range S, ((m + s).choose s : ℝ) * x ^ (s + 1) =
          ∑ s ∈ range (S + 1), ((m + s - 1).choose s : ℝ) * x ^ s := by
        rw [add_sub_right_comm, ← sum_sub_distrib, sum_range_succ' _ S]
        have hbase : ((m + 0 - 1).choose 0 : ℝ) * x ^ 0 = 1 := by simp
        rw [hbase]
        congr 1
        refine sum_congr rfl fun s _ ↦ ?_
        have hpas : (m + s + 1).choose (s + 1) = (m + s).choose s + (m + s).choose (s + 1) := by
          rw [Nat.choose_succ_succ, add_comm]
        have hpas' : ((m + s + 1).choose (s + 1) : ℝ) - ((m + s).choose s : ℝ) =
            ((m + s).choose (s + 1) : ℝ) := by
          have hcast := congr_arg (Nat.cast (R := ℝ)) hpas
          push_cast at hcast
          linarith
        rw [show m + 1 + (s + 1) - 1 = m + s + 1 by omega,
          show m + (s + 1) - 1 = m + s by omega]
        rw [← sub_mul, hpas']
      linarith [hcomb]
    have htail : Tendsto (fun S : ℕ ↦ ((m + S).choose S : ℝ) * x ^ (S + 1)) atTop (𝓝 0) := by
      by_cases hx_zero : x = 0
      · subst hx_zero
        simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]
        exact tendsto_const_nhds
      · have hpoly : ∀ S : ℕ, 0 ≤ ((m + S).choose S : ℝ) * x ^ (S + 1) ∧
            ((m + S).choose S : ℝ) * x ^ (S + 1) ≤ ((S + m : ℕ) : ℝ) ^ m * x ^ S := by
          intro S
          refine ⟨by positivity, ?_⟩
          rw [add_comm m S, Nat.choose_symm_add]
          have hle1 : ((S + m).choose m : ℝ) ≤ ((S + m : ℕ) : ℝ) ^ m := by
            exact_mod_cast Nat.choose_le_pow (S + m) m
          have hle2 : x ^ (S + 1) ≤ x ^ S := by
            rw [pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg hx0 S) hx1.le
          exact mul_le_mul hle1 hle2 (pow_nonneg hx0 (S + 1)) (by positivity)
        have hbound : Tendsto (fun S : ℕ ↦ ((S + m : ℕ) : ℝ) ^ m * x ^ S) atTop (𝓝 0) := by
          have h0 : Tendsto (fun S : ℕ ↦ ((S : ℝ) ^ m) * x ^ S) atTop (𝓝 0) :=
            tendsto_pow_const_mul_const_pow_of_abs_lt_one m (by rwa [abs_of_nonneg hx0])
          have h1 : Tendsto (fun S : ℕ ↦ ((S : ℝ) + m) ^ m * x ^ (S + m)) atTop (𝓝 0) := by
            simpa [Function.comp_def] using h0.comp (tendsto_add_atTop_nat m)
          have hxpos : 0 < x ^ m := pow_pos (lt_of_le_of_ne hx0 (Ne.symm hx_zero)) m
          have h2 : Tendsto (fun S : ℕ ↦ (((S : ℝ) + m) ^ m * x ^ (S + m)) / x ^ m)
              atTop (𝓝 (0 / x ^ m)) := h1.div_const (x ^ m)
          rw [zero_div] at h2
          refine h2.congr fun S ↦ ?_
          rw [Nat.cast_add, pow_add, ← mul_assoc, mul_div_cancel_right₀ _ hxpos.ne']
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
          (fun S ↦ (hpoly S).1) (fun S ↦ (hpoly S).2)
    have hprod : Tendsto
        (fun S : ℕ ↦ (1 - x) * ∑ s ∈ range (S + 1), ((m + 1 + s - 1).choose s : ℝ) * x ^ s)
        atTop (𝓝 ((1 - x)⁻¹ ^ m - 0)) := by
      refine (ih.sub htail).congr fun S ↦ (halg S).symm
    rw [sub_zero] at hprod
    have hdiv := hprod.const_mul (1 - x)⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ h1x, one_mul, ← pow_succ'] at hdiv
    exact hdiv

private theorem tendsto_range_prod {k : ℕ} {f : ℕ → ℕ → ℝ} {L : ℕ → ℝ}
    (hf : ∀ i < k, Tendsto (fun n ↦ f i n) atTop (𝓝 (L i))) :
    Tendsto (fun n ↦ ∏ i ∈ range k, f i n) atTop (𝓝 (∏ i ∈ range k, L i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [prod_range_succ]
    exact (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).mul (hf k (Nat.lt_succ_self k))

private theorem tendsto_range_sum {k : ℕ} {f : ℕ → ℕ → ℝ} {L : ℕ → ℝ}
    (hf : ∀ i < k, Tendsto (fun n ↦ f i n) atTop (𝓝 (L i))) :
    Tendsto (fun n ↦ ∑ i ∈ range k, f i n) atTop (𝓝 (∑ i ∈ range k, L i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [sum_range_succ]
    exact (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).add (hf k (Nat.lt_succ_self k))

/-- For fixed `m ≥ 1` and `s`, `preimageProb n m s → C(m + s - 1, s) / 2^{m + s}` as `n → ∞`. -/
private theorem tendsto_preimageProb (m s : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ preimageProb n m s) atTop
      (𝓝 (((m + s - 1).choose s : ℝ) / (2 : ℝ) ^ (m + s))) := by
  have hform : ∀ᶠ n : ℕ in atTop,
      preimageProb n m s =
        ((m + s - 1).choose s : ℝ) *
          ((∏ i ∈ range s, ((n - i : ℕ) : ℝ)) *
            (∏ j ∈ range m, ((n - 1 - j : ℕ) : ℝ)) /
            (∏ l ∈ range (m + s), ((2 * n - 1 - l : ℕ) : ℝ))) := by
    filter_upwards [eventually_ge_atTop (m + s + 1)] with n hn
    unfold preimageProb preimageCount
    rw [result_1_2 n (by omega)]
    push_cast
    rw [mul_div_assoc]
    congr 1
    have hchoose1 : ((n - m + (n - s) - 1).choose (n - s) : ℝ) *
        ((n - s).factorial : ℝ) * ((n - m - 1).factorial : ℝ) =
        ((2 * n - m - s - 1).factorial : ℝ) := by
      have hch := Nat.choose_mul_factorial_mul_factorial (by omega : n - s ≤ 2 * n - m - s - 1)
      rw [show 2 * n - m - s - 1 - (n - s) = n - m - 1 by omega] at hch
      rw [show n - m + (n - s) - 1 = 2 * n - m - s - 1 by omega]
      exact_mod_cast hch
    have hchoose2 : ((2 * n - 1).choose (n - 1) : ℝ) *
        ((n - 1).factorial : ℝ) * (n.factorial : ℝ) = ((2 * n - 1).factorial : ℝ) := by
      have hch := Nat.choose_mul_factorial_mul_factorial (by omega : n - 1 ≤ 2 * n - 1)
      rw [show 2 * n - 1 - (n - 1) = n by omega] at hch
      exact_mod_cast hch
    have hfac1 : (n.factorial : ℝ) =
        (∏ i ∈ range s, ((n - i : ℕ) : ℝ)) * ((n - s).factorial : ℝ) := by
      clear hchoose1 hchoose2
      induction s with
      | zero => simp
      | succ s ih =>
        rw [prod_range_succ, mul_assoc, ← Nat.cast_mul,
          show (n - s) * (n - (s + 1)).factorial = (n - s).factorial by
            rw [show n - s = (n - (s + 1)) + 1 by omega, Nat.factorial_succ]]
        exact ih (by omega)
    have hfac2 : ((n - 1).factorial : ℝ) =
        (∏ j ∈ range m, ((n - 1 - j : ℕ) : ℝ)) * ((n - m - 1).factorial : ℝ) := by
      clear hchoose1 hchoose2 hfac1
      induction m, hm using Nat.le_induction with
      | base =>
        simp only [range_one, prod_singleton, tsub_zero, ← Nat.cast_mul]
        congr 1
        rw [show n - 1 = (n - 1 - 1) + 1 by omega, Nat.factorial_succ]
        simp [show n - 1 - 1 + 1 - 1 = n - 1 - 1 by omega]
      | succ m hm ih =>
        rw [prod_range_succ, mul_assoc, ← Nat.cast_mul,
          show (n - 1 - m) * (n - (m + 1) - 1).factorial = (n - m - 1).factorial by
            rw [show n - 1 - m = n - m - 1 by omega,
              show n - m - 1 = (n - (m + 1) - 1) + 1 by omega, Nat.factorial_succ]]
        exact ih (by omega)
    have hfac3_gen : ∀ k ≤ 2 * n - 1, ((2 * n - 1).factorial : ℝ) =
        (∏ l ∈ range k, ((2 * n - 1 - l : ℕ) : ℝ)) * ((2 * n - 1 - k).factorial : ℝ) := by
      intro k hkn
      induction k with
      | zero => simp
      | succ k ih =>
        rw [prod_range_succ, mul_assoc, ← Nat.cast_mul,
          show (2 * n - 1 - k) * (2 * n - 1 - (k + 1)).factorial = (2 * n - 1 - k).factorial by
            rw [show 2 * n - 1 - k = (2 * n - 1 - (k + 1)) + 1 by omega, Nat.factorial_succ]]
        exact ih (by omega)
    have hfac3 : ((2 * n - 1).factorial : ℝ) =
        (∏ l ∈ range (m + s), ((2 * n - 1 - l : ℕ) : ℝ)) *
          ((2 * n - m - s - 1).factorial : ℝ) := by
      simpa [show 2 * n - 1 - (m + s) = 2 * n - m - s - 1 by omega] using
        hfac3_gen (m + s) (by omega)
    have hnz : ((n - s).factorial : ℝ) ≠ 0 ∧ ((n - m - 1).factorial : ℝ) ≠ 0 ∧
        ((n - 1).factorial : ℝ) ≠ 0 ∧ (n.factorial : ℝ) ≠ 0 ∧
        ((2 * n - 1).factorial : ℝ) ≠ 0 ∧ ((2 * n - m - s - 1).factorial : ℝ) ≠ 0 ∧
        ((2 * n - 1).choose (n - 1) : ℝ) ≠ 0 ∧
        (∏ l ∈ range (m + s), ((2 * n - 1 - l : ℕ) : ℝ)) ≠ 0 := by
      refine ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne', ?_⟩
      exact prod_ne_zero_iff.mpr fun l hl ↦ by
        rw [mem_range] at hl
        exact Nat.cast_ne_zero.mpr (by omega)
    have hr1 : ((n - m + (n - s) - 1).choose (n - s) : ℝ) =
        ((2 * n - m - s - 1).factorial : ℝ) /
          (((n - s).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hnz.1 hnz.2.1)]
      linarith [hchoose1]
    have hr2 : ((2 * n - 1).choose (n - 1) : ℝ) =
        ((2 * n - 1).factorial : ℝ) / (((n - 1).factorial : ℝ) * (n.factorial : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hnz.2.2.1 hnz.2.2.2.1)]
      linarith [hchoose2]
    rw [hr1, hr2, div_div_div_eq, hfac1, hfac2, hfac3]
    field_simp [hnz.1, hnz.2.1, hnz.2.2.1, hnz.2.2.2.1, hnz.2.2.2.2.2.1, hnz.2.2.2.2.2.2.2]
  have hlim_ratio :
      Tendsto (fun n : ℕ ↦
        (∏ i ∈ range s, ((n - i : ℕ) : ℝ)) * (∏ j ∈ range m, ((n - 1 - j : ℕ) : ℝ)) /
          (∏ l ∈ range (m + s), ((2 * n - 1 - l : ℕ) : ℝ)))
        atTop (𝓝 (1 / (2 : ℝ) ^ (m + s))) := by
    have hdiv_n : ∀ᶠ n : ℕ in atTop,
        (∏ i ∈ range s, ((n - i : ℕ) : ℝ)) * (∏ j ∈ range m, ((n - 1 - j : ℕ) : ℝ)) /
            (∏ l ∈ range (m + s), ((2 * n - 1 - l : ℕ) : ℝ)) =
          (∏ i ∈ range s, (1 - (i : ℝ) / n)) * (∏ j ∈ range m, (1 - (j + 1 : ℝ) / n)) /
            (∏ l ∈ range (m + s), (2 - (l + 1 : ℝ) / n)) := by
      filter_upwards [eventually_ge_atTop (m + s + 1)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hA : (∏ i ∈ range s, ((n - i : ℕ) : ℝ)) =
          (n : ℝ) ^ s * ∏ i ∈ range s, (1 - (i : ℝ) / n) := by
        have hpow : (n : ℝ) ^ s = ∏ _i ∈ range s, (n : ℝ) := by simp
        rw [hpow, ← prod_mul_distrib]
        refine prod_congr rfl fun i hi ↦ ?_
        rw [mem_range] at hi
        rw [Nat.cast_sub (by omega)]
        field_simp [hn0]
      have hB : (∏ j ∈ range m, ((n - 1 - j : ℕ) : ℝ)) =
          (n : ℝ) ^ m * ∏ j ∈ range m, (1 - (j + 1 : ℝ) / n) := by
        have hpow : (n : ℝ) ^ m = ∏ _j ∈ range m, (n : ℝ) := by simp
        rw [hpow, ← prod_mul_distrib]
        refine prod_congr rfl fun j hj ↦ ?_
        rw [mem_range] at hj
        rw [show n - 1 - j = n - (j + 1) by omega, Nat.cast_sub (by omega)]
        push_cast
        field_simp [hn0]
      have hC : (∏ l ∈ range (m + s), ((2 * n - 1 - l : ℕ) : ℝ)) =
          (n : ℝ) ^ (m + s) * ∏ l ∈ range (m + s), (2 - (l + 1 : ℝ) / n) := by
        have hpow : (n : ℝ) ^ (m + s) = ∏ _l ∈ range (m + s), (n : ℝ) := by simp
        rw [hpow, ← prod_mul_distrib]
        refine prod_congr rfl fun l hl ↦ ?_
        rw [mem_range] at hl
        rw [show 2 * n - 1 - l = 2 * n - (l + 1) by omega, Nat.cast_sub (by omega)]
        push_cast
        field_simp [hn0]
      rw [hA, hB, hC, pow_add]
      have hpow : (n : ℝ) ^ m * (n : ℝ) ^ s ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hn0) (pow_ne_zero _ hn0)
      field_simp [hpow]
    have hlimA : Tendsto (fun n : ℕ ↦ ∏ i ∈ range s, (1 - (i : ℝ) / n)) atTop (𝓝 1) := by
      simpa using tendsto_range_prod fun i _ ↦
        (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hlimB : Tendsto (fun n : ℕ ↦ ∏ j ∈ range m, (1 - (j + 1 : ℝ) / n)) atTop (𝓝 1) := by
      simpa using tendsto_range_prod fun j _ ↦
        (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hlimC : Tendsto (fun n : ℕ ↦ ∏ l ∈ range (m + s), (2 - ((l : ℝ) + 1) / n))
        atTop (𝓝 ((2 : ℝ) ^ (m + s))) := by
      have h := tendsto_range_prod (k := m + s) (f := fun l n ↦ 2 - ((l : ℝ) + 1) / n)
        (L := fun _ ↦ (2 : ℝ)) fun l _ ↦ by
          simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa [prod_const, card_range] using h
    have hlim' : Tendsto (fun n : ℕ ↦
        (∏ i ∈ range s, (1 - (i : ℝ) / n)) * (∏ j ∈ range m, (1 - (j + 1 : ℝ) / n)) /
          (∏ l ∈ range (m + s), (2 - (l + 1 : ℝ) / n)))
        atTop (𝓝 (1 * 1 / (2 : ℝ) ^ (m + s))) :=
      (hlimA.mul hlimB).div hlimC (pow_ne_zero _ two_ne_zero)
    rw [one_mul] at hlim'
    exact hlim'.congr' (hdiv_n.mono fun _ h ↦ h.symm)
  have hlim_full := (tendsto_const_nhds (x := ((m + s - 1).choose s : ℝ))).mul hlim_ratio
  rw [mul_one_div] at hlim_full
  exact hlim_full.congr' (hform.mono fun _ h ↦ h.symm)

theorem tendsto_probMiss (k m : ℕ) :
    Tendsto (fun n : ℕ ↦ probMiss n k m) atTop (𝓝 (((k : ℝ) / (k + 1)) ^ m)) := by
  induction k generalizing m with
  | zero =>
    simp only [probMiss_zero, Nat.cast_zero, zero_div]
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm, zero_pow hm]
  | succ k ih =>
    by_cases hm : m = 0
    · subst hm
      have hcount0 : ∀ j n, 1 ≤ n → countMiss n j 0 = #(orderPres n) ^ j := by
        intro j n hn
        induction j with
        | zero => simp [countMiss]
        | succ j ihj =>
          rw [countMiss, sum_eq_single 0]
          · simp only [preimageCount, add_zero, tsub_zero, Nat.choose_zero_right, one_mul,
              ihj, pow_succ']
            congr 1
            rw [result_1_2 n hn, show n + n - 1 = 2 * n - 1 by omega,
              show 2 * n - 1 = n + (n - 1) by omega, Nat.choose_symm_add]
          · intro s _ hs0
            simp [preimageCount, Nat.choose_eq_zero_of_lt (by omega : s - 1 < s)]
          · simp
      have h1 : ∀ᶠ n : ℕ in atTop, probMiss n (k + 1) 0 = 1 := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hc0 : (#(orderPres n) : ℝ) ^ (k + 1) ≠ 0 := by
          rw [result_1_2 n hn]
          exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
        rw [probMiss, hcount0 (k + 1) n hn]
        push_cast
        exact div_self hc0
      simpa using tendsto_const_nhds.congr' (h1.mono fun _ h ↦ h.symm)
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      let q : ℝ := (k : ℝ) / (k + 1)
      let pLim : ℕ → ℝ := fun s ↦ ((m + s - 1).choose s : ℝ) / (2 : ℝ) ^ (m + s)
      have hq0 : 0 ≤ q := by positivity
      have hq1 : q < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hhalf0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have hhalf1 : (1 : ℝ) / 2 < 1 := by norm_num
      have hsum1 : Tendsto (fun S : ℕ ↦ ∑ s ∈ range (S + 1), pLim s) atTop (𝓝 1) := by
        have h := (tendsto_sum_choose_neg_binom m hm1 hhalf0 hhalf1).div_const ((2 : ℝ) ^ m)
        have hval : (1 - (1 / 2 : ℝ))⁻¹ ^ m / (2 : ℝ) ^ m = 1 := by
          norm_num
        rw [hval] at h
        refine h.congr fun S ↦ ?_
        rw [sum_div]
        refine sum_congr rfl fun s _ ↦ ?_
        simp only [pLim, pow_add, one_div_pow]
        field_simp
      have hsum2 : Tendsto (fun S : ℕ ↦ ∑ s ∈ range (S + 1), pLim s * q ^ s)
          atTop (𝓝 ((((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1)) ^ m)) := by
        have h := tendsto_sum_choose_neg_binom m hm1 (mul_nonneg hhalf0 hq0) (by nlinarith)
        have hval : (1 - 1 / 2 * q)⁻¹ ^ m / (2 : ℝ) ^ m =
            (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1)) ^ m := by
          rw [← div_pow]
          congr 1
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
          simp only [q]
          push_cast
          field_simp [hk1, hk2]
          rw [show 2 * ((k : ℝ) + 1) - (k : ℝ) = (k : ℝ) + 1 + 1 by ring, div_self (by positivity)]
        have h' := h.div_const ((2 : ℝ) ^ m)
        rw [hval] at h'
        refine h'.congr fun S ↦ ?_
        rw [sum_div]
        refine sum_congr rfl fun s _ ↦ ?_
        simp only [pLim, pow_add, mul_pow, one_div_pow]
        field_simp
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨S, hS_sum⟩ := Metric.tendsto_atTop.mp hsum1 (ε / 8) (by positivity)
      obtain ⟨S2, hS2_sum⟩ := Metric.tendsto_atTop.mp hsum2 (ε / 4) (by positivity)
      let M := max S S2
      have hM1 : 1 - ε / 8 < ∑ s ∈ range (M + 1), pLim s := by
        have := (hS_sum M (le_max_left S S2))
        rw [Real.dist_eq, abs_lt] at this
        linarith
      have hM2 : |∑ s ∈ range (M + 1), pLim s * q ^ s -
          (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1)) ^ m| < ε / 4 := by
        simpa [Real.dist_eq] using hS2_sum M (le_max_right S S2)
      have hfin : Tendsto
          (fun n : ℕ ↦ ∑ s ∈ range (M + 1), preimageProb n m s * probMiss n k s)
          atTop (𝓝 (∑ s ∈ range (M + 1), pLim s * q ^ s)) :=
        tendsto_range_sum fun s _ ↦ (tendsto_preimageProb m s hm1).mul (ih s)
      have hfin_p : Tendsto
          (fun n : ℕ ↦ ∑ s ∈ range (M + 1), preimageProb n m s)
          atTop (𝓝 (∑ s ∈ range (M + 1), pLim s)) :=
        tendsto_range_sum fun s _ ↦ tendsto_preimageProb m s hm1
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hfin (ε / 4) (by positivity)
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hfin_p (ε / 8) (by positivity)
      refine ⟨max (max N1 N2) (max M m), fun n hn ↦ ?_⟩
      have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hMn : M ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hmn : m ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have hn_pos : 1 ≤ n := le_trans hm1 hmn
      have hsplit_n : probMiss n (k + 1) m =
          (∑ s ∈ range (M + 1), preimageProb n m s * probMiss n k s) +
            ∑ s ∈ Ico (M + 1) (n + 1), preimageProb n m s * probMiss n k s := by
        rw [probMiss_succ,
          ← sum_range_add_sum_Ico (fun s ↦ preimageProb n m s * probMiss n k s)
            (by omega : M + 1 ≤ n + 1)]
      have htail_n_nonneg : 0 ≤ ∑ s ∈ Ico (M + 1) (n + 1), preimageProb n m s * probMiss n k s :=
        sum_nonneg fun s _ ↦ mul_nonneg (by unfold preimageProb; positivity) (probMiss_nonneg n k s)
      have htail_n_le : ∑ s ∈ Ico (M + 1) (n + 1), preimageProb n m s * probMiss n k s ≤
          ∑ s ∈ Ico (M + 1) (n + 1), preimageProb n m s := by
        refine sum_le_sum fun s hs ↦ ?_
        rw [mem_Ico] at hs
        exact mul_le_of_le_one_right (by unfold preimageProb; positivity)
          (probMiss_le_one n k s hn_pos (Nat.lt_succ_iff.mp hs.2))
      have htail_sum : ∑ s ∈ Ico (M + 1) (n + 1), preimageProb n m s =
          1 - ∑ s ∈ range (M + 1), preimageProb n m s := by
        have htot := sum_preimageProb_eq_one n m hn_pos hmn
        rw [← sum_range_add_sum_Ico (fun s ↦ preimageProb n m s) (by omega : M + 1 ≤ n + 1)] at htot
        linarith
      have hN2' := hN2 n hn2
      rw [Real.dist_eq, abs_lt] at hN2'
      have htail_lt : ∑ s ∈ Ico (M + 1) (n + 1), preimageProb n m s * probMiss n k s < ε / 4 := by
        linarith
      have hN1' := hN1 n hn1
      rw [Real.dist_eq, abs_lt] at hN1'
      rw [abs_lt] at hM2
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith

/-- **Theorem 2.5.** For every `k ≥ 1`, the expected rank of a product `α_k ∘ ⋯ ∘ α_1` of `k`
independently and uniformly chosen members of `𝒪_n`, divided by `n`, converges to `1 / (k + 1)`
as `n → ∞`. -/
theorem theorem_2_5 (k : ℕ) (_hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦
        (∑ α ∈ orderPresProd n k, (rank (compEval α) : ℝ)) / (#(orderPresProd n k) : ℝ) / n)
      atTop (𝓝 (1 / ((k : ℝ) + 1))) := by
  have hform : ∀ᶠ n : ℕ in atTop,
      (∑ α ∈ orderPresProd n k, (rank (compEval α) : ℝ)) / (#(orderPresProd n k) : ℝ) / n =
        1 - probMiss n k 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc0 : (#(orderPres n) : ℝ) ^ k ≠ 0 := by
      rw [result_1_2 n hn]
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
    have hsum : (∑ α ∈ orderPresProd n k, (rank (compEval α) : ℝ)) =
        (n : ℝ) * ((#(orderPres n) : ℝ) ^ k - (countMiss n k 1 : ℝ)) := by
      have h := congr_arg (Nat.cast (R := ℝ)) (sum_rank_orderPresProd n k hn)
      have hcm := countMiss_le_card_orderPresProd n k 1 hn
      push_cast [hcm] at h
      exact h
    rw [hsum, card_orderPresProd]
    push_cast
    unfold probMiss
    field_simp [hn0, hc0]
  have hlim : Tendsto (fun n : ℕ ↦ 1 - probMiss n k 1) atTop
      (𝓝 (1 - ((k : ℝ) / (k + 1)) ^ 1)) :=
    tendsto_const_nhds.sub (tendsto_probMiss k 1)
  have hval : 1 - ((k : ℝ) / (k + 1)) ^ 1 = 1 / ((k : ℝ) + 1) := by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]
    ring
  rw [hval] at hlim
  exact hlim.congr' (hform.mono fun _ h ↦ h.symm)

end Papers.arxiv_2611_15369
