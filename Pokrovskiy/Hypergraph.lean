module

public import Pokrovskiy.Defs

/-!
# The cyclic double-interval hypergraph

Defines `H_{n,k}` and proves its local interval, slot, bundle, and spread-out
properties following Pokrovskiy (2015).
-/

@[expose] public section

section

/-!
# Pokrovskiy's linear bound for the Manickam-Miklos-Singhi conjecture (Step H2)

Self-contained formalization of Pokrovskiy's cyclic double-interval hypergraph theorem
(arXiv:1308.2176, Theorem 1.5), establishing that for `2 <= k`, `10^46 * k <= n < 8 * k^2`,
and any zero-sum weighting `x : Fin n -> Real`, at least `k * (k - 1)^2` cyclic double
intervals have nonnegative sum.
-/

namespace PokrovskiyHypergraph
open Finset

abbrev Idx (n k : ℕ) := Fin n × Fin (k - 1) × Fin (k - 1)

/-- Canonical `ℕ → Fin n` map without typeclass ambiguity. -/
def natToFin {n : ℕ} [NeZero n] (d : ℕ) : Fin n :=
  ⟨d % n, Nat.mod_lt d (NeZero.pos n)⟩

@[simp]
lemma val_natToFin {n : ℕ} [NeZero n] (d : ℕ) : (natToFin d : Fin n).val = d % n := rfl

lemma natToFin_zero {n : ℕ} [NeZero n] : (natToFin 0 : Fin n) = 0 := by
  ext; simp

lemma natToFin_add {n : ℕ} [NeZero n] (a b : ℕ) :
    (natToFin (a + b) : Fin n) = natToFin a + natToFin b := by
  ext
  simp [Fin.val_add, Nat.add_mod]

/-- Exact edge Finset from `H2`. -/
def edgeSet {n k : ℕ} (hn : 2 * k ≤ n) (a : Idx n k) : Finset (Fin n) :=
  univ.image (fun t : Fin k => a.1 + (⟨if t.val ≤ a.2.1.val then t.val else t.val + a.2.2.val + 1,
    by have := t.isLt; have := a.2.2.isLt; split <;> omega⟩ : Fin n))

/-- Cyclic interval `{u, u + 1, ..., u + L - 1}` in `Fin n`. -/
def cycInt {n : ℕ} [NeZero n] (u : Fin n) (L : ℕ) : Finset (Fin n) :=
  image (fun d : ℕ => u + natToFin d) (range L)

lemma card_cycInt {n : ℕ} [NeZero n] (u : Fin n) {L : ℕ} (hL : L ≤ n) :
    #(cycInt u L) = L := by
  unfold cycInt
  rw [card_image_of_injOn, card_range]
  intro d₁ hd₁ d₂ hd₂ heq
  rw [mem_coe, mem_range] at hd₁ hd₂
  have hcancel : (natToFin d₁ : Fin n) = natToFin d₂ := add_left_cancel heq
  have hval := congrArg Fin.val hcancel
  simp only [val_natToFin, Nat.mod_eq_of_lt (lt_of_lt_of_le hd₁ hL),
    Nat.mod_eq_of_lt (lt_of_lt_of_le hd₂ hL)] at hval
  exact hval

lemma cycInt_zero {n : ℕ} [NeZero n] (u : Fin n) : cycInt u 0 = ∅ := by
  simp [cycInt]

lemma cycInt_add {n : ℕ} [NeZero n] (u : Fin n) (L₁ L₂ : ℕ) :
    cycInt u (L₁ + L₂) = cycInt u L₁ ∪ cycInt (u + natToFin L₁) L₂ := by
  ext w
  simp only [cycInt, mem_union, mem_image, mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩
    by_cases h : d < L₁
    · exact Or.inl ⟨d, h, rfl⟩
    · refine Or.inr ⟨d - L₁, by omega, ?_⟩
      have hd_eq : natToFin L₁ + natToFin (d - L₁) = (natToFin d : Fin n) := by
        rw [← natToFin_add, show L₁ + (d - L₁) = d by omega]
      rw [add_assoc, hd_eq]
  · rintro (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
    · exact ⟨d, by omega, rfl⟩
    · refine ⟨L₁ + d, by omega, ?_⟩
      rw [natToFin_add, add_assoc]

lemma disjoint_cycInt_add {n : ℕ} [NeZero n] (u : Fin n) {L₁ L₂ : ℕ} (hL : L₁ + L₂ ≤ n) :
    Disjoint (cycInt u L₁) (cycInt (u + natToFin L₁) L₂) := by
  rw [disjoint_left]
  intro w hw₁ hw₂
  simp only [cycInt, mem_image, mem_range] at hw₁ hw₂
  rcases hw₁ with ⟨d₁, hd₁, rfl⟩
  rcases hw₂ with ⟨d₂, hd₂, heq⟩
  have h1 : (natToFin d₁ : Fin n) = natToFin (L₁ + d₂) := by
    rw [natToFin_add]
    rw [add_assoc] at heq
    exact add_left_cancel heq.symm
  have hval := congrArg Fin.val h1
  simp only [val_natToFin, Nat.mod_eq_of_lt (by omega : d₁ < n),
    Nat.mod_eq_of_lt (by omega : L₁ + d₂ < n)] at hval
  omega

def intSum {n : ℕ} [NeZero n] (x : Fin n → ℝ) (u : Fin n) (L : ℕ) : ℝ :=
  ∑ w ∈ cycInt u L, x w

lemma intSum_zero {n : ℕ} [NeZero n] (x : Fin n → ℝ) (u : Fin n) :
    intSum x u 0 = 0 := by
  simp [intSum, cycInt_zero]

lemma intSum_add {n : ℕ} [NeZero n] (x : Fin n → ℝ) (u : Fin n) {L₁ L₂ : ℕ}
    (hL : L₁ + L₂ ≤ n) :
    intSum x u (L₁ + L₂) = intSum x u L₁ + intSum x (u + natToFin L₁) L₂ := by
  unfold intSum
  rw [cycInt_add, sum_union (disjoint_cycInt_add u hL)]

lemma intSum_seg {n : ℕ} [NeZero n] (x : Fin n → ℝ) (v : Fin n) {a len : ℕ}
    (h : a + len ≤ n) :
    intSum x (v + natToFin a) len = intSum x v (a + len) - intSum x v a := by
  rw [intSum_add x v h]
  ring

/-- Double-interval decomposition into two disjoint cyclic intervals. -/
lemma edgeSet_eq_union {n k : ℕ} [NeZero n] (hn : 2 * k ≤ n) (a : Idx n k) :
    let i := a.2.1.val + 1
    let j := a.2.2.val + 1
    edgeSet hn a = cycInt a.1 i ∪ cycInt (a.1 + natToFin (i + j)) (k - i) := by
  intro i j
  ext w
  simp only [edgeSet, cycInt, mem_union, mem_image, mem_univ, true_and, mem_range]
  have hi_lt : i < k := by have := a.2.1.isLt; omega
  have hj_lt : j < k := by have := a.2.2.isLt; omega
  constructor
  · rintro ⟨t, rfl⟩
    by_cases ht : t.val ≤ a.2.1.val
    · refine Or.inl ⟨t.val, by omega, ?_⟩
      congr 1
      apply Fin.ext
      simp [ht, Nat.mod_eq_of_lt (by omega : t.val < n)]
    · refine Or.inr ⟨t.val - i, by omega, ?_⟩
      have heq : (i + j) + (t.val - i) = t.val + a.2.2.val + 1 := by omega
      rw [add_assoc, ← natToFin_add, heq]
      congr 1
      apply Fin.ext
      simp [ht, Nat.mod_eq_of_lt (by omega : t.val + a.2.2.val + 1 < n)]
  · rintro (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
    · refine ⟨⟨d, by omega⟩, ?_⟩
      have hd_le : d ≤ a.2.1.val := by omega
      congr 1
      apply Fin.ext
      simp [hd_le, Nat.mod_eq_of_lt (by omega : d < n)]
    · refine ⟨⟨i + d, by omega⟩, ?_⟩
      have hd_gt : ¬ (i + d ≤ a.2.1.val) := by omega
      rw [add_assoc a.1, ← natToFin_add]
      congr 1
      apply Fin.ext
      dsimp only
      rw [ite_eq_right hd_gt, val_natToFin, Nat.mod_eq_of_lt (by omega : (i + j) + d < n)]
      omega

lemma disjoint_edgeSet_parts {n k : ℕ} [NeZero n] (hn : 2 * k ≤ n) (a : Idx n k) :
    let i := a.2.1.val + 1
    let j := a.2.2.val + 1
    Disjoint (cycInt a.1 i) (cycInt (a.1 + natToFin (i + j)) (k - i)) := by
  dsimp only
  have hi_lt : a.2.1.val + 1 < k := by have := a.2.1.isLt; omega
  have hj_lt : a.2.2.val + 1 < k := by have := a.2.2.isLt; omega
  have hsub : cycInt a.1 (a.2.1.val + 1) ⊆ cycInt a.1 (a.2.1.val + 1 + (a.2.2.val + 1)) := by
    rw [cycInt_add a.1 (a.2.1.val + 1) (a.2.2.val + 1)]
    intro w hw
    exact mem_union_left _ hw
  exact (disjoint_cycInt_add a.1
    (by omega : (a.2.1.val + 1 + (a.2.2.val + 1)) + (k - (a.2.1.val + 1)) ≤ n)).mono_left hsub

def edgeSum {n k : ℕ} (hn : 2 * k ≤ n) (x : Fin n → ℝ) (a : Idx n k) : ℝ :=
  ∑ w ∈ edgeSet hn a, x w

lemma edgeSum_eq_intSum_add {n k : ℕ} [NeZero n] (hn : 2 * k ≤ n) (x : Fin n → ℝ) (a : Idx n k) :
    edgeSum hn x a =
      intSum x a.1 (a.2.1.val + 1) +
        intSum x (a.1 + natToFin (a.2.1.val + 1 + (a.2.2.val + 1))) (k - (a.2.1.val + 1)) := by
  unfold edgeSum intSum
  rw [edgeSet_eq_union hn a, sum_union (disjoint_edgeSet_parts hn a)]

def mkIdx {n k : ℕ} (u : Fin n) (a b : ℕ)
    (ha : 1 ≤ a ∧ a ≤ k - 1) (hb : 1 ≤ b ∧ b ≤ k - 1) : Idx n k :=
  (u, ⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩)

/-- Express `edgeSum` of a shifted `mkIdx` directly via prefix sums from `v`! -/
lemma edgeSum_mkIdx_prefix {n k : ℕ} [NeZero n] (hn : 2 * k ≤ n) (x : Fin n → ℝ)
    (v : Fin n) (off a b : ℕ) (ha : 1 ≤ a ∧ a ≤ k - 1) (hb : 1 ≤ b ∧ b ≤ k - 1)
    (hbound : off + k + b ≤ n) :
    edgeSum hn x (mkIdx (v + natToFin off) a b ha hb) =
      (intSum x v (off + a) - intSum x v off) +
        (intSum x v (off + k + b) - intSum x v (off + a + b)) := by
  rw [edgeSum_eq_intSum_add]
  simp only [mkIdx]
  have ha1 : a - 1 + 1 = a := by omega
  have hb1 : b - 1 + 1 = b := by omega
  rw [ha1, hb1]
  have h1 : intSum x (v + natToFin off) a = intSum x v (off + a) - intSum x v off :=
    intSum_seg x v (by omega)
  have h2 : v + natToFin off + natToFin (a + b) = v + natToFin (off + a + b) := by
    rw [add_assoc v, ← natToFin_add, ← add_assoc]
  have h3 : (off + a + b) + (k - a) = off + k + b := by omega
  rw [h1, h2, intSum_seg x v (by omega : (off + a + b) + (k - a) ≤ n), h3]

/- Shift and reflection symmetries on `Idx n k` -/

def shiftIdx {n k : ℕ} (d : Fin n) (e : Idx n k) : Idx n k :=
  (d + e.1, e.2.1, e.2.2)

lemma shiftIdx_injective {n k : ℕ} (d : Fin n) : Function.Injective (shiftIdx (k := k) d) := by
  rintro ⟨u₁, i₁, j₁⟩ ⟨u₂, i₂, j₂⟩ h
  simp only [shiftIdx, Prod.mk.injEq] at h
  exact Prod.ext (add_left_cancel h.1) (Prod.ext h.2.1 h.2.2)

lemma edgeSet_shiftIdx {n k : ℕ} (hn : 2 * k ≤ n) (d : Fin n) (e : Idx n k) :
    edgeSet hn (shiftIdx d e) = image (fun w => d + w) (edgeSet hn e) := by
  ext w
  simp only [edgeSet, shiftIdx, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨e.1 + _, ⟨t, rfl⟩, (add_assoc d e.1 _).symm⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, add_assoc d e.1 _⟩

lemma edgeSum_shiftIdx {n k : ℕ} (hn : 2 * k ≤ n) (x : Fin n → ℝ) (d : Fin n) (e : Idx n k) :
    edgeSum hn x (shiftIdx d e) = edgeSum hn (fun w => x (d + w)) e := by
  unfold edgeSum
  rw [edgeSet_shiftIdx, sum_image (fun _ _ _ _ h => add_left_cancel h)]

def reflIdx {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (c : Fin n) (e : Idx n k) : Idx n k :=
  (c - (e.1 + natToFin (e.2.2.val + k)),
    ⟨k - 2 - e.2.1.val, by have := e.2.1.isLt; omega⟩,
    e.2.2)

lemma reflIdx_involutive {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (c : Fin n) :
    Function.Involutive (reflIdx (n := n) hk c) := by
  rintro ⟨u, i₀, j₀⟩
  have hi : i₀.val < k - 1 := i₀.isLt
  ext
  · simp only [reflIdx]; abel_nf
  · simp only [reflIdx]; omega
  · rfl

lemma reflIdx_injective {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (c : Fin n) :
    Function.Injective (reflIdx (n := n) hk c) :=
  (reflIdx_involutive hk c).injective

lemma cycInt_image_sub {n : ℕ} [NeZero n] (c u : Fin n) {L : ℕ} (hL : 1 ≤ L) :
    image (fun w => c - w) (cycInt u L) = cycInt (c - (u + natToFin (L - 1))) L := by
  ext w
  simp only [cycInt, mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    refine ⟨L - 1 - d, by omega, ?_⟩
    have heq : L - 1 = d + (L - 1 - d) := by omega
    have hcast : (natToFin (L - 1) : Fin n) = natToFin d + natToFin (L - 1 - d) := by
      rw [← natToFin_add, ← heq]
    rw [hcast]; abel
  · rintro ⟨d, hd, rfl⟩
    refine ⟨u + natToFin (L - 1 - d), ⟨L - 1 - d, by omega, rfl⟩, ?_⟩
    have heq : L - 1 = (L - 1 - d) + d := by omega
    have hcast : (natToFin (L - 1) : Fin n) = natToFin (L - 1 - d) + natToFin d := by
      rw [← natToFin_add, ← heq]
    rw [hcast]; abel

lemma edgeSet_reflIdx {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (c : Fin n) (e : Idx n k) :
    edgeSet hn (reflIdx hk c e) = image (fun w => c - w) (edgeSet hn e) := by
  have hi : e.2.1.val < k - 1 := e.2.1.isLt
  have hj : e.2.2.val < k - 1 := e.2.2.isLt
  rw [edgeSet_eq_union hn e, image_union,
    cycInt_image_sub c e.1 (by omega : 1 ≤ e.2.1.val + 1),
    cycInt_image_sub c _ (by omega : 1 ≤ k - (e.2.1.val + 1)),
    edgeSet_eq_union hn (reflIdx hk c e), union_comm]
  congr 1
  · simp only [reflIdx]
    have hlen : k - (k - 2 - e.2.1.val + 1) = e.2.1.val + 1 := by omega
    rw [hlen]
    congr 1
    have h1 : e.2.1.val + 1 - 1 = e.2.1.val := by omega
    have h2 : (k - 2 - e.2.1.val + 1 + (e.2.2.val + 1)) + e.2.1.val = e.2.2.val + k := by omega
    rw [h1]
    have hcast : (natToFin (k - 2 - e.2.1.val + 1 + (e.2.2.val + 1)) : Fin n) =
        natToFin (e.2.2.val + k) - natToFin e.2.1.val := by
      rw [eq_sub_iff_add_eq, ← natToFin_add, h2]
    rw [hcast]; abel
  · simp only [reflIdx]
    have hlen : k - 2 - e.2.1.val + 1 = k - (e.2.1.val + 1) := by omega
    rw [hlen]
    congr 1
    have hsum : (e.2.1.val + 1 + (e.2.2.val + 1)) + (k - (e.2.1.val + 1) - 1) =
        e.2.2.val + k := by omega
    rw [add_assoc, ← natToFin_add, hsum]

lemma edgeSum_reflIdx {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (x : Fin n → ℝ) (c : Fin n) (e : Idx n k) :
    edgeSum hn x (reflIdx hk c e) = edgeSum hn (fun w => x (c - w)) e := by
  unfold edgeSum
  rw [edgeSet_reflIdx, sum_image (fun _ _ _ _ h => sub_right_injective h)]

/- Structured 41-element Slot type -/

inductive Slot : Type
  | univ : Fin 4 → Slot
  | gtExtra : Fin 3 → Slot
  | gtGe : Fin 6 → Slot
  | gtLt : Fin 6 → Slot
  | ltPar : Bool → Fin 11 → Slot
  deriving DecidableEq

def allSlots : Finset Slot :=
  image Slot.univ univ ∪
  image Slot.gtExtra univ ∪
  image Slot.gtGe univ ∪
  image Slot.gtLt univ ∪
  image (Slot.ltPar false) univ ∪
  image (Slot.ltPar true) univ

lemma mem_allSlots (s : Slot) : s ∈ allSlots := by
  unfold allSlots
  cases s with
  | univ m => simp
  | gtExtra m => simp
  | gtGe m => simp
  | gtLt m => simp
  | ltPar b m => cases b <;> simp

lemma card_allSlots_le : #allSlots ≤ 41 := by
  unfold allSlots
  have h1 := card_union_le (image Slot.univ univ ∪ image Slot.gtExtra univ ∪
    image Slot.gtGe univ ∪ image Slot.gtLt univ ∪ image (Slot.ltPar false) univ)
    (image (Slot.ltPar true) univ)
  have h2 := card_union_le (image Slot.univ univ ∪ image Slot.gtExtra univ ∪
    image Slot.gtGe univ ∪ image Slot.gtLt univ) (image (Slot.ltPar false) univ)
  have h3 := card_union_le (image Slot.univ univ ∪ image Slot.gtExtra univ ∪
    image Slot.gtGe univ) (image Slot.gtLt univ)
  have h4 := card_union_le (image Slot.univ univ ∪ image Slot.gtExtra univ)
    (image Slot.gtGe univ)
  have h5 := card_union_le (image Slot.univ univ) (image Slot.gtExtra univ)
  have c1 : #(image Slot.univ univ) ≤ 4 := card_image_le.trans (by simp)
  have c2 : #(image Slot.gtExtra univ) ≤ 3 := card_image_le.trans (by simp)
  have c3 : #(image Slot.gtGe univ) ≤ 6 := card_image_le.trans (by simp)
  have c4 : #(image Slot.gtLt univ) ≤ 6 := card_image_le.trans (by simp)
  have c5 : #(image (Slot.ltPar false) univ) ≤ 11 := card_image_le.trans (by simp)
  have c6 : #(image (Slot.ltPar true) univ) ≤ 11 := card_image_le.trans (by simp)
  omega

instance : Fintype Slot where
  elems := allSlots
  complete := mem_allSlots

lemma fintype_card_slot_le : Fintype.card Slot ≤ 41 :=
  card_allSlots_le

/-- Slot specification `(cond, offset, lenA, lenB)` for `1 ≤ i, j ≤ k - 1`. -/
def slotSpec (k : ℕ) (s : Slot) (i j : ℕ) : Bool × ℕ × ℕ × ℕ :=
  match s with
  | .univ m =>
    match m.val with
    | 0 => (true, 0, i, j)
    | 1 => (true, i, j, k - i)
    | 2 => (true, 2 * k, i, j)
    | _ => (true, 2 * k + i, j, k - i)
  | .gtExtra m =>
    let c := decide (k < i + j)
    match m.val with
    | 0 => (c, i, j, 2 * k - i - j)
    | 1 => (c, 3 * k - j, i, j)
    | _ => (c, 3 * k - j + i, j, k - i)
  | .gtGe m =>
    let c := decide (k < i + j ∧ j ≤ i)
    match m.val with
    | 0 => (c, 0, i, i + j - k)
    | 1 => (c, i, i + j - k, 2 * k - 2 * i)
    | 2 => (c, i + j, k - i, 2 * k - i - j)
    | 3 => (c, k + j, i, i + j - k)
    | 4 => (c, k + i + j, i + j - k, 2 * k - 2 * i)
    | _ => (c, k + i + 2 * j, k - i, 2 * k - i - j)
  | .gtLt m =>
    let c := decide (k < i + j ∧ i < j)
    match m.val with
    | 0 => (c, 0, j, i + j - k)
    | 1 => (c, j, i + j - k, 2 * k - 2 * j)
    | 2 => (c, i + j, k - j, 2 * k - i - j)
    | 3 => (c, k + j, j, i + j - k)
    | 4 => (c, k + 2 * j, i + j - k, 2 * k - 2 * j)
    | _ => (c, k + i + 2 * j, k - j, 2 * k - i - j)
  | .ltPar odd m =>
    let c := decide (i + j < k ∧ 2 ≤ i ∧ i % 2 = (if odd then 1 else 0))
    let h := i / 2
    match m.val with
    | 0 => (c, 0, k - h, i + j)
    | 1 => (c, k - h, i + j, 2 * h)
    | 2 => (c, k + i + j, h, k - i - j)
    | 3 => (c, k + j, k - h, i + j)
    | 4 => (c, 2 * k + j - h, i + j, 2 * h)
    | 5 => (c, 2 * k + i + 2 * j, h, k - i - j)
    | 6 => (c, 0, i + j, h)
    | 7 => (c, i, j + h, k - i - j)
    | 8 => (c, 2 * k - j, k - h, i + j)
    | 9 => (c, 3 * k - j - h, i + j, 2 * h)
    | _ => (c, 3 * k + i, h, k - i - j)

lemma slotSpec_valid {k : ℕ} (s : Slot) {i j : ℕ}
    (hi : 1 ≤ i ∧ i ≤ k - 1) (hj : 1 ≤ j ∧ j ≤ k - 1)
    (hc : (slotSpec k s i j).1 = true) :
    1 ≤ (slotSpec k s i j).2.2.1 ∧ (slotSpec k s i j).2.2.1 ≤ k - 1 ∧
      1 ≤ (slotSpec k s i j).2.2.2 ∧ (slotSpec k s i j).2.2.2 ≤ k - 1 := by
  cases s with
  | univ m => fin_cases m <;> simp only [slotSpec] at hc ⊢ <;> omega
  | gtExtra m => fin_cases m <;> simp only [slotSpec, decide_eq_true_eq] at hc ⊢ <;> omega
  | gtGe m => fin_cases m <;> simp only [slotSpec, decide_eq_true_eq] at hc ⊢ <;> omega
  | gtLt m => fin_cases m <;> simp only [slotSpec, decide_eq_true_eq] at hc ⊢ <;> omega
  | ltPar odd m =>
    cases odd <;> fin_cases m <;> simp only [slotSpec, decide_eq_true_eq] at hc ⊢ <;> omega

lemma slotSpec_inj {k : ℕ} (s : Slot) {i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : 1 ≤ i₁ ∧ i₁ ≤ k - 1) (hj₁ : 1 ≤ j₁ ∧ j₁ ≤ k - 1)
    (hi₂ : 1 ≤ i₂ ∧ i₂ ≤ k - 1) (hj₂ : 1 ≤ j₂ ∧ j₂ ≤ k - 1)
    (hc₁ : (slotSpec k s i₁ j₁).1 = true) (hc₂ : (slotSpec k s i₂ j₂).1 = true)
    (ha : (slotSpec k s i₁ j₁).2.2.1 = (slotSpec k s i₂ j₂).2.2.1)
    (hb : (slotSpec k s i₁ j₁).2.2.2 = (slotSpec k s i₂ j₂).2.2.2) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  cases s with
  | univ m => fin_cases m <;> simp only [slotSpec] at hc₁ hc₂ ha hb <;> omega
  | gtExtra m => fin_cases m <;> simp only [slotSpec, decide_eq_true_eq] at hc₁ hc₂ ha hb <;> omega
  | gtGe m => fin_cases m <;> simp only [slotSpec, decide_eq_true_eq] at hc₁ hc₂ ha hb <;> omega
  | gtLt m => fin_cases m <;> simp only [slotSpec, decide_eq_true_eq] at hc₁ hc₂ ha hb <;> omega
  | ltPar odd m =>
    cases odd <;> fin_cases m <;> simp only [slotSpec, decide_eq_true_eq] at hc₁ hc₂ ha hb <;> omega

def evalSlot {n k : ℕ} [NeZero n] (s : Slot) (p : Idx n k) : Option (Idx n k) :=
  let sp := slotSpec k s (p.2.1.val + 1) (p.2.2.val + 1)
  if hc : sp.1 = true then
    let vld := slotSpec_valid s ⟨by omega, by have := p.2.1.isLt; omega⟩
      ⟨by omega, by have := p.2.2.isLt; omega⟩ hc
    some (mkIdx (p.1 + natToFin sp.2.1)
      sp.2.2.1 sp.2.2.2 ⟨vld.1, vld.2.1⟩ ⟨vld.2.2.1, vld.2.2.2⟩)
  else
    none

lemma evalSlot_shift {n k : ℕ} [NeZero n] (s : Slot) (d : Fin n) (p : Idx n k) :
    evalSlot s (shiftIdx d p) = (evalSlot s p).map (shiftIdx d) := by
  unfold evalSlot shiftIdx
  dsimp only
  split_ifs with hc
  · simp only [Option.map_some, mkIdx, add_assoc]
  · rfl

lemma evalSlot_inj {n k : ℕ} [NeZero n] (s : Slot) {p₁ p₂ : Idx n k} {e : Idx n k}
    (h₁ : evalSlot s p₁ = some e) (h₂ : evalSlot s p₂ = some e) :
    p₁ = p₂ := by
  unfold evalSlot at h₁ h₂
  dsimp only at h₁ h₂
  split_ifs at h₁ with hc₁
  split_ifs at h₂ with hc₂
  rw [Option.some.injEq] at h₁ h₂
  have heq := h₁.trans h₂.symm
  simp only [mkIdx, Prod.mk.injEq, Fin.ext_iff] at heq
  have vld₁ := slotSpec_valid s ⟨by omega, by have := p₁.2.1.isLt; omega⟩
    ⟨by omega, by have := p₁.2.2.isLt; omega⟩ hc₁
  have vld₂ := slotSpec_valid s ⟨by omega, by have := p₂.2.1.isLt; omega⟩
    ⟨by omega, by have := p₂.2.2.isLt; omega⟩ hc₂
  have ha : (slotSpec k s (p₁.2.1.val + 1) (p₁.2.2.val + 1)).2.2.1 =
      (slotSpec k s (p₂.2.1.val + 1) (p₂.2.2.val + 1)).2.2.1 := by omega
  have hb : (slotSpec k s (p₁.2.1.val + 1) (p₁.2.2.val + 1)).2.2.2 =
      (slotSpec k s (p₂.2.1.val + 1) (p₂.2.2.val + 1)).2.2.2 := by omega
  obtain ⟨hi_eq, hj_eq⟩ := slotSpec_inj s
    ⟨by omega, by have := p₁.2.1.isLt; omega⟩ ⟨by omega, by have := p₁.2.2.isLt; omega⟩
    ⟨by omega, by have := p₂.2.1.isLt; omega⟩ ⟨by omega, by have := p₂.2.2.isLt; omega⟩
    hc₁ hc₂ ha hb
  have hij₁ : p₁.2.1 = p₂.2.1 := Fin.ext (by omega)
  have hij₂ : p₁.2.2 = p₂.2.2 := Fin.ext (by omega)
  have hoff : (slotSpec k s (p₁.2.1.val + 1) (p₁.2.2.val + 1)).2.1 =
      (slotSpec k s (p₂.2.1.val + 1) (p₂.2.2.val + 1)).2.1 := by
    rw [hi_eq, hj_eq]
  have hv_fin : p₁.1 + natToFin (slotSpec k s (p₁.2.1.val + 1) (p₁.2.2.val + 1)).2.1 =
      p₂.1 + natToFin (slotSpec k s (p₂.2.1.val + 1) (p₂.2.2.val + 1)).2.1 :=
    Fin.ext heq.1
  rw [hoff] at hv_fin
  exact Prod.ext (add_right_cancel hv_fin) (Prod.ext hij₁ hij₂)

def bundlePlus {n k : ℕ} [NeZero n] (v : Fin n) (i₀ j₀ : Fin (k - 1)) : Finset (Idx n k) :=
  allSlots.biUnion (fun s =>
    match evalSlot s (v, i₀, j₀) with
    | some e => {e}
    | none => ∅)

def bundleMinus {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (v : Fin n) (i₀ j₀ : Fin (k - 1)) :
    Finset (Idx n k) :=
  image (reflIdx hk (v + v)) (bundlePlus v i₀ j₀)

def bundle {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (v : Fin n) : Finset (Idx n k) :=
  (univ : Finset (Fin (k - 1) × Fin (k - 1))).biUnion
    (fun ij => bundlePlus v ij.1 ij.2 ∪ bundleMinus hk v ij.1 ij.2)

lemma bundlePlus_shift {n k : ℕ} [NeZero n] (d v : Fin n) (i₀ j₀ : Fin (k - 1)) :
    bundlePlus (d + v) i₀ j₀ = image (shiftIdx d) (bundlePlus v i₀ j₀) := by
  ext e
  simp only [bundlePlus, mem_biUnion, mem_image]
  constructor
  · rintro ⟨s, hs, he⟩
    have hsh := evalSlot_shift s d (v, i₀, j₀)
    change evalSlot s (d + v, i₀, j₀) = _ at hsh
    rw [hsh] at he
    cases h : evalSlot s (v, i₀, j₀) with
    | none => simp [h] at he
    | some e₀ =>
      simp only [h, Option.map_some, mem_singleton] at he
      exact ⟨e₀, ⟨s, hs, by simp [h]⟩, he.symm⟩
  · rintro ⟨e₀, ⟨s, hs, he₀⟩, rfl⟩
    refine ⟨s, hs, ?_⟩
    have hsh := evalSlot_shift s d (v, i₀, j₀)
    change evalSlot s (d + v, i₀, j₀) = _ at hsh
    rw [hsh]
    cases h : evalSlot s (v, i₀, j₀) with
    | none => simp [h] at he₀
    | some e₁ =>
      simp only [h, mem_singleton] at he₀
      subst he₀
      simp

lemma bundle_shift {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (d v : Fin n) :
    bundle hk (d + v) = image (shiftIdx d) (bundle hk v) := by
  have hminus : ∀ i₀ j₀, bundleMinus hk (d + v) i₀ j₀ =
      image (shiftIdx d) (bundleMinus hk v i₀ j₀) := by
    intro i₀ j₀
    unfold bundleMinus
    rw [bundlePlus_shift, image_image, image_image]
    refine image_congr fun e _ => ?_
    ext
    · simp only [Function.comp_apply, reflIdx, shiftIdx]
      abel_nf
    · rfl
    · rfl
  ext e
  simp only [bundle, mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨ij, hij⟩
    rw [bundlePlus_shift, hminus, ← image_union, mem_image] at hij
    rcases hij with ⟨e₀, he₀, rfl⟩
    exact ⟨e₀, ⟨ij, he₀⟩, rfl⟩
  · rintro ⟨e₀, ⟨ij, he₀⟩, rfl⟩
    refine ⟨ij, ?_⟩
    rw [bundlePlus_shift, hminus, ← image_union]
    exact mem_image_of_mem _ he₀

lemma bundle_refl {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (m v : Fin n) :
    image (reflIdx hk m) (bundle hk v) = bundle hk (m - v) := by
  have hswap : ∀ i₀ j₀,
      image (reflIdx hk m) (bundlePlus v i₀ j₀ ∪ bundleMinus hk v i₀ j₀) =
        bundlePlus (m - v) i₀ j₀ ∪ bundleMinus hk (m - v) i₀ j₀ := by
    intro i₀ j₀
    rw [image_union, union_comm]
    have hsh : m - v = (m - (v + v)) + v := by abel
    congr 1
    · unfold bundleMinus
      rw [hsh, bundlePlus_shift, image_image]
      refine image_congr fun e _ => ?_
      ext
      · simp only [Function.comp_apply, reflIdx, shiftIdx]
        abel_nf
      · simp only [Function.comp_apply, reflIdx, shiftIdx]
        have hi : e.2.1.val < k - 1 := e.2.1.isLt
        omega
      · rfl
    · unfold bundleMinus
      have hsh2 := bundlePlus_shift (m - (v + v)) v i₀ j₀
      rw [← hsh] at hsh2
      rw [hsh2, image_image]
      refine image_congr fun e _ => ?_
      ext
      · simp only [Function.comp_apply, reflIdx, shiftIdx]
        abel_nf
      · rfl
      · rfl
  ext e
  simp only [bundle, mem_image, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨e₀, ⟨ij, he₀⟩, rfl⟩
    exact ⟨ij, by rw [← hswap]; exact mem_image_of_mem _ he₀⟩
  · rintro ⟨ij, he⟩
    rw [← hswap, mem_image] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    exact ⟨e₀, ⟨ij, he₀⟩, rfl⟩

/-- Degree bound Lemma 3.2 (`spreadout`): every `e : Idx n k` belongs to at most `88`
triples `(v, i₀, j₀)` via `bundlePlus ∪ bundleMinus`! -/
lemma card_triples_containing_le {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (e : Idx n k) :
    #(univ.filter (fun p : Idx n k => e ∈ bundlePlus p.1 p.2.1 p.2.2 ∪
      bundleMinus hk p.1 p.2.1 p.2.2)) ≤ 88 := by
  let Fplus := univ.filter (fun p : Idx n k => e ∈ bundlePlus p.1 p.2.1 p.2.2)
  let Fminus := univ.filter (fun p : Idx n k => e ∈ bundleMinus hk p.1 p.2.1 p.2.2)
  have hsub : univ.filter (fun p : Idx n k => e ∈ bundlePlus p.1 p.2.1 p.2.2 ∪
      bundleMinus hk p.1 p.2.1 p.2.2) ⊆ Fplus ∪ Fminus := by
    intro p hp
    simp only [Fplus, Fminus, mem_union, mem_filter, mem_univ, true_and] at hp ⊢
    exact hp
  have hplus_le : #Fplus ≤ 41 := by
    have hex : ∀ p ∈ Fplus, ∃ s : Slot, evalSlot s p = some e := by
      intro p hp
      simp only [Fplus, bundlePlus, mem_filter, mem_univ, true_and, mem_biUnion] at hp
      rcases hp with ⟨s, _, hs⟩
      cases h : evalSlot s p with
      | none => simp [h] at hs
      | some e' =>
        simp only [h, mem_singleton] at hs
        exact ⟨s, hs ▸ h⟩
    choose f hf using hex
    have hinj : Function.Injective (fun x : {p // p ∈ Fplus} => f x.1 x.2) := by
      intro x y heq
      have h1 := hf x.1 x.2
      have h2 := hf y.1 y.2
      dsimp at heq
      rw [heq] at h1
      exact Subtype.ext (evalSlot_inj _ h1 h2)
    have hcard := (Fintype.card_le_of_injective _ hinj).trans fintype_card_slot_le
    simpa using hcard
  have hminus_le : #Fminus ≤ 41 := by
    have hex : ∀ p ∈ Fminus, ∃ s : Slot, evalSlot s p = some (reflIdx hk (p.1 + p.1) e) := by
      intro p hp
      simp only [Fminus, bundleMinus, bundlePlus, mem_filter, mem_univ, true_and, mem_image,
        mem_biUnion] at hp
      rcases hp with ⟨e', ⟨s, _, hs⟩, he'⟩
      cases h : evalSlot s p with
      | none => simp [h] at hs
      | some e₁ =>
        simp only [h, mem_singleton] at hs
        have hrev : e₁ = reflIdx hk (p.1 + p.1) e := by
          rw [← he', hs, reflIdx_involutive hk (p.1 + p.1) e₁]
        exact ⟨s, hrev ▸ h⟩
    choose f hf using hex
    have hinj : Function.Injective (fun x : {p // p ∈ Fminus} => f x.1 x.2) := by
      intro x y heq
      have h1 := hf x.1 x.2
      have h2 := hf y.1 y.2
      dsimp at heq
      rw [heq] at h1
      let s := f y.1 y.2
      change evalSlot s x.1 = _ at h1
      change evalSlot s y.1 = _ at h2
      unfold evalSlot at h1 h2
      dsimp only at h1 h2
      split_ifs at h1 with hc₁
      split_ifs at h2 with hc₂
      rw [Option.some.injEq] at h1 h2
      simp only [mkIdx, reflIdx, Prod.mk.injEq, Fin.ext_iff] at h1 h2
      have vld₁ := slotSpec_valid s ⟨by omega, by have := x.1.2.1.isLt; omega⟩
        ⟨by omega, by have := x.1.2.2.isLt; omega⟩ hc₁
      have vld₂ := slotSpec_valid s ⟨by omega, by have := y.1.2.1.isLt; omega⟩
        ⟨by omega, by have := y.1.2.2.isLt; omega⟩ hc₂
      have ha : (slotSpec k s (x.1.2.1.val + 1) (x.1.2.2.val + 1)).2.2.1 =
          (slotSpec k s (y.1.2.1.val + 1) (y.1.2.2.val + 1)).2.2.1 := by omega
      have hb : (slotSpec k s (x.1.2.1.val + 1) (x.1.2.2.val + 1)).2.2.2 =
          (slotSpec k s (y.1.2.1.val + 1) (y.1.2.2.val + 1)).2.2.2 := by omega
      obtain ⟨hi_eq, hj_eq⟩ := slotSpec_inj s
        ⟨by omega, by have := x.1.2.1.isLt; omega⟩ ⟨by omega, by have := x.1.2.2.isLt; omega⟩
        ⟨by omega, by have := y.1.2.1.isLt; omega⟩ ⟨by omega, by have := y.1.2.2.isLt; omega⟩
        hc₁ hc₂ ha hb
      have hij₁ : x.1.2.1 = y.1.2.1 := Fin.ext (by omega)
      have hij₂ : x.1.2.2 = y.1.2.2 := Fin.ext (by omega)
      have hoff : (slotSpec k s (x.1.2.1.val + 1) (x.1.2.2.val + 1)).2.1 =
          (slotSpec k s (y.1.2.1.val + 1) (y.1.2.2.val + 1)).2.1 := by
        rw [hi_eq, hj_eq]
      have hx_fin : x.1.1 + natToFin (slotSpec k s (x.1.2.1.val + 1) (x.1.2.2.val + 1)).2.1 =
          (x.1.1 + x.1.1) - (e.1 + natToFin (e.2.2.val + k)) := Fin.ext h1.1
      have hy_fin : y.1.1 + natToFin (slotSpec k s (y.1.2.1.val + 1) (y.1.2.2.val + 1)).2.1 =
          (y.1.1 + y.1.1) - (e.1 + natToFin (e.2.2.val + k)) := Fin.ext h2.1
      rw [hoff] at hx_fin
      have hv_eq : x.1.1 = y.1.1 := by
        have hx' : x.1.1 = (e.1 + natToFin (e.2.2.val + k)) +
            natToFin (slotSpec k s (y.1.2.1.val + 1) (y.1.2.2.val + 1)).2.1 := by
          calc x.1.1 = ((x.1.1 + x.1.1) - (e.1 + natToFin (e.2.2.val + k))) - x.1.1 +
              (e.1 + natToFin (e.2.2.val + k)) := by abel
          _ = (x.1.1 + natToFin (slotSpec k s (y.1.2.1.val + 1) (y.1.2.2.val + 1)).2.1) -
              x.1.1 + (e.1 + natToFin (e.2.2.val + k)) := by rw [hx_fin]
          _ = _ := by abel
        have hy' : y.1.1 = (e.1 + natToFin (e.2.2.val + k)) +
            natToFin (slotSpec k s (y.1.2.1.val + 1) (y.1.2.2.val + 1)).2.1 := by
          calc y.1.1 = ((y.1.1 + y.1.1) - (e.1 + natToFin (e.2.2.val + k))) - y.1.1 +
              (e.1 + natToFin (e.2.2.val + k)) := by abel
          _ = (y.1.1 + natToFin (slotSpec k s (y.1.2.1.val + 1) (y.1.2.2.val + 1)).2.1) -
              y.1.1 + (e.1 + natToFin (e.2.2.val + k)) := by rw [hy_fin]
          _ = _ := by abel
        exact hx'.trans hy'.symm
      exact Subtype.ext (Prod.ext hv_eq (Prod.ext hij₁ hij₂))
    have hcard := (Fintype.card_le_of_injective _ hinj).trans fintype_card_slot_le
    simpa using hcard
  have hunion := (card_le_card hsub).trans (card_union_le Fplus Fminus)
  omega

lemma card_vertices_containing_le {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (e : Idx n k) :
    #(univ.filter (fun v : Fin n => e ∈ bundle hk v)) ≤ 88 := by
  let V := univ.filter (fun v : Fin n => e ∈ bundle hk v)
  let T := univ.filter (fun p : Idx n k => e ∈ bundlePlus p.1 p.2.1 p.2.2 ∪
    bundleMinus hk p.1 p.2.1 p.2.2)
  have hex : ∀ x : {v // v ∈ V}, ∃ ij : Fin (k - 1) × Fin (k - 1), (x.1, ij) ∈ T := by
    rintro ⟨v, hv⟩
    simp only [V, bundle, mem_filter, mem_univ, true_and, mem_biUnion] at hv
    rcases hv with ⟨ij, hij⟩
    exact ⟨ij, mem_filter.mpr ⟨mem_univ _, hij⟩⟩
  choose g hg using hex
  have hinj : Function.Injective (fun x : {v // v ∈ V} => (⟨(x.1, g x), hg x⟩ : {p // p ∈ T})) := by
    intro x y h
    have hv : x.1 = y.1 := congrArg (fun z : {p // p ∈ T} => z.1.1) h
    exact Subtype.ext hv
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_coe] at hcard
  exact hcard.trans (card_triples_containing_le hk e)

lemma card_bundle_le {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (v : Fin n) :
    #(bundle hk v) ≤ 88 * k ^ 2 := by
  unfold bundle
  calc #((univ : Finset (Fin (k - 1) × Fin (k - 1))).biUnion _)
    _ ≤ ∑ ij : Fin (k - 1) × Fin (k - 1), #(bundlePlus v ij.1 ij.2 ∪ bundleMinus hk v ij.1 ij.2) :=
      card_biUnion_le
    _ ≤ ∑ _ij : Fin (k - 1) × Fin (k - 1), 88 := by
      refine sum_le_sum fun ij _ => ?_
      have hp : #(bundlePlus v ij.1 ij.2) ≤ 41 := by
        unfold bundlePlus
        calc #(allSlots.biUnion _)
          _ ≤ ∑ s ∈ allSlots, #(match evalSlot s (v, ij.1, ij.2) with | some e => {e} | none => ∅) :=
            card_biUnion_le
          _ ≤ ∑ _s ∈ allSlots, 1 := by
            refine sum_le_sum fun s _ => ?_
            cases evalSlot s (v, ij.1, ij.2) <;> simp
          _ = #allSlots := by simp
          _ ≤ 41 := card_allSlots_le
      have hm : #(bundleMinus hk v ij.1 ij.2) ≤ 41 := card_image_le.trans hp
      have hu := card_union_le (bundlePlus v ij.1 ij.2) (bundleMinus hk v ij.1 ij.2)
      omega
    _ = (k - 1) * (k - 1) * 88 := by simp
    _ ≤ 88 * k ^ 2 := by
      have hle : k - 1 ≤ k := Nat.sub_le k 1
      calc (k - 1) * (k - 1) * 88 ≤ k * k * 88 :=
          Nat.mul_le_mul_right 88 (Nat.mul_le_mul hle hle)
        _ = 88 * k ^ 2 := by ring

/- Lemma 3.1 (`nonnegativeintervals`): the 5 interval sum identities -/

def isInterior (k : ℕ) (i₀ j₀ : Fin (k - 1)) : Prop :=
  let i := i₀.val + 1
  let j := j₀.val + 1
  i + j ≠ k ∧ (i + j < k → 2 ≤ i)

lemma slot_edgeSum_neg {n k : ℕ} [NeZero n] (hn : 5 * k ≤ n) {x : Fin n → ℝ}
    {v : Fin n} {i₀ j₀ : Fin (k - 1)}
    (hall : ∀ e ∈ bundlePlus v i₀ j₀, edgeSum (by omega) x e < 0)
    (s : Slot) (hc : (slotSpec k s (i₀.val + 1) (j₀.val + 1)).1 = true) :
    (intSum x v ((slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.1 +
        (slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.2.1) -
      intSum x v (slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.1) +
    (intSum x v ((slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.1 + k +
        (slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.2.2) -
      intSum x v ((slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.1 +
        (slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.2.1 +
        (slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.2.2)) < 0 := by
  have hi : 1 ≤ i₀.val + 1 ∧ i₀.val + 1 ≤ k - 1 := ⟨by omega, by have := i₀.isLt; omega⟩
  have hj : 1 ≤ j₀.val + 1 ∧ j₀.val + 1 ≤ k - 1 := ⟨by omega, by have := j₀.isLt; omega⟩
  have vld := slotSpec_valid s hi hj hc
  let e := mkIdx (v + natToFin (slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.1)
    (slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.2.1
    (slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.2.2
    ⟨vld.1, vld.2.1⟩ ⟨vld.2.2.1, vld.2.2.2⟩
  have hmem : e ∈ bundlePlus v i₀ j₀ := by
    unfold bundlePlus
    rw [mem_biUnion]
    refine ⟨s, mem_allSlots s, ?_⟩
    have hev : evalSlot s (v, i₀, j₀) = some e := by
      unfold evalSlot
      dsimp only
      rw [dite_eq_left hc]
    rw [hev]
    exact mem_singleton_self e
  have hneg := hall e hmem
  have hbound : (slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.1 + k +
      (slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.2.2 ≤ n := by
    cases s with
    | univ m => fin_cases m <;> simp only [slotSpec] at hc ⊢ <;> omega
    | gtExtra m => fin_cases m <;> simp only [slotSpec, decide_eq_true_eq] at hc ⊢ <;> omega
    | gtGe m => fin_cases m <;> simp only [slotSpec, decide_eq_true_eq] at hc ⊢ <;> omega
    | gtLt m => fin_cases m <;> simp only [slotSpec, decide_eq_true_eq] at hc ⊢ <;> omega
    | ltPar odd m =>
      cases odd <;> fin_cases m <;> simp only [slotSpec, decide_eq_true_eq] at hc ⊢ <;> omega
  rw [edgeSum_mkIdx_prefix (by omega) x v _ _ _
    ⟨vld.1, vld.2.1⟩ ⟨vld.2.2.1, vld.2.2.2⟩ hbound] at hneg
  exact hneg

/-- Lemma 3.1(i): `intSum x v (2 * k) < 0` whenever `bundlePlus v i₀ j₀` is all-negative. -/
lemma intSum_twoK_neg {n k : ℕ} [NeZero n] (hn : 5 * k ≤ n) {x : Fin n → ℝ}
    {v : Fin n} {i₀ j₀ : Fin (k - 1)}
    (hall : ∀ e ∈ bundlePlus v i₀ j₀, edgeSum (by omega) x e < 0) :
    intSum x v (2 * k) < 0 := by
  have hi : i₀.val < k - 1 := i₀.isLt
  let i := i₀.val + 1
  let j := j₀.val + 1
  have h0 := slot_edgeSum_neg hn hall (.univ 0) rfl
  have h1 := slot_edgeSum_neg hn hall (.univ 1) rfl
  change (intSum x v (0 + i) - intSum x v 0) + (intSum x v (0 + k + j) - intSum x v (0 + i + j)) < 0 at h0
  change (intSum x v (i + j) - intSum x v i) + (intSum x v (i + k + (k - i)) - intSum x v (i + j + (k - i))) < 0 at h1
  simp only [zero_add, intSum_zero] at h0
  rw [show k + j = i + j + (k - i) by omega] at h0
  rw [show i + k + (k - i) = 2 * k by omega] at h1
  linarith

/-- Lemma 3.1(iii): `intSum x v (4 * k) < 0` whenever `bundlePlus v i₀ j₀` is all-negative. -/
lemma intSum_fourK_neg {n k : ℕ} [NeZero n] (hn : 5 * k ≤ n) {x : Fin n → ℝ}
    {v : Fin n} {i₀ j₀ : Fin (k - 1)}
    (hall : ∀ e ∈ bundlePlus v i₀ j₀, edgeSum (by omega) x e < 0) :
    intSum x v (4 * k) < 0 := by
  have hi : i₀.val < k - 1 := i₀.isLt
  let i := i₀.val + 1
  let j := j₀.val + 1
  have h2k := intSum_twoK_neg hn hall
  have h2 := slot_edgeSum_neg hn hall (.univ 2) rfl
  have h3 := slot_edgeSum_neg hn hall (.univ 3) rfl
  change (intSum x v (2 * k + i) - intSum x v (2 * k)) +
    (intSum x v (2 * k + k + j) - intSum x v (2 * k + i + j)) < 0 at h2
  change (intSum x v (2 * k + i + j) - intSum x v (2 * k + i)) +
    (intSum x v (2 * k + i + k + (k - i)) - intSum x v (2 * k + i + j + (k - i))) < 0 at h3
  rw [show 2 * k + k + j = 3 * k + j by omega] at h2
  rw [show 2 * k + i + k + (k - i) = 4 * k by omega,
      show 2 * k + i + j + (k - i) = 3 * k + j by omega] at h3
  linarith

/-- Lemma 3.1(ii): `intSum x v (3 * k) < 0` for interior `(i₀, j₀)`. -/
lemma intSum_threeK_neg {n k : ℕ} [NeZero n] (hn : 5 * k ≤ n) {x : Fin n → ℝ}
    {v : Fin n} {i₀ j₀ : Fin (k - 1)} (hint : isInterior k i₀ j₀)
    (hall : ∀ e ∈ bundlePlus v i₀ j₀, edgeSum (by omega) x e < 0) :
    intSum x v (3 * k) < 0 := by
  have hi : i₀.val < k - 1 := i₀.isLt
  have hj : j₀.val < k - 1 := j₀.isLt
  let i := i₀.val + 1
  let j := j₀.val + 1
  rcases lt_trichotomy (i + j) k with hlt | heq | hgt
  · have hi2 : 2 ≤ i := hint.2 hlt
    let odd := decide (i % 2 = 1)
    have hc : (i + j < k ∧ 2 ≤ i ∧ i % 2 = (if odd then 1 else 0)) := by
      refine ⟨hlt, hi2, ?_⟩
      dsimp only [odd]
      by_cases hpar : i % 2 = 1
      · simp [hpar]
      · simp [hpar]; omega
    have h0 := slot_edgeSum_neg hn hall (.ltPar odd 0) (by simp [slotSpec, i, j, hc])
    have h1 := slot_edgeSum_neg hn hall (.ltPar odd 1) (by simp [slotSpec, i, j, hc])
    have h2 := slot_edgeSum_neg hn hall (.ltPar odd 2) (by simp [slotSpec, i, j, hc])
    dsimp [slotSpec] at h0 h1 h2
    change (intSum x v (0 + (k - i / 2)) - intSum x v 0) +
      (intSum x v (0 + k + (i + j)) - intSum x v (0 + (k - i / 2) + (i + j))) < 0 at h0
    change (intSum x v (k - i / 2 + (i + j)) - intSum x v (k - i / 2)) +
      (intSum x v (k - i / 2 + k + 2 * (i / 2)) - intSum x v (k - i / 2 + (i + j) + 2 * (i / 2))) < 0 at h1
    change (intSum x v (k + i + j + i / 2) - intSum x v (k + i + j)) +
      (intSum x v (k + i + j + k + (k - i - j)) - intSum x v (k + i + j + i / 2 + (k - i - j))) < 0 at h2
    simp only [zero_add, intSum_zero] at h0
    rw [show k + (i + j) = k + i + j by omega] at h0
    rw [show k - i / 2 + k + 2 * (i / 2) = 2 * k + i / 2 by omega,
        show k - i / 2 + (i + j) + 2 * (i / 2) = k + i + j + i / 2 by omega] at h1
    rw [show k + i + j + k + (k - i - j) = 3 * k by omega,
        show k + i + j + i / 2 + (k - i - j) = 2 * k + i / 2 by omega] at h2
    linarith
  · exact (hint.1 heq).elim
  · by_cases hij : j ≤ i
    · have h0 := slot_edgeSum_neg hn hall (.gtGe 0) (by simp [slotSpec, i, j, hgt, hij])
      have h1 := slot_edgeSum_neg hn hall (.gtGe 1) (by simp [slotSpec, i, j, hgt, hij])
      have h2 := slot_edgeSum_neg hn hall (.gtGe 2) (by simp [slotSpec, i, j, hgt, hij])
      dsimp [slotSpec] at h0 h1 h2
      change (intSum x v (0 + i) - intSum x v 0) +
        (intSum x v (0 + k + (i + j - k)) - intSum x v (0 + i + (i + j - k))) < 0 at h0
      change (intSum x v (i + (i + j - k)) - intSum x v i) +
        (intSum x v (i + k + (2 * k - 2 * i)) - intSum x v (i + (i + j - k) + (2 * k - 2 * i))) < 0 at h1
      change (intSum x v (i + j + (k - i)) - intSum x v (i + j)) +
        (intSum x v (i + j + k + (2 * k - i - j)) - intSum x v (i + j + (k - i) + (2 * k - i - j))) < 0 at h2
      simp only [zero_add, intSum_zero] at h0
      rw [show k + (i + j - k) = i + j by omega] at h0
      rw [show i + k + (2 * k - 2 * i) = 3 * k - i by omega,
          show i + (i + j - k) + (2 * k - 2 * i) = k + j by omega] at h1
      rw [show i + j + (k - i) = k + j by omega,
          show i + j + k + (2 * k - i - j) = 3 * k by omega,
          show k + j + (2 * k - i - j) = 3 * k - i by omega] at h2
      linarith
    · have hij' : i < j := not_le.mp hij
      have h0 := slot_edgeSum_neg hn hall (.gtLt 0) (by simp [slotSpec, i, j, hgt, hij'])
      have h1 := slot_edgeSum_neg hn hall (.gtLt 1) (by simp [slotSpec, i, j, hgt, hij'])
      have h2 := slot_edgeSum_neg hn hall (.gtLt 2) (by simp [slotSpec, i, j, hgt, hij'])
      dsimp [slotSpec] at h0 h1 h2
      change (intSum x v (0 + j) - intSum x v 0) +
        (intSum x v (0 + k + (i + j - k)) - intSum x v (0 + j + (i + j - k))) < 0 at h0
      change (intSum x v (j + (i + j - k)) - intSum x v j) +
        (intSum x v (j + k + (2 * k - 2 * j)) - intSum x v (j + (i + j - k) + (2 * k - 2 * j))) < 0 at h1
      change (intSum x v (i + j + (k - j)) - intSum x v (i + j)) +
        (intSum x v (i + j + k + (2 * k - i - j)) - intSum x v (i + j + (k - j) + (2 * k - i - j))) < 0 at h2
      simp only [zero_add, intSum_zero] at h0
      rw [show k + (i + j - k) = i + j by omega] at h0
      rw [show j + k + (2 * k - 2 * j) = 3 * k - j by omega,
          show j + (i + j - k) + (2 * k - 2 * j) = k + i by omega] at h1
      rw [show i + j + (k - j) = k + i by omega,
          show i + j + k + (2 * k - i - j) = 3 * k by omega,
          show k + i + (2 * k - i - j) = 3 * k - j by omega] at h2
      linarith

/-- Lemma 3.1(iv): `intSum x (v + i) j < 0 → intSum x v (4 * k + j) < 0` for interior `(i₀, j₀)`. -/
lemma intSum_fourKPlusJ_neg {n k : ℕ} [NeZero n] (hn : 5 * k ≤ n) {x : Fin n → ℝ}
    {v : Fin n} {i₀ j₀ : Fin (k - 1)} (hint : isInterior k i₀ j₀)
    (hall : ∀ e ∈ bundlePlus v i₀ j₀, edgeSum (by omega) x e < 0)
    (hgap : intSum x (v + natToFin (i₀.val + 1)) (j₀.val + 1) < 0) :
    intSum x v (4 * k + (j₀.val + 1)) < 0 := by
  have hi : i₀.val < k - 1 := i₀.isLt
  have hj : j₀.val < k - 1 := j₀.isLt
  let i := i₀.val + 1
  let j := j₀.val + 1
  have hgap' : intSum x v (i + j) - intSum x v i < 0 := by
    rwa [← intSum_seg x v (by omega : i + j ≤ n)]
  have hu0 := slot_edgeSum_neg hn hall (.univ 0) rfl
  dsimp [slotSpec] at hu0
  change (intSum x v (0 + i) - intSum x v 0) + (intSum x v (0 + k + j) - intSum x v (0 + i + j)) < 0 at hu0
  simp only [zero_add, intSum_zero] at hu0
  have hkj : intSum x v (k + j) < 0 := by linarith
  rcases lt_trichotomy (i + j) k with hlt | heq | hgt
  · have hi2 : 2 ≤ i := hint.2 hlt
    let odd := decide (i % 2 = 1)
    have hc : (i + j < k ∧ 2 ≤ i ∧ i % 2 = (if odd then 1 else 0)) := by
      refine ⟨hlt, hi2, ?_⟩
      dsimp only [odd]
      by_cases hpar : i % 2 = 1
      · simp [hpar]
      · simp [hpar]; omega
    have h3 := slot_edgeSum_neg hn hall (.ltPar odd 3) (by simp [slotSpec, i, j, hc])
    have h4 := slot_edgeSum_neg hn hall (.ltPar odd 4) (by simp [slotSpec, i, j, hc])
    have h5 := slot_edgeSum_neg hn hall (.ltPar odd 5) (by simp [slotSpec, i, j, hc])
    dsimp [slotSpec] at h3 h4 h5
    change (intSum x v (k + j + (k - i / 2)) - intSum x v (k + j)) +
      (intSum x v (k + j + k + (i + j)) - intSum x v (k + j + (k - i / 2) + (i + j))) < 0 at h3
    change (intSum x v (2 * k + j - i / 2 + (i + j)) - intSum x v (2 * k + j - i / 2)) +
      (intSum x v (2 * k + j - i / 2 + k + 2 * (i / 2)) -
        intSum x v (2 * k + j - i / 2 + (i + j) + 2 * (i / 2))) < 0 at h4
    change (intSum x v (2 * k + i + 2 * j + i / 2) - intSum x v (2 * k + i + 2 * j)) +
      (intSum x v (2 * k + i + 2 * j + k + (k - i - j)) -
        intSum x v (2 * k + i + 2 * j + i / 2 + (k - i - j))) < 0 at h5
    rw [show k + j + (k - i / 2) = 2 * k + j - i / 2 by omega,
        show k + j + k + (i + j) = 2 * k + i + 2 * j by omega] at h3
    rw [show 2 * k + j - i / 2 + k + 2 * (i / 2) = 3 * k + j + i / 2 by omega,
        show 2 * k + j - i / 2 + (i + j) + 2 * (i / 2) = 2 * k + i + 2 * j + i / 2 by omega] at h4
    rw [show 2 * k + i + 2 * j + k + (k - i - j) = 4 * k + j by omega,
        show 2 * k + i + 2 * j + i / 2 + (k - i - j) = 3 * k + j + i / 2 by omega] at h5
    linarith
  · exact (hint.1 heq).elim
  · by_cases hij : j ≤ i
    · have h3 := slot_edgeSum_neg hn hall (.gtGe 3) (by simp [slotSpec, i, j, hgt, hij])
      have h4 := slot_edgeSum_neg hn hall (.gtGe 4) (by simp [slotSpec, i, j, hgt, hij])
      have h5 := slot_edgeSum_neg hn hall (.gtGe 5) (by simp [slotSpec, i, j, hgt, hij])
      dsimp [slotSpec] at h3 h4 h5
      change (intSum x v (k + j + i) - intSum x v (k + j)) +
        (intSum x v (k + j + k + (i + j - k)) - intSum x v (k + j + i + (i + j - k))) < 0 at h3
      change (intSum x v (k + i + j + (i + j - k)) - intSum x v (k + i + j)) +
        (intSum x v (k + i + j + k + (2 * k - 2 * i)) -
          intSum x v (k + i + j + (i + j - k) + (2 * k - 2 * i))) < 0 at h4
      change (intSum x v (k + i + 2 * j + (k - i)) - intSum x v (k + i + 2 * j)) +
        (intSum x v (k + i + 2 * j + k + (2 * k - i - j)) -
          intSum x v (k + i + 2 * j + (k - i) + (2 * k - i - j))) < 0 at h5
      rw [show k + j + i = k + i + j by omega,
          show k + j + k + (i + j - k) = k + i + 2 * j by omega] at h3
      rw [show k + i + j + k + (2 * k - 2 * i) = 4 * k + j - i by omega,
          show k + i + j + (i + j - k) + (2 * k - 2 * i) = 2 * k + 2 * j by omega] at h4
      rw [show k + i + 2 * j + (k - i) = 2 * k + 2 * j by omega,
          show k + i + 2 * j + k + (2 * k - i - j) = 4 * k + j by omega,
          show 2 * k + 2 * j + (2 * k - i - j) = 4 * k + j - i by omega] at h5
      linarith
    · have hij' : i < j := not_le.mp hij
      have h3 := slot_edgeSum_neg hn hall (.gtLt 3) (by simp [slotSpec, i, j, hgt, hij'])
      have h4 := slot_edgeSum_neg hn hall (.gtLt 4) (by simp [slotSpec, i, j, hgt, hij'])
      have h5 := slot_edgeSum_neg hn hall (.gtLt 5) (by simp [slotSpec, i, j, hgt, hij'])
      dsimp [slotSpec] at h3 h4 h5
      change (intSum x v (k + j + j) - intSum x v (k + j)) +
        (intSum x v (k + j + k + (i + j - k)) - intSum x v (k + j + j + (i + j - k))) < 0 at h3
      change (intSum x v (k + 2 * j + (i + j - k)) - intSum x v (k + 2 * j)) +
        (intSum x v (k + 2 * j + k + (2 * k - 2 * j)) -
          intSum x v (k + 2 * j + (i + j - k) + (2 * k - 2 * j))) < 0 at h4
      change (intSum x v (k + i + 2 * j + (k - j)) - intSum x v (k + i + 2 * j)) +
        (intSum x v (k + i + 2 * j + k + (2 * k - i - j)) -
          intSum x v (k + i + 2 * j + (k - j) + (2 * k - i - j))) < 0 at h5
      rw [show k + j + j = k + 2 * j by omega,
          show k + j + k + (i + j - k) = k + i + 2 * j by omega] at h3
      rw [show k + 2 * j + k + (2 * k - 2 * j) = 4 * k by omega,
          show k + 2 * j + (i + j - k) + (2 * k - 2 * j) = 2 * k + i + j by omega] at h4
      rw [show k + i + 2 * j + (k - j) = 2 * k + i + j by omega,
          show k + i + 2 * j + k + (2 * k - i - j) = 4 * k + j by omega,
          show 2 * k + i + j + (2 * k - i - j) = 4 * k by omega] at h5
      linarith

/-- Lemma 3.1(v): `0 ≤ intSum x (v + i) j → intSum x v (5 * k - j) < 0` for interior `(i₀, j₀)`. -/
lemma intSum_fiveKMinusJ_neg {n k : ℕ} [NeZero n] (hn : 5 * k ≤ n) {x : Fin n → ℝ}
    {v : Fin n} {i₀ j₀ : Fin (k - 1)} (hint : isInterior k i₀ j₀)
    (hall : ∀ e ∈ bundlePlus v i₀ j₀, edgeSum (by omega) x e < 0)
    (hgap : 0 ≤ intSum x (v + natToFin (i₀.val + 1)) (j₀.val + 1)) :
    intSum x v (5 * k - (j₀.val + 1)) < 0 := by
  have hi : i₀.val < k - 1 := i₀.isLt
  have hj : j₀.val < k - 1 := j₀.isLt
  let i := i₀.val + 1
  let j := j₀.val + 1
  have hgap' : 0 ≤ intSum x v (i + j) - intSum x v i := by
    rwa [← intSum_seg x v (by omega : i + j ≤ n)]
  rcases lt_trichotomy (i + j) k with hlt | heq | hgt
  · have hi2 : 2 ≤ i := hint.2 hlt
    let odd := decide (i % 2 = 1)
    have hc : (i + j < k ∧ 2 ≤ i ∧ i % 2 = (if odd then 1 else 0)) := by
      refine ⟨hlt, hi2, ?_⟩
      dsimp only [odd]
      by_cases hpar : i % 2 = 1
      · simp [hpar]
      · simp [hpar]; omega
    have h6 := slot_edgeSum_neg hn hall (.ltPar odd 6) (by simp [slotSpec, i, j, hc])
    have h7 := slot_edgeSum_neg hn hall (.ltPar odd 7) (by simp [slotSpec, i, j, hc])
    have h8 := slot_edgeSum_neg hn hall (.ltPar odd 8) (by simp [slotSpec, i, j, hc])
    have h9 := slot_edgeSum_neg hn hall (.ltPar odd 9) (by simp [slotSpec, i, j, hc])
    have h10 := slot_edgeSum_neg hn hall (.ltPar odd 10) (by simp [slotSpec, i, j, hc])
    dsimp [slotSpec] at h6 h7 h8 h9 h10
    change (intSum x v (0 + (i + j)) - intSum x v 0) +
      (intSum x v (0 + k + i / 2) - intSum x v (0 + (i + j) + i / 2)) < 0 at h6
    change (intSum x v (i + (j + i / 2)) - intSum x v i) +
      (intSum x v (i + k + (k - i - j)) - intSum x v (i + (j + i / 2) + (k - i - j))) < 0 at h7
    change (intSum x v (2 * k - j + (k - i / 2)) - intSum x v (2 * k - j)) +
      (intSum x v (2 * k - j + k + (i + j)) - intSum x v (2 * k - j + (k - i / 2) + (i + j))) < 0 at h8
    change (intSum x v (3 * k - j - i / 2 + (i + j)) - intSum x v (3 * k - j - i / 2)) +
      (intSum x v (3 * k - j - i / 2 + k + 2 * (i / 2)) -
        intSum x v (3 * k - j - i / 2 + (i + j) + 2 * (i / 2))) < 0 at h9
    change (intSum x v (3 * k + i + i / 2) - intSum x v (3 * k + i)) +
      (intSum x v (3 * k + i + k + (k - i - j)) -
        intSum x v (3 * k + i + i / 2 + (k - i - j))) < 0 at h10
    simp only [zero_add, intSum_zero] at h6
    rw [show i + (j + i / 2) = i + j + i / 2 by omega,
        show i + k + (k - i - j) = 2 * k - j by omega,
        show i + j + i / 2 + (k - i - j) = k + i / 2 by omega] at h7
    rw [show 2 * k - j + (k - i / 2) = 3 * k - j - i / 2 by omega,
        show 2 * k - j + k + (i + j) = 3 * k + i by omega] at h8
    rw [show 3 * k - j - i / 2 + k + 2 * (i / 2) = 4 * k - j + i / 2 by omega,
        show 3 * k - j - i / 2 + (i + j) + 2 * (i / 2) = 3 * k + i + i / 2 by omega] at h9
    rw [show 3 * k + i + k + (k - i - j) = 5 * k - j by omega,
        show 3 * k + i + i / 2 + (k - i - j) = 4 * k - j + i / 2 by omega] at h10
    linarith
  · exact (hint.1 heq).elim
  · have h2k := intSum_twoK_neg hn hall
    have he0 := slot_edgeSum_neg hn hall (.gtExtra 0) (by simp [slotSpec, i, j, hgt])
    have he1 := slot_edgeSum_neg hn hall (.gtExtra 1) (by simp [slotSpec, i, j, hgt])
    have he2 := slot_edgeSum_neg hn hall (.gtExtra 2) (by simp [slotSpec, i, j, hgt])
    dsimp [slotSpec] at he0 he1 he2
    change (intSum x v (i + j) - intSum x v i) +
      (intSum x v (i + k + (2 * k - i - j)) - intSum x v (i + j + (2 * k - i - j))) < 0 at he0
    change (intSum x v (3 * k - j + i) - intSum x v (3 * k - j)) +
      (intSum x v (3 * k - j + k + j) - intSum x v (3 * k - j + i + j)) < 0 at he1
    change (intSum x v (3 * k - j + i + j) - intSum x v (3 * k - j + i)) +
      (intSum x v (3 * k - j + i + k + (k - i)) - intSum x v (3 * k - j + i + j + (k - i))) < 0 at he2
    rw [show i + k + (2 * k - i - j) = 3 * k - j by omega,
        show i + j + (2 * k - i - j) = 2 * k by omega] at he0
    rw [show 3 * k - j + k + j = 4 * k by omega,
        show 3 * k - j + i + j = 3 * k + i by omega] at he1
    rw [show 3 * k - j + i + j = 3 * k + i by omega,
        show 3 * k - j + i + k + (k - i) = 5 * k - j by omega,
        show 3 * k + i + (k - i) = 4 * k by omega] at he2
    linarith

end PokrovskiyHypergraph
