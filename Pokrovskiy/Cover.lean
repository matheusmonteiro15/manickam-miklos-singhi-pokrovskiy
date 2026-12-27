module

public import Pokrovskiy.Hypergraph

/-!
# Cover claim for the cyclic double-interval hypergraph

Proves Pokrovskiy's cover claim for short intervals.
-/

@[expose] public section

namespace PokrovskiyCover
open Finset PokrovskiyHypergraph

lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    #(s.filter p) + #(s.filter (fun x => ¬ p x)) = #s := by
  rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1
  ext x
  simp only [mem_union, mem_filter]
  tauto

open Classical in
noncomputable def nonnegEdges {n k : ℕ} (hn : 2 * k ≤ n) (x : Fin n → ℝ) : Finset (Idx n k) :=
  univ.filter (fun e => 0 ≤ edgeSum hn x e)

open Classical in
noncomputable def badEdgesAt {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (x : Fin n → ℝ) (v : Fin n) : Finset (Idx n k) :=
  (bundle hk v).filter (fun e => 0 ≤ edgeSum hn x e)

def isBad {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n) (x : Fin n → ℝ) (v : Fin n) : Prop :=
  3 * k ^ 2 / (2 * 10 ^ 9) ≤ #(badEdgesAt hk hn x v)

def isGood {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n) (x : Fin n → ℝ) (v : Fin n) : Prop :=
  ¬ isBad hk hn x v

lemma badEdgesAt_subset_nonnegEdges {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (x : Fin n → ℝ) (v : Fin n) :
    badEdgesAt hk hn x v ⊆ nonnegEdges hn x := by
  intro e he
  simp only [badEdgesAt, nonnegEdges, mem_filter, mem_univ, true_and] at he ⊢
  exact he.2

/- Shift and reflection symmetries for `cycInt`, `intSum`, `nonnegEdges`, `isBad`, `isGood` -/

lemma cycInt_shift {n : ℕ} [NeZero n] (d u : Fin n) (L : ℕ) :
    cycInt (d + u) L = image (fun w => d + w) (cycInt u L) := by
  ext w
  simp only [cycInt, mem_image, mem_range]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨u + natToFin m, ⟨m, hm, rfl⟩, (add_assoc d u _).symm⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨m, hm, add_assoc d u _⟩

lemma intSum_shift {n : ℕ} [NeZero n] (x : Fin n → ℝ) (d u : Fin n) (L : ℕ) :
    intSum (fun w => x (d + w)) u L = intSum x (d + u) L := by
  unfold intSum
  rw [cycInt_shift, sum_image (fun _ _ _ _ h => add_left_cancel h)]

lemma intSum_refl {n : ℕ} [NeZero n] (x : Fin n → ℝ) (c u : Fin n) {L : ℕ} (hL : 1 ≤ L) :
    intSum (fun w => x (c - w)) u L = intSum x (c - (u + natToFin (L - 1))) L := by
  unfold intSum
  rw [← cycInt_image_sub c u hL, sum_image (fun _ _ _ _ h => sub_right_injective h)]

lemma card_nonnegEdges_shift {n k : ℕ} [NeZero n] (hn : 2 * k ≤ n) (x : Fin n → ℝ) (d : Fin n) :
    #(nonnegEdges hn (fun w => x (d + w))) = #(nonnegEdges hn x) := by
  classical
  unfold nonnegEdges
  refine card_nbij' (shiftIdx d) (shiftIdx (-d)) ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_coe, mem_filter, mem_univ, true_and] at he ⊢
    rwa [edgeSum_shiftIdx]
  · intro e he
    simp only [mem_coe, mem_filter, mem_univ, true_and] at he ⊢
    have h1 := edgeSum_shiftIdx hn x d (shiftIdx (-d) e)
    have h2 : shiftIdx d (shiftIdx (-d) e) = e :=
      Prod.ext (by dsimp [shiftIdx]; abel_nf) rfl
    rw [h2] at h1
    rwa [← h1]
  · intro e _; exact Prod.ext (by dsimp [shiftIdx]; abel_nf) rfl
  · intro e _; exact Prod.ext (by dsimp [shiftIdx]; abel_nf) rfl

lemma badEdgesAt_shift {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (x : Fin n → ℝ) (d v : Fin n) :
    badEdgesAt hk hn x (d + v) = image (shiftIdx d) (badEdgesAt hk hn (fun w => x (d + w)) v) := by
  classical
  ext e
  simp only [badEdgesAt, mem_filter, mem_image]
  constructor
  · rintro ⟨hb, hsum⟩
    rw [bundle_shift, mem_image] at hb
    rcases hb with ⟨e₀, he₀, rfl⟩
    rw [edgeSum_shiftIdx] at hsum
    exact ⟨e₀, ⟨he₀, hsum⟩, rfl⟩
  · rintro ⟨e₀, ⟨he₀, hsum⟩, rfl⟩
    rw [bundle_shift, edgeSum_shiftIdx]
    exact ⟨mem_image_of_mem _ he₀, hsum⟩

lemma isBad_shift {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (x : Fin n → ℝ) (d v : Fin n) :
    isBad hk hn x (d + v) ↔ isBad hk hn (fun w => x (d + w)) v := by
  unfold isBad
  rw [badEdgesAt_shift, card_image_of_injective _ (shiftIdx_injective d)]

lemma isGood_shift {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (x : Fin n → ℝ) (d v : Fin n) :
    isGood hk hn x (d + v) ↔ isGood hk hn (fun w => x (d + w)) v :=
  not_congr (isBad_shift hk hn x d v)

lemma card_nonnegEdges_refl {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (x : Fin n → ℝ) (c : Fin n) :
    #(nonnegEdges hn (fun w => x (c - w))) = #(nonnegEdges hn x) := by
  classical
  unfold nonnegEdges
  refine card_nbij' (reflIdx hk c) (reflIdx hk c) ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_coe, mem_filter, mem_univ, true_and] at he ⊢
    rwa [edgeSum_reflIdx hk hn x c e]
  · intro e he
    simp only [mem_coe, mem_filter, mem_univ, true_and] at he ⊢
    have h1 := edgeSum_reflIdx hk hn x c (reflIdx hk c e)
    rw [reflIdx_involutive hk c e] at h1
    rwa [← h1]
  · intro e _; exact reflIdx_involutive hk c e
  · intro e _; exact reflIdx_involutive hk c e

lemma badEdgesAt_refl {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (x : Fin n → ℝ) (c v : Fin n) :
    image (reflIdx hk c) (badEdgesAt hk hn x v) =
      badEdgesAt hk hn (fun w => x (c - w)) (c - v) := by
  classical
  ext e
  simp only [badEdgesAt, mem_image, mem_filter]
  constructor
  · rintro ⟨e₀, ⟨he₀, hsum⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← bundle_refl hk c v]
      exact mem_image_of_mem _ he₀
    · have h1 := edgeSum_reflIdx hk hn x c (reflIdx hk c e₀)
      rw [reflIdx_involutive hk c e₀] at h1
      rwa [← h1]
  · rintro ⟨he, hsum⟩
    rw [← bundle_refl hk c v, mem_image] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    refine ⟨e₀, ⟨he₀, ?_⟩, rfl⟩
    have h1 := edgeSum_reflIdx hk hn x c (reflIdx hk c e₀)
    rw [reflIdx_involutive hk c e₀] at h1
    rwa [h1]

lemma isBad_refl {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (x : Fin n → ℝ) (c v : Fin n) :
    isBad hk hn (fun w => x (c - w)) (c - v) ↔ isBad hk hn x v := by
  unfold isBad
  rw [← badEdgesAt_refl, card_image_of_injective _ (reflIdx_injective hk c)]

lemma isGood_refl {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (x : Fin n → ℝ) (c v : Fin n) :
    isGood hk hn (fun w => x (c - w)) (c - v) ↔ isGood hk hn x v :=
  not_congr (isBad_refl hk hn x c v)

/- Double counting bad vertices against nonnegative edges -/

lemma card_biUnion_badEdgesAt_ge {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (x : Fin n → ℝ) (V : Finset (Fin n)) (hV : ∀ v ∈ V, isBad hk hn x v) :
    #V * (3 * k ^ 2 / (2 * 10 ^ 9)) ≤ 88 * #(V.biUnion (badEdgesAt hk hn x)) := by
  let U := V.biUnion (badEdgesAt hk hn x)
  have h1 : #V * (3 * k ^ 2 / (2 * 10 ^ 9)) ≤ ∑ v ∈ V, #(badEdgesAt hk hn x v) := by
    calc #V * (3 * k ^ 2 / (2 * 10 ^ 9))
      _ = ∑ _v ∈ V, (3 * k ^ 2 / (2 * 10 ^ 9)) := by simp
      _ ≤ ∑ v ∈ V, #(badEdgesAt hk hn x v) := sum_le_sum hV
  have h2 : ∑ v ∈ V, #(badEdgesAt hk hn x v) =
      ∑ e ∈ U, #(V.filter (fun v => e ∈ badEdgesAt hk hn x v)) := by
    have hrew : ∀ v ∈ V, #(badEdgesAt hk hn x v) =
        ∑ e ∈ U, if e ∈ badEdgesAt hk hn x v then 1 else 0 := by
      intro v hv
      rw [← card_filter]
      congr 1
      ext e
      simp only [mem_filter]
      exact ⟨fun he => ⟨mem_biUnion.mpr ⟨v, hv, he⟩, he⟩, fun h => h.2⟩
    rw [sum_congr rfl hrew, sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [card_filter]
  have h3 : ∑ e ∈ U, #(V.filter (fun v => e ∈ badEdgesAt hk hn x v)) ≤ 88 * #U := by
    calc ∑ e ∈ U, #(V.filter (fun v => e ∈ badEdgesAt hk hn x v))
      _ ≤ ∑ e ∈ U, #(univ.filter (fun v : Fin n => e ∈ bundle hk v)) := by
        refine sum_le_sum fun e _ => card_le_card fun v hv => ?_
        simp only [badEdgesAt, mem_filter, mem_univ, true_and] at hv ⊢
        exact hv.2.1
      _ ≤ ∑ _e ∈ U, 88 := sum_le_sum fun e _ => card_vertices_containing_le hk e
      _ = 88 * #U := by simp [mul_comm]
  exact h1.trans (h2.trans_le h3)

/- Arithmetic & structural helpers for Claim `cover` -/

lemma nat_mul_add_inj {M q₁ r₁ q₂ r₂ : ℕ} (hr₁ : r₁ < M) (hr₂ : r₂ < M)
    (heq : M * q₁ + r₁ = M * q₂ + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
  · exfalso
    have hle : M * (q₁ + 1) ≤ M * q₂ := Nat.mul_le_mul_left M hlt
    have hmul : M * (q₁ + 1) = M * q₁ + M := by ring
    omega
  · exact ⟨rfl, by omega⟩
  · exfalso
    have hle : M * (q₂ + 1) ≤ M * q₁ := Nat.mul_le_mul_left M hgt
    have hmul : M * (q₂ + 1) = M * q₂ + M := by ring
    omega

lemma nat_mul_add_icc_inj {M q₁ r₁ q₂ r₂ : ℕ}
    (hr₁ : 1 ≤ r₁ ∧ r₁ ≤ M) (hr₂ : 1 ≤ r₂ ∧ r₂ ≤ M)
    (heq : M * q₁ + r₁ = M * q₂ + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have heq' : M * q₁ + (r₁ - 1) = M * q₂ + (r₂ - 1) := by omega
  obtain ⟨hq, hr⟩ := nat_mul_add_inj (M := M) (by omega) (by omega) heq'
  exact ⟨hq, by omega⟩

def covEdge1 {n k : ℕ} (v : Fin n) (i₀ j₀ : Fin (k - 1)) : Idx n k :=
  mkIdx v (i₀.val + 1) (j₀.val + 1)
    ⟨by omega, by have := i₀.isLt; omega⟩
    ⟨by omega, by have := j₀.isLt; omega⟩

def covEdge2 {n k : ℕ} [NeZero n] (v : Fin n) (i₀ j₀ : Fin (k - 1)) : Idx n k :=
  mkIdx (v + natToFin (i₀.val + 1)) (j₀.val + 1) (k - (i₀.val + 1))
    ⟨by omega, by have := j₀.isLt; omega⟩
    ⟨by have := i₀.isLt; omega, by omega⟩

lemma intSum_twoK_neg_of_covEdges {n k : ℕ} [NeZero n] (hn : 2 * k ≤ n)
    (x : Fin n → ℝ) (v : Fin n) (i₀ j₀ : Fin (k - 1))
    (h1 : edgeSum hn x (covEdge1 v i₀ j₀) < 0)
    (h2 : edgeSum hn x (covEdge2 v i₀ j₀) < 0) :
    intSum x v (2 * k) < 0 := by
  have hi : i₀.val < k - 1 := i₀.isLt
  have hj : j₀.val < k - 1 := j₀.isLt
  have eq1 : covEdge1 v i₀ j₀ =
      mkIdx (v + natToFin 0) (i₀.val + 1) (j₀.val + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ := by
    simp [covEdge1, natToFin_zero]
  rw [eq1, edgeSum_mkIdx_prefix hn x v 0 (i₀.val + 1) (j₀.val + 1)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)] at h1
  unfold covEdge2 at h2
  rw [edgeSum_mkIdx_prefix hn x v (i₀.val + 1) (j₀.val + 1) (k - (i₀.val + 1))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)] at h2
  simp only [zero_add, intSum_zero] at h1
  rw [show i₀.val + 1 + k + (k - (i₀.val + 1)) = 2 * k by omega,
      show i₀.val + 1 + (j₀.val + 1) + (k - (i₀.val + 1)) = k + (j₀.val + 1) by omega] at h2
  linarith

lemma intSum_mul_twoK_neg {n k : ℕ} [NeZero n] (x : Fin n → ℝ) (v : Fin n) :
    ∀ {d : ℕ}, 1 ≤ d → 2 * k * d ≤ n →
      (∀ u < d, intSum x (v + natToFin (2 * k * u)) (2 * k) < 0) →
      intSum x v (2 * k * d) < 0
  | 0, hd, _, _ => by omega
  | 1, _, _, hall => by
    simpa [natToFin_zero] using hall 0 (by omega)
  | d + 2, _, hbound, hall => by
    have hsplit : 2 * k * (d + 2) = 2 * k * (d + 1) + 2 * k := by ring
    rw [hsplit, intSum_add x v (by omega)]
    have hprev := intSum_mul_twoK_neg x v (d := d + 1) (by omega) (by omega)
      (fun u hu => hall u (by omega))
    have hlast := hall (d + 1) (by omega)
    linarith

lemma bundle_base_val_lt {n k : ℕ} [NeZero n] (hk : 2 ≤ k)
    {s₀ : ℕ} (hs₀ : s₀ ≤ 2 * k) {e₀ : Idx n k}
    (he₀ : e₀ ∈ bundle hk (natToFin (6 * k + s₀))) :
    ∃ u₀ < 13 * k, e₀.1 = natToFin u₀ := by
  let b₀ : Fin n := natToFin (6 * k + s₀)
  have hplus_spec : ∀ i₀ j₀ : Fin (k - 1), ∀ e₁ ∈ bundlePlus b₀ i₀ j₀,
      ∃ off ≤ 4 * k, off + (e₁.2.2.val + k) < 5 * k ∧ e₁.1 = natToFin (6 * k + s₀ + off) := by
    intro i₀ j₀ e₁ he₁
    have hi : i₀.val < k - 1 := i₀.isLt
    have hj : j₀.val < k - 1 := j₀.isLt
    simp only [bundlePlus, mem_biUnion] at he₁
    rcases he₁ with ⟨s, _, hs⟩
    unfold evalSlot at hs
    dsimp only at hs
    split_ifs at hs with hc
    swap
    · simp at hs
    rw [mem_singleton] at hs
    subst hs
    have vld := slotSpec_valid s ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hc
    have hsp_bounds : (slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.1 ≤ 4 * k ∧
        (slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.1 + k +
          (slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.2.2 ≤ 5 * k := by
      cases s with
      | univ m => fin_cases m <;> simp only [slotSpec] at hc ⊢ <;> omega
      | gtExtra m => fin_cases m <;> simp only [slotSpec, decide_eq_true_eq] at hc ⊢ <;> omega
      | gtGe m => fin_cases m <;> simp only [slotSpec, decide_eq_true_eq] at hc ⊢ <;> omega
      | gtLt m => fin_cases m <;> simp only [slotSpec, decide_eq_true_eq] at hc ⊢ <;> omega
      | ltPar odd m =>
        cases odd <;> fin_cases m <;> simp only [slotSpec, decide_eq_true_eq] at hc ⊢ <;> omega
    refine ⟨(slotSpec k s (i₀.val + 1) (j₀.val + 1)).2.1, hsp_bounds.1, ?_, ?_⟩
    · simp only [mkIdx]
      have := vld.2.2.1
      omega
    · simp only [mkIdx, b₀, ← natToFin_add]
  simp only [bundle, mem_biUnion, mem_univ, true_and, mem_union] at he₀
  rcases he₀ with ⟨⟨i₀, j₀⟩, hplus | hminus⟩
  · obtain ⟨off, hoff, _, heq⟩ := hplus_spec i₀ j₀ e₀ hplus
    exact ⟨6 * k + s₀ + off, by omega, heq⟩
  · simp only [bundleMinus, mem_image] at hminus
    rcases hminus with ⟨e₁, he₁, rfl⟩
    obtain ⟨off, _, hoff2, heq₁⟩ := hplus_spec i₀ j₀ e₁ he₁
    refine ⟨(6 * k + s₀) - (off + (e₁.2.2.val + k)), by omega, ?_⟩
    simp only [reflIdx, heq₁]
    rw [sub_eq_iff_eq_add]
    rw [← natToFin_add, ← natToFin_add, ← natToFin_add]
    congr 1
    omega

/-- Helper 1 for `claim_cover`: construct `U₁, U₂` for blocked `r` and bound intersection
with any shift-tower over `Ico 3 T_end`. -/
lemma cover_blocked_and_tower {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (x' : Fin n → ℝ) {T_end : ℕ}
    (hTend_bound : 2 * k * T_end + 4 * k < n)
    (hShift_bound : 2 * k * (T_end - 3) + 13 * k < n)
    (blocked : Finset ℕ) (hblk_sub : blocked ⊆ Icc 1 (2 * k))
    (hblk_prop : ∀ r ∈ blocked, ∃ t ∈ Ico 3 T_end, ∀ ij : Fin (k - 1) × Fin (k - 1),
      0 ≤ edgeSum hn x' (covEdge1 (natToFin (2 * k * t + r)) ij.1 ij.2) ∨
      0 ≤ edgeSum hn x' (covEdge2 (natToFin (2 * k * t + r)) ij.1 ij.2)) :
    ∃ U_blk ⊆ nonnegEdges hn x',
      #blocked * (k - 1) ^ 2 ≤ 2 * #U_blk ∧
      ∀ (W : Finset (Fin n)) (s₀ : ℕ), s₀ ≤ 2 * k →
        (∀ v ∈ W, ∃ t ∈ Ico 3 T_end, v = natToFin (2 * k * t + s₀)) →
        #((W.biUnion (badEdgesAt hk hn x')) ∩ U_blk) ≤ 176 * k ^ 2 := by
  classical
  let T_all := Ico 3 T_end
  have hblk_ex : ∀ r : ℕ, ∃ t : ℕ, r ∉ blocked ∨
      (t ∈ T_all ∧ ∀ ij : Fin (k - 1) × Fin (k - 1),
        0 ≤ edgeSum hn x' (covEdge1 (natToFin (2 * k * t + r)) ij.1 ij.2) ∨
        0 ≤ edgeSum hn x' (covEdge2 (natToFin (2 * k * t + r)) ij.1 ij.2)) := by
    intro r
    by_cases hr : r ∈ blocked
    · rcases hblk_prop r hr with ⟨t, ht, hij⟩
      exact ⟨t, Or.inr ⟨ht, hij⟩⟩
    · exact ⟨3, Or.inl hr⟩
  choose t_blk ht_blk_or using hblk_ex
  have ht_blk : ∀ r : ℕ, r ∈ blocked →
      t_blk r ∈ T_all ∧ ∀ ij : Fin (k - 1) × Fin (k - 1),
        0 ≤ edgeSum hn x' (covEdge1 (natToFin (2 * k * t_blk r + r)) ij.1 ij.2) ∨
        0 ≤ edgeSum hn x' (covEdge2 (natToFin (2 * k * t_blk r + r)) ij.1 ij.2) :=
    fun r hr => (ht_blk_or r).resolve_left fun hnot => hnot hr
  let B_pairs := blocked ×ˢ (univ : Finset (Fin (k - 1) × Fin (k - 1)))
  let S₁ := B_pairs.filter (fun p =>
    0 ≤ edgeSum hn x' (covEdge1 (natToFin (2 * k * t_blk p.1 + p.1)) p.2.1 p.2.2))
  let S₂ := B_pairs.filter (fun p =>
    ¬ 0 ≤ edgeSum hn x' (covEdge1 (natToFin (2 * k * t_blk p.1 + p.1)) p.2.1 p.2.2))
  let U₁ : Finset (Idx n k) := S₁.image (fun p => covEdge1 (natToFin (2 * k * t_blk p.1 + p.1)) p.2.1 p.2.2)
  let U₂ : Finset (Idx n k) := S₂.image (fun p => covEdge2 (natToFin (2 * k * t_blk p.1 + p.1)) p.2.1 p.2.2)
  let U_blk := U₁ ∪ U₂
  have hUblk_sub : U_blk ⊆ nonnegEdges hn x' := by
    intro e he
    simp only [U_blk, U₁, U₂, S₁, S₂, nonnegEdges, mem_union, mem_image, mem_filter, mem_univ,
      true_and] at he ⊢
    rcases he with ⟨p, ⟨_, hnonneg⟩, rfl⟩ | ⟨p, ⟨hpB, hneg1⟩, rfl⟩
    · exact hnonneg
    · have hrB : p.1 ∈ blocked := (mem_product.mp hpB).1
      exact ((ht_blk p.1 hrB).2 p.2).resolve_left hneg1
  have hU₁_card : #U₁ = #S₁ := by
    dsimp only [U₁]
    refine card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
    rw [mem_coe, mem_filter, mem_product] at hp₁ hp₂
    have hr₁ : 1 ≤ p₁.1 ∧ p₁.1 ≤ 2 * k := mem_Icc.mp (hblk_sub hp₁.1.1)
    have hr₂ : 1 ≤ p₂.1 ∧ p₂.1 ≤ 2 * k := mem_Icc.mp (hblk_sub hp₂.1.1)
    have ht₁ : t_blk p₁.1 < T_end := (mem_Ico.mp (ht_blk p₁.1 hp₁.1.1).1).2
    have ht₂ : t_blk p₂.1 < T_end := (mem_Ico.mp (ht_blk p₂.1 hp₂.1.1).1).2
    simp only [covEdge1, mkIdx, Prod.mk.injEq, Fin.ext_iff] at heq
    have hij1 : p₁.2.1 = p₂.2.1 := Fin.ext (by omega)
    have hij2 : p₁.2.2 = p₂.2.2 := Fin.ext (by omega)
    have hlt1 : 2 * k * t_blk p₁.1 + p₁.1 < n := by
      have := Nat.mul_le_mul_left (2 * k) ht₁.le; omega
    have hlt2 : 2 * k * t_blk p₂.1 + p₂.1 < n := by
      have := Nat.mul_le_mul_left (2 * k) ht₂.le; omega
    have hv := heq.1
    simp only [val_natToFin, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    have hr_eq := (nat_mul_add_icc_inj hr₁ hr₂ hv).2
    exact Prod.ext hr_eq (Prod.ext hij1 hij2)
  have hU₂_card : #U₂ = #S₂ := by
    dsimp only [U₂]
    refine card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
    rw [mem_coe, mem_filter, mem_product] at hp₁ hp₂
    have hr₁ : 1 ≤ p₁.1 ∧ p₁.1 ≤ 2 * k := mem_Icc.mp (hblk_sub hp₁.1.1)
    have hr₂ : 1 ≤ p₂.1 ∧ p₂.1 ≤ 2 * k := mem_Icc.mp (hblk_sub hp₂.1.1)
    have ht₁ : t_blk p₁.1 < T_end := (mem_Ico.mp (ht_blk p₁.1 hp₁.1.1).1).2
    have ht₂ : t_blk p₂.1 < T_end := (mem_Ico.mp (ht_blk p₂.1 hp₂.1.1).1).2
    have hi₁ : p₁.2.1.val < k - 1 := p₁.2.1.isLt
    have hi₂ : p₂.2.1.val < k - 1 := p₂.2.1.isLt
    simp only [covEdge2, mkIdx, Prod.mk.injEq, Fin.ext_iff] at heq
    have hij2 : p₁.2.2 = p₂.2.2 := Fin.ext (by omega)
    have hij1 : p₁.2.1 = p₂.2.1 := Fin.ext (by omega)
    have hlt1 : 2 * k * t_blk p₁.1 + p₁.1 + (p₁.2.1.val + 1) < n := by
      have := Nat.mul_le_mul_left (2 * k) ht₁.le; omega
    have hlt2 : 2 * k * t_blk p₂.1 + p₂.1 + (p₂.2.1.val + 1) < n := by
      have := Nat.mul_le_mul_left (2 * k) ht₂.le; omega
    have hv := heq.1
    rw [← natToFin_add, ← natToFin_add] at hv
    simp only [val_natToFin, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    rw [hij1] at hv
    have hv' : 2 * k * t_blk p₁.1 + p₁.1 = 2 * k * t_blk p₂.1 + p₂.1 := by omega
    have hr_eq := (nat_mul_add_icc_inj hr₁ hr₂ hv').2
    exact Prod.ext hr_eq (Prod.ext hij1 hij2)
  have hUblk_lb : #blocked * (k - 1) ^ 2 ≤ 2 * #U_blk := by
    have hS_sum : #S₁ + #S₂ = #blocked * (k - 1) ^ 2 := by
      have h1 := card_filter_add_not B_pairs
        (fun p => 0 ≤ edgeSum hn x' (covEdge1 (natToFin (2 * k * t_blk p.1 + p.1)) p.2.1 p.2.2))
      have h2 : #B_pairs = #blocked * (k - 1) ^ 2 := by
        simp [B_pairs, pow_two]
      change #S₁ + #S₂ = #B_pairs at h1
      omega
    have hle1 : #U₁ ≤ #U_blk := card_le_card fun _ h => mem_union_left _ h
    have hle2 : #U₂ ≤ #U_blk := card_le_card fun _ h => mem_union_right _ h
    omega
  refine ⟨U_blk, hUblk_sub, hUblk_lb, ?_⟩
  intro W s₀ hs₀ hv_shift
  let b₀ : Fin n := natToFin (6 * k + s₀)
  let sh (t : ℕ) (e₀ : Idx n k) : Idx n k := shiftIdx (natToFin (2 * k * (t - 3))) e₀
  have hsub_tower : (W.biUnion (badEdgesAt hk hn x')) ∩ U_blk ⊆
      (bundle hk b₀).biUnion (fun e₀ =>
        (T_all.filter (fun t => sh t e₀ ∈ U_blk)).image (fun t => sh t e₀)) := by
    intro e he
    rcases mem_inter.mp he with ⟨heV, heB⟩
    rcases mem_biUnion.mp heV with ⟨v, hv, hev⟩
    obtain ⟨t, ht, rfl⟩ := hv_shift v hv
    have ht3 : 3 ≤ t := (mem_Ico.mp ht).1
    have hv_eq : (natToFin (2 * k * t + s₀) : Fin n) = natToFin (2 * k * (t - 3)) + b₀ := by
      dsimp only [b₀]
      rw [← natToFin_add]
      congr 1
      have h1 : 2 * k * (t - 3) + 2 * k * 3 = 2 * k * t := by
        rw [← Nat.mul_add, Nat.sub_add_cancel ht3]
      linarith
    have he_bun : e ∈ bundle hk (natToFin (2 * k * (t - 3)) + b₀) := by
      rw [← hv_eq]
      exact (mem_filter.mp hev).1
    rw [bundle_shift] at he_bun
    rcases mem_image.mp he_bun with ⟨e₀, he₀, rfl⟩
    exact mem_biUnion.mpr ⟨e₀, he₀, mem_image.mpr ⟨t, mem_filter.mpr ⟨ht, heB⟩, rfl⟩⟩
  have hfiber_le_two : ∀ e₀ ∈ bundle hk b₀,
      #(T_all.filter (fun t => sh t e₀ ∈ U_blk)) ≤ 2 := by
    intro e₀ he₀
    obtain ⟨u₀, hu₀, he₀_fst⟩ := bundle_base_val_lt hk hs₀ he₀
    let F₁ := T_all.filter (fun t => sh t e₀ ∈ U₁)
    let F₂ := T_all.filter (fun t => sh t e₀ ∈ U₂)
    have hF_sub : T_all.filter (fun t => sh t e₀ ∈ U_blk) ⊆ F₁ ∪ F₂ := by
      intro t ht
      simp only [F₁, F₂, U_blk, mem_union, mem_filter] at ht ⊢
      exact ht.2.imp (fun h => ⟨ht.1, h⟩) (fun h => ⟨ht.1, h⟩)
    have hF₁ : #F₁ ≤ 1 := by
      refine card_le_one.mpr fun t ht t' ht' => ?_
      simp only [F₁, U₁, mem_filter, mem_image] at ht ht'
      rcases ht with ⟨ht_mem, p, hp, heq⟩
      rcases ht' with ⟨ht'_mem, p', hp', heq'⟩
      rw [mem_Ico] at ht_mem ht'_mem
      rw [mem_filter, mem_product] at hp hp'
      have hrp : 1 ≤ p.1 ∧ p.1 ≤ 2 * k := mem_Icc.mp (hblk_sub hp.1.1)
      have hrp' : 1 ≤ p'.1 ∧ p'.1 ≤ 2 * k := mem_Icc.mp (hblk_sub hp'.1.1)
      have htp : t_blk p.1 < T_end := (mem_Ico.mp (ht_blk p.1 hp.1.1).1).2
      have htp' : t_blk p'.1 < T_end := (mem_Ico.mp (ht_blk p'.1 hp'.1.1).1).2
      have hv1 := congrArg (fun z : Idx n k => z.1.val) heq
      have hv2 := congrArg (fun z : Idx n k => z.1.val) heq'
      simp only [covEdge1, mkIdx, sh, shiftIdx, he₀_fst, ← natToFin_add] at hv1 hv2
      have hlt_sh1 : 2 * k * (t - 3) + u₀ < n := by
        have hle : t - 3 ≤ T_end - 3 := by omega
        have := Nat.mul_le_mul_left (2 * k) hle; linarith
      have hlt_sh2 : 2 * k * (t' - 3) + u₀ < n := by
        have hle : t' - 3 ≤ T_end - 3 := by omega
        have := Nat.mul_le_mul_left (2 * k) hle; linarith
      have hlt_p1 : 2 * k * t_blk p.1 + p.1 < n := by
        have := Nat.mul_le_mul_left (2 * k) htp.le; omega
      have hlt_p2 : 2 * k * t_blk p'.1 + p'.1 < n := by
        have := Nat.mul_le_mul_left (2 * k) htp'.le; omega
      simp only [val_natToFin, Nat.mod_eq_of_lt hlt_sh1, Nat.mod_eq_of_lt hlt_sh2,
        Nat.mod_eq_of_lt hlt_p1, Nat.mod_eq_of_lt hlt_p2] at hv1 hv2
      have hcross : 2 * k * (t_blk p.1 + (t' - 3)) + p.1 =
          2 * k * (t_blk p'.1 + (t - 3)) + p'.1 := by
        have hmul1 : 2 * k * (t_blk p.1 + (t' - 3)) = 2 * k * t_blk p.1 + 2 * k * (t' - 3) := by ring
        have hmul2 : 2 * k * (t_blk p'.1 + (t - 3)) = 2 * k * t_blk p'.1 + 2 * k * (t - 3) := by ring
        linarith
      have hp_eq : p.1 = p'.1 := (nat_mul_add_icc_inj hrp hrp' hcross).2
      rw [hp_eq] at hv1
      have hdiff : 2 * k * (t - 3) = 2 * k * (t' - 3) := by linarith
      have hpos : 0 < 2 * k := by omega
      have ht3_eq : t - 3 = t' - 3 := Nat.eq_of_mul_eq_mul_left hpos hdiff
      omega
    have hF₂ : #F₂ ≤ 1 := by
      refine card_le_one.mpr fun t ht t' ht' => ?_
      simp only [F₂, U₂, mem_filter, mem_image] at ht ht'
      rcases ht with ⟨ht_mem, p, hp, heq⟩
      rcases ht' with ⟨ht'_mem, p', hp', heq'⟩
      rw [mem_Ico] at ht_mem ht'_mem
      rw [mem_filter, mem_product] at hp hp'
      have hrp : 1 ≤ p.1 ∧ p.1 ≤ 2 * k := mem_Icc.mp (hblk_sub hp.1.1)
      have hrp' : 1 ≤ p'.1 ∧ p'.1 ≤ 2 * k := mem_Icc.mp (hblk_sub hp'.1.1)
      have htp : t_blk p.1 < T_end := (mem_Ico.mp (ht_blk p.1 hp.1.1).1).2
      have htp' : t_blk p'.1 < T_end := (mem_Ico.mp (ht_blk p'.1 hp'.1.1).1).2
      have hip : p.2.1.val < k - 1 := p.2.1.isLt
      have hip' : p'.2.1.val < k - 1 := p'.2.1.isLt
      have hi_eq1 : k - (p.2.1.val + 1) - 1 = e₀.2.2.val :=
        congrArg (fun z : Idx n k => z.2.2.val) heq
      have hi_eq2 : k - (p'.2.1.val + 1) - 1 = e₀.2.2.val :=
        congrArg (fun z : Idx n k => z.2.2.val) heq'
      have hp_ival : p.2.1.val = p'.2.1.val := by omega
      have hv1 := congrArg (fun z : Idx n k => z.1.val) heq
      have hv2 := congrArg (fun z : Idx n k => z.1.val) heq'
      simp only [covEdge2, mkIdx, sh, shiftIdx, he₀_fst, ← natToFin_add] at hv1 hv2
      have hlt_sh1 : 2 * k * (t - 3) + u₀ < n := by
        have hle : t - 3 ≤ T_end - 3 := by omega
        have := Nat.mul_le_mul_left (2 * k) hle; linarith
      have hlt_sh2 : 2 * k * (t' - 3) + u₀ < n := by
        have hle : t' - 3 ≤ T_end - 3 := by omega
        have := Nat.mul_le_mul_left (2 * k) hle; linarith
      have hlt_p1 : 2 * k * t_blk p.1 + p.1 + (p.2.1.val + 1) < n := by
        have := Nat.mul_le_mul_left (2 * k) htp.le; omega
      have hlt_p2 : 2 * k * t_blk p'.1 + p'.1 + (p'.2.1.val + 1) < n := by
        have := Nat.mul_le_mul_left (2 * k) htp'.le; omega
      simp only [val_natToFin, Nat.mod_eq_of_lt hlt_sh1, Nat.mod_eq_of_lt hlt_sh2,
        Nat.mod_eq_of_lt hlt_p1, Nat.mod_eq_of_lt hlt_p2] at hv1 hv2
      rw [hp_ival] at hv1
      have hcross : 2 * k * (t_blk p.1 + (t' - 3)) + p.1 =
          2 * k * (t_blk p'.1 + (t - 3)) + p'.1 := by
        have hmul1 : 2 * k * (t_blk p.1 + (t' - 3)) = 2 * k * t_blk p.1 + 2 * k * (t' - 3) := by ring
        have hmul2 : 2 * k * (t_blk p'.1 + (t - 3)) = 2 * k * t_blk p'.1 + 2 * k * (t - 3) := by ring
        linarith
      have hp_eq : p.1 = p'.1 := (nat_mul_add_icc_inj hrp hrp' hcross).2
      rw [hp_eq] at hv1
      have hdiff : 2 * k * (t - 3) = 2 * k * (t' - 3) := by linarith
      have hpos : 0 < 2 * k := by omega
      have ht3_eq : t - 3 = t' - 3 := Nat.eq_of_mul_eq_mul_left hpos hdiff
      omega
    have hu := (card_le_card hF_sub).trans (card_union_le F₁ F₂)
    omega
  calc #((W.biUnion (badEdgesAt hk hn x')) ∩ U_blk)
    _ ≤ #((bundle hk b₀).biUnion (fun e₀ =>
        (T_all.filter (fun t => sh t e₀ ∈ U_blk)).image (fun t => sh t e₀))) :=
      card_le_card hsub_tower
    _ ≤ ∑ e₀ ∈ bundle hk b₀, #((T_all.filter (fun t => sh t e₀ ∈ U_blk)).image (fun t => sh t e₀)) :=
      card_biUnion_le
    _ ≤ ∑ e₀ ∈ bundle hk b₀, #(T_all.filter (fun t => sh t e₀ ∈ U_blk)) :=
      sum_le_sum fun _ _ => card_image_le
    _ ≤ ∑ _e₀ ∈ bundle hk b₀, 2 := sum_le_sum hfiber_le_two
    _ = 2 * #(bundle hk b₀) := by simp [mul_comm]
    _ ≤ 2 * (88 * k ^ 2) := Nat.mul_le_mul_left 2 (card_bundle_le hk b₀)
    _ = 176 * k ^ 2 := by ring

/-- Claim `cover` (Claim 4.1 of Pokrovskiy): any interval `cycInt a₀ L` of length
`1 ≤ L` with `L + (4 * 10 ^ 15 + 20) * k ≤ n` can be extended to `cycInt j₀ L_J` of
length `L_J ≤ L + 4 * 10 ^ 15 * k` with negative sum and good outer neighbors. -/
theorem claim_cover {n k : ℕ} [NeZero n]
    (hk_large : 10 ^ 45 < k)
    (hn : 2 * k ≤ n)
    (x : Fin n → ℝ)
    (h_few : #(nonnegEdges hn x) < k * (k - 1) ^ 2)
    (a₀ : Fin n) {L : ℕ} (hL_pos : 1 ≤ L)
    (hL_ub : L + (4 * 10 ^ 15 + 20) * k ≤ n) :
    ∃ (j₀ : Fin n) (L_J : ℕ),
      1 ≤ L_J ∧
      L_J ≤ L + 4 * 10 ^ 15 * k ∧
      cycInt a₀ L ⊆ cycInt j₀ L_J ∧
      isGood (by omega) hn x (j₀ - natToFin 1) ∧
      isGood (by omega) hn x (j₀ + natToFin L_J) ∧
      intSum x j₀ L_J < 0 := by
  classical
  have hk : 2 ≤ k := by omega
  let d : Fin n := a₀ - natToFin (2 * k * (10 ^ 15 + 3))
  let x' : Fin n → ℝ := fun w => x (d + w)
  have h_few' : #(nonnegEdges hn x') < k * (k - 1) ^ 2 := by
    rwa [card_nonnegEdges_shift]
  suffices hshifted : ∃ (j₀' : Fin n) (L_J : ℕ),
      1 ≤ L_J ∧
      L_J ≤ L + 4 * 10 ^ 15 * k ∧
      cycInt (natToFin (2 * k * (10 ^ 15 + 3))) L ⊆ cycInt j₀' L_J ∧
      isGood hk hn x' (j₀' - natToFin 1) ∧
      isGood hk hn x' (j₀' + natToFin L_J) ∧
      intSum x' j₀' L_J < 0 by
    rcases hshifted with ⟨j₀', L_J, h1, h2, hsub, hg1, hg2, hsum⟩
    refine ⟨d + j₀', L_J, h1, h2, ?_, ?_, ?_, ?_⟩
    · have hdO : d + natToFin (2 * k * (10 ^ 15 + 3)) = a₀ := sub_add_cancel a₀ _
      rw [← hdO, cycInt_shift d _ L, cycInt_shift d j₀' L_J]
      exact image_subset_image hsub
    · have heq : d + j₀' - natToFin 1 = d + (j₀' - natToFin 1) := by abel_nf
      rw [heq, isGood_shift]
      exact hg1
    · rw [add_assoc, isGood_shift]
      exact hg2
    · rwa [← intSum_shift]
  by_contra hno
  obtain ⟨C2, hC2_eq⟩ : ∃ C2, C2 = 10 ^ 15 := ⟨_, rfl⟩
  obtain ⟨m, hm_eq⟩ : ∃ m, m = (L - 1) / (2 * k) := ⟨_, rfl⟩
  have hm_lb : 2 * k * m < L := by
    have hle : 2 * k * m ≤ L - 1 := hm_eq ▸ Nat.mul_div_le (L - 1) (2 * k)
    omega
  have hm_ub : L ≤ 2 * k * (m + 1) := by
    have hpos : 0 < 2 * k := by omega
    have hlt : L - 1 < 2 * k * (m + 1) := by
      have := Nat.lt_mul_div_succ (L - 1) hpos
      rw [← hm_eq] at this
      simpa [Nat.add_comm] using this
    omega
  obtain ⟨T_end, hTend_eq⟩ : ∃ T_end, T_end = 2 * C2 + m + 4 := ⟨_, rfl⟩
  have hTend_bound : 2 * k * T_end + 4 * k < n := by
    have heq : 2 * k * T_end + 4 * k = 2 * k * m + (4 * 10 ^ 15 + 12) * k := by
      rw [hTend_eq, hC2_eq]; ring
    linarith
  have hShift_bound : 2 * k * (T_end - 3) + 13 * k < n := by
    have hsub3 : T_end - 3 = 2 * C2 + m + 1 := by omega
    have heq : 2 * k * (T_end - 3) + 13 * k = 2 * k * m + (4 * 10 ^ 15 + 15) * k := by
      rw [hsub3, hC2_eq]; ring
    linarith
  let T₁ : Finset ℕ := Ico 3 (3 + C2)
  let T₂ : Finset ℕ := Ico (C2 + m + 4) T_end
  let T_all : Finset ℕ := Ico 3 T_end
  let R_all : Finset ℕ := Icc 1 (2 * k)
  let isUnblocked (r : ℕ) : Prop :=
    ∀ t ∈ T_all, ∃ ij : Fin (k - 1) × Fin (k - 1),
      edgeSum hn x' (covEdge1 (natToFin (2 * k * t + r)) ij.1 ij.2) < 0 ∧
      edgeSum hn x' (covEdge2 (natToFin (2 * k * t + r)) ij.1 ij.2) < 0
  let unblocked : Finset ℕ := R_all.filter (fun r => isUnblocked r)
  let blocked : Finset ℕ := R_all.filter (fun r => ¬ isUnblocked r)
  have hpart_card : #unblocked + #blocked = 2 * k := by
    have h1 := card_filter_add_not R_all (fun r => isUnblocked r)
    have h2 : #R_all = 2 * k := by simp [R_all]
    change #unblocked + #blocked = #R_all at h1
    omega
  have hunb_bad : ∀ r ∈ unblocked,
      (∀ t₁ ∈ T₁, isBad hk hn x' (natToFin (2 * k * t₁ + r - 1))) ∨
      (∀ t₂ ∈ T₂, isBad hk hn x' (natToFin (2 * k * t₂ + r))) := by
    intro r hr
    simp only [unblocked, R_all, mem_filter, mem_Icc] at hr
    rcases hr with ⟨⟨hr1, hr2⟩, hunb⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨t₁, ht₁, hg₁⟩, ⟨t₂, ht₂, hg₂⟩⟩
    simp only [T₁, T₂, mem_Ico] at ht₁ ht₂
    have ht_lt : t₁ < t₂ := by omega
    let j₀' : Fin n := natToFin (2 * k * t₁ + r)
    let L_J : ℕ := 2 * k * (t₂ - t₁)
    have h1 : 1 ≤ L_J := by
      dsimp only [L_J]
      have hpos_d : 1 ≤ t₂ - t₁ := by omega
      nlinarith only [hk, hpos_d]
    have h2 : L_J ≤ L + 4 * 10 ^ 15 * k := by
      dsimp only [L_J]
      have hdiff : t₂ - t₁ ≤ 2 * 10 ^ 15 + m := by omega
      have hmul := Nat.mul_le_mul_left (2 * k) hdiff
      have hring : 2 * k * (2 * 10 ^ 15 + m) = 2 * k * m + 4 * 10 ^ 15 * k := by ring
      linarith only [hmul, hring, hm_lb]
    have h3 : cycInt (natToFin (2 * k * (10 ^ 15 + 3))) L ⊆ cycInt j₀' L_J := by
      intro w hw
      simp only [cycInt, mem_image, mem_range] at hw ⊢
      rcases hw with ⟨p, hp, rfl⟩
      have hlo : 2 * k * t₁ + r ≤ 2 * k * (10 ^ 15 + 3) + p := by
        have ht₁_le : t₁ + 1 ≤ 10 ^ 15 + 3 := by omega
        have hmul := Nat.mul_le_mul_left (2 * k) ht₁_le
        have hring : 2 * k * (t₁ + 1) = 2 * k * t₁ + 2 * k := by ring
        linarith only [hmul, hring, hr2]
      have hhi : 2 * k * (10 ^ 15 + 3) + p < (2 * k * t₁ + r) + L_J := by
        dsimp only [L_J]
        have ht₂_ge : 10 ^ 15 + m + 4 ≤ t₂ := hC2_eq ▸ ht₂.1
        have hmul := Nat.mul_le_mul_left (2 * k) ht₂_ge
        have hring1 : 2 * k * (10 ^ 15 + m + 4) = 2 * k * (10 ^ 15 + 3) + 2 * k * (m + 1) := by ring
        have hsub_add : 2 * k * t₁ + 2 * k * (t₂ - t₁) = 2 * k * t₂ := by
          rw [← Nat.mul_add, Nat.add_sub_of_le ht_lt.le]
        linarith only [hmul, hring1, hsub_add, hp, hm_ub, hr1]
      refine ⟨(2 * k * (10 ^ 15 + 3) + p) - (2 * k * t₁ + r), by omega, ?_⟩
      dsimp only [j₀']
      rw [← natToFin_add, ← natToFin_add]
      congr 1
      omega
    have h4 : isGood hk hn x' (j₀' - natToFin 1) := by
      have heq : j₀' - natToFin 1 = natToFin (2 * k * t₁ + r - 1) := by
        rw [sub_eq_iff_eq_add, ← natToFin_add]
        dsimp only [j₀']
        congr 1
        omega
      rw [heq]
      exact hg₁
    have h5 : isGood hk hn x' (j₀' + natToFin L_J) := by
      have heq : j₀' + natToFin L_J = natToFin (2 * k * t₂ + r) := by
        dsimp only [j₀', L_J]
        rw [← natToFin_add]
        congr 1
        have hsub_add : 2 * k * t₁ + 2 * k * (t₂ - t₁) = 2 * k * t₂ := by
          rw [← Nat.mul_add, Nat.add_sub_of_le ht_lt.le]
        linarith
      rw [heq]
      exact hg₂
    have h6 : intSum x' j₀' L_J < 0 := by
      have hLJ_le_n : 2 * k * (t₂ - t₁) ≤ n := by
        have hle : t₂ - t₁ ≤ T_end := by omega
        have := Nat.mul_le_mul_left (2 * k) hle
        linarith
      refine intSum_mul_twoK_neg x' j₀' (d := t₂ - t₁) (by omega) hLJ_le_n fun u hu => ?_
      have htu_mem : t₁ + u ∈ T_all := by
        simp only [T_all, mem_Ico]
        omega
      obtain ⟨ij, he1, he2⟩ := hunb (t₁ + u) htu_mem
      have hv_eq : j₀' + natToFin (2 * k * u) = natToFin (2 * k * (t₁ + u) + r) := by
        dsimp only [j₀']
        rw [← natToFin_add]
        congr 1
        ring
      rw [hv_eq]
      exact intSum_twoK_neg_of_covEdges hn x' _ ij.1 ij.2 he1 he2
    exact hno ⟨j₀', L_J, h1, h2, h3, h4, h5, h6⟩
  -- Unblocked vertex sets V_r
  let V_r (r : ℕ) : Finset (Fin n) :=
    if ∀ t₁ ∈ T₁, isBad hk hn x' (natToFin (2 * k * t₁ + r - 1)) then
      T₁.image (fun t₁ => natToFin (2 * k * t₁ + r - 1))
    else
      T₂.image (fun t₂ => natToFin (2 * k * t₂ + r))
  have hVr_bad : ∀ r ∈ unblocked, ∀ v ∈ V_r r, isBad hk hn x' v := by
    intro r hr v hv
    dsimp only [V_r] at hv
    split_ifs at hv with hleft
    · rcases mem_image.mp hv with ⟨t₁, ht₁, rfl⟩
      exact hleft t₁ ht₁
    · rcases mem_image.mp hv with ⟨t₂, ht₂, rfl⟩
      exact (hunb_bad r hr).resolve_left hleft t₂ ht₂
  have hVr_card : ∀ r ∈ unblocked, #(V_r r) = C2 := by
    intro r hr
    have hr_mem : 1 ≤ r ∧ r ≤ 2 * k := mem_Icc.mp (mem_filter.mp hr).1
    dsimp only [V_r]
    split_ifs with hleft
    · rw [card_image_of_injOn]
      · simp [T₁]
      · intro t₁ ht₁ t₁' ht₁' heq
        rw [mem_coe, mem_Ico] at ht₁ ht₁'
        have hlt1 : 2 * k * t₁ + r - 1 < n := by
          have hle : t₁ ≤ T_end := by omega
          have := Nat.mul_le_mul_left (2 * k) hle
          omega
        have hlt2 : 2 * k * t₁' + r - 1 < n := by
          have hle : t₁' ≤ T_end := by omega
          have := Nat.mul_le_mul_left (2 * k) hle
          omega
        have hv := congrArg Fin.val heq
        simp only [val_natToFin, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        have hv' : 2 * k * t₁ + (r - 1) = 2 * k * t₁' + (r - 1) := by omega
        exact (nat_mul_add_inj (M := 2 * k) (by omega) (by omega) hv').1
    · rw [card_image_of_injOn]
      · simp [T₂]; omega
      · intro t₂ ht₂ t₂' ht₂' heq
        rw [mem_coe, mem_Ico] at ht₂ ht₂'
        have hlt1 : 2 * k * t₂ + r < n := by
          have := Nat.mul_le_mul_left (2 * k) ht₂.2.le; omega
        have hlt2 : 2 * k * t₂' + r < n := by
          have := Nat.mul_le_mul_left (2 * k) ht₂'.2.le; omega
        have hv := congrArg Fin.val heq
        simp only [val_natToFin, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        exact (nat_mul_add_icc_inj hr_mem hr_mem hv).1
  have hVr_disj : (unblocked : Set ℕ).PairwiseDisjoint V_r := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [mem_coe] at hr₁ hr₂
    have hr₁_mem : 1 ≤ r₁ ∧ r₁ ≤ 2 * k := mem_Icc.mp (mem_filter.mp hr₁).1
    have hr₂_mem : 1 ≤ r₂ ∧ r₂ ≤ 2 * k := mem_Icc.mp (mem_filter.mp hr₂).1
    rw [Function.onFun, disjoint_left]
    intro v hv₁ hv₂
    dsimp only [V_r] at hv₁ hv₂
    split_ifs at hv₁ with hl₁ <;> split_ifs at hv₂ with hl₂
    · rcases mem_image.mp hv₁ with ⟨t₁, ht₁, rfl⟩
      rcases mem_image.mp hv₂ with ⟨t₁', ht₁', heq⟩
      rw [mem_Ico] at ht₁ ht₁'
      have hlt1 : 2 * k * t₁ + r₁ - 1 < n := by
        have hle : t₁ ≤ T_end := by omega
        have := Nat.mul_le_mul_left (2 * k) hle; omega
      have hlt2 : 2 * k * t₁' + r₂ - 1 < n := by
        have hle : t₁' ≤ T_end := by omega
        have := Nat.mul_le_mul_left (2 * k) hle; omega
      have hv := congrArg Fin.val heq
      simp only [val_natToFin, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      have hv' : 2 * k * t₁ + (r₁ - 1) = 2 * k * t₁' + (r₂ - 1) := by omega
      have hreq := (nat_mul_add_inj (M := 2 * k) (by omega) (by omega) hv').2
      omega
    · rcases mem_image.mp hv₁ with ⟨t₁, ht₁, rfl⟩
      rcases mem_image.mp hv₂ with ⟨t₂, ht₂, heq⟩
      rw [mem_Ico] at ht₁ ht₂
      have hlt1 : 2 * k * t₁ + r₁ - 1 < 2 * k * (10 ^ 15 + 3) := by
        have ht₁_le : t₁ + 1 ≤ 10 ^ 15 + 3 := by omega
        have hmul := Nat.mul_le_mul_left (2 * k) ht₁_le
        have : 2 * k * (t₁ + 1) = 2 * k * t₁ + 2 * k := by ring
        omega
      have hge2 : 2 * k * (10 ^ 15 + 3) < 2 * k * t₂ + r₂ := by
        have ht₀_le : 10 ^ 15 + 3 ≤ t₂ := by omega
        have hmul := Nat.mul_le_mul_left (2 * k) ht₀_le
        omega
      have hlt2 : 2 * k * t₂ + r₂ < n := by
        have := Nat.mul_le_mul_left (2 * k) ht₂.2.le; omega
      have hv := congrArg Fin.val heq
      simp only [val_natToFin, Nat.mod_eq_of_lt (by linarith : 2 * k * t₁ + r₁ - 1 < n),
        Nat.mod_eq_of_lt hlt2] at hv
      omega
    · rcases mem_image.mp hv₁ with ⟨t₂, ht₂, rfl⟩
      rcases mem_image.mp hv₂ with ⟨t₁, ht₁, heq⟩
      rw [mem_Ico] at ht₁ ht₂
      have hlt1 : 2 * k * t₁ + r₂ - 1 < 2 * k * (10 ^ 15 + 3) := by
        have ht₁_le : t₁ + 1 ≤ 10 ^ 15 + 3 := by omega
        have hmul := Nat.mul_le_mul_left (2 * k) ht₁_le
        have : 2 * k * (t₁ + 1) = 2 * k * t₁ + 2 * k := by ring
        omega
      have hge2 : 2 * k * (10 ^ 15 + 3) < 2 * k * t₂ + r₁ := by
        have ht₀_le : 10 ^ 15 + 3 ≤ t₂ := by omega
        have hmul := Nat.mul_le_mul_left (2 * k) ht₀_le
        omega
      have hlt2 : 2 * k * t₂ + r₁ < n := by
        have := Nat.mul_le_mul_left (2 * k) ht₂.2.le; omega
      have hv := congrArg Fin.val heq
      simp only [val_natToFin, Nat.mod_eq_of_lt (by linarith : 2 * k * t₁ + r₂ - 1 < n),
        Nat.mod_eq_of_lt hlt2] at hv
      omega
    · rcases mem_image.mp hv₁ with ⟨t₂, ht₂, rfl⟩
      rcases mem_image.mp hv₂ with ⟨t₂', ht₂', heq⟩
      rw [mem_Ico] at ht₂ ht₂'
      have hlt1 : 2 * k * t₂ + r₁ < n := by
        have := Nat.mul_le_mul_left (2 * k) ht₂.2.le; omega
      have hlt2 : 2 * k * t₂' + r₂ < n := by
        have := Nat.mul_le_mul_left (2 * k) ht₂'.2.le; omega
      have hv := congrArg Fin.val heq
      simp only [val_natToFin, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      exact hne (nat_mul_add_icc_inj hr₁_mem hr₂_mem hv.symm).2
  let V_all : Finset (Fin n) := unblocked.biUnion V_r
  let U_unb : Finset (Idx n k) := V_all.biUnion (badEdgesAt hk hn x')
  have hVall_card : #V_all = #unblocked * C2 := by
    dsimp only [V_all]
    rw [card_biUnion hVr_disj, sum_congr rfl hVr_card, sum_const, smul_eq_mul]
  have hVall_bad : ∀ v ∈ V_all, isBad hk hn x' v := by
    intro v hv
    rcases mem_biUnion.mp hv with ⟨r, hr, hvr⟩
    exact hVr_bad r hr v hvr
  have hUunb_lb : (#unblocked * 10 ^ 15) * (3 * k ^ 2 / (2 * 10 ^ 9)) ≤ 88 * #U_unb := by
    rw [← hC2_eq, ← hVall_card]
    exact card_biUnion_badEdgesAt_ge hk hn x' V_all hVall_bad
  have hUunb_sub : U_unb ⊆ nonnegEdges hn x' := by
    intro e he
    rcases mem_biUnion.mp he with ⟨v, _, hev⟩
    exact badEdgesAt_subset_nonnegEdges hk hn x' v hev
  have hblk_prop : ∀ r ∈ blocked, ∃ t ∈ Ico 3 T_end, ∀ ij : Fin (k - 1) × Fin (k - 1),
      0 ≤ edgeSum hn x' (covEdge1 (natToFin (2 * k * t + r)) ij.1 ij.2) ∨
      0 ≤ edgeSum hn x' (covEdge2 (natToFin (2 * k * t + r)) ij.1 ij.2) := by
    intro r hr
    have hnot_unb : ¬ isUnblocked r := (mem_filter.mp hr).2
    dsimp only [isUnblocked, T_all] at hnot_unb
    push Not at hnot_unb
    rcases hnot_unb with ⟨t, ht, hij⟩
    refine ⟨t, ht, fun ij => ?_⟩
    by_cases h1 : 0 ≤ edgeSum hn x' (covEdge1 (natToFin (2 * k * t + r)) ij.1 ij.2)
    · exact Or.inl h1
    · exact Or.inr (hij ij (lt_of_not_ge h1))
  obtain ⟨U_blk, hUblk_sub, hUblk_lb, htower⟩ :=
    cover_blocked_and_tower hk hn x' hTend_bound hShift_bound blocked (filter_subset _ R_all) hblk_prop
  have hinter_per_r : ∀ r ∈ unblocked,
      #(((V_r r).biUnion (badEdgesAt hk hn x')) ∩ U_blk) ≤ 176 * k ^ 2 := by
    intro r hr
    have hr_mem : 1 ≤ r ∧ r ≤ 2 * k := mem_Icc.mp (mem_filter.mp hr).1
    dsimp only [V_r]
    split_ifs with hl
    · refine htower _ (r - 1) (by omega) fun v hv => ?_
      rcases mem_image.mp hv with ⟨t₁, ht₁, rfl⟩
      rw [mem_Ico] at ht₁
      exact ⟨t₁, mem_Ico.mpr ⟨ht₁.1, by omega⟩, by congr 1; omega⟩
    · refine htower _ r hr_mem.2 fun v hv => ?_
      rcases mem_image.mp hv with ⟨t₂, ht₂, rfl⟩
      rw [mem_Ico] at ht₂
      exact ⟨t₂, mem_Ico.mpr ⟨by omega, ht₂.2⟩, rfl⟩
  have hinter_ub : #(U_unb ∩ U_blk) ≤ #unblocked * (176 * k ^ 2) := by
    have hsub_inter : U_unb ∩ U_blk ⊆
        unblocked.biUnion (fun r => ((V_r r).biUnion (badEdgesAt hk hn x')) ∩ U_blk) := by
      intro e he
      rcases mem_inter.mp he with ⟨heU, heB⟩
      rcases mem_biUnion.mp heU with ⟨v, hv, hev⟩
      rcases mem_biUnion.mp hv with ⟨r, hr, hvr⟩
      exact mem_biUnion.mpr ⟨r, hr, mem_inter.mpr ⟨mem_biUnion.mpr ⟨v, hvr, hev⟩, heB⟩⟩
    calc #(U_unb ∩ U_blk)
      _ ≤ #(unblocked.biUnion (fun r => ((V_r r).biUnion (badEdgesAt hk hn x')) ∩ U_blk)) :=
        card_le_card hsub_inter
      _ ≤ ∑ r ∈ unblocked, #(((V_r r).biUnion (badEdgesAt hk hn x')) ∩ U_blk) :=
        card_biUnion_le
      _ ≤ ∑ _r ∈ unblocked, 176 * k ^ 2 := sum_le_sum hinter_per_r
      _ = #unblocked * (176 * k ^ 2) := by simp
  -- Final inclusion-exclusion contradiction
  have hunion_sub : U_blk ∪ U_unb ⊆ nonnegEdges hn x' :=
    union_subset hUblk_sub hUunb_sub
  have hunion_le : #(U_blk ∪ U_unb) ≤ #(nonnegEdges hn x') := card_le_card hunion_sub
  have hie := card_union_add_card_inter U_blk U_unb
  rw [inter_comm] at hie
  obtain ⟨B0, hB0_eq⟩ : ∃ B0, B0 = 3 * k ^ 2 / (2 * 10 ^ 9) := ⟨_, rfl⟩
  rw [← hB0_eq] at hUunb_lb
  have hB0_lb : k ^ 2 ≤ 10 ^ 9 * B0 := by
    have hdiv := Nat.div_add_mod (3 * k ^ 2) (2 * 10 ^ 9)
    rw [← hB0_eq] at hdiv
    have hmod : 3 * k ^ 2 % (2 * 10 ^ 9) < 2 * 10 ^ 9 := Nat.mod_lt _ (by positivity)
    have hk_sq : 2 * 10 ^ 9 < k ^ 2 := by nlinarith only [hk_large]
    linarith only [hdiv, hmod, hk_sq]
  have hUunb_strong : #unblocked * (177 * k ^ 2) ≤ #U_unb := by
    have h1 : #unblocked * (10 ^ 6 * k ^ 2) ≤ (#unblocked * 10 ^ 15) * B0 := by
      calc #unblocked * (10 ^ 6 * k ^ 2)
        _ = (#unblocked * 10 ^ 6) * k ^ 2 := by ring
        _ ≤ (#unblocked * 10 ^ 6) * (10 ^ 9 * B0) := Nat.mul_le_mul_left _ hB0_lb
        _ = (#unblocked * 10 ^ 15) * B0 := by ring
    have h2 : 88 * (#unblocked * (177 * k ^ 2)) ≤ #unblocked * (10 ^ 6 * k ^ 2) := by
      have hc : 88 * 177 ≤ 10 ^ 6 := by norm_num
      have hm := Nat.mul_le_mul_right (#unblocked * k ^ 2) hc
      have hr1 : 88 * 177 * (#unblocked * k ^ 2) = 88 * (#unblocked * (177 * k ^ 2)) := by ring
      have hr2 : 10 ^ 6 * (#unblocked * k ^ 2) = #unblocked * (10 ^ 6 * k ^ 2) := by ring
      linarith only [hm, hr1, hr2]
    have h3 : 88 * (#unblocked * (177 * k ^ 2)) ≤ 88 * #U_unb := h2.trans (h1.trans hUunb_lb)
    linarith only [h3]
  have hnet_unb : #unblocked * (k - 1) ^ 2 + #(U_unb ∩ U_blk) ≤ #U_unb := by
    have hk1_sq : (k - 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.sub_le k 1) 2
    have h1 : #unblocked * (k - 1) ^ 2 ≤ #unblocked * k ^ 2 := Nat.mul_le_mul_left _ hk1_sq
    have hr : #unblocked * (177 * k ^ 2) = #unblocked * k ^ 2 + #unblocked * (176 * k ^ 2) := by ring
    linarith only [h1, hr, hUunb_strong, hinter_ub]
  have htotal : 2 * (k * (k - 1) ^ 2) ≤ 2 * #(U_blk ∪ U_unb) := by
    have hsum_parts : (#unblocked + #blocked) * (k - 1) ^ 2 =
        #unblocked * (k - 1) ^ 2 + #blocked * (k - 1) ^ 2 := by ring
    rw [hpart_card] at hsum_parts
    have hr : 2 * k * (k - 1) ^ 2 = 2 * (k * (k - 1) ^ 2) := by ring
    have h0_unb : 0 ≤ #unblocked * (k - 1) ^ 2 := Nat.zero_le _
    linarith only [hsum_parts, hr, hnet_unb, hUblk_lb, hie, h0_unb]
  linarith only [htotal, hunion_le, h_few']

end PokrovskiyCover
