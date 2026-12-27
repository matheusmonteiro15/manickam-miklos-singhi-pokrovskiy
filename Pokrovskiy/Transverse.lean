module

public import Pokrovskiy.Hypergraph
public import Pokrovskiy.AddComb
public import Pokrovskiy.Cover

/-!
# Transverse claim for the cyclic double-interval hypergraph

Proves the transverse interval estimate using the additive-combinatorial
sumset-growth theorem.
-/

@[expose] public section

namespace PokrovskiyTransverse
open Finset PokrovskiyHypergraph PokrovskiyCover PokrovskiyAddComb

open Classical

/- Section 1: Good vertices have an interior all-negative `bundlePlus` -/

lemma card_interiorPairs_ge {k : ℕ} (hk : 4 ≤ k) :
    (k - 3) ^ 2 ≤ #(univ.filter (fun ij : Fin (k - 1) × Fin (k - 1) => isInterior k ij.1 ij.2)) := by
  let U : Finset (Fin (k - 1) × Fin (k - 1)) := univ
  let IntP := U.filter (fun ij => isInterior k ij.1 ij.2)
  let BadP := U.filter (fun ij => ¬ isInterior k ij.1 ij.2)
  have hpart : #IntP + #BadP = (k - 1) ^ 2 := by
    have h1 := card_filter_add_not U (fun ij => isInterior k ij.1 ij.2)
    have h2 : #U = (k - 1) ^ 2 := by simp [U, pow_two]
    dsimp only [IntP, BadP]
    omega
  let B₁ : Finset (Fin (k - 1) × Fin (k - 1)) :=
    (univ : Finset (Fin (k - 1))).image (fun j₀ => (⟨0, by omega⟩, j₀))
  let B₂ : Finset (Fin (k - 1) × Fin (k - 1)) :=
    (univ : Finset (Fin (k - 1))).image (fun i₀ => (i₀, ⟨k - 2 - i₀.val, by have := i₀.isLt; omega⟩))
  have hBad_sub : BadP ⊆ B₁ ∪ B₂ := by
    intro ⟨i₀, j₀⟩ h
    have hnot_int : ¬ isInterior k i₀ j₀ := (mem_filter.mp h).2
    unfold isInterior at hnot_int
    have hi : i₀.val < k - 1 := i₀.isLt
    have hj : j₀.val < k - 1 := j₀.isLt
    by_cases hsum : (i₀.val + 1) + (j₀.val + 1) = k
    · refine mem_union_right _ (mem_image.mpr ⟨i₀, mem_univ _, ?_⟩)
      ext
      · simp
      · simp; omega
    · have hlt_not : (i₀.val + 1) + (j₀.val + 1) < k ∧ ¬ (2 ≤ i₀.val + 1) := by
        by_contra hnot
        apply hnot_int
        refine ⟨hsum, fun hlt => ?_⟩
        by_contra hn2
        exact hnot ⟨hlt, hn2⟩
      have hi0 : i₀.val = 0 := by omega
      refine mem_union_left _ (mem_image.mpr ⟨j₀, mem_univ _, ?_⟩)
      ext <;> simp [hi0]
  have hB₁_le : #B₁ ≤ k - 1 := card_image_le.trans (by simp)
  have hB₂_le : #B₂ ≤ k - 1 := card_image_le.trans (by simp)
  have hBad_le : #BadP ≤ 2 * (k - 1) := by
    have := (card_le_card hBad_sub).trans (card_union_le B₁ B₂)
    omega
  have hcalc : (k - 3) ^ 2 + 2 * (k - 1) ≤ (k - 1) ^ 2 := by
    zify [show 3 ≤ k by omega, show 1 ≤ k by omega]
    nlinarith
  linarith

lemma card_pairs_containing_plus_le {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (v : Fin n) (e : Idx n k) :
    #(univ.filter (fun ij : Fin (k - 1) × Fin (k - 1) => e ∈ bundlePlus v ij.1 ij.2)) ≤ 88 := by
  let P := univ.filter (fun ij : Fin (k - 1) × Fin (k - 1) => e ∈ bundlePlus v ij.1 ij.2)
  let T := univ.filter (fun p : Idx n k => e ∈ bundlePlus p.1 p.2.1 p.2.2 ∪
    bundleMinus hk p.1 p.2.1 p.2.2)
  have hinj : ∀ ij₁ ∈ P, ∀ ij₂ ∈ P, (v, ij₁) = (v, ij₂) → ij₁ = ij₂ := by
    intro _ _ _ _ h; exact (Prod.mk.inj h).2
  have hmaps : ∀ ij ∈ P, (v, ij) ∈ T := by
    intro ij hij
    simp only [P, T, mem_filter, mem_univ, true_and, mem_union] at hij ⊢
    exact Or.inl hij
  exact (card_le_card_of_injOn (fun ij => (v, ij)) hmaps (fun _ h1 _ h2 h => hinj _ h1 _ h2 h)).trans
    (card_triples_containing_le hk e)

lemma exists_interior_all_neg {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hk_large : 10 ^ 45 < k)
    (hn : 2 * k ≤ n) (z : Fin n → ℝ) (v : Fin n) (hv : isGood hk hn z v) :
    ∃ i₀ j₀ : Fin (k - 1), isInterior k i₀ j₀ ∧
      ∀ e ∈ bundlePlus v i₀ j₀, edgeSum hn z e < 0 := by
  by_contra hno
  push Not at hno
  let IntP := univ.filter (fun ij : Fin (k - 1) × Fin (k - 1) => isInterior k ij.1 ij.2)
  have hex : ∀ ij ∈ IntP, ∃ e : Idx n k,
      e ∈ badEdgesAt hk hn z v ∧ e ∈ bundlePlus v ij.1 ij.2 := by
    intro ij hij
    have hint : isInterior k ij.1 ij.2 := (mem_filter.mp hij).2
    obtain ⟨e, he_in, he_ge⟩ := hno ij.1 ij.2 hint
    have he_bun : e ∈ bundle hk v := by
      unfold bundle
      exact mem_biUnion.mpr ⟨ij, mem_univ _, mem_union_left _ he_in⟩
    exact ⟨e, mem_filter.mpr ⟨he_bun, he_ge⟩, he_in⟩
  have hInt_le : #IntP ≤ 88 * #(badEdgesAt hk hn z v) := by
    let B := badEdgesAt hk hn z v
    have hcov : IntP ⊆ B.biUnion (fun e => univ.filter (fun ij : Fin (k - 1) × Fin (k - 1) =>
        e ∈ bundlePlus v ij.1 ij.2)) := by
      intro ij hij
      obtain ⟨e, heB, heP⟩ := hex ij hij
      exact mem_biUnion.mpr ⟨e, heB, mem_filter.mpr ⟨mem_univ _, heP⟩⟩
    calc #IntP
      _ ≤ #(B.biUnion (fun e => univ.filter (fun ij : Fin (k - 1) × Fin (k - 1) =>
          e ∈ bundlePlus v ij.1 ij.2))) := card_le_card hcov
      _ ≤ ∑ e ∈ B, #(univ.filter (fun ij : Fin (k - 1) × Fin (k - 1) =>
          e ∈ bundlePlus v ij.1 ij.2)) := card_biUnion_le
      _ ≤ ∑ _e ∈ B, 88 := sum_le_sum fun e _ => card_pairs_containing_plus_le hk v e
      _ = 88 * #B := by simp [mul_comm]
  have hInt_ge := card_interiorPairs_ge (k := k) (by omega)
  have hv_lt : #(badEdgesAt hk hn z v) < 3 * k ^ 2 / (2 * 10 ^ 9) := not_le.mp hv
  have hB0_ub : 2 * 10 ^ 9 * (3 * k ^ 2 / (2 * 10 ^ 9)) ≤ 3 * k ^ 2 :=
    Nat.mul_div_le (3 * k ^ 2) (2 * 10 ^ 9)
  have hquad : 2 * 10 ^ 9 * (k - 3) ^ 2 > 88 * (3 * k ^ 2) := by
    zify [show 3 ≤ k by omega]
    nlinarith only [hk_large]
  have hmul := Nat.mul_le_mul_left (2 * 10 ^ 9) (hInt_ge.trans hInt_le)
  have hmul2 := Nat.mul_le_mul_left 88 (Nat.mul_le_mul_left (2 * 10 ^ 9) hv_lt.le)
  have hr : 88 * (2 * 10 ^ 9 * #(badEdgesAt hk hn z v)) =
      2 * 10 ^ 9 * (88 * #(badEdgesAt hk hn z v)) := by ring
  have hr2 : 88 * (2 * 10 ^ 9 * (3 * k ^ 2 / (2 * 10 ^ 9))) ≤ 88 * (3 * k ^ 2) :=
    Nat.mul_le_mul_left 88 hB0_ub
  linarith only [hmul, hmul2, hr, hr2, hquad]

lemma good_intSum_neg_234 {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hk_large : 10 ^ 45 < k)
    (hn : 2 * k ≤ n) (hn5 : 5 * k ≤ n)
    (z : Fin n → ℝ) (v : Fin n) (hv : isGood hk hn z v) :
    intSum z v (2 * k) < 0 ∧ intSum z v (3 * k) < 0 ∧ intSum z v (4 * k) < 0 := by
  obtain ⟨i₀, j₀, hint, hall⟩ := exists_interior_all_neg hk hk_large hn z v hv
  exact ⟨intSum_twoK_neg hn5 hall, intSum_threeK_neg hn5 hint hall, intSum_fourK_neg hn5 hall⟩

/- Section 2: `Rset`, `basicR`, and propagation -/

noncomputable def Rset {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n) (z : Fin n → ℝ) (m v : ℕ) :
    Finset ℕ :=
  (Icc (v + 1) m).filter (fun u => intSum z (natToFin v) (u - v) < 0 ∧ isGood hk hn z (natToFin u))

lemma Rset_trans {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n) (z : Fin n → ℝ)
    {m : ℕ} (hm_n : m + 1 ≤ n) {v u w : ℕ}
    (hu : u ∈ Rset hk hn z m v) (hw : w ∈ Rset hk hn z m u) :
    w ∈ Rset hk hn z m v := by
  simp only [Rset, mem_filter, mem_Icc] at hu hw ⊢
  rcases hu with ⟨⟨hvu, _⟩, hsum_vu, _⟩
  rcases hw with ⟨⟨huw, hwm⟩, hsum_uw, hgw⟩
  refine ⟨⟨by omega, hwm⟩, ?_, hgw⟩
  have hlen : w - v = (u - v) + (w - u) := by omega
  have hvu_eq : natToFin v + natToFin (u - v) = (natToFin u : Fin n) := by
    rw [← natToFin_add, show v + (u - v) = u by omega]
  rw [hlen, intSum_add z (natToFin v) (by omega), hvu_eq]
  linarith

lemma Rset_step_twoK {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hk_large : 10 ^ 45 < k)
    (hn : 2 * k ≤ n) (hn5 : 5 * k ≤ n)
    (z : Fin n → ℝ) {m : ℕ} (hm_n : m + 1 ≤ n) {v u : ℕ}
    (hu : u ∈ Rset hk hn z m v)
    (hum : u + 2 * k ≤ m)
    (hg : isGood hk hn z (natToFin (u + 2 * k))) :
    u + 2 * k ∈ Rset hk hn z m v := by
  simp only [Rset, mem_filter, mem_Icc] at hu ⊢
  rcases hu with ⟨⟨hvu, _⟩, hsum_vu, hgu⟩
  refine ⟨⟨by omega, hum⟩, ?_, hg⟩
  have h2k := (good_intSum_neg_234 hk hk_large hn hn5 z (natToFin u) hgu).1
  have hlen : u + 2 * k - v = (u - v) + 2 * k := by omega
  have hvu_eq : natToFin v + natToFin (u - v) = (natToFin u : Fin n) := by
    rw [← natToFin_add, show v + (u - v) = u by omega]
  rw [hlen, intSum_add z (natToFin v) (by omega), hvu_eq]
  linarith

lemma Rset_step_threeK {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hk_large : 10 ^ 45 < k)
    (hn : 2 * k ≤ n) (hn5 : 5 * k ≤ n)
    (z : Fin n → ℝ) {m : ℕ} (hm_n : m + 1 ≤ n) {v u : ℕ}
    (hu : u ∈ Rset hk hn z m v)
    (hum : u + 3 * k ≤ m)
    (hg : isGood hk hn z (natToFin (u + 3 * k))) :
    u + 3 * k ∈ Rset hk hn z m v := by
  simp only [Rset, mem_filter, mem_Icc] at hu ⊢
  rcases hu with ⟨⟨hvu, _⟩, hsum_vu, hgu⟩
  refine ⟨⟨by omega, hum⟩, ?_, hg⟩
  have h3k := (good_intSum_neg_234 hk hk_large hn hn5 z (natToFin u) hgu).2.1
  have hlen : u + 3 * k - v = (u - v) + 3 * k := by omega
  have hvu_eq : natToFin v + natToFin (u - v) = (natToFin u : Fin n) := by
    rw [← natToFin_add, show v + (u - v) = u by omega]
  rw [hlen, intSum_add z (natToFin v) (by omega), hvu_eq]
  linarith

lemma card_filter_shift_bad_le {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (z : Fin n → ℝ) {m B1 : ℕ}
    (hz_sparse : ∀ u : ℕ, u + k ≤ m + 1 →
      #((Ico u (u + k)).filter (fun p => isBad hk hn z (natToFin p))) ≤ B1)
    {X : Finset ℕ} {u₀ sh : ℕ}
    (hX : X ⊆ Ico u₀ (u₀ + k))
    (hub : u₀ + sh + k ≤ m + 1) :
    #(X.filter (fun x => isBad hk hn z (natToFin (x + sh)))) ≤ B1 := by
  let S_src := X.filter (fun x => isBad hk hn z (natToFin (x + sh)))
  let S_dst := (Ico (u₀ + sh) (u₀ + sh + k)).filter (fun p => isBad hk hn z (natToFin p))
  have hinj : Set.InjOn (fun x => x + sh) S_src :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  have hmaps : Set.MapsTo (fun x => x + sh) S_src S_dst := by
    intro x hx
    rw [mem_coe] at hx ⊢
    rcases mem_filter.mp hx with ⟨hxX, hxB⟩
    have hxI := mem_Ico.mp (hX hxX)
    dsimp only
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hxB⟩
  exact (card_le_card_of_injOn _ hmaps hinj).trans (hz_sparse (u₀ + sh) hub)

lemma propagate_R0_steps {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hk_large : 10 ^ 45 < k)
    (hn : 2 * k ≤ n) (hn5 : 5 * k ≤ n)
    (z : Fin n → ℝ) {m B1 : ℕ} (hm_n : m + 1 ≤ n)
    (hz_sparse : ∀ u : ℕ, u + k ≤ m + 1 →
      #((Ico u (u + k)).filter (fun p => isBad hk hn z (natToFin p))) ≤ B1) :
    ∀ {d : ℕ}, 2 ≤ d → 16 * k + (d + 2) * k ≤ m + 1 →
      ∃ Xd ⊆ Ico (16 * k) (17 * k),
        #(Rset hk hn z m 0 ∩ Ico (16 * k) (17 * k)) ≤ #Xd + (d + 1) * B1 ∧
        ∀ x ∈ Xd, x + d * k ∈ Rset hk hn z m 0 ∧
          x + (d + 1) * k ∈ Rset hk hn z m 0
  | 0, hd, _ => by omega
  | 1, hd, _ => by omega
  | 2, _, hub => by
    let X₀ := Rset hk hn z m 0 ∩ Ico (16 * k) (17 * k)
    let X₂ := X₀.filter (fun x =>
      isGood hk hn z (natToFin (x + 2 * k)) ∧ isGood hk hn z (natToFin (x + 3 * k)))
    refine ⟨X₂, (filter_subset _ X₀).trans inter_subset_right, ?_, ?_⟩
    · have hsub : X₀ \ X₂ ⊆
          X₀.filter (fun x => isBad hk hn z (natToFin (x + 2 * k))) ∪
          X₀.filter (fun x => isBad hk hn z (natToFin (x + 3 * k))) := by
        intro x hx
        rcases mem_sdiff.mp hx with ⟨hx0, hx_not⟩
        have hbad_or : isBad hk hn z (natToFin (x + 2 * k)) ∨
            isBad hk hn z (natToFin (x + 3 * k)) := by
          by_contra hnb
          push Not at hnb
          exact hx_not (mem_filter.mpr ⟨hx0, hnb⟩)
        exact hbad_or.imp
          (fun h => mem_filter.mpr ⟨hx0, h⟩)
          (fun h => mem_filter.mpr ⟨hx0, h⟩) |> mem_union.mpr
      have hX₀_ico : X₀ ⊆ Ico (16 * k) (16 * k + k) := by
        rw [show 16 * k + k = 17 * k by omega]
        exact inter_subset_right
      have hb1 := card_filter_shift_bad_le hk hn z hz_sparse hX₀_ico (sh := 2 * k) (by omega)
      have hb2 := card_filter_shift_bad_le hk hn z hz_sparse hX₀_ico (sh := 3 * k) (by omega)
      have hX₂_sub : X₂ ⊆ X₀ := filter_subset _ X₀
      have hsd := card_sdiff_add_card_eq_card hX₂_sub
      have hun := (card_le_card hsub).trans (card_union_le _ _)
      linarith only [hsd, hun, hb1, hb2]
    · intro x hx
      rcases mem_filter.mp hx with ⟨hx0, hg2, hg3⟩
      rcases mem_inter.mp hx0 with ⟨hxR, hxI⟩
      have hxhi := (mem_Ico.mp hxI).2
      exact ⟨Rset_step_twoK hk hk_large hn hn5 z hm_n hxR (by omega) hg2,
             Rset_step_threeK hk hk_large hn hn5 z hm_n hxR (by omega) hg3⟩
  | d + 3, _, hub => by
    have hub_prev : 16 * k + (d + 2 + 2) * k ≤ m + 1 := by
      have : (d + 3 + 2) * k = (d + 2 + 2) * k + k := by ring
      omega
    obtain ⟨Xd, hXd_sub, hXd_card, hXd_mem⟩ :=
      propagate_R0_steps hk hk_large hn hn5 z hm_n hz_sparse (d := d + 2) (by omega) hub_prev
    let Xnext := Xd.filter (fun x => isGood hk hn z (natToFin (x + (d + 4) * k)))
    have hXnext_sub : Xnext ⊆ Xd := filter_subset _ Xd
    refine ⟨Xnext, hXnext_sub.trans hXd_sub, ?_, ?_⟩
    · have hbad : Xd \ Xnext = Xd.filter (fun x => isBad hk hn z (natToFin (x + (d + 4) * k))) := by
        ext x
        constructor
        · intro hx
          rcases mem_sdiff.mp hx with ⟨hx1, hx2⟩
          exact mem_filter.mpr ⟨hx1, by by_contra h; exact hx2 (mem_filter.mpr ⟨hx1, h⟩)⟩
        · intro hx
          rcases mem_filter.mp hx with ⟨hx1, hx2⟩
          exact mem_sdiff.mpr ⟨hx1, fun h => (mem_filter.mp h).2 hx2⟩
      have hXd_ico : Xd ⊆ Ico (16 * k) (16 * k + k) := by
        rwa [show 16 * k + k = 17 * k by omega]
      have hb := card_filter_shift_bad_le hk hn z hz_sparse hXd_ico (sh := (d + 4) * k)
        (by
          have : 16 * k + (d + 4) * k + k = 16 * k + (d + 3 + 2) * k := by ring
          omega)
      have hsd := card_sdiff_add_card_eq_card hXnext_sub
      rw [hbad] at hsd
      have hring : (d + 3 + 1) * B1 = (d + 2 + 1) * B1 + B1 := by ring
      linarith only [hXd_card, hsd, hb, hring]
    · intro x hx
      rcases mem_filter.mp hx with ⟨hxXd, hg4⟩
      obtain ⟨hR_d2, hR_d3⟩ := hXd_mem x hxXd
      refine ⟨hR_d3, ?_⟩
      have hx_lt : x < 17 * k := (mem_Ico.mp (hXd_sub hxXd)).2
      have hsum_eq : x + (d + 4) * k = (x + (d + 2) * k) + 2 * k := by ring
      have hum : (x + (d + 2) * k) + 2 * k ≤ m := by
        have h1 : 17 * k + (d + 4) * k = 16 * k + (d + 3 + 2) * k := by ring
        omega
      rw [hsum_eq] at hg4 ⊢
      exact Rset_step_twoK hk hk_large hn hn5 z hm_n hR_d2 hum hg4

lemma propagate_R0_window {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hk_large : 10 ^ 45 < k)
    (hn : 2 * k ≤ n) (hn5 : 5 * k ≤ n)
    (z : Fin n → ℝ) {m B1 : ℕ} (hm_n : m + 1 ≤ n)
    (hz_sparse : ∀ u : ℕ, u + k ≤ m + 1 →
      #((Ico u (u + k)).filter (fun p => isBad hk hn z (natToFin p))) ≤ B1)
    {v₀ : ℕ} (hv₀_lb : 18 * k ≤ v₀) (hv₀_ub : v₀ + 2 * k ≤ m + 1) :
    #(Rset hk hn z m 0 ∩ Ico (16 * k) (17 * k)) ≤
      #(Rset hk hn z m 0 ∩ Ico v₀ (v₀ + k)) + ((v₀ - 16 * k) / k + 1) * B1 := by
  obtain ⟨q, hq_eq⟩ : ∃ q, q = (v₀ - 16 * k) / k := ⟨_, rfl⟩
  rw [← hq_eq]
  have hq_ge : 2 ≤ q := by
    have h1 : 2 * k ≤ v₀ - 16 * k := by omega
    rw [hq_eq]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr h1
  have hqk_le : 16 * k + q * k ≤ v₀ := by
    have := hq_eq ▸ Nat.mul_div_le (v₀ - 16 * k) k
    have hr : k * q = q * k := by ring
    omega
  have hqk_gt : v₀ < 16 * k + (q + 1) * k := by
    have hpos : 0 < k := by omega
    have := hq_eq ▸ Nat.lt_mul_div_succ (v₀ - 16 * k) hpos
    have hr : k * (q + 1) = (q + 1) * k := by ring
    omega
  have hub_q : 16 * k + (q + 2) * k ≤ m + 1 := by
    have : 16 * k + (q + 2) * k = (16 * k + q * k) + 2 * k := by ring
    linarith only [hqk_le, hv₀_ub, this]
  obtain ⟨Xq, hXq_sub, hXq_card, hXq_mem⟩ :=
    propagate_R0_steps hk hk_large hn hn5 z hm_n hz_sparse hq_ge hub_q
  let f (x : ℕ) : ℕ := if v₀ ≤ x + q * k then x + q * k else x + (q + 1) * k
  let Target : Finset ℕ := Rset hk hn z m 0 ∩ Ico v₀ (v₀ + k)
  have hmaps : Set.MapsTo f Xq Target := by
    intro x hx
    rw [mem_coe] at hx ⊢
    have hxI := mem_Ico.mp (hXq_sub hx)
    obtain ⟨h1, h2⟩ := hXq_mem x hx
    dsimp only [f, Target]
    split_ifs with hge
    · refine mem_inter.mpr ⟨h1, mem_Ico.mpr ⟨hge, ?_⟩⟩
      have : 17 * k + q * k = (16 * k + q * k) + k := by ring
      linarith
    · refine mem_inter.mpr ⟨h2, mem_Ico.mpr ⟨?_, ?_⟩⟩
      · have : (q + 1) * k = q * k + k := by ring
        omega
      · have : (q + 1) * k = q * k + k := by ring
        omega
  have hinj : Set.InjOn f Xq := by
    intro x₁ hx₁ x₂ hx₂ heq
    rw [mem_coe] at hx₁ hx₂
    have h1 := mem_Ico.mp (hXq_sub hx₁)
    have h2 := mem_Ico.mp (hXq_sub hx₂)
    dsimp only [f] at heq
    have hk_expand : (q + 1) * k = q * k + k := by ring
    split_ifs at heq <;> omega
  have hXq_le : #Xq ≤ #Target :=
    card_le_card_of_injOn f hmaps hinj
  dsimp only [Target] at hXq_le
  linarith only [hXq_card, hXq_le]

/- Section 3: `Qset`, `basicQ`, `firstpower`, and `Qsumset` -/

noncomputable def Qlt {n : ℕ} [NeZero n] (k : ℕ) (z : Fin n → ℝ) (v thr : ℕ) : Finset ℕ :=
  (Icc 1 (k - 1)).filter (fun j =>
    thr ≤ #((Icc 1 (k - 1)).filter (fun i => intSum z (natToFin (v + i)) j < 0)))

noncomputable def Qge {n : ℕ} [NeZero n] (k : ℕ) (z : Fin n → ℝ) (v thr : ℕ) : Finset ℕ :=
  (Icc 1 (k - 1)).filter (fun j' =>
    thr ≤ #((Icc 1 (k - 1)).filter (fun i => 0 ≤ intSum z (natToFin (v + i)) (k - j'))))

noncomputable def Qset {n : ℕ} [NeZero n] (k : ℕ) (z : Fin n → ℝ) (v thr : ℕ) : Finset ℕ :=
  Qlt k z v thr ∪ Qge k z v thr ∪ {0}

lemma Qset_subset_range {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (z : Fin n → ℝ) (v thr : ℕ) :
    Qset k z v thr ⊆ range k := by
  intro j hj
  simp only [Qset, Qlt, Qge, mem_union, mem_filter, mem_Icc, mem_singleton, mem_range] at hj ⊢
  rcases hj with (⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩) | rfl <;> omega

lemma natCast_injOn_range_k {k : ℕ} [NeZero k] :
    Set.InjOn (fun j : ℕ => (j : ZMod k)) (range k) := by
  intro j₁ hj₁ j₂ hj₂ heq
  rw [mem_coe, mem_range] at hj₁ hj₂
  have hv := congrArg ZMod.val heq
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hv
  exact hv

lemma Qset_image_antisymm {n k : ℕ} [NeZero n] [NeZero k] (hk : 2 ≤ k)
    (z : Fin n → ℝ) (v thr : ℕ) (hthr : 2 * thr ≤ k - 1) :
    ∀ x : ZMod k,
      x ∈ (Qset k z v thr).image (fun j : ℕ => (j : ZMod k)) ∨
      -x ∈ (Qset k z v thr).image (fun j : ℕ => (j : ZMod k)) := by
  intro x
  let j := x.val
  have hj_lt : j < k := ZMod.val_lt x
  have hx_eq : (j : ZMod k) = x := ZMod.natCast_zmod_val x
  by_cases hj0 : j = 0
  · refine Or.inl (mem_image.mpr ⟨0, ?_, by rw [← hx_eq, hj0]⟩)
    simp [Qset]
  · have hj_mem : j ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
    let S_lt := (Icc 1 (k - 1)).filter (fun i => intSum z (natToFin (v + i)) j < 0)
    let S_ge := (Icc 1 (k - 1)).filter (fun i => ¬ intSum z (natToFin (v + i)) j < 0)
    have hsum : #S_lt + #S_ge = k - 1 := by
      have h1 := card_filter_add_not (Icc 1 (k - 1))
        (fun i => intSum z (natToFin (v + i)) j < 0)
      have h2 : #(Icc 1 (k - 1)) = k - 1 := by simp
      dsimp only [S_lt, S_ge]
      omega
    by_cases hlt : thr ≤ #S_lt
    · refine Or.inl (mem_image.mpr ⟨j, ?_, hx_eq⟩)
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj_mem, hlt⟩))
    · have hge : thr ≤ #S_ge := by omega
      refine Or.inr (mem_image.mpr ⟨k - j, ?_, ?_⟩)
      · refine mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩))
        have hkj : k - (k - j) = j := by omega
        rw [hkj]
        have hS_eq : S_ge = (Icc 1 (k - 1)).filter (fun i => 0 ≤ intSum z (natToFin (v + i)) j) := by
          ext i; simp [S_ge, not_lt]
        rwa [← hS_eq]
      · have hadd : ((k - j : ℕ) : ZMod k) + (j : ZMod k) = 0 := by
          rw [← Nat.cast_add, show k - j + j = k by omega, ZMod.natCast_self]
        rw [hx_eq] at hadd
        exact eq_neg_of_add_eq_zero_left hadd

lemma Qset_sevenK_subset {n k : ℕ} [NeZero n] (hk_large : 10 ^ 45 < k)
    (z : Fin n → ℝ) {a : ℕ} (ha : a < k) :
    Qset k z (7 * k) (9 * k / 20) ⊆
      Qset k z (a + 6 * k) (k / 5) ∪ Qset k z (a + 7 * k) (k / 5) := by
  have hthr_gap : 2 * (k / 5) + 1 < 9 * k / 20 := by
    have hd1 := Nat.div_add_mod (9 * k) 20
    have hm1 : 9 * k % 20 < 20 := Nat.mod_lt _ (by positivity)
    have hd2 : 5 * (k / 5) ≤ k := Nat.mul_div_le k 5
    linarith only [hd1, hm1, hd2, hk_large]
  have hsplit_idx : ∀ P : ℕ → Prop,
      9 * k / 20 ≤ #((Icc 1 (k - 1)).filter (fun i => P (7 * k + i))) →
      k / 5 ≤ #((Icc 1 (k - 1)).filter (fun i => P (a + 6 * k + i))) ∨
      k / 5 ≤ #((Icc 1 (k - 1)).filter (fun i => P (a + 7 * k + i))) := by
    intro P hbig
    let Big := (Icc 1 (k - 1)).filter (fun i => P (7 * k + i))
    let L1 := Big.filter (fun i => i < a)
    let Lmid := Big.filter (fun i => i = a)
    let L2 := Big.filter (fun i => a < i)
    have hBig_sub : Big ⊆ L1 ∪ Lmid ∪ L2 := by
      intro i hi
      rcases lt_trichotomy i a with h1 | h2 | h3
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi, h1⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi, h2⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hi, h3⟩)
    have hLmid_le : #Lmid ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => ?_
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hL1_le : #L1 ≤ #((Icc 1 (k - 1)).filter (fun i' => P (a + 6 * k + i'))) := by
      refine card_le_card_of_injOn (fun i => k + i - a) ?_ ?_
      · intro i hi
        rw [mem_coe] at hi ⊢
        rcases mem_filter.mp hi with ⟨hiB, hia⟩
        rcases mem_filter.mp hiB with ⟨hiIcc, hiP⟩
        have hiI := mem_Icc.mp hiIcc
        dsimp only
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        have heq : a + 6 * k + (k + i - a) = 7 * k + i := by omega
        rwa [heq]
      · intro i₁ h₁ i₂ h₂ heq
        rw [mem_coe] at h₁ h₂
        have hia₁ : i₁ < a := (mem_filter.mp h₁).2
        have hia₂ : i₂ < a := (mem_filter.mp h₂).2
        dsimp only at heq
        omega
    have hL2_le : #L2 ≤ #((Icc 1 (k - 1)).filter (fun i' => P (a + 7 * k + i'))) := by
      refine card_le_card_of_injOn (fun i => i - a) ?_ ?_
      · intro i hi
        rw [mem_coe] at hi ⊢
        rcases mem_filter.mp hi with ⟨hiB, hai⟩
        rcases mem_filter.mp hiB with ⟨hiIcc, hiP⟩
        have hiI := mem_Icc.mp hiIcc
        dsimp only
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        have heq : a + 7 * k + (i - a) = 7 * k + i := by omega
        rwa [heq]
      · intro i₁ h₁ i₂ h₂ heq
        rw [mem_coe] at h₁ h₂
        have hai₁ : a < i₁ := (mem_filter.mp h₁).2
        have hai₂ : a < i₂ := (mem_filter.mp h₂).2
        dsimp only at heq
        omega
    have hun1 := (card_le_card hBig_sub).trans (card_union_le _ _)
    have hun2 := card_union_le L1 Lmid
    by_contra hnot
    push Not at hnot
    dsimp only [Big] at hun1
    linarith only [hbig, hun1, hun2, hLmid_le, hL1_le, hL2_le, hnot.1, hnot.2, hthr_gap]
  intro j hj
  simp only [Qset, mem_union, mem_singleton] at hj ⊢
  rcases hj with (hj_lt | hj_ge) | rfl
  · simp only [Qlt, mem_filter] at hj_lt
    rcases hsplit_idx (fun u => intSum z (natToFin u) j < 0) hj_lt.2 with h1 | h2
    · exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨hj_lt.1, h1⟩)))
    · exact Or.inr (Or.inl (Or.inl (mem_filter.mpr ⟨hj_lt.1, h2⟩)))
  · simp only [Qge, mem_filter] at hj_ge
    rcases hsplit_idx (fun u => 0 ≤ intSum z (natToFin u) (k - j)) hj_ge.2 with h1 | h2
    · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hj_ge.1, h1⟩)))
    · exact Or.inr (Or.inl (Or.inr (mem_filter.mpr ⟨hj_ge.1, h2⟩)))
  · exact Or.inl (Or.inr rfl)

/-- Claim 5.5 (`firstpower`): for a good vertex `v` with `v + 5 * k ≤ m + 1`, most of
`Qset k z v (k / 5)` lands in `Rset` after shifting by `v + 4 * k`. -/
lemma exists_Q_shift_fourK {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hk_large : 10 ^ 45 < k)
    (hn : 2 * k ≤ n) (hn5 : 5 * k ≤ n)
    (z : Fin n → ℝ) {m B1 : ℕ} (_hm_n : m + 1 ≤ n)
    (hz_sparse : ∀ u : ℕ, u + k ≤ m + 1 →
      #((Ico u (u + k)).filter (fun p => isBad hk hn z (natToFin p))) ≤ B1)
    (hB1_ub : B1 ≤ k / (5 * 10 ^ 18))
    {v : ℕ} (hv_ub : v + 5 * k ≤ m + 1)
    (hv_good : isGood hk hn z (natToFin v)) :
    ∃ Q' ⊆ Qset k z v (k / 5),
      #(Qset k z v (k / 5)) ≤ #Q' + 3 * k / (2 * 10 ^ 6) ∧
      ∀ j' ∈ Q', v + 4 * k + j' ∈ Rset hk hn z m v := by
  let vf : Fin n := natToFin v
  let hasBadPlus (i j : ℕ) : Prop :=
    ∃ hi : i - 1 < k - 1, ∃ hj : j - 1 < k - 1,
      ∃ e ∈ bundlePlus vf ⟨i - 1, hi⟩ ⟨j - 1, hj⟩, 0 ≤ edgeSum hn z e
  let T_bad : Finset ℕ := (Icc 1 (k - 1)).filter (fun j =>
    19 * k / 100 ≤ #((Icc 1 (k - 1)).filter (fun i => hasBadPlus i j)))
  -- Bound #T_bad using goodness of vf
  have hT_card_mul : #T_bad * (19 * k / 100) ≤ 88 * #(badEdgesAt hk hn z vf) := by
    let Pairs := T_bad.biUnion (fun j =>
      ((Icc 1 (k - 1)).filter (fun i => hasBadPlus i j)).image (fun i => (i, j)))
    have hP_lb : #T_bad * (19 * k / 100) ≤ #Pairs := by
      dsimp only [Pairs]
      rw [card_biUnion]
      · calc #T_bad * (19 * k / 100)
          _ = ∑ _j ∈ T_bad, (19 * k / 100) := by simp
          _ ≤ ∑ j ∈ T_bad, #(((Icc 1 (k - 1)).filter (fun i => hasBadPlus i j)).image (fun i => (i, j))) := by
            refine sum_le_sum fun j hj => ?_
            rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
            exact (mem_filter.mp hj).2
      · intro j₁ _ j₂ _ hne
        rw [Function.onFun, disjoint_left]
        intro p hp1 hp2
        rcases mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
    let B := badEdgesAt hk hn z vf
    have hP_ub : #Pairs ≤ 88 * #B := by
      let IJ_bad := univ.filter (fun ij : Fin (k - 1) × Fin (k - 1) =>
        ∃ e ∈ bundlePlus vf ij.1 ij.2, 0 ≤ edgeSum hn z e)
      have hPairs_le_IJ : #Pairs ≤ #IJ_bad := by
        refine card_le_card_of_injOn
          (fun p : ℕ × ℕ => (⟨(p.1 - 1) % (k - 1), Nat.mod_lt _ (by omega)⟩,
                             ⟨(p.2 - 1) % (k - 1), Nat.mod_lt _ (by omega)⟩)) ?_ ?_
        · intro ⟨i, j⟩ hp
          rw [mem_coe, mem_biUnion] at hp
          rcases hp with ⟨j', hj', hp'⟩
          rcases mem_image.mp hp' with ⟨i', hi', heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hi_f := mem_filter.mp hi'
          rcases hi_f.2 with ⟨hi_lt, hj_lt, e, he_in, he_ge⟩
          rw [mem_coe]
          dsimp only
          refine mem_filter.mpr ⟨mem_univ _, e, ?_, he_ge⟩
          have hfin1 : (⟨(i' - 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ : Fin (k - 1)) =
              ⟨i' - 1, hi_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hi_lt)
          have hfin2 : (⟨(j' - 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ : Fin (k - 1)) =
              ⟨j' - 1, hj_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hj_lt)
          rwa [hfin1, hfin2]
        · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
          rw [mem_coe, mem_biUnion] at h₁ h₂
          rcases h₁ with ⟨j₁', hj₁, hp₁⟩
          rcases h₂ with ⟨j₂', hj₂, hp₂⟩
          rcases mem_image.mp hp₁ with ⟨i₁', hi₁, heq₁⟩
          rcases mem_image.mp hp₂ with ⟨i₂', hi₂, heq₂⟩
          rcases Prod.mk.inj heq₁ with ⟨rfl, rfl⟩
          rcases Prod.mk.inj heq₂ with ⟨rfl, rfl⟩
          have hi₁_mem := mem_Icc.mp (mem_filter.mp hi₁).1
          have hi₂_mem := mem_Icc.mp (mem_filter.mp hi₂).1
          have hj₁_mem := mem_Icc.mp (mem_filter.mp hj₁).1
          have hj₂_mem := mem_Icc.mp (mem_filter.mp hj₂).1
          simp only [Prod.mk.injEq, Fin.ext_iff,
            Nat.mod_eq_of_lt (by omega : i₁' - 1 < k - 1),
            Nat.mod_eq_of_lt (by omega : i₂' - 1 < k - 1),
            Nat.mod_eq_of_lt (by omega : j₁' - 1 < k - 1),
            Nat.mod_eq_of_lt (by omega : j₂' - 1 < k - 1)] at heq
          exact Prod.ext (by omega) (by omega)
      have hIJ_sub : IJ_bad ⊆ B.biUnion (fun e =>
          univ.filter (fun ij : Fin (k - 1) × Fin (k - 1) => e ∈ bundlePlus vf ij.1 ij.2)) := by
        intro ij hij
        rcases (mem_filter.mp hij).2 with ⟨e, he_in, he_ge⟩
        have heB : e ∈ B := by
          refine mem_filter.mpr ⟨?_, he_ge⟩
          unfold bundle
          exact mem_biUnion.mpr ⟨ij, mem_univ _, mem_union_left _ he_in⟩
        exact mem_biUnion.mpr ⟨e, heB, mem_filter.mpr ⟨mem_univ _, he_in⟩⟩
      calc #Pairs
        _ ≤ #IJ_bad := hPairs_le_IJ
        _ ≤ #(B.biUnion (fun e =>
            univ.filter (fun ij : Fin (k - 1) × Fin (k - 1) => e ∈ bundlePlus vf ij.1 ij.2))) :=
          card_le_card hIJ_sub
        _ ≤ ∑ e ∈ B, #(univ.filter (fun ij : Fin (k - 1) × Fin (k - 1) => e ∈ bundlePlus vf ij.1 ij.2)) :=
          card_biUnion_le
        _ ≤ ∑ _e ∈ B, 88 := sum_le_sum fun e _ => card_pairs_containing_plus_le hk vf e
        _ = 88 * #B := by simp [mul_comm]
    exact hP_lb.trans hP_ub
  let T_both : Finset ℕ := T_bad ∪ T_bad.image (fun j => k - j)
  let Q_clean : Finset ℕ := Qset k z v (k / 5) \ T_both
  -- Show every j' ∈ Q_clean satisfies intSum z vf (4 * k + j') < 0
  have hthr_pigeon : (19 * k / 100) + 2 < k / 5 := by
    have hd1 := Nat.div_add_mod k 5
    have hm1 : k % 5 < 5 := Nat.mod_lt _ (by positivity)
    have hd2 : 100 * (19 * k / 100) ≤ 19 * k := Nat.mul_div_le (19 * k) 100
    linarith only [hd1, hm1, hd2, hk_large]
  have hpigeon_i : ∀ (j : ℕ) (hj : j ∈ Icc 1 (k - 1)) (hjT : j ∉ T_bad)
      (P : ℕ → Prop),
      k / 5 ≤ #((Icc 1 (k - 1)).filter P) →
      ∃ i₀ : Fin (k - 1),
        let j₀ : Fin (k - 1) := ⟨j - 1, by have := mem_Icc.mp hj; omega⟩
        isInterior k i₀ j₀ ∧
        (∀ e ∈ bundlePlus vf i₀ j₀, edgeSum hn z e < 0) ∧
        P (i₀.val + 1) := by
    intro j hj hjT P hP_card
    have hj_b := mem_Icc.mp hj
    have hnot_ge : #((Icc 1 (k - 1)).filter (fun i => hasBadPlus i j)) < 19 * k / 100 := by
      by_contra hge
      exact hjT (mem_filter.mpr ⟨hj, le_of_not_gt hge⟩)
    let GoodI := (Icc 1 (k - 1)).filter P
    let BadI := (Icc 1 (k - 1)).filter (fun i => hasBadPlus i j) ∪ ({1, k - j} : Finset ℕ)
    have hBadI_card : #BadI ≤ (19 * k / 100) + 2 := by
      have h1 := card_union_le ((Icc 1 (k - 1)).filter (fun i => hasBadPlus i j)) ({1, k - j} : Finset ℕ)
      have h2 : #({1, k - j} : Finset ℕ) ≤ 2 := (card_insert_le _ _).trans (by simp)
      dsimp only [BadI]
      linarith only [h1, h2, hnot_ge]
    have hpos : 0 < #(GoodI \ BadI) := by
      have hsd := card_sdiff_add_card_inter GoodI BadI
      have hin : #(GoodI ∩ BadI) ≤ #BadI := card_le_card inter_subset_right
      dsimp only [GoodI] at hsd hin ⊢
      linarith only [hthr_pigeon, hP_card, hBadI_card, hsd, hin]
    obtain ⟨i, hi_mem⟩ := card_pos.mp hpos
    rw [mem_sdiff] at hi_mem
    rcases hi_mem with ⟨hiG, hi_notB⟩
    have hiI := mem_Icc.mp (mem_filter.mp hiG).1
    have hiP : P i := (mem_filter.mp hiG).2
    simp only [BadI, mem_union, mem_insert, mem_singleton, not_or] at hi_notB
    rcases hi_notB with ⟨hno_bad, hi_ne1, hi_nekj⟩
    have hno_plus : ¬ hasBadPlus i j := fun h => hno_bad (mem_filter.mpr ⟨mem_Icc.mpr hiI, h⟩)
    let i₀ : Fin (k - 1) := ⟨i - 1, by omega⟩
    let j₀ : Fin (k - 1) := ⟨j - 1, by omega⟩
    have hi₀_eq : i₀.val + 1 = i := by dsimp [i₀]; omega
    have hj₀_eq : j₀.val + 1 = j := by dsimp [j₀]; omega
    refine ⟨i₀, ?_, ?_, ?_⟩
    · unfold isInterior
      rw [hi₀_eq, hj₀_eq]
      exact ⟨by omega, fun _ => by omega⟩
    · intro e he
      by_contra hge
      exact hno_plus ⟨by omega, by omega, e, he, not_lt.mp hge⟩
    · rwa [hi₀_eq]
  have hQ_clean_neg : ∀ j' ∈ Q_clean, intSum z vf (4 * k + j') < 0 := by
    intro j' hj'
    rw [mem_sdiff] at hj'
    rcases hj' with ⟨hj'Q, hj'_notT⟩
    simp only [Qset, mem_union, mem_singleton] at hj'Q
    rcases hj'Q with (hj_lt | hj_ge) | rfl
    · have hj_mem := (mem_filter.mp hj_lt).1
      have hj_card := (mem_filter.mp hj_lt).2
      have hj_not_bad : j' ∉ T_bad := fun h => hj'_notT (mem_union_left _ h)
      obtain ⟨i₀, hint, hall, hgap⟩ := hpigeon_i j' hj_mem hj_not_bad
        (fun i => intSum z (natToFin (v + i)) j' < 0) hj_card
      have hj₀_eq : (⟨j' - 1, by have := mem_Icc.mp hj_mem; omega⟩ : Fin (k - 1)).val + 1 = j' := by
        dsimp; have := mem_Icc.mp hj_mem; omega
      have hgap' : intSum z (vf + natToFin (i₀.val + 1))
          ((⟨j' - 1, by have := mem_Icc.mp hj_mem; omega⟩ : Fin (k - 1)).val + 1) < 0 := by
        rw [hj₀_eq]
        simpa [vf, natToFin_add] using hgap
      have hres := intSum_fourKPlusJ_neg hn5 hint hall hgap'
      rwa [hj₀_eq] at hres
    · have hj'_mem := (mem_filter.mp hj_ge).1
      have hj'_b := mem_Icc.mp hj'_mem
      have hj'_card := (mem_filter.mp hj_ge).2
      let j := k - j'
      have hj_mem : j ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
      have hj_not_bad : j ∉ T_bad := by
        intro h
        apply hj'_notT
        refine mem_union_right _ (mem_image.mpr ⟨j, h, ?_⟩)
        dsimp [j]; omega
      obtain ⟨i₀, hint, hall, hgap⟩ := hpigeon_i j hj_mem hj_not_bad
        (fun i => 0 ≤ intSum z (natToFin (v + i)) j) hj'_card
      have hj₀_eq : (⟨j - 1, by omega⟩ : Fin (k - 1)).val + 1 = j := by
        dsimp; omega
      have hgap' : 0 ≤ intSum z (vf + natToFin (i₀.val + 1))
          ((⟨j - 1, by omega⟩ : Fin (k - 1)).val + 1) := by
        rw [hj₀_eq]
        simpa [vf, natToFin_add] using hgap
      have hres := intSum_fiveKMinusJ_neg hn5 hint hall hgap'
      rw [hj₀_eq, show 5 * k - j = 4 * k + j' by dsimp [j]; omega] at hres
      exact hres
    · simpa using (good_intSum_neg_234 hk hk_large hn hn5 z vf hv_good).2.2
  let Q' := Q_clean.filter (fun j' => isGood hk hn z (natToFin (v + 4 * k + j')))
  refine ⟨Q', (filter_subset _ Q_clean).trans sdiff_subset, ?_, ?_⟩
  · have hQ_sub : Qset k z v (k / 5) ⊆ Q' ∪ T_both ∪
        Q_clean.filter (fun j' => isBad hk hn z (natToFin (v + 4 * k + j'))) := by
      intro x hx
      by_cases hxT : x ∈ T_both
      · exact mem_union_left _ (mem_union_right _ hxT)
      · have hxC : x ∈ Q_clean := mem_sdiff.mpr ⟨hx, hxT⟩
        by_cases hxg : isGood hk hn z (natToFin (v + 4 * k + x))
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hxC, hxg⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hxC, not_not.mp hxg⟩)
    have hQc_range : Q_clean ⊆ Ico 0 (0 + k) := by
      intro x hx
      have := mem_range.mp (Qset_subset_range (by omega) z v (k / 5) (mem_sdiff.mp hx).1)
      exact mem_Ico.mpr ⟨Nat.zero_le x, by omega⟩
    have hbad_sh : #(Q_clean.filter (fun j' => isBad hk hn z (natToFin (v + 4 * k + j')))) ≤ B1 := by
      have hrew : Q_clean.filter (fun j' => isBad hk hn z (natToFin (v + 4 * k + j'))) =
          Q_clean.filter (fun j' => isBad hk hn z (natToFin (j' + (v + 4 * k)))) := by
        congr 1; ext j'; rw [Nat.add_comm j' (v + 4 * k)]
      rw [hrew]
      exact card_filter_shift_bad_le hk hn z hz_sparse hQc_range (sh := v + 4 * k) (by omega)
    have hTboth_le : #T_both ≤ 2 * #T_bad := by
      have h1 := card_union_le T_bad (T_bad.image (fun j => k - j))
      have h2 : #(T_bad.image (fun j => k - j)) ≤ #T_bad := card_image_le
      dsimp only [T_both]
      linarith only [h1, h2]
    have h2T_B1_le : 2 * #T_bad + B1 ≤ 3 * k / (2 * 10 ^ 6) := by
      obtain ⟨q19, hq19_eq⟩ : ∃ q19, q19 = 19 * k / 100 := ⟨_, rfl⟩
      rw [← hq19_eq] at hT_card_mul
      obtain ⟨B2, hB2_eq⟩ : ∃ B2, B2 = 3 * k / (2 * 10 ^ 6) := ⟨_, rfl⟩
      rw [← hB2_eq]
      have hv_lt : #(badEdgesAt hk hn z vf) ≤ 3 * k ^ 2 / (2 * 10 ^ 9) := (not_le.mp hv_good).le
      have hB0_ub : 2 * 10 ^ 9 * (3 * k ^ 2 / (2 * 10 ^ 9)) ≤ 3 * k ^ 2 :=
        Nat.mul_div_le (3 * k ^ 2) (2 * 10 ^ 9)
      have h19_lb : 19 * k - 100 < 100 * q19 := by
        have hd := Nat.div_add_mod (19 * k) 100
        rw [← hq19_eq] at hd
        have hm : 19 * k % 100 < 100 := Nat.mod_lt _ (by positivity)
        omega
      have hT_ineq : 2 * 10 ^ 9 * (#T_bad * (19 * k - 100)) ≤ 88 * 100 * (3 * k ^ 2) := by
        have h1 : #T_bad * (19 * k - 100) ≤ #T_bad * (100 * q19) :=
          Nat.mul_le_mul_left _ h19_lb.le
        have h2 : #T_bad * (100 * q19) = 100 * (#T_bad * q19) := by ring
        have h3 := Nat.mul_le_mul_left 100 (hT_card_mul.trans (Nat.mul_le_mul_left 88 hv_lt))
        have h4 := Nat.mul_le_mul_left (2 * 10 ^ 9) (h1.trans (h2.trans_le h3))
        have h5 := Nat.mul_le_mul_left 8800 hB0_ub
        have hr : 2 * 10 ^ 9 * (100 * (88 * (3 * k ^ 2 / (2 * 10 ^ 9)))) =
            8800 * (2 * 10 ^ 9 * (3 * k ^ 2 / (2 * 10 ^ 9))) := by ring
        linarith only [h4, h5, hr]
      obtain ⟨q14, hq14_eq⟩ : ∃ q14, q14 = 14 * k / 10 ^ 7 := ⟨_, rfl⟩
      have h2T_ub : 2 * #T_bad ≤ q14 := by
        by_contra hgt
        have hge : q14 + 1 ≤ 2 * #T_bad := by omega
        have hd : 14 * k < 10 ^ 7 * (q14 + 1) := by
          have := hq14_eq ▸ Nat.lt_mul_div_succ (14 * k) (by positivity : 0 < 10 ^ 7)
          linarith only [this]
        have hmul1 : 14 * k < 10 ^ 7 * (2 * #T_bad) := hd.trans_le (Nat.mul_le_mul_left _ hge)
        have hmul2 := Nat.mul_le_mul_right (19 * k - 100) hmul1.le
        zify [show 100 ≤ 19 * k by omega] at hT_ineq hmul2
        nlinarith only [hT_ineq, hmul2, hk_large]
      have hB2_lb : 3 * k < 2 * 10 ^ 6 * B2 + 2 * 10 ^ 6 := by
        have hd := Nat.div_add_mod (3 * k) (2 * 10 ^ 6)
        rw [← hB2_eq] at hd
        have hm : 3 * k % (2 * 10 ^ 6) < 2 * 10 ^ 6 := Nat.mod_lt _ (by positivity)
        linarith only [hd, hm]
      have h14_ub : 10 ^ 7 * q14 ≤ 14 * k := hq14_eq ▸ Nat.mul_div_le (14 * k) (10 ^ 7)
      have hB1_k : 5 * 10 ^ 18 * B1 ≤ k :=
        (Nat.mul_le_mul_left (5 * 10 ^ 18) hB1_ub).trans (Nat.mul_div_le k (5 * 10 ^ 18))
      have hm_2T := Nat.mul_le_mul_left (10 ^ 7) h2T_ub
      have h0_B1 : 0 ≤ B1 := Nat.zero_le B1
      linarith only [hm_2T, h14_ub, hB1_k, hB2_lb, hk_large, h0_B1]
    have hun1 := (card_le_card hQ_sub).trans (card_union_le _ _)
    have hun2 := card_union_le Q' T_both
    linarith only [hun1, hun2, hbad_sh, hTboth_le, h2T_B1_le]
  · intro j' hj'
    rcases mem_filter.mp hj' with ⟨hj'C, hj'g⟩
    have hj'_lt : j' < k := mem_range.mp (Qset_subset_range (by omega) z v (k / 5) (mem_sdiff.mp hj'C).1)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_, hj'g⟩
    have hlen : v + 4 * k + j' - v = 4 * k + j' := by omega
    rw [hlen]
    exact hQ_clean_neg j' hj'C

lemma exists_Qv_six_seven {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hk_large : 10 ^ 45 < k)
    (hn : 2 * k ≤ n) (hn5 : 5 * k ≤ n)
    (z : Fin n → ℝ) {m B1 : ℕ} (hm_n : m + 1 ≤ n)
    (hz_sparse : ∀ u : ℕ, u + k ≤ m + 1 →
      #((Ico u (u + k)).filter (fun p => isBad hk hn z (natToFin p))) ≤ B1)
    (hB1_ub : B1 ≤ k / (5 * 10 ^ 18))
    {v : ℕ} (hv_ub : v + 8 * k ≤ m + 1)
    (hv_good : isGood hk hn z (natToFin v)) :
    ∃ Qv ⊆ Qset k z v (k / 5),
      #(Qset k z v (k / 5)) ≤ #Qv + (3 * k / (2 * 10 ^ 6) + 2 * B1) ∧
      ∀ j ∈ Qv, v + 6 * k + j ∈ Rset hk hn z m v ∧
        v + 7 * k + j ∈ Rset hk hn z m v := by
  obtain ⟨Q', hQ'_sub, hQ'_card, hQ'_R⟩ :=
    exists_Q_shift_fourK hk hk_large hn hn5 z hm_n hz_sparse hB1_ub (by omega) hv_good
  let Qv := Q'.filter (fun j =>
    isGood hk hn z (natToFin (v + 6 * k + j)) ∧ isGood hk hn z (natToFin (v + 7 * k + j)))
  refine ⟨Qv, (filter_subset _ Q').trans hQ'_sub, ?_, ?_⟩
  · have hQ'_ico : Q' ⊆ Ico 0 (0 + k) := by
      intro j hj
      have := mem_range.mp (Qset_subset_range (by omega) z v (k / 5) (hQ'_sub hj))
      exact mem_Ico.mpr ⟨Nat.zero_le j, by omega⟩
    have hsub : Q' \ Qv ⊆
        Q'.filter (fun j => isBad hk hn z (natToFin (j + (v + 6 * k)))) ∪
        Q'.filter (fun j => isBad hk hn z (natToFin (j + (v + 7 * k)))) := by
      intro j hj
      rcases mem_sdiff.mp hj with ⟨hj0, hj_not⟩
      have hbad_or : isBad hk hn z (natToFin (j + (v + 6 * k))) ∨
          isBad hk hn z (natToFin (j + (v + 7 * k))) := by
        by_contra hnb
        push Not at hnb
        rw [Nat.add_comm j (v + 6 * k), Nat.add_comm j (v + 7 * k)] at hnb
        exact hj_not (mem_filter.mpr ⟨hj0, hnb⟩)
      exact mem_union.mpr (hbad_or.imp (fun h => mem_filter.mpr ⟨hj0, h⟩) (fun h => mem_filter.mpr ⟨hj0, h⟩))
    have hb6 := card_filter_shift_bad_le hk hn z hz_sparse hQ'_ico (sh := v + 6 * k) (by omega)
    have hb7 := card_filter_shift_bad_le hk hn z hz_sparse hQ'_ico (sh := v + 7 * k) (by omega)
    have hQv_sub : Qv ⊆ Q' := filter_subset _ Q'
    have hsd := card_sdiff_add_card_eq_card hQv_sub
    have hun := (card_le_card hsub).trans (card_union_le _ _)
    linarith only [hQ'_card, hsd, hun, hb6, hb7]
  · intro j hj
    rcases mem_filter.mp hj with ⟨hjQ', hg6, hg7⟩
    have hj_lt : j < k := mem_range.mp (Qset_subset_range (by omega) z v (k / 5) (hQ'_sub hjQ'))
    have hR4 := hQ'_R j hjQ'
    have h6_eq : v + 6 * k + j = (v + 4 * k + j) + 2 * k := by omega
    have h7_eq : v + 7 * k + j = (v + 4 * k + j) + 3 * k := by omega
    rw [h6_eq] at hg6 ⊢
    rw [h7_eq] at hg7 ⊢
    exact ⟨Rset_step_twoK hk hk_large hn hn5 z hm_n hR4 (by omega) hg6,
           Rset_step_threeK hk hk_large hn hn5 z hm_n hR4 (by omega) hg7⟩

/-- Forward density lemma at `[16k, 17k)` for any `z` with `0` good and `B1`-sparse length-`k` subintervals. -/
lemma forward_R0_density {n k : ℕ} [NeZero n]
    (hk : 2 ≤ k) (hk_large : 10 ^ 45 < k) (hn : 2 * k ≤ n) (hn5 : 5 * k ≤ n)
    (z : Fin n → ℝ) {m B1 : ℕ}
    (hm_lb : 40 * k ≤ m + 1) (hm_n : m + 1 ≤ n)
    (hz0 : isGood hk hn z 0)
    (hz_sparse : ∀ u : ℕ, u + k ≤ m + 1 →
      #((Ico u (u + k)).filter (fun p => isBad hk hn z (natToFin p))) ≤ B1)
    (hB1_ub : B1 ≤ k / (5 * 10 ^ 18)) :
    508 * k ≤ 1000 * (#(Rset hk hn z m 0 ∩ Ico (16 * k) (17 * k)) + B1) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨loss1, hloss1_eq⟩ : ∃ loss1, loss1 = 3 * k / (2 * 10 ^ 6) + 2 * B1 := ⟨_, rfl⟩
  have hex_Qv : ∀ v : ℕ, ∃ Qv : Finset ℕ,
      ¬ (v + 8 * k ≤ m + 1 ∧ isGood hk hn z (natToFin v)) ∨
        (Qv ⊆ Qset k z v (k / 5) ∧
        #(Qset k z v (k / 5)) ≤ #Qv + loss1 ∧
        ∀ j ∈ Qv, v + 6 * k + j ∈ Rset hk hn z m v ∧ v + 7 * k + j ∈ Rset hk hn z m v) := by
    intro v
    by_cases hv : v + 8 * k ≤ m + 1 ∧ isGood hk hn z (natToFin v)
    · obtain ⟨Qv, h1, h2, h3⟩ := exists_Qv_six_seven hk hk_large hn hn5 z hm_n hz_sparse hB1_ub hv.1 hv.2
      exact ⟨Qv, Or.inr ⟨h1, hloss1_eq ▸ h2, h3⟩⟩
    · exact ⟨∅, Or.inl hv⟩
  choose Qv hQv_or using hex_Qv
  have hQv : ∀ v : ℕ, (v + 8 * k ≤ m + 1 ∧ isGood hk hn z (natToFin v)) →
      Qv v ⊆ Qset k z v (k / 5) ∧
      #(Qset k z v (k / 5)) ≤ #(Qv v) + loss1 ∧
      ∀ j ∈ Qv v, v + 6 * k + j ∈ Rset hk hn z m v ∧ v + 7 * k + j ∈ Rset hk hn z m v :=
    fun v hv => (hQv_or v).resolve_left fun hnot => hnot hv
  have h0_ok : 0 + 8 * k ≤ m + 1 ∧ isGood hk hn z (natToFin 0) := by
    refine ⟨by omega, ?_⟩
    simpa [natToFin_zero] using hz0
  obtain ⟨hQ0_sub, hQ0_card, hQ0_R⟩ := hQv 0 h0_ok
  let Q0_full := Qset k z 0 (k / 5)
  let Q7_full := Qset k z (7 * k) (9 * k / 20)
  let S_nat : Finset (ℕ × ℕ) := (Qv 0).biUnion (fun a =>
    ((Qv (a + 6 * k) ∪ Qv (a + 7 * k)) ∩ Q7_full).image (fun b => (a, b)))
  have hS_sub : S_nat ⊆ Q0_full ×ˢ Q7_full := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨a, ha, hp'⟩
    rcases mem_image.mp hp' with ⟨b, hb, rfl⟩
    exact mem_product.mpr ⟨hQ0_sub ha, (mem_inter.mp hb).2⟩
  have hS_sum_R0 : ∀ p ∈ S_nat, p.1 + p.2 + 13 * k ∈ Rset hk hn z m 0 := by
    intro ⟨a, b⟩ hp
    rcases mem_biUnion.mp hp with ⟨a', ha', hp'⟩
    rcases mem_image.mp hp' with ⟨b', hb', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    obtain ⟨ha6_R0, ha7_R0⟩ := hQ0_R a' ha'
    rw [zero_add, Nat.add_comm (6 * k) a'] at ha6_R0
    rw [zero_add, Nat.add_comm (7 * k) a'] at ha7_R0
    have ha_lt : a' < k := mem_range.mp (Qset_subset_range (by omega) z 0 (k / 5) (hQ0_sub ha'))
    rcases mem_union.mp (mem_inter.mp hb').1 with hb6 | hb7
    · have hg6 : isGood hk hn z (natToFin (a' + 6 * k)) := by
        have hmem := ha6_R0; rw [Rset, mem_filter] at hmem; exact hmem.2.2
      have ha6_ok : (a' + 6 * k) + 8 * k ≤ m + 1 ∧ isGood hk hn z (natToFin (a' + 6 * k)) :=
        ⟨by omega, hg6⟩
      have hb_R := ((hQv (a' + 6 * k) ha6_ok).2.2 b' hb6).2
      have heq_sum : (a' + 6 * k) + 7 * k + b' = a' + b' + 13 * k := by omega
      rw [heq_sum] at hb_R
      exact Rset_trans hk hn z hm_n ha6_R0 hb_R
    · have hg7 : isGood hk hn z (natToFin (a' + 7 * k)) := by
        have hmem := ha7_R0; rw [Rset, mem_filter] at hmem; exact hmem.2.2
      have ha7_ok : (a' + 7 * k) + 8 * k ≤ m + 1 ∧ isGood hk hn z (natToFin (a' + 7 * k)) :=
        ⟨by omega, hg7⟩
      have hb_R := ((hQv (a' + 7 * k) ha7_ok).2.2 b' hb7).1
      have heq_sum : (a' + 7 * k) + 6 * k + b' = a' + b' + 13 * k := by omega
      rw [heq_sum] at hb_R
      exact Rset_trans hk hn z hm_n ha7_R0 hb_R
  -- Lower bound #S_nat
  have hSnat_loss : #(Q0_full ×ˢ Q7_full) - #S_nat ≤ 3 * loss1 * k := by
    have hfiber_lb : ∀ a ∈ Qv 0,
        #Q7_full ≤ #((Qv (a + 6 * k) ∪ Qv (a + 7 * k)) ∩ Q7_full) + 2 * loss1 := by
      intro a ha
      obtain ⟨ha6_R0, ha7_R0⟩ := hQ0_R a ha
      rw [zero_add, Nat.add_comm (6 * k) a] at ha6_R0
      rw [zero_add, Nat.add_comm (7 * k) a] at ha7_R0
      have ha_lt : a < k := mem_range.mp (Qset_subset_range (by omega) z 0 (k / 5) (hQ0_sub ha))
      have hg6 : isGood hk hn z (natToFin (a + 6 * k)) := by
        have hmem := ha6_R0; rw [Rset, mem_filter] at hmem; exact hmem.2.2
      have hg7 : isGood hk hn z (natToFin (a + 7 * k)) := by
        have hmem := ha7_R0; rw [Rset, mem_filter] at hmem; exact hmem.2.2
      obtain ⟨hsub6, hcard6, _⟩ := hQv (a + 6 * k) ⟨by omega, hg6⟩
      obtain ⟨hsub7, hcard7, _⟩ := hQv (a + 7 * k) ⟨by omega, hg7⟩
      have hcov7 := Qset_sevenK_subset hk_large z ha_lt
      have hQ7_sub_union : Q7_full ⊆
          ((Qv (a + 6 * k) ∪ Qv (a + 7 * k)) ∩ Q7_full) ∪
          (Qset k z (a + 6 * k) (k / 5) \ Qv (a + 6 * k)) ∪
          (Qset k z (a + 7 * k) (k / 5) \ Qv (a + 7 * k)) := by
        intro b hb
        by_cases hb_in : b ∈ Qv (a + 6 * k) ∪ Qv (a + 7 * k)
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hb_in, hb⟩))
        · simp only [mem_union, not_or] at hb_in
          rcases mem_union.mp (hcov7 hb) with h6 | h7
          · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨h6, hb_in.1⟩))
          · exact mem_union_right _ (mem_sdiff.mpr ⟨h7, hb_in.2⟩)
      have hsd6 := card_sdiff_add_card_eq_card hsub6
      have hsd7 := card_sdiff_add_card_eq_card hsub7
      have hun1 := (card_le_card hQ7_sub_union).trans (card_union_le _ _)
      have hun2 := card_union_le ((Qv (a + 6 * k) ∪ Qv (a + 7 * k)) ∩ Q7_full)
        (Qset k z (a + 6 * k) (k / 5) \ Qv (a + 6 * k))
      linarith only [hun1, hun2, hsd6, hsd7, hcard6, hcard7]
    have hS_eq_sum : #S_nat = ∑ a ∈ Qv 0, #((Qv (a + 6 * k) ∪ Qv (a + 7 * k)) ∩ Q7_full) := by
      dsimp only [S_nat]
      rw [card_biUnion]
      · refine sum_congr rfl fun a _ => ?_
        exact card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro a₁ _ a₂ _ hne
        rw [Function.onFun, disjoint_left]
        intro p hp1 hp2
        rcases mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hQ0_le_k : #Q0_full ≤ k :=
      (card_le_card (Qset_subset_range (by omega) z 0 (k / 5))).trans (by simp)
    have hQ7_le_k : #Q7_full ≤ k :=
      (card_le_card (Qset_subset_range (by omega) z (7 * k) (9 * k / 20))).trans (by simp)
    have hsum_add : #S_nat + #(Qv 0) * (2 * loss1) ≥ #(Qv 0) * #Q7_full := by
      calc #(Qv 0) * #Q7_full
        _ = ∑ _a ∈ Qv 0, #Q7_full := by simp
        _ ≤ ∑ a ∈ Qv 0, (#((Qv (a + 6 * k) ∪ Qv (a + 7 * k)) ∩ Q7_full) + 2 * loss1) :=
          sum_le_sum hfiber_lb
        _ = #S_nat + #(Qv 0) * (2 * loss1) := by rw [sum_add_distrib, ← hS_eq_sum]; simp
    have hQv0_le_k : #(Qv 0) ≤ k := (card_le_card hQ0_sub).trans hQ0_le_k
    have hprod_card : #(Q0_full ×ˢ Q7_full) = #Q0_full * #Q7_full := card_product _ _
    have hm1 : (#Q0_full - #(Qv 0)) * #Q7_full ≤ loss1 * k := by
      have hd : #Q0_full - #(Qv 0) ≤ loss1 := by
        dsimp only [Q0_full]; omega
      exact Nat.mul_le_mul hd hQ7_le_k
    have hm2 : #(Qv 0) * (2 * loss1) ≤ 2 * loss1 * k := by
      calc #(Qv 0) * (2 * loss1) = 2 * loss1 * #(Qv 0) := by ring
        _ ≤ 2 * loss1 * k := Nat.mul_le_mul_left _ hQv0_le_k
    have hsplit_q0 : #Q0_full * #Q7_full = (#Q0_full - #(Qv 0)) * #Q7_full + #(Qv 0) * #Q7_full := by
      have hle : #(Qv 0) ≤ #Q0_full := card_le_card hQ0_sub
      rw [← Nat.add_mul, Nat.sub_add_cancel hle]
    have hr3 : loss1 * k + 2 * loss1 * k = 3 * loss1 * k := by ring
    omega
  -- Push into ZMod k and invoke `sumset_growth_zmod`
  let A₀ : Finset (ZMod k) := Q0_full.image (fun j : ℕ => (j : ZMod k))
  let B₀ : Finset (ZMod k) := Q7_full.image (fun j : ℕ => (j : ZMod k))
  let pairCast (p : ℕ × ℕ) : ZMod k × ZMod k := ((p.1 : ZMod k), (p.2 : ZMod k))
  let S_zmod : Finset (ZMod k × ZMod k) := S_nat.image pairCast
  have hA₀_card : #A₀ = #Q0_full :=
    card_image_of_injOn (natCast_injOn_range_k.mono (Qset_subset_range (by omega) z 0 (k / 5)))
  have hB₀_card : #B₀ = #Q7_full :=
    card_image_of_injOn (natCast_injOn_range_k.mono (Qset_subset_range (by omega) z (7 * k) (9 * k / 20)))
  have hSzmod_card : #S_zmod = #S_nat := by
    refine card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
    rw [mem_coe] at hp₁ hp₂
    have hp₁' := mem_product.mp (hS_sub hp₁)
    have hp₂' := mem_product.mp (hS_sub hp₂)
    have h1 := natCast_injOn_range_k
      (Qset_subset_range (by omega) z 0 (k / 5) hp₁'.1)
      (Qset_subset_range (by omega) z 0 (k / 5) hp₂'.1)
      (Prod.mk.inj heq).1
    have h2 := natCast_injOn_range_k
      (Qset_subset_range (by omega) z (7 * k) (9 * k / 20) hp₁'.2)
      (Qset_subset_range (by omega) z (7 * k) (9 * k / 20) hp₂'.2)
      (Prod.mk.inj heq).2
    exact Prod.ext h1 h2
  have hSzmod_sub : S_zmod ⊆ A₀ ×ˢ B₀ := by
    intro q hq
    rcases mem_image.mp hq with ⟨p, hp, rfl⟩
    have hp' := mem_product.mp (hS_sub hp)
    exact mem_product.mpr ⟨mem_image_of_mem _ hp'.1, mem_image_of_mem _ hp'.2⟩
  have hA₀_anti : ∀ x : ZMod k, x ∈ A₀ ∨ -x ∈ A₀ := by
    refine Qset_image_antisymm hk z 0 (k / 5) ?_
    obtain ⟨q5, hq5⟩ : ∃ q5, q5 = k / 5 := ⟨_, rfl⟩
    rw [← hq5]
    have : 5 * q5 ≤ k := hq5 ▸ Nat.mul_div_le k 5
    omega
  have hB₀_anti : ∀ x : ZMod k, x ∈ B₀ ∨ -x ∈ B₀ := by
    refine Qset_image_antisymm hk z (7 * k) (9 * k / 20) ?_
    obtain ⟨q20, hq20⟩ : ∃ q20, q20 = 9 * k / 20 := ⟨_, rfl⟩
    rw [← hq20]
    have : 20 * q20 ≤ 9 * k := hq20 ▸ Nat.mul_div_le (9 * k) 20
    omega
  obtain ⟨b3, hb3_eq⟩ : ∃ b3, b3 = k / 400 := ⟨_, rfl⟩
  have hb3_ub : 400 * b3 ≤ k := hb3_eq ▸ Nat.mul_div_le k 400
  have hb3_lb : k ≤ 400 * (b3 + 1) := by
    have := hb3_eq ▸ Nat.lt_mul_div_succ k (by positivity : 0 < 400)
    linarith only [this]
  have hloss_le_b3 : #(A₀ ×ˢ B₀) - #S_zmod ≤ b3 ^ 2 := by
    rw [card_product, hA₀_card, hB₀_card, hSzmod_card, ← card_product]
    refine hSnat_loss.trans ?_
    have hB2_ub : 2 * 10 ^ 6 * (3 * k / (2 * 10 ^ 6)) ≤ 3 * k := Nat.mul_div_le (3 * k) (2 * 10 ^ 6)
    have hB1_k : 5 * 10 ^ 18 * B1 ≤ k :=
      (Nat.mul_le_mul_left (5 * 10 ^ 18) hB1_ub).trans (Nat.mul_div_le k (5 * 10 ^ 18))
    have hloss1_ub : 10 ^ 6 * loss1 ≤ 2 * k := by
      have h0_B1 : 0 ≤ B1 := Nat.zero_le B1
      rw [hloss1_eq]
      linarith only [hB2_ub, hB1_k, h0_B1]
    have h1 : 10 ^ 6 * (3 * loss1 * k) ≤ 6 * k ^ 2 := by
      calc 10 ^ 6 * (3 * loss1 * k) = 3 * k * (10 ^ 6 * loss1) := by ring
        _ ≤ 3 * k * (2 * k) := Nat.mul_le_mul_left _ hloss1_ub
        _ = 6 * k ^ 2 := by ring
    have hb3_lb2 : k - 400 < 400 * b3 := by
      have hd := Nat.div_add_mod k 400
      rw [← hb3_eq] at hd
      have hm : k % 400 < 400 := Nat.mod_lt _ (by positivity)
      omega
    have hquad : 400 ^ 2 * (6 * k ^ 2) ≤ 10 ^ 6 * (k - 400) ^ 2 := by
      zify [show 400 ≤ k by omega]
      nlinarith only [hk_large]
    have h2 : (k - 400) ^ 2 ≤ (400 * b3) ^ 2 := Nat.pow_le_pow_left hb3_lb2.le 2
    have h3 : 400 ^ 2 * 10 ^ 6 * (3 * loss1 * k) ≤ 400 ^ 2 * 10 ^ 6 * b3 ^ 2 := by
      have hm := Nat.mul_le_mul_left (400 ^ 2) h1
      have hm2 := Nat.mul_le_mul_left (10 ^ 6) h2
      have hr : 10 ^ 6 * (400 * b3) ^ 2 = 400 ^ 2 * 10 ^ 6 * b3 ^ 2 := by ring
      have hr2 : 400 ^ 2 * (10 ^ 6 * (3 * loss1 * k)) = 400 ^ 2 * 10 ^ 6 * (3 * loss1 * k) := by ring
      linarith only [hm, hm2, hquad, hr, hr2]
    linarith only [h3]
  let Im := S_zmod.image (fun q => q.1 + q.2)
  have hIm_large : 508 * k ≤ 1000 * #Im :=
    sumset_growth_zmod (by omega) A₀ B₀ hA₀_anti hB₀_anti S_zmod hSzmod_sub b3 hb3_ub hb3_lb hloss_le_b3
  -- Mod-k lift from Im ⊆ ZMod k directly into Ico (16*k) (17*k)
  have hIm_neg16 : ∀ z_bar ∈ Im, intSum z 0 (z_bar.val + 16 * k) < 0 := by
    intro z_bar hz_bar
    rcases mem_image.mp hz_bar with ⟨_, hp_zmod, rfl⟩
    rcases mem_image.mp hp_zmod with ⟨⟨a, b⟩, habS, rfl⟩
    have hab_R0 := hS_sum_R0 (a, b) habS
    have hab_prod := mem_product.mp (hS_sub habS)
    have ha_lt : a < k := mem_range.mp (Qset_subset_range (by omega) z 0 (k / 5) hab_prod.1)
    have hb_lt : b < k := mem_range.mp (Qset_subset_range (by omega) z (7 * k) (9 * k / 20) hab_prod.2)
    have hval_eq : ((a : ZMod k) + (b : ZMod k)).val = (a + b) % k := by
      rw [← Nat.cast_add, ZMod.val_natCast]
    dsimp only [pairCast]
    rw [hval_eq]
    simp only [Rset, mem_filter, Nat.sub_zero, natToFin_zero] at hab_R0
    rcases hab_R0 with ⟨_, hsum13, hg13⟩
    by_cases hab_k : a + b < k
    · rw [Nat.mod_eq_of_lt hab_k]
      have h3k := (good_intSum_neg_234 hk hk_large hn hn5 z (natToFin (a + b + 13 * k)) hg13).2.1
      have hlen : a + b + 16 * k = (a + b + 13 * k) + 3 * k := by omega
      rw [hlen, intSum_add z 0 (by omega), zero_add]
      linarith only [hsum13, h3k]
    · have hmod_sub : (a + b) % k = a + b - k := by
        conv_lhs => rw [show a + b = (a + b - k) + k by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod_sub]
      have h2k := (good_intSum_neg_234 hk hk_large hn hn5 z (natToFin (a + b + 13 * k)) hg13).1
      have hlen : a + b - k + 16 * k = (a + b + 13 * k) + 2 * k := by omega
      rw [hlen, intSum_add z 0 (by omega), zero_add]
      linarith only [hsum13, h2k]
  let Im_nat := Im.image (fun z_bar : ZMod k => z_bar.val + 16 * k)
  have hIm_nat_card : #Im_nat = #Im :=
    card_image_of_injective _ (fun _ _ h => ZMod.val_injective k (Nat.add_right_cancel h))
  have hIm_nat_sub : Im_nat ⊆
      (Rset hk hn z m 0 ∩ Ico (16 * k) (17 * k)) ∪
      (Ico (16 * k) (17 * k)).filter (fun p => isBad hk hn z (natToFin p)) := by
    intro p hp
    rcases mem_image.mp hp with ⟨z_bar, hz_bar, rfl⟩
    have hc_lt : z_bar.val < k := ZMod.val_lt z_bar
    have hp_ico : z_bar.val + 16 * k ∈ Ico (16 * k) (17 * k) := mem_Ico.mpr ⟨by omega, by omega⟩
    by_cases hgood : isGood hk hn z (natToFin (z_bar.val + 16 * k))
    · refine mem_union_left _ (mem_inter.mpr ⟨?_, hp_ico⟩)
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_, hgood⟩
      simpa [natToFin_zero] using hIm_neg16 z_bar hz_bar
    · exact mem_union_right _ (mem_filter.mpr ⟨hp_ico, not_not.mp hgood⟩)
  have hbad16 := hz_sparse (16 * k) (by omega)
  rw [show 16 * k + k = 17 * k by omega] at hbad16
  have hun := (card_le_card hIm_nat_sub).trans (card_union_le _ _)
  rw [hIm_nat_card] at hun
  linarith only [hIm_large, hun, hbad16]

/-- Claim 4.2 (`transverse`): any interval `cycInt a₀ (m + 1)` of length between `40 * k`
and `(4 * 10 ^ 15 + 40) * k` with good endpoints and `B1`-sparse length-`k` subintervals
has strictly negative sum. -/
theorem claim_transverse {n k : ℕ} [NeZero n]
    (hk : 2 ≤ k)
    (hk_large : 10 ^ 45 < k)
    (hn : 2 * k ≤ n)
    (hn_large : (4 * 10 ^ 15 + 50) * k ≤ n)
    (x : Fin n → ℝ)
    (a₀ : Fin n) {m : ℕ}
    (hm_lb : 40 * k ≤ m + 1)
    (hm_ub : m + 1 ≤ (4 * 10 ^ 15 + 40) * k)
    (hgood_left : isGood hk hn x a₀)
    (hgood_right : isGood hk hn x (a₀ + natToFin m))
    (hsparse : ∀ u : ℕ, u + k ≤ m + 1 →
      #((cycInt (a₀ + natToFin u) k).filter (fun w => isBad hk hn x w)) ≤
        k / (5 * 10 ^ 18)) :
    intSum x a₀ (m + 1) < 0 := by
  have hn5 : 5 * k ≤ n := by linarith only [hn_large]
  have hm_n : m + 1 ≤ n := by linarith only [hm_ub, hn_large]
  obtain ⟨B1, hB1_eq⟩ : ∃ B1, B1 = k / (5 * 10 ^ 18) := ⟨_, rfl⟩
  -- Shift a₀ to 0
  let x' : Fin n → ℝ := fun w => x (a₀ + w)
  have hx'0 : isGood hk hn x' 0 := by
    rw [← isGood_shift hk hn x a₀ 0, add_zero]
    exact hgood_left
  have hx'm : isGood hk hn x' (natToFin m) := by
    rw [← isGood_shift hk hn x a₀ (natToFin m)]
    exact hgood_right
  have hx'_sparse : ∀ u : ℕ, u + k ≤ m + 1 →
      #((Ico u (u + k)).filter (fun p => isBad hk hn x' (natToFin p))) ≤ B1 := by
    intro u hu
    let S_src := (Ico u (u + k)).filter (fun p => isBad hk hn x' (natToFin p))
    let S_dst := (cycInt (a₀ + natToFin u) k).filter (fun w => isBad hk hn x w)
    have hmaps : Set.MapsTo (fun p => a₀ + natToFin p) S_src S_dst := by
      intro p hp
      rw [mem_coe] at hp ⊢
      rcases mem_filter.mp hp with ⟨hp_ico, hp_bad⟩
      have hpI := mem_Ico.mp hp_ico
      refine mem_filter.mpr ⟨?_, (isBad_shift hk hn x a₀ (natToFin p)).mpr hp_bad⟩
      simp only [cycInt, mem_image, mem_range]
      refine ⟨p - u, by omega, ?_⟩
      rw [add_assoc, ← natToFin_add, show u + (p - u) = p by omega]
    have hinj : Set.InjOn (fun p => a₀ + natToFin p) S_src := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [mem_coe] at hp₁ hp₂
      have h1 := mem_Ico.mp (mem_filter.mp hp₁).1
      have h2 := mem_Ico.mp (mem_filter.mp hp₂).1
      have hv := congrArg Fin.val (add_left_cancel heq)
      simp only [val_natToFin, Nat.mod_eq_of_lt (by omega : p₁ < n),
        Nat.mod_eq_of_lt (by omega : p₂ < n)] at hv
      exact hv
    exact (card_le_card_of_injOn _ hmaps hinj).trans (hB1_eq ▸ hsparse u hu)
  -- Reflected function y(w) = x' (natToFin m - w)
  let y : Fin n → ℝ := fun w => x' (natToFin m - w)
  have hy0 : isGood hk hn y 0 := by
    have := (isGood_refl hk hn x' (natToFin m) (natToFin m)).mpr hx'm
    rwa [sub_self] at this
  have hy_sparse : ∀ u : ℕ, u + k ≤ m + 1 →
      #((Ico u (u + k)).filter (fun p => isBad hk hn y (natToFin p))) ≤ B1 := by
    intro u hu
    let u' := m + 1 - (u + k)
    have hu' : u' + k ≤ m + 1 := by omega
    let S_src := (Ico u (u + k)).filter (fun p => isBad hk hn y (natToFin p))
    let S_dst := (Ico u' (u' + k)).filter (fun p => isBad hk hn x' (natToFin p))
    have hmaps : Set.MapsTo (fun p => m - p) S_src S_dst := by
      intro p hp
      rw [mem_coe] at hp ⊢
      rcases mem_filter.mp hp with ⟨hp_ico, hp_bad⟩
      have hpI := mem_Ico.mp hp_ico
      dsimp only
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      have hsub_fin : (natToFin m : Fin n) - natToFin (m - p) = natToFin p := by
        rw [sub_eq_iff_eq_add, ← natToFin_add, show p + (m - p) = m by omega]
      have hy_bad : isBad hk hn y (natToFin m - natToFin (m - p)) := by
        rwa [hsub_fin]
      exact (isBad_refl hk hn x' (natToFin m) (natToFin (m - p))).mp hy_bad
    have hinj : Set.InjOn (fun p => m - p) S_src := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [mem_coe] at hp₁ hp₂
      have h1 := mem_Ico.mp (mem_filter.mp hp₁).1
      have h2 := mem_Ico.mp (mem_filter.mp hp₂).1
      dsimp only at heq
      omega
    exact (card_le_card_of_injOn _ hmaps hinj).trans (hx'_sparse u' hu')
  -- Apply forward_R0_density to x' (propagated to W) and to y (at [16k, 17k))
  have hfwd_x := forward_R0_density hk hk_large hn hn5 x' hm_lb hm_n hx'0 hx'_sparse hB1_eq.le
  have hfwd_y := forward_R0_density hk hk_large hn hn5 y hm_lb hm_n hy0 hy_sparse hB1_eq.le
  let v₀ := m + 2 - 17 * k
  let W := Ico v₀ (v₀ + k)
  have hprop_x := propagate_R0_window hk hk_large hn hn5 x' hm_n hx'_sparse
    (v₀ := v₀) (by omega) (by omega)
  obtain ⟨qv, hqv_eq⟩ : ∃ qv, qv = (v₀ - 16 * k) / k := ⟨_, rfl⟩
  rw [← hqv_eq] at hprop_x
  have hloss_x_small : 1000 * (B1 + (qv + 1) * B1) < 2 * k := by
    have hq_ub : qv ≤ 4 * 10 ^ 15 + 40 := by
      have h1 : v₀ - 16 * k ≤ k * (4 * 10 ^ 15 + 40) := by
        have hr : k * (4 * 10 ^ 15 + 40) = (4 * 10 ^ 15 + 40) * k := by ring
        dsimp only [v₀]
        omega
      rw [hqv_eq]
      exact Nat.div_le_of_le_mul h1
    have hB1_k : 5 * 10 ^ 18 * B1 ≤ k := hB1_eq ▸ Nat.mul_div_le k (5 * 10 ^ 18)
    have hsum_coeff : 1000 * (B1 + (qv + 1) * B1) ≤ 5 * 10 ^ 18 * B1 := by
      have h0_B1 : 0 ≤ B1 := Nat.zero_le B1
      nlinarith only [hq_ub, h0_B1]
    linarith only [hsum_coeff, hB1_k, hk_large]
  have hA_gt_half : k < 2 * #(Rset hk hn x' m 0 ∩ W) := by
    dsimp only [W]
    linarith only [hfwd_x, hprop_x, hloss_x_small]
  let B_W := (Rset hk hn y m 0 ∩ Ico (16 * k) (17 * k)).image (fun u' => m + 1 - u')
  have hBW_sub : B_W ⊆ W := by
    intro w hw
    rcases mem_image.mp hw with ⟨u', hu', rfl⟩
    have hu'I := mem_Ico.mp (mem_inter.mp hu').2
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hBW_card : #B_W = #(Rset hk hn y m 0 ∩ Ico (16 * k) (17 * k)) := by
    refine card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq => ?_
    rw [mem_coe, mem_inter] at hu₁ hu₂
    have h1 := mem_Ico.mp hu₁.2
    have h2 := mem_Ico.mp hu₂.2
    omega
  have hBW_gt_half : k < 2 * #B_W := by
    have hB1_k : 5 * 10 ^ 18 * B1 ≤ k := hB1_eq ▸ Nat.mul_div_le k (5 * 10 ^ 18)
    have h0_B1 : 0 ≤ B1 := Nat.zero_le B1
    rw [hBW_card]
    linarith only [hfwd_y, hB1_k, hk_large, h0_B1]
  have hW_card : #W = k := by simp [W]
  have hinter_pos : 0 < #((Rset hk hn x' m 0 ∩ W) ∩ B_W) := by
    have hsub_u : (Rset hk hn x' m 0 ∩ W) ∪ B_W ⊆ W :=
      union_subset inter_subset_right hBW_sub
    have h1 := card_inter_add_card_union (Rset hk hn x' m 0 ∩ W) B_W
    have h2 := card_le_card hsub_u
    linarith only [h1, h2, hW_card, hA_gt_half, hBW_gt_half]
  obtain ⟨w, hw⟩ := card_pos.mp hinter_pos
  rcases mem_inter.mp hw with ⟨hwA, hwB⟩
  have hwRx : w ∈ Rset hk hn x' m 0 := (mem_inter.mp hwA).1
  have hwW := mem_Ico.mp (mem_inter.mp hwA).2
  have hsum_left : intSum x' 0 w < 0 := by
    rw [Rset, mem_filter] at hwRx
    simpa [natToFin_zero] using hwRx.2.1
  rcases mem_image.mp hwB with ⟨u', hu', rfl⟩
  have hu'Ry : u' ∈ Rset hk hn y m 0 := (mem_inter.mp hu').1
  have hu'I := mem_Ico.mp (mem_inter.mp hu').2
  have hsum_y : intSum y 0 u' < 0 := by
    rw [Rset, mem_filter] at hu'Ry
    simpa [natToFin_zero] using hu'Ry.2.1
  have hy_eq_right : intSum y 0 u' = intSum x' (natToFin (m + 1 - u')) u' := by
    dsimp only [y]
    rw [intSum_refl x' (natToFin m) 0 (by omega : 1 ≤ u'), zero_add]
    congr 1
    rw [sub_eq_iff_eq_add, ← natToFin_add]
    congr 1
    omega
  rw [hy_eq_right] at hsum_y
  have htotal_x' : intSum x' 0 (m + 1) < 0 := by
    have hsplit : m + 1 = (m + 1 - u') + u' := by omega
    rw [hsplit, intSum_add x' 0 (by omega), zero_add]
    linarith only [hsum_left, hsum_y]
  have hsh := intSum_shift x a₀ 0 (m + 1)
  rw [add_zero] at hsh
  rwa [← hsh]

end PokrovskiyTransverse
