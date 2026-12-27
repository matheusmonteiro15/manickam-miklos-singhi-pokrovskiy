module

public import Pokrovskiy.Averaging
public import Pokrovskiy.Hypergraph
public import Pokrovskiy.Cover
public import Pokrovskiy.Transverse

/-!
# Assembly of the linear bound

Combines the cover and transverse claims to prove the sparse hypergraph bound
`H2`, hence Pokrovskiy's linear bound for the Manickam–Miklós–Singhi conjecture.
-/

@[expose] public section

namespace PokrovskiyMain
open Finset PokrovskiyHypergraph PokrovskiyCover PokrovskiyTransverse

open Classical

lemma cycInt_univ {n : ℕ} [NeZero n] (u : Fin n) : cycInt u n = univ :=
  eq_univ_of_card _ (by rw [card_cycInt u le_rfl, Fintype.card_fin])

lemma intSum_univ {n : ℕ} [NeZero n] (x : Fin n → ℝ) (u : Fin n) :
    intSum x u n = ∑ v : Fin n, x v := by
  unfold intSum
  rw [cycInt_univ]

lemma nat_split_three {W u k : ℕ} (h : u + k ≤ W) : W = u + (k + (W - u - k)) := by
  omega

theorem prove_H2 :
    OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_variants_pokrovskiy_R1.H2 := by
  intro n k hk hn_lb hn_ub hn x hx_zero
  dsimp only
  have hk_large : 10 ^ 45 < k := by nlinarith only [hn_lb, hn_ub, hk]
  have hn_pos : 0 < n := by linarith only [hk, hn]
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  suffices h_goal : k * (k - 1) ^ 2 ≤ #(nonnegEdges hn x) by
    refine Nat.le_trans h_goal (Nat.le_of_eq (congrArg Finset.card ?_))
    unfold nonnegEdges
    let p : Idx n k → Prop := fun e => 0 ≤ edgeSum hn x e
    change @Finset.filter (Idx n k) p _ univ = @Finset.filter (Idx n k) p _ univ
    exact congrArg (fun inst => @Finset.filter (Idx n k) p inst univ) (Subsingleton.elim _ _)
  by_contra h_lt
  have h_lt' : #(nonnegEdges hn x) < k * (k - 1) ^ 2 := not_le.mp h_lt
  obtain ⟨W_len, hW_eq⟩ : ∃ W_len, W_len = (4 * 10 ^ 15 + 40) * k := ⟨_, rfl⟩
  obtain ⟨B1, hB1_eq⟩ : ∃ B1, B1 = k / (5 * 10 ^ 18) := ⟨_, rfl⟩
  let isSparse (a₀ : Fin n) : Prop :=
    ∀ u : ℕ, u + k ≤ W_len →
      #((cycInt (a₀ + natToFin u) k).filter (fun w => isBad hk hn x w)) ≤ B1
  by_cases hex_sparse : ∃ a₀ : Fin n, isSparse a₀
  · -- Case 2: a sparse interval of length W_len exists; apply cover + transverse
    rcases hex_sparse with ⟨a₀, ha₀_sparse⟩
    let c₀ : Fin n := a₀ + natToFin W_len
    let L_c : ℕ := n - W_len
    have hW_lt_n : W_len < n := by
      rw [hW_eq]
      linarith only [hn_lb, hk]
    have hWLc : W_len + L_c = n := Nat.add_sub_of_le hW_lt_n.le
    have hLc_pos : 1 ≤ L_c := by linarith only [hW_lt_n, hWLc]
    have hLc_ub : L_c + (4 * 10 ^ 15 + 20) * k ≤ n := by
      have hr : (4 * 10 ^ 15 + 40) * k = (4 * 10 ^ 15 + 20) * k + 20 * k := by ring
      linarith only [hWLc, hW_eq, hr, hk]
    obtain ⟨j₀, L_J, _hLJ_pos, hLJ_ub, hsub_cov, hg_left_cov, hg_right_cov, hsum_J_neg⟩ :=
      claim_cover hk_large hn x h_lt' c₀ hLc_pos hLc_ub
    have hLJ_le_n40 : L_J + 40 * k ≤ n := by
      have hr : (4 * 10 ^ 15 + 40) * k = 4 * 10 ^ 15 * k + 40 * k := by ring
      linarith only [hLJ_ub, hWLc, hW_eq, hr]
    let b₀ : Fin n := j₀ + natToFin L_J
    let L_K : ℕ := n - L_J
    let m_K : ℕ := L_K - 1
    have hLJ_le_n : L_J ≤ n := by linarith only [hLJ_le_n40, hk]
    have hJLK : L_J + L_K = n := Nat.add_sub_of_le hLJ_le_n
    have hLK_ge : 40 * k ≤ L_K := by linarith only [hLJ_le_n40, hJLK]
    have hLK_pos : 1 ≤ L_K := by linarith only [hLK_ge, hk]
    have hmK_eq : m_K + 1 = L_K := Nat.sub_add_cancel hLK_pos
    have hLc_le_LJ : L_c ≤ L_J := by
      have hc1 := card_cycInt c₀ (by linarith only [hWLc] : L_c ≤ n)
      have hc2 := card_cycInt j₀ hLJ_le_n
      have hle := card_le_card hsub_cov
      linarith only [hc1, hc2, hle]
    have hmK_ub : m_K + 1 ≤ (4 * 10 ^ 15 + 40) * k := by
      linarith only [hmK_eq, hLc_le_LJ, hWLc, hJLK, hW_eq]
    -- Complement inclusion: cycInt b₀ L_K ⊆ cycInt a₀ W_len
    have hpart_a₀ : cycInt a₀ W_len ∪ cycInt c₀ L_c = univ := by
      rw [← cycInt_add a₀ W_len L_c, hWLc, cycInt_univ]
    have hdisj_a₀ : Disjoint (cycInt a₀ W_len) (cycInt c₀ L_c) :=
      disjoint_cycInt_add a₀ hWLc.le
    have hpart_j₀ : cycInt j₀ L_J ∪ cycInt b₀ L_K = univ := by
      rw [← cycInt_add j₀ L_J L_K, hJLK, cycInt_univ]
    have hdisj_j₀ : Disjoint (cycInt j₀ L_J) (cycInt b₀ L_K) :=
      disjoint_cycInt_add j₀ hJLK.le
    have hsub_K_W : cycInt b₀ L_K ⊆ cycInt a₀ W_len := by
      intro w hw
      have hw_not_J : w ∉ cycInt j₀ L_J := disjoint_right.mp hdisj_j₀ hw
      have hw_not_c : w ∉ cycInt c₀ L_c := fun hc => hw_not_J (hsub_cov hc)
      have hw_u : w ∈ cycInt a₀ W_len ∪ cycInt c₀ L_c := by rw [hpart_a₀]; exact mem_univ w
      exact (mem_union.mp hw_u).resolve_right hw_not_c
    -- Find offset d₀ < W_len with b₀ = a₀ + natToFin d₀ and d₀ + L_K ≤ W_len
    have hb₀_in_K : b₀ ∈ cycInt b₀ L_K := by
      simp only [cycInt, mem_image, mem_range]
      exact ⟨0, hLK_pos, by simp [natToFin_zero]⟩
    obtain ⟨d₀, hd₀_lt, hb₀_eq⟩ := by
      simpa only [cycInt, mem_image, mem_range] using hsub_K_W hb₀_in_K
    have hd₀_LK_le : d₀ + L_K ≤ W_len := by
      by_contra hgt
      have hgt' : W_len < d₀ + L_K := not_le.mp hgt
      have hd₀_sub : d₀ + (W_len - d₀) = W_len := Nat.add_sub_of_le hd₀_lt.le
      have hdiff_lt : W_len - d₀ < L_K := by linarith only [hgt', hd₀_sub]
      have hc₀_in_K : c₀ ∈ cycInt b₀ L_K := by
        simp only [cycInt, mem_image, mem_range]
        refine ⟨W_len - d₀, hdiff_lt, ?_⟩
        rw [← hb₀_eq, add_assoc, ← natToFin_add, hd₀_sub]
      have hc₀_in_c : c₀ ∈ cycInt c₀ L_c := by
        simp only [cycInt, mem_image, mem_range]
        exact ⟨0, hLc_pos, by simp [natToFin_zero]⟩
      exact disjoint_left.mp hdisj_a₀ (hsub_K_W hc₀_in_K) hc₀_in_c
    have hK_sparse : ∀ u : ℕ, u + k ≤ m_K + 1 →
        #((cycInt (b₀ + natToFin u) k).filter (fun w => isBad hk hn x w)) ≤ B1 := by
      intro u hu
      have hb_u : b₀ + natToFin u = a₀ + natToFin (d₀ + u) := by
        rw [← hb₀_eq, add_assoc, ← natToFin_add]
      rw [hb_u]
      exact ha₀_sparse (d₀ + u) (by linarith only [hu, hmK_eq, hd₀_LK_le])
    have hg_K_right : isGood hk hn x (b₀ + natToFin m_K) := by
      have heq : b₀ + natToFin m_K = j₀ - natToFin 1 := by
        dsimp only [b₀]
        rw [add_assoc, ← natToFin_add, eq_sub_iff_add_eq, add_assoc, ← natToFin_add]
        have hsum_n : L_J + m_K + 1 = n := by linarith only [hmK_eq, hJLK]
        have hn0 : (natToFin n : Fin n) = 0 := by ext; simp
        rw [hsum_n, hn0, add_zero]
      rw [heq]
      exact hg_left_cov
    have hsum_K_neg : intSum x b₀ (m_K + 1) < 0 :=
      claim_transverse hk hk_large hn (by linarith only [hn_lb]) x b₀
        (by rw [hmK_eq]; exact hLK_ge) hmK_ub hg_right_cov hg_K_right
        (fun u hu => hB1_eq ▸ hK_sparse u hu)
    rw [hmK_eq] at hsum_K_neg
    have htotal := intSum_add x j₀ (L₁ := L_J) (L₂ := L_K) hJLK.le
    rw [hJLK, intSum_univ] at htotal
    change ∑ v, x v = intSum x j₀ L_J + intSum x b₀ L_K at htotal
    linarith only [htotal, hx_zero, hsum_J_neg, hsum_K_neg]
  · -- Case 1: every interval of length W_len has ≥ B1 + 1 bad vertices
    have hnot_sp : ∀ a₀ : Fin n, ∃ u, u + k ≤ W_len ∧
        B1 < #((cycInt (a₀ + natToFin u) k).filter (fun w => isBad hk hn x w)) := by
      intro a₀
      by_contra hall
      push Not at hall
      exact hex_sparse ⟨a₀, hall⟩
    obtain ⟨M, hM_eq⟩ : ∃ M, M = n / W_len := ⟨_, rfl⟩
    have hW_pos : 0 < W_len := by rw [hW_eq]; linarith only [hk]
    have hM_lb : 2 * 10 ^ 30 ≤ M := by
      have hdiv := hM_eq ▸ Nat.lt_mul_div_succ n hW_pos
      have hW_ub : W_len < 5 * 10 ^ 15 * k := by rw [hW_eq]; linarith only [hk_large]
      have h1 : 10 ^ 46 * k < (5 * 10 ^ 15 * k) * (M + 1) := by
        calc 10 ^ 46 * k ≤ n := hn_lb
          _ < W_len * (M + 1) := hdiv
          _ < (5 * 10 ^ 15 * k) * (M + 1) :=
            Nat.mul_lt_mul_of_pos_right hW_ub (Nat.succ_pos M)
      have hr : (5 * 10 ^ 15 * k) * (M + 1) = 5 * 10 ^ 15 * (M + 1) * k := by ring
      have hr2 : 10 ^ 46 * k = 5 * 10 ^ 15 * (2 * 10 ^ 30) * k := by ring
      rw [hr, hr2] at h1
      have h3 : 5 * 10 ^ 15 * (2 * 10 ^ 30) < 5 * 10 ^ 15 * (M + 1) :=
        Nat.lt_of_mul_lt_mul_right h1
      have h4 : 2 * 10 ^ 30 < M + 1 := by linarith only [h3]
      exact Nat.le_of_lt_succ h4
    let block (q : ℕ) : Finset (Fin n) := (cycInt (natToFin (q * W_len)) W_len).filter (isBad hk hn x)
    have hblock_ge : ∀ q ∈ range M, B1 + 1 ≤ #(block q) := by
      intro q _
      let v_q : Fin n := natToFin (q * W_len)
      obtain ⟨u, hu, hgt⟩ := hnot_sp v_q
      have hsub : cycInt (v_q + natToFin u) k ⊆ cycInt v_q W_len := by
        have hw_split := nat_split_three hu
        conv_rhs => rw [hw_split]
        rw [cycInt_add v_q u (k + (W_len - u - k)),
            cycInt_add (v_q + natToFin u) k (W_len - u - k)]
        intro w hw
        exact mem_union_right _ (mem_union_left _ hw)
      have hf_sub : (cycInt (v_q + natToFin u) k).filter (isBad hk hn x) ⊆ block q :=
        filter_subset_filter _ hsub
      exact (Nat.succ_le_of_lt hgt).trans (card_le_card hf_sub)
    have hMW : M * W_len ≤ n := by
      have h1 := hM_eq ▸ Nat.mul_div_le n W_len
      have hr : W_len * M = M * W_len := by ring
      linarith only [h1, hr]
    have hblock_disj : (range M : Set ℕ).PairwiseDisjoint block := by
      intro q₁ hq₁ q₂ hq₂ hne
      rw [mem_coe, mem_range] at hq₁ hq₂
      rw [Function.onFun, disjoint_left]
      intro w hw₁ hw₂
      have hc₁ := (mem_filter.mp hw₁).1
      have hc₂ := (mem_filter.mp hw₂).1
      simp only [cycInt, mem_image, mem_range] at hc₁ hc₂
      rcases hc₁ with ⟨d₁, hd₁, rfl⟩
      rcases hc₂ with ⟨d₂, hd₂, heq⟩
      rw [← natToFin_add, ← natToFin_add] at heq
      have hlt₁ : q₁ * W_len + d₁ < n := by
        have hm1 : (q₁ + 1) * W_len ≤ M * W_len := Nat.mul_le_mul_right W_len hq₁
        have hr1 : (q₁ + 1) * W_len = q₁ * W_len + W_len := by ring
        linarith only [hm1, hr1, hd₁, hMW]
      have hlt₂ : q₂ * W_len + d₂ < n := by
        have hm2 : (q₂ + 1) * W_len ≤ M * W_len := Nat.mul_le_mul_right W_len hq₂
        have hr2 : (q₂ + 1) * W_len = q₂ * W_len + W_len := by ring
        linarith only [hm2, hr2, hd₂, hMW]
      have hv := congrArg Fin.val heq
      simp only [val_natToFin, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hv
      have hr_c1 : q₁ * W_len = W_len * q₁ := by ring
      have hr_c2 : q₂ * W_len = W_len * q₂ := by ring
      have hv' : W_len * q₁ + d₁ = W_len * q₂ + d₂ := by linarith only [hv, hr_c1, hr_c2]
      exact hne (nat_mul_add_inj hd₁ hd₂ hv').1
    let V_bad := (range M).biUnion block
    have hVbad_card : M * (B1 + 1) ≤ #V_bad := by
      dsimp only [V_bad]
      rw [card_biUnion hblock_disj]
      calc M * (B1 + 1)
        _ = ∑ _q ∈ range M, (B1 + 1) := by simp
        _ ≤ ∑ q ∈ range M, #(block q) := sum_le_sum hblock_ge
    have hVbad_bad : ∀ v ∈ V_bad, isBad hk hn x v := by
      intro v hv
      rcases mem_biUnion.mp hv with ⟨q, _, hvq⟩
      exact (mem_filter.mp hvq).2
    have hU_ge := card_biUnion_badEdgesAt_ge hk hn x V_bad hVbad_bad
    have hU_le : #(V_bad.biUnion (badEdgesAt hk hn x)) ≤ #(nonnegEdges hn x) := by
      refine card_le_card fun e he => ?_
      rcases mem_biUnion.mp he with ⟨v, _, hev⟩
      exact badEdgesAt_subset_nonnegEdges hk hn x v hev
    have hVbad_k : 4 * 10 ^ 11 * k ≤ #V_bad := by
      have hB1_lb : k < 5 * 10 ^ 18 * (B1 + 1) :=
        hB1_eq ▸ Nat.lt_mul_div_succ k (by positivity : 0 < 5 * 10 ^ 18)
      have h1 : 2 * 10 ^ 30 * k ≤ 5 * 10 ^ 18 * (M * (B1 + 1)) := by
        calc 2 * 10 ^ 30 * k ≤ M * k := Nat.mul_le_mul_right k hM_lb
          _ ≤ M * (5 * 10 ^ 18 * (B1 + 1)) := Nat.mul_le_mul_left M hB1_lb.le
          _ = 5 * 10 ^ 18 * (M * (B1 + 1)) := by ring
      have h2 := Nat.mul_le_mul_left (5 * 10 ^ 18) hVbad_card
      linarith only [h1, h2]
    obtain ⟨B0, hB0_eq⟩ : ∃ B0, B0 = 3 * k ^ 2 / (2 * 10 ^ 9) := ⟨_, rfl⟩
    rw [← hB0_eq] at hU_ge
    have hB0_lb : k ^ 2 ≤ 10 ^ 9 * B0 := by
      have hd := Nat.div_add_mod (3 * k ^ 2) (2 * 10 ^ 9)
      rw [← hB0_eq] at hd
      have hm : 3 * k ^ 2 % (2 * 10 ^ 9) < 2 * 10 ^ 9 := Nat.mod_lt _ (by positivity)
      have hk_sq : 2 * 10 ^ 9 < k ^ 2 := by nlinarith only [hk_large]
      linarith only [hd, hm, hk_sq]
    have hprod_ge : 88 * (k * (k - 1) ^ 2) ≤ #V_bad * B0 := by
      have hk1_sq : (k - 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.sub_le k 1) 2
      have h1 : 400 * k ^ 3 ≤ #V_bad * B0 := by
        have hm := Nat.mul_le_mul hVbad_k hB0_lb
        have hr : (4 * 10 ^ 11 * k) * k ^ 2 = 10 ^ 9 * (400 * k ^ 3) := by ring
        have hr2 : #V_bad * (10 ^ 9 * B0) = 10 ^ 9 * (#V_bad * B0) := by ring
        rw [hr, hr2] at hm
        linarith only [hm]
      have h2 : 88 * (k * (k - 1) ^ 2) ≤ 88 * k ^ 3 := by
        have hm2 := Nat.mul_le_mul_left (88 * k) hk1_sq
        have hr1 : 88 * k * k ^ 2 = 88 * k ^ 3 := by ring
        have hr2 : 88 * k * (k - 1) ^ 2 = 88 * (k * (k - 1) ^ 2) := by ring
        linarith only [hm2, hr1, hr2]
      have hk3_0 : 0 ≤ k ^ 3 := Nat.zero_le _
      linarith only [h1, h2, hk3_0]
    have h88 : 88 * (k * (k - 1) ^ 2) ≤ 88 * #(nonnegEdges hn x) :=
      hprod_ge.trans (hU_ge.trans (Nat.mul_le_mul_left 88 hU_le))
    linarith only [h88, h_lt']

end PokrovskiyMain

theorem OMA.npokStep2 : OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_variants_pokrovskiy_R1.H2 :=
  PokrovskiyMain.prove_H2

end
