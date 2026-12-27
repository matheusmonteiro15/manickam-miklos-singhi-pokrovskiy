module

public import Pokrovskiy.Defs

/-!
# Additive-combinatorial core: Dyson transforms and sumset growth

Proves the cyclic restricted-sumset estimate used in the transverse claim.
-/

@[expose] public section

namespace PokrovskiyAddComb
open Finset
open scoped Pointwise Combinatorics.Additive

/- Basic representation counts and Dyson e-transform -/

def repCount {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) (z : G) : ℕ :=
  #{ab ∈ A ×ˢ B | ab.1 + ab.2 = z}

lemma repCount_eq_card_filter_left {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (z : G) :
    repCount A B z = #{a ∈ A | z - a ∈ B} := by
  unfold repCount
  refine card_nbij' (fun ab => ab.1) (fun a => (a, z - a)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [mem_coe, mem_filter, mem_product] at h ⊢
    exact ⟨h.1.1, by convert h.1.2 using 1; rw [← h.2]; abel_nf⟩
  · intro a h
    simp only [mem_coe, mem_filter, mem_product] at h ⊢
    exact ⟨⟨h.1, h.2⟩, by abel_nf⟩
  · rintro ⟨a, b⟩ h
    simp only [mem_coe, mem_filter, mem_product] at h
    ext <;> [rfl; (rw [← h.2]; abel_nf)]
  · intro a _; rfl

lemma repCount_le_card_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (z : G) :
    repCount A B z ≤ #B := by
  simpa [repCount, card_add_eq] using addConvolution_le_card_right (A := A) (B := B) (x := z)

lemma sum_repCount {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) :
    ∑ z : G, repCount A B z = #A * #B := by
  unfold repCount
  rw [← card_product, card_eq_sum_card_fiberwise (f := fun ab : G × G => ab.1 + ab.2)
    (t := univ) (fun _ _ => mem_univ _)]

def dysonA {G : Type*} [AddCommGroup G] [DecidableEq G] (e : G) (A B : Finset G) : Finset G :=
  A ∪ (e +ᵥ B)

def dysonB {G : Type*} [AddCommGroup G] [DecidableEq G] (e : G) (A B : Finset G) : Finset G :=
  B ∩ ((-e) +ᵥ A)

lemma dyson_card_sum {G : Type*} [AddCommGroup G] [DecidableEq G] (e : G) (A B : Finset G) :
    #(dysonA e A B) + #(dysonB e A B) = #A + #B := by
  simpa [dysonA, dysonB] using addDysonETransform.card e (A, B)

lemma dyson_repCount_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (e : G) (A B : Finset G) (z : G) :
    repCount (dysonA e A B) (dysonB e A B) z ≤ repCount A B z := by
  rw [repCount_eq_card_filter_left, repCount_eq_card_filter_left]
  let S := {a ∈ A | z - a ∈ B}
  let S' := {a ∈ dysonA e A B | z - a ∈ dysonB e A B}
  let f : G → G := fun a => if a ∈ A then a else z + e - a
  refine card_le_card_of_injOn f (s := S') (t := S) ?_ ?_
  · intro a ha
    rw [mem_coe] at ha ⊢
    simp only [S', dysonA, dysonB, mem_filter, mem_union, mem_inter, mem_vadd_finset,
      vadd_eq_add] at ha
    rcases ha with ⟨ha1, hb1, a', ha', heq⟩
    by_cases hA : a ∈ A
    · change (if a ∈ A then a else z + e - a) ∈ S
      rw [ite_eq_left hA]
      exact mem_filter.mpr ⟨hA, hb1⟩
    · change (if a ∈ A then a else z + e - a) ∈ S
      rw [ite_eq_right hA]
      rcases ha1.resolve_left hA with ⟨b, hb, rfl⟩
      have ha'_eq : z + e - (e + b) = a' := by
        calc z + e - (e + b) = (z - (e + b)) + e := by abel_nf
        _ = (-e + a') + e := by rw [← heq]
        _ = a' := by abel_nf
      refine mem_filter.mpr ⟨ha'_eq ▸ ha', ?_⟩
      convert hb using 1
      abel_nf
  · intro a₁ ha₁ a₂ ha₂ hfeq
    rw [mem_coe] at ha₁ ha₂
    simp only [S', dysonA, dysonB, mem_filter, mem_union, mem_inter, mem_vadd_finset,
      vadd_eq_add] at ha₁ ha₂
    by_cases h1 : a₁ ∈ A <;> by_cases h2 : a₂ ∈ A
    · simp only [f, h1, h2, ↓reduceIte] at hfeq
      exact hfeq
    · simp only [f, h1, h2, ↓reduceIte] at hfeq
      rcases ha₁.2.2 with ⟨a''', ha''', heq1⟩
      have ha2_eq : a₂ = a''' := by
        have : -e + a''' = z - (z + e - a₂) := by rw [← hfeq, heq1]
        calc a₂ = e + (z - (z + e - a₂)) := by abel_nf
        _ = e + (-e + a''') := by rw [← this]
        _ = a''' := by abel_nf
      exact (h2 (ha2_eq ▸ ha''')).elim
    · simp only [f, h1, h2, ↓reduceIte] at hfeq
      rcases ha₂.2.2 with ⟨a''', ha''', heq2⟩
      have ha1_eq : a₁ = a''' := by
        have : -e + a''' = z - (z + e - a₁) := by rw [hfeq, heq2]
        calc a₁ = e + (z - (z + e - a₁)) := by abel_nf
        _ = e + (-e + a''') := by rw [← this]
        _ = a''' := by abel_nf
      exact (h1 (ha1_eq ▸ ha''')).elim
    · simp only [f, h1, h2, ↓reduceIte] at hfeq
      calc a₁ = z + e - (z + e - a₁) := by abel_nf
      _ = z + e - (z + e - a₂) := by rw [hfeq]
      _ = a₂ := by abel_nf

lemma exists_dyson_minimal {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A₀ B₀ : Finset G) (t : ℕ) (ht : t ≤ #B₀) :
    ∃ A B : Finset G,
      A₀ ⊆ A ∧
      #A + #B = #A₀ + #B₀ ∧
      t ≤ #B ∧
      (∀ z : G, repCount A B z ≤ repCount A₀ B₀ z) ∧
      (∀ e : G, #(dysonB e A B) < #B → #(dysonB e A B) < t) := by
  suffices ∀ m : ℕ, ∀ A₀ B₀ : Finset G, #B₀ = m → t ≤ #B₀ →
      ∃ A B : Finset G,
        A₀ ⊆ A ∧
        #A + #B = #A₀ + #B₀ ∧
        t ≤ #B ∧
        (∀ z : G, repCount A B z ≤ repCount A₀ B₀ z) ∧
        (∀ e : G, #(dysonB e A B) < #B → #(dysonB e A B) < t) by
    exact this #B₀ A₀ B₀ rfl ht
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A₀ B₀ hm ht
    by_cases hex : ∃ e : G, t ≤ #(dysonB e A₀ B₀) ∧ #(dysonB e A₀ B₀) < #B₀
    · rcases hex with ⟨e, hge, hlt⟩
      rw [hm] at hlt
      obtain ⟨A, B, hsub, hsum, hBt, hrep, hmin⟩ :=
        ih #(dysonB e A₀ B₀) hlt (dysonA e A₀ B₀) (dysonB e A₀ B₀) rfl hge
      refine ⟨A, B, subset_union_left.trans hsub, ?_, hBt, ?_, hmin⟩
      · rw [hsum, dyson_card_sum]
      · intro z; exact (hrep z).trans (dyson_repCount_le e A₀ B₀ z)
    · refine ⟨A₀, B₀, Subset.rfl, rfl, ht, fun _ => le_rfl, ?_⟩
      intro e hlt
      by_contra hnot
      exact hex ⟨e, le_of_not_gt hnot, hlt⟩

private lemma mem_neg_of_neg_mem {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {x : G}
    (h : -x ∈ A) : x ∈ -A :=
  mem_neg.mpr ⟨-x, h, neg_neg x⟩

private lemma neg_mem_of_mem_neg {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {x : G}
    (h : x ∈ -A) : -x ∈ A := by
  rcases mem_neg.mp h with ⟨y, hy, rfl⟩
  simpa using hy

lemma addEnergy_eq_sum_dysonB_sq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) :
    E[A, B] = ∑ e : G, #(dysonB e A B) ^ 2 := by
  have hswap : E[A, B] = E[A, -B] := by
    unfold addEnergy
    refine card_nbij' (fun x => (x.1, (-x.2.2, -x.2.1)))
      (fun y => (y.1, (-y.2.2, -y.2.1))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ h
      simp only [mem_coe, mem_filter, mem_product] at h ⊢
      refine ⟨⟨h.1.1, ⟨mem_neg_of_neg_mem (by simpa using h.1.2.2),
        mem_neg_of_neg_mem (by simpa using h.1.2.1)⟩⟩, ?_⟩
      calc a₁ + -b₂ = a₁ + b₁ - b₁ - b₂ := by abel_nf
      _ = a₂ + b₂ - b₁ - b₂ := by rw [h.2]
      _ = a₂ + -b₁ := by abel_nf
    · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ h
      simp only [mem_coe, mem_filter, mem_product] at h ⊢
      refine ⟨⟨h.1.1, ⟨neg_mem_of_mem_neg h.1.2.2, neg_mem_of_mem_neg h.1.2.1⟩⟩, ?_⟩
      calc a₁ + -b₂ = a₁ + b₁ - b₁ - b₂ := by abel_nf
      _ = a₂ + b₂ - b₁ - b₂ := by rw [h.2]
      _ = a₂ + -b₁ := by abel_nf
    · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ _; simp
    · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ _; simp
  rw [hswap, addEnergy_eq_sum_sq]
  refine Fintype.sum_congr _ _ fun e => ?_
  congr 1
  unfold dysonB
  refine card_nbij' (fun ab => -ab.2) (fun b => (e + b, -b)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [mem_coe, mem_filter, mem_product, mem_inter, mem_vadd_finset, vadd_eq_add] at h ⊢
    refine ⟨neg_mem_of_mem_neg h.1.2, ⟨a, h.1.1, ?_⟩⟩
    rw [← h.2]; abel_nf
  · intro b h
    simp only [mem_coe, mem_inter, mem_vadd_finset, vadd_eq_add, mem_filter, mem_product] at h ⊢
    rcases h with ⟨hb, a, ha, heq⟩
    have ha_eq : e + b = a := by rw [← heq]; abel_nf
    exact ⟨⟨ha_eq ▸ ha, mem_neg_of_neg_mem (by simpa using hb)⟩, by abel_nf⟩
  · rintro ⟨a, b⟩ h
    simp only [mem_coe, mem_filter, mem_product] at h
    ext
    · dsimp; rw [← h.2]; abel_nf
    · simp
  · intro b _; simp

lemma sum_dysonB_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) :
    ∑ e : G, #(dysonB e A B) = #A * #B := by
  unfold dysonB
  have h1 : ∀ e : G, #(B ∩ ((-e) +ᵥ A)) = #{ab ∈ A ×ˢ B | ab.1 - ab.2 = e} := by
    intro e
    refine card_nbij' (fun b => (e + b, b)) (fun ab => ab.2) ?_ ?_ ?_ ?_
    · intro b h
      simp only [mem_coe, mem_inter, mem_vadd_finset, vadd_eq_add, mem_filter, mem_product] at h ⊢
      rcases h with ⟨hb, a, ha, heq⟩
      have : e + b = a := by rw [← heq]; abel_nf
      exact ⟨⟨this ▸ ha, hb⟩, by abel_nf⟩
    · rintro ⟨a, b⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_inter, mem_vadd_finset, vadd_eq_add] at h ⊢
      exact ⟨h.1.2, a, h.1.1, by rw [← h.2]; abel_nf⟩
    · intro b _; rfl
    · rintro ⟨a, b⟩ h
      simp only [mem_coe, mem_filter, mem_product] at h
      ext <;> [ (rw [← h.2]; abel_nf); rfl ]
  simp_rw [h1]
  rw [← card_product, card_eq_sum_card_fiberwise (f := fun ab : G × G => ab.1 - ab.2)
    (t := univ) (fun _ _ => mem_univ _)]

/- Asymmetric small-doubling subgroup closure on finsets -/

lemma card_inter_vadd_of_subset_sum {G : Type*} [AddCommGroup G] [DecidableEq G]
    (T' B' U' : Finset G) (hTU : T' + B' ⊆ U') {b₁ b₂ : G} (hb₁ : b₁ ∈ B') (hb₂ : b₂ ∈ B') :
    2 * #T' ≤ #(T' ∩ ((b₁ - b₂) +ᵥ T')) + #U' := by
  have hsub1 : (b₁ +ᵥ T') ⊆ U' := by
    intro x hx
    rw [mem_vadd_finset] at hx
    rcases hx with ⟨t, ht, rfl⟩
    exact hTU (by simpa [add_comm] using add_mem_add ht hb₁)
  have hsub2 : (b₂ +ᵥ T') ⊆ U' := by
    intro x hx
    rw [mem_vadd_finset] at hx
    rcases hx with ⟨t, ht, rfl⟩
    exact hTU (by simpa [add_comm] using add_mem_add ht hb₂)
  have hunion : #((b₁ +ᵥ T') ∪ (b₂ +ᵥ T')) ≤ #U' :=
    card_le_card (union_subset hsub1 hsub2)
  have hinter : #((b₁ +ᵥ T') ∩ (b₂ +ᵥ T')) = #(T' ∩ ((b₁ - b₂) +ᵥ T')) := by
    rw [← card_vadd_finset (-b₂) ((b₁ +ᵥ T') ∩ (b₂ +ᵥ T')), vadd_finset_inter,
      neg_vadd_vadd, inter_comm]
    have hv : (-b₂) +ᵥ (b₁ +ᵥ T') = (b₁ - b₂) +ᵥ T' := by
      rw [vadd_vadd]
      have : -b₂ + b₁ = b₁ - b₂ := by abel_nf
      rw [this]
    rw [hv]
  have hsum := card_inter_add_card_union (b₁ +ᵥ T') (b₂ +ᵥ T')
  rw [card_vadd_finset, card_vadd_finset, hinter] at hsum
  omega

lemma diff_finset_closed {G : Type*} [AddCommGroup G] [DecidableEq G]
    (T' B' : Finset G) (hB0 : (0 : G) ∈ B')
    (hTB : 2 * #(T' + B') < 3 * #T') (hBT : 2 * #(T' + B') < 3 * #B') :
    let H := B' - B'
    (0 : G) ∈ H ∧ (∀ x ∈ H, -x ∈ H) ∧ (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) ∧
      (∀ h ∈ H, 2 * #T' ≤ #(T' ∩ (h +ᵥ T')) + #(T' + B')) := by
  intro H
  have h0 : (0 : G) ∈ H := mem_sub.mpr ⟨0, hB0, 0, hB0, sub_self 0⟩
  have hneg : ∀ x ∈ H, -x ∈ H := by
    intro x hx
    rcases mem_sub.mp hx with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    exact mem_sub.mpr ⟨b₂, hb₂, b₁, hb₁, by abel_nf⟩
  have hinter : ∀ h ∈ H, 2 * #T' ≤ #(T' ∩ (h +ᵥ T')) + #(T' + B') := by
    intro h hh
    rcases mem_sub.mp hh with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    exact card_inter_vadd_of_subset_sum T' B' (T' + B') Subset.rfl hb₁ hb₂
  have hadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H := by
    intro x hx y hy
    have h1 := hinter x hx
    have h2 := hinter (-y) (hneg y hy)
    let X₁ := T' ∩ (x +ᵥ T')
    let X₂ := T' ∩ ((-y) +ᵥ T')
    have hXsub : X₁ ∪ X₂ ⊆ T' := union_subset inter_subset_left inter_subset_left
    have hXcard : 0 < #(X₁ ∩ X₂) := by
      have := card_inter_add_card_union X₁ X₂
      have := card_le_card hXsub
      change 2 * #T' ≤ #X₁ + #(T' + B') at h1
      change 2 * #T' ≤ #X₂ + #(T' + B') at h2
      omega
    obtain ⟨t₀, ht₀⟩ := card_pos.mp hXcard
    simp only [X₁, X₂, mem_inter, mem_vadd_finset, vadd_eq_add] at ht₀
    rcases ht₀ with ⟨⟨_, t₁, ht₁, heq₁⟩, ⟨_, t₂, ht₂, heq₂⟩⟩
    have h3 := card_inter_vadd_of_subset_sum B' T' (T' + B')
      (by rw [add_comm]) ht₂ ht₁
    have hposB : 0 < #(B' ∩ ((t₂ - t₁) +ᵥ B')) := by omega
    obtain ⟨b₅, hb₅⟩ := card_pos.mp hposB
    simp only [mem_inter, mem_vadd_finset, vadd_eq_add] at hb₅
    rcases hb₅ with ⟨hb₅, b₆, hb₆, heq₃⟩
    refine mem_sub.mpr ⟨b₅, hb₅, b₆, hb₆, ?_⟩
    have ht_eq : t₂ - t₁ = x + y := by
      have : x + t₁ = -y + t₂ := heq₁.trans heq₂.symm
      calc t₂ - t₁ = (-y + t₂) - (x + t₁) + (x + y) := by abel_nf
      _ = (x + t₁) - (x + t₁) + (x + y) := by rw [← this]
      _ = x + y := by abel_nf
    calc b₅ - b₆ = t₂ - t₁ := by rw [← heq₃]; abel_nf
    _ = x + y := ht_eq
  exact ⟨h0, hneg, hadd, hinter⟩

lemma sum_inter_vadd_le_sq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (T' H : Finset G) :
    ∑ h ∈ H, #(T' ∩ (h +ᵥ T')) ≤ #T' ^ 2 := by
  have h1 : ∀ h : G, #(T' ∩ (h +ᵥ T')) = #{ab ∈ T' ×ˢ T' | ab.1 - ab.2 = h} := by
    intro h
    refine card_nbij' (fun x => (x, x - h)) (fun ab => ab.1) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_coe, mem_inter, mem_vadd_finset, vadd_eq_add, mem_filter, mem_product] at hx ⊢
      rcases hx with ⟨hxT, t, ht, rfl⟩
      exact ⟨⟨hxT, by convert ht using 1; abel_nf⟩, by abel_nf⟩
    · rintro ⟨a, b⟩ hab
      simp only [mem_coe, mem_filter, mem_product, mem_inter, mem_vadd_finset, vadd_eq_add] at hab ⊢
      exact ⟨hab.1.1, b, hab.1.2, by rw [← hab.2]; abel_nf⟩
    · intro x _; rfl
    · rintro ⟨a, b⟩ hab
      simp only [mem_coe, mem_filter, mem_product] at hab
      ext <;> [rfl; (rw [← hab.2]; abel_nf)]
  simp_rw [h1]
  rw [sq, ← card_product, ← card_biUnion]
  · refine card_le_card fun ab hab => ?_
    rw [mem_biUnion] at hab
    rcases hab with ⟨_, _, hmem⟩
    exact (mem_filter.mp hmem).1
  · intro h₁ _ h₂ _ hne
    exact disjoint_left.mpr fun ab hab1 hab2 =>
      hne ((mem_filter.mp hab1).2.symm.trans (mem_filter.mp hab2).2)

/- Antisymmetric cardinality helpers in `ZMod k` -/

lemma card_ge_half_of_antisymm {k : ℕ} [NeZero k] {A : Finset (ZMod k)}
    (hA : ∀ x : ZMod k, x ∈ A ∨ -x ∈ A) :
    k ≤ 2 * #A := by
  have huniv : (univ : Finset (ZMod k)) = A ∪ (-A) := by
    ext x
    simp only [mem_univ, mem_union, true_iff]
    exact (hA x).imp id mem_neg_of_neg_mem
  have h1 : k = #(A ∪ (-A)) := by
    rw [← huniv, card_univ, ZMod.card]
  have h2 := card_union_le A (-A)
  rw [card_neg] at h2
  omega

lemma card_inter_coset_ge_quarter {k : ℕ} [NeZero k] {A C₂ : Finset (ZMod k)}
    (hA : ∀ x : ZMod k, x ∈ A ∨ -x ∈ A)
    (hC₂_card : 2 * #C₂ = k)
    (hC₂_neg : ∀ x ∈ C₂, -x ∈ C₂) :
    k ≤ 4 * #(A ∩ C₂) := by
  have hcov : C₂ ⊆ (A ∩ C₂) ∪ ((-A) ∩ C₂) := by
    intro x hx
    simp only [mem_union, mem_inter]
    rcases hA x with h | h
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr ⟨mem_neg_of_neg_mem h, hx⟩
  have hcard_neg : #((-A) ∩ C₂) = #(A ∩ C₂) := by
    refine card_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_coe, mem_inter] at hx ⊢
      exact ⟨neg_mem_of_mem_neg hx.1, hC₂_neg x hx.2⟩
    · intro x hx
      simp only [mem_coe, mem_inter] at hx ⊢
      exact ⟨mem_neg_of_neg_mem (by simpa using hx.1), hC₂_neg x hx.2⟩
    · intro x _; simp
    · intro x _; simp
  have hle := (card_le_card hcov).trans (card_union_le _ _)
  rw [hcard_neg] at hle
  omega

/-- Main restricted sumset growth lemma (Claim 5.8 of Pokrovskiy), completely self-contained. -/
theorem sumset_growth_zmod {k : ℕ} [NeZero k] (hk : 200000 < k)
    (A₀ B₀ : Finset (ZMod k))
    (hA₀ : ∀ x : ZMod k, x ∈ A₀ ∨ -x ∈ A₀)
    (hB₀ : ∀ x : ZMod k, x ∈ B₀ ∨ -x ∈ B₀)
    (S : Finset (ZMod k × ZMod k))
    (hS : S ⊆ A₀ ×ˢ B₀)
    (b3 : ℕ) (hb3_ub : 400 * b3 ≤ k) (hb3_lb : k ≤ 400 * (b3 + 1))
    (hS_loss : #(A₀ ×ˢ B₀) - #S ≤ b3 ^ 2) :
    508 * k ≤ 1000 * #(S.image (fun p => p.1 + p.2)) := by
  have hA₀_card : k ≤ 2 * #A₀ := card_ge_half_of_antisymm hA₀
  have hB₀_card : k ≤ 2 * #B₀ := card_ge_half_of_antisymm hB₀
  let t : ℕ := 12 * b3
  have ht_ub : 100 * t ≤ 3 * k := by omega
  have ht_lb : 299 * k ≤ 10000 * t := by omega
  have ht_le_B₀ : t ≤ #B₀ := by omega
  obtain ⟨A, B, hA_sub, hAB_sum, htB, hrep_le, hmin⟩ :=
    exists_dyson_minimal A₀ B₀ t ht_le_B₀
  have hA_anti : ∀ x : ZMod k, x ∈ A ∨ -x ∈ A := by
    intro x
    exact (hA₀ x).imp (fun h => hA_sub h) (fun h => hA_sub h)
  have hA_half : k ≤ 2 * #A := card_ge_half_of_antisymm hA_anti
  have hA_le_k : #A ≤ k := by simpa [ZMod.card] using card_le_univ A
  have hB_le_k : #B ≤ k := by simpa [ZMod.card] using card_le_univ B
  have hAB_ge_k : k ≤ #A + #B := by linarith only [hA₀_card, hB₀_card, hAB_sum]
  let P : Finset (ZMod k) := univ.filter (fun z => b3 + 1 ≤ repCount A B z)
  have hP_large : 511 * k ≤ 1000 * #P := by
    have hsum_compl : ∑ z ∈ univ \ P, repCount A B z ≤ k * b3 := by
      calc ∑ z ∈ univ \ P, repCount A B z
        _ ≤ ∑ _z ∈ univ \ P, b3 := by
          refine sum_le_sum fun z hz => ?_
          simp only [P, mem_sdiff, mem_univ, mem_filter, true_and] at hz
          omega
        _ = #(univ \ P) * b3 := by simp
        _ ≤ k * b3 := by
          refine Nat.mul_le_mul_right b3 ?_
          simpa [ZMod.card] using card_le_univ (univ \ P)
    have hsum_split : ∑ z ∈ P, repCount A B z + ∑ z ∈ univ \ P, repCount A B z = #A * #B := by
      rw [add_comm, sum_sdiff (subset_univ P), sum_repCount]
    by_cases hCase1 : 595 * k ≤ 1000 * #A
    · have hP_upper : ∑ z ∈ P, repCount A B z ≤ #P * #B := by
        calc ∑ z ∈ P, repCount A B z
          _ ≤ ∑ _z ∈ P, #B := sum_le_sum fun z _ => repCount_le_card_right A B z
          _ = #P * #B := by simp
      have hineq : #A * #B ≤ #P * #B + k * b3 := by linarith only [hsum_split, hsum_compl, hP_upper]
      have hBt_num : 299 * k ≤ 10000 * #B := by linarith only [ht_lb, htB]
      have hkB_pos : 0 < #B := by linarith only [hBt_num, hk]
      have hstep : 595 * 299 * (k * #B) ≤ 299000 * (#P * #B) + 25000 * (k * #B) := by
        have h1 : 595 * (k * #B) ≤ 1000 * (#A * #B) := by
          calc 595 * (k * #B) = (595 * k) * #B := by ring
            _ ≤ (1000 * #A) * #B := Nat.mul_le_mul_right #B hCase1
            _ = 1000 * (#A * #B) := by ring
        have h2 : 400 * (k * b3) ≤ k * k := by
          calc 400 * (k * b3) = k * (400 * b3) := by ring
            _ ≤ k * k := Nat.mul_le_mul_left k hb3_ub
        have h3 : 299 * (k * k) ≤ 10000 * (k * #B) := by
          calc 299 * (k * k) = k * (299 * k) := by ring
            _ ≤ k * (10000 * #B) := Nat.mul_le_mul_left k hBt_num
            _ = 10000 * (k * #B) := by ring
        linarith only [hineq, h1, h2, h3]
      have hstep' : (595 * 299 - 25000) * k * #B ≤ 299000 * #P * #B := by
        have h4 : 152905 * (k * #B) ≤ 299000 * (#P * #B) := by linarith only [hstep]
        calc (595 * 299 - 25000) * k * #B = 152905 * (k * #B) := by ring
          _ ≤ 299000 * (#P * #B) := h4
          _ = 299000 * #P * #B := by ring
      have hcancel : (595 * 299 - 25000) * k ≤ 299000 * #P :=
        Nat.le_of_mul_le_mul_right hstep' hkB_pos
      linarith only [hcancel]
    · have hA_lt : 1000 * #A < 595 * k := not_le.mp hCase1
      have hB_gt : 405 * k < 1000 * #B := by linarith only [hAB_ge_k, hA_lt]
      let T : Finset (ZMod k) := univ.filter (fun e => #(dysonB e A B) = #B)
      by_cases hCase2 : 1000 * #T ≤ 420 * k
      · have hdyson_le : ∀ e : ZMod k, #(dysonB e A B) ≤ #B := by
          intro e; unfold dysonB; exact card_le_card inter_subset_left
        have hdyson_notT : ∀ e ∈ univ \ T, #(dysonB e A B) ≤ t := by
          intro e he
          simp only [T, mem_sdiff, mem_univ, mem_filter, true_and] at he
          exact le_of_lt (hmin e (lt_of_le_of_ne (hdyson_le e) he))
        have hE_bound : E[A, B] ≤ #T * #B ^ 2 + t * (#A * #B) := by
          rw [addEnergy_eq_sum_dysonB_sq]
          have hsplitE : ∑ e : ZMod k, #(dysonB e A B) ^ 2 =
              ∑ e ∈ T, #(dysonB e A B) ^ 2 + ∑ e ∈ univ \ T, #(dysonB e A B) ^ 2 := by
            rw [add_comm, sum_sdiff (subset_univ T)]
          rw [hsplitE]
          have hET : ∑ e ∈ T, #(dysonB e A B) ^ 2 = #T * #B ^ 2 := by
            have hcongr : ∀ e ∈ T, #(dysonB e A B) ^ 2 = #B ^ 2 := by
              intro e he; simp only [T, mem_filter, mem_univ, true_and] at he; rw [he]
            rw [sum_congr rfl hcongr, sum_const, smul_eq_mul]
          have hEnotT : ∑ e ∈ univ \ T, #(dysonB e A B) ^ 2 ≤ t * (#A * #B) := by
            calc ∑ e ∈ univ \ T, #(dysonB e A B) ^ 2
              _ ≤ ∑ e ∈ univ \ T, t * #(dysonB e A B) := by
                refine sum_le_sum fun e he => ?_
                rw [sq]
                exact Nat.mul_le_mul_right _ (hdyson_notT e he)
              _ = t * ∑ e ∈ univ \ T, #(dysonB e A B) := by rw [mul_sum]
              _ ≤ t * ∑ e : ZMod k, #(dysonB e A B) :=
                Nat.mul_le_mul_left t (sum_le_sum_of_subset (subset_univ _))
              _ = t * (#A * #B) := by rw [sum_dysonB_card]
          linarith only [hET, hEnotT]
        have hCS := card_sq_le_card_mul_addEnergy A B P
        have hcardP_prod : #{ab ∈ A ×ˢ B | ab.1 + ab.2 ∈ P} = ∑ z ∈ P, repCount A B z := by
          unfold repCount
          exact (sum_card_fiberwise_eq_card_filter (A ×ˢ B) P (fun ab => ab.1 + ab.2)).symm
        rw [hcardP_prod] at hCS
        have hkb3_small : 1000 * (k * b3) ≤ 13 * (#A * #B) := by
          have h1 : 400 * (k * b3) ≤ k * k := by
            calc 400 * (k * b3) = k * (400 * b3) := by ring
              _ ≤ k * k := Nat.mul_le_mul_left k hb3_ub
          have h2 : 405 * (k * k) ≤ 2000 * (#A * #B) := by
            calc 405 * (k * k) = k * (405 * k) := by ring
              _ ≤ (2 * #A) * (1000 * #B) := Nat.mul_le_mul hA_half hB_gt.le
              _ = 2000 * (#A * #B) := by ring
          have h3 : 0 ≤ #A * #B := Nat.zero_le _
          linarith only [h1, h2, h3]
        have hP_sum_lb : 987 * (#A * #B) ≤ 1000 * ∑ z ∈ P, repCount A B z := by
          linarith only [hsum_split, hsum_compl, hkb3_small]
        have htA_bound : 40500 * (t * (#A * #B)) ≤ 1785 * (k * #B ^ 2) := by
          have h1 : 100000 * (t * #A) ≤ 1785 * (k * k) := by
            calc 100000 * (t * #A) = (100 * t) * (1000 * #A) := by ring
              _ ≤ (3 * k) * (595 * k) := Nat.mul_le_mul ht_ub hA_lt.le
              _ = 1785 * (k * k) := by ring
          have h4 := Nat.mul_le_mul_right #B h1
          have h5 := Nat.mul_le_mul_left (1785 * k * #B) hB_gt.le
          have h6 : 40500000 * (t * (#A * #B)) ≤ 1785000 * (k * #B ^ 2) := by
            calc 40500000 * (t * (#A * #B))
              _ = 405 * (100000 * (t * #A) * #B) := by ring
              _ ≤ 405 * (1785 * (k * k) * #B) := Nat.mul_le_mul_left 405 h4
              _ = 1785 * k * #B * (405 * k) := by ring
              _ ≤ 1785 * k * #B * (1000 * #B) := h5
              _ = 1785000 * (k * #B ^ 2) := by ring
          linarith only [h6]
        have hE_scaled : 40500 * E[A, B] ≤ 18805 * (k * #B ^ 2) := by
          have hT_mul := Nat.mul_le_mul_right (#B ^ 2) hCase2
          have hEb := Nat.mul_le_mul_left 40500 hE_bound
          have hT_rw : 1000 * #T * #B ^ 2 = 1000 * (#T * #B ^ 2) := by ring
          have hK_rw : 420 * k * #B ^ 2 = 420 * (k * #B ^ 2) := by ring
          rw [hT_rw, hK_rw] at hT_mul
          linarith only [hEb, hT_mul, htA_bound]
        have hCS_scaled : 974169 * (#A * #B) ^ 2 ≤ 1000000 * (#P * E[A, B]) := by
          have h1 : (987 * (#A * #B)) ^ 2 ≤ (1000 * ∑ z ∈ P, repCount A B z) ^ 2 :=
            Nat.pow_le_pow_left hP_sum_lb 2
          have h2 := Nat.mul_le_mul_left 1000000 hCS
          calc 974169 * (#A * #B) ^ 2 = (987 * (#A * #B)) ^ 2 := by ring
            _ ≤ (1000 * ∑ z ∈ P, repCount A B z) ^ 2 := h1
            _ = 1000000 * (∑ z ∈ P, repCount A B z) ^ 2 := by ring
            _ ≤ 1000000 * (#P * E[A, B]) := h2
        have hAB_sq : k ^ 2 * #B ^ 2 ≤ 4 * (#A * #B) ^ 2 := by
          have h1 : k * #B ≤ 2 * (#A * #B) := by
            have := Nat.mul_le_mul_right #B hA_half; linarith only [this]
          calc k ^ 2 * #B ^ 2 = (k * #B) ^ 2 := by ring
            _ ≤ (2 * (#A * #B)) ^ 2 := Nat.pow_le_pow_left h1 2
            _ = 4 * (#A * #B) ^ 2 := by ring
        have hB2_pos : 0 < k * #B ^ 2 := by
          have hBpos : 0 < #B := by linarith only [hB_gt, hk]
          positivity
        have hmain_ineq : 39453844500 * k * (k * #B ^ 2) ≤ 75220000000 * #P * (k * #B ^ 2) := by
          calc 39453844500 * k * (k * #B ^ 2)
            _ = 40500 * 974169 * (k ^ 2 * #B ^ 2) := by ring
            _ ≤ 40500 * 974169 * (4 * (#A * #B) ^ 2) := Nat.mul_le_mul_left _ hAB_sq
            _ = 4 * 40500 * (974169 * (#A * #B) ^ 2) := by ring
            _ ≤ 4 * 40500 * (1000000 * (#P * E[A, B])) := Nat.mul_le_mul_left _ hCS_scaled
            _ = 4000000 * #P * (40500 * E[A, B]) := by ring
            _ ≤ 4000000 * #P * (18805 * (k * #B ^ 2)) := Nat.mul_le_mul_left _ hE_scaled
            _ = 75220000000 * #P * (k * #B ^ 2) := by ring
        have hmain_cancel : 39453844500 * k ≤ 75220000000 * #P :=
          Nat.le_of_mul_le_mul_right hmain_ineq hB2_pos
        have hP0 : 0 ≤ #P := Nat.zero_le _
        linarith only [hmain_cancel, hP0]
      · exfalso
        have hT_gt : 420 * k < 1000 * #T := not_le.mp hCase2
        have hTB_sub_A : T + B ⊆ A := by
          intro x hx
          rcases mem_add.mp hx with ⟨e, he, b, hb, rfl⟩
          have he' : #(B ∩ ((-e) +ᵥ A)) = #B := (mem_filter.mp he).2
          have hBsub : B ⊆ (-e) +ᵥ A := by
            have heq := eq_of_subset_of_card_le inter_subset_left he'.ge
            rw [← heq]
            exact inter_subset_right
          have hmem := hBsub hb
          rw [mem_vadd_finset] at hmem
          rcases hmem with ⟨a, ha, heq⟩
          have : e + b = a := by simp only [vadd_eq_add] at heq; rw [← heq]; abel_nf
          exact this ▸ ha
        obtain ⟨t₀, ht₀⟩ : T.Nonempty := card_pos.mp (by linarith only [hT_gt, hk])
        obtain ⟨b₀, hb₀⟩ : B.Nonempty := card_pos.mp (by linarith only [hB_gt, hk])
        let T' : Finset (ZMod k) := (-t₀) +ᵥ T
        let B' : Finset (ZMod k) := (-b₀) +ᵥ B
        have hT'card : #T' = #T := card_vadd_finset (-t₀) T
        have hB'card : #B' = #B := card_vadd_finset (-b₀) B
        have hT'0 : (0 : ZMod k) ∈ T' :=
          mem_vadd_finset.mpr ⟨t₀, ht₀, neg_add_cancel t₀⟩
        have hB'0 : (0 : ZMod k) ∈ B' :=
          mem_vadd_finset.mpr ⟨b₀, hb₀, neg_add_cancel b₀⟩
        have hT'B'_card : #(T' + B') ≤ #A := by
          have hshift : T' + B' = (-(t₀ + b₀)) +ᵥ (T + B) := by
            ext x
            constructor
            · intro hx
              rcases mem_add.mp hx with ⟨_, ha1, _, hb1, rfl⟩
              rw [mem_vadd_finset] at ha1 hb1 ⊢
              rcases ha1 with ⟨t₁, ht₁, rfl⟩
              rcases hb1 with ⟨b₁, hb₁, rfl⟩
              refine ⟨t₁ + b₁, add_mem_add ht₁ hb₁, ?_⟩
              simp only [vadd_eq_add]; abel_nf
            · intro hx
              rw [mem_vadd_finset] at hx
              rcases hx with ⟨_, hx, rfl⟩
              rcases mem_add.mp hx with ⟨t₁, ht₁, b₁, hb₁, rfl⟩
              refine mem_add.mpr ⟨-t₀ +ᵥ t₁, mem_vadd_finset.mpr ⟨t₁, ht₁, rfl⟩,
                -b₀ +ᵥ b₁, mem_vadd_finset.mpr ⟨b₁, hb₁, rfl⟩, ?_⟩
              simp only [vadd_eq_add]; abel_nf
          rw [hshift, card_vadd_finset]
          exact card_le_card hTB_sub_A
        have h2TB_T : 2 * #(T' + B') < 3 * #T' := by linarith only [hT'B'_card, hA_lt, hT'card, hT_gt]
        have h2TB_B : 2 * #(T' + B') < 3 * #B' := by linarith only [hT'B'_card, hA_lt, hB'card, hB_gt]
        let H : Finset (ZMod k) := B' - B'
        obtain ⟨_hH0, hHneg, hHadd, hHinter⟩ :=
          diff_finset_closed T' B' hB'0 h2TB_T h2TB_B
        have hB'_sub_H : B' ⊆ H := by
          intro x hx
          exact mem_sub.mpr ⟨x, hx, 0, hB'0, sub_zero x⟩
        have hH_gt : 405 * k < 1000 * #H := by
          have := card_le_card hB'_sub_H; linarith only [this, hB'card, hB_gt]
        have hH_lt_k : #H < k := by
          have hsum_lb : #H * (2 * #T' - #(T' + B')) ≤ ∑ h ∈ H, #(T' ∩ (h +ᵥ T')) := by
            calc #H * (2 * #T' - #(T' + B'))
              _ = ∑ _h ∈ H, (2 * #T' - #(T' + B')) := by simp
              _ ≤ ∑ h ∈ H, #(T' ∩ (h +ᵥ T')) := by
                refine sum_le_sum fun h hh => ?_
                have := hHinter h hh
                omega
          have hsum_ub := sum_inter_vadd_le_sq T' H
          have hle_sq : #H * (2 * #T' - #(T' + B')) ≤ #T' ^ 2 := hsum_lb.trans hsum_ub
          have hsub_pos : #(T' + B') < 2 * #T' := by linarith only [h2TB_T]
          have hquad : #T' ^ 2 < k * (2 * #T' - #(T' + B')) := by
            have hkT : #T' ≤ k := by rw [hT'card]; simpa [ZMod.card] using card_le_univ T
            have hkTB : #(T' + B') ≤ k := hT'B'_card.trans hA_le_k
            have h1 : 1000 * (k - #T') < 580 * k := by omega
            have h2 : (1000 * (k - #T')) ^ 2 < (580 * k) ^ 2 := by
              nlinarith only [h1, hk]
            have h3 : 405 * k < 1000 * (k - #(T' + B')) := by omega
            zify [hsub_pos.le, hkT, hkTB] at h2 h3 ⊢
            nlinarith only [h2, h3, hk]
          exact Nat.lt_of_mul_lt_mul_right (hle_sq.trans_lt hquad)
        have hnot_univ : H ≠ univ := by
          intro heq
          rw [heq, card_univ, ZMod.card] at hH_lt_k
          exact lt_irrefl k hH_lt_k
        obtain ⟨g, hg⟩ : (univ \ H).Nonempty := by
          rw [sdiff_nonempty]
          intro h
          exact hnot_univ (Subset.antisymm (subset_univ H) h)
        rw [mem_sdiff] at hg
        have hgH : g ∉ H := hg.2
        have hdisj_g : Disjoint H (g +ᵥ H) := by
          rw [disjoint_left]
          intro x hx1 hx2
          rw [mem_vadd_finset] at hx2
          rcases hx2 with ⟨h, hh, heq⟩
          simp only [vadd_eq_add] at heq
          have : g = x + (-h) := by rw [← heq]; abel_nf
          exact hgH (this ▸ hHadd x hx1 (-h) (hHneg h hh))
        have huniv_eq : (univ : Finset (ZMod k)) = H ∪ (g +ᵥ H) := by
          by_contra hne
          have hne' : (univ \ (H ∪ (g +ᵥ H))).Nonempty := by
            rw [sdiff_nonempty]
            intro h
            exact hne (Subset.antisymm h (subset_univ _))
          obtain ⟨w, hw⟩ := hne'
          simp only [mem_sdiff, mem_univ, mem_union, true_and, not_or] at hw
          have hdisj_w1 : Disjoint H (w +ᵥ H) := by
            rw [disjoint_left]
            intro x hx1 hx2
            rw [mem_vadd_finset] at hx2
            rcases hx2 with ⟨h, hh, heq⟩
            simp only [vadd_eq_add] at heq
            have : w = x + (-h) := by rw [← heq]; abel_nf
            exact hw.1 (this ▸ hHadd x hx1 (-h) (hHneg h hh))
          have hdisj_w2 : Disjoint (g +ᵥ H) (w +ᵥ H) := by
            rw [disjoint_left]
            intro x hx1 hx2
            rw [mem_vadd_finset] at hx1 hx2
            rcases hx1 with ⟨h₁, hh₁, rfl⟩
            rcases hx2 with ⟨h₂, hh₂, heq⟩
            simp only [vadd_eq_add] at heq
            have hw_eq : w = g + (h₁ + (-h₂)) := by
              calc w = (w + h₂) - h₂ := by abel_nf
              _ = (g + h₁) - h₂ := by rw [heq]
              _ = g + (h₁ + (-h₂)) := by abel_nf
            exact hw.2 (mem_vadd_finset.mpr ⟨h₁ + (-h₂), hHadd h₁ hh₁ (-h₂) (hHneg h₂ hh₂), hw_eq.symm⟩)
          have h3card : 3 * #H ≤ k := by
            have hsub3 : H ∪ (g +ᵥ H) ∪ (w +ᵥ H) ⊆ univ := subset_univ _
            have hc := card_le_card hsub3
            rw [card_univ, ZMod.card, card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_w1, hdisj_w2⟩),
              card_union_of_disjoint hdisj_g, card_vadd_finset, card_vadd_finset] at hc
            linarith only [hc]
          linarith only [h3card, hH_gt]
        have h2H_eq_k : 2 * #H = k := by
          have hc := congrArg card huniv_eq
          rw [card_univ, ZMod.card, card_union_of_disjoint hdisj_g, card_vadd_finset] at hc
          linarith only [hc]
        have hT'_sub_H : T' ⊆ H := by
          intro x hx
          have h3 := card_inter_vadd_of_subset_sum B' T' (T' + B')
            (by rw [add_comm]) hx hT'0
          have hposB : 0 < #(B' ∩ ((x - 0) +ᵥ B')) := by omega
          obtain ⟨b₅, hb₅⟩ := card_pos.mp hposB
          simp only [sub_zero, mem_inter, mem_vadd_finset, vadd_eq_add] at hb₅
          rcases hb₅ with ⟨hb₅, b₆, hb₆, heq⟩
          exact mem_sub.mpr ⟨b₅, hb₅, b₆, hb₆, by rw [← heq]; abel_nf⟩
        let C₁ : Finset (ZMod k) := (t₀ + b₀) +ᵥ H
        have hTB_sub_C₁ : T + B ⊆ C₁ := by
          intro x hx
          rcases mem_add.mp hx with ⟨t₁, ht₁, b₁, hb₁, rfl⟩
          have ht₁' : -t₀ + t₁ ∈ H := hT'_sub_H (mem_vadd_finset.mpr ⟨t₁, ht₁, rfl⟩)
          have hb₁' : -b₀ + b₁ ∈ H := hB'_sub_H (mem_vadd_finset.mpr ⟨b₁, hb₁, rfl⟩)
          exact mem_vadd_finset.mpr ⟨(-t₀ + t₁) + (-b₀ + b₁), hHadd _ ht₁' _ hb₁', by
            simp only [vadd_eq_add]; abel_nf⟩
        let C₂ : Finset (ZMod k) := univ \ C₁
        have hC₁_card : #C₁ = #H := card_vadd_finset _ H
        have hC₂_card : 2 * #C₂ = k := by
          have := card_sdiff_add_card_eq_card (subset_univ C₁)
          rw [card_univ, ZMod.card, hC₁_card] at this
          linarith only [this, h2H_eq_k]
        have htwo_mem_H : ∀ x : ZMod k, x + x ∈ H := by
          intro x
          have hx : x ∈ H ∪ (g +ᵥ H) := huniv_eq ▸ mem_univ x
          rcases mem_union.mp hx with hxH | hxgH
          · exact hHadd x hxH x hxH
          · rw [mem_vadd_finset] at hxgH
            rcases hxgH with ⟨h₁, hh₁, rfl⟩
            have hgg : g + g ∈ H := by
              have hgg_u : g + g ∈ H ∪ (g +ᵥ H) := huniv_eq ▸ mem_univ (g + g)
              rcases mem_union.mp hgg_u with h | h
              · exact h
              · rw [mem_vadd_finset] at h
                rcases h with ⟨h₂, hh₂, heq⟩
                simp only [vadd_eq_add] at heq
                have : g = h₂ := add_left_cancel heq.symm
                exact (hgH (this ▸ hh₂)).elim
            simp only [vadd_eq_add]
            have : (g + h₁) + (g + h₁) = (g + g) + (h₁ + h₁) := by abel_nf
            rw [this]
            exact hHadd _ hgg _ (hHadd h₁ hh₁ h₁ hh₁)
        have hC₂_neg : ∀ x ∈ C₂, -x ∈ C₂ := by
          intro x hx
          simp only [C₂, C₁, mem_sdiff, mem_univ, true_and, mem_vadd_finset, vadd_eq_add] at hx ⊢
          rintro ⟨h, hh, heq⟩
          apply hx
          refine ⟨h + (x + x), hHadd h hh _ (htwo_mem_H x), ?_⟩
          calc t₀ + b₀ + (h + (x + x)) = (t₀ + b₀ + h) + x + x := by abel_nf
          _ = -x + x + x := by rw [heq]
          _ = x := by abel_nf
        have hAC₂_quarter : k ≤ 4 * #(A ∩ C₂) :=
          card_inter_coset_ge_quarter hA_anti hC₂_card hC₂_neg
        obtain ⟨a, ha⟩ : (A ∩ C₂).Nonempty := card_pos.mp (by linarith only [hAC₂_quarter, hk])
        obtain ⟨_haA, haC₂⟩ := mem_inter.mp ha
        let e₀ : ZMod k := a - b₀
        have he₀_not_T : e₀ ∉ T := by
          intro he₀T
          have ha_in_TB : a ∈ T + B := mem_add.mpr ⟨e₀, he₀T, b₀, hb₀, sub_add_cancel a b₀⟩
          exact (mem_sdiff.mp haC₂).2 (hTB_sub_C₁ ha_in_TB)
        have hdyson_lt_B : #(dysonB e₀ A B) < #B := by
          have hle : #(dysonB e₀ A B) ≤ #B := card_le_card inter_subset_left
          refine lt_of_le_of_ne hle fun heq => he₀_not_T ?_
          simp only [T, mem_filter, mem_univ, true_and]
          exact heq
        have he₀B_sub_C₂ : (e₀ +ᵥ B) ⊆ C₂ := by
          intro y hy
          rw [mem_vadd_finset] at hy
          rcases hy with ⟨b₁, hb₁, rfl⟩
          simp only [C₂, C₁, mem_sdiff, mem_univ, true_and, mem_vadd_finset, vadd_eq_add]
          rintro ⟨h, hh, heq⟩
          apply (mem_sdiff.mp haC₂).2
          simp only [C₁, mem_vadd_finset, vadd_eq_add]
          have hb₁' : -b₀ + b₁ ∈ H := hB'_sub_H (mem_vadd_finset.mpr ⟨b₁, hb₁, rfl⟩)
          refine ⟨h + (-(-b₀ + b₁)), hHadd h hh _ (hHneg _ hb₁'), ?_⟩
          dsimp only [e₀] at heq
          calc t₀ + b₀ + (h + -(-b₀ + b₁)) = (t₀ + b₀ + h) - b₁ + b₀ := by abel_nf
          _ = (a - b₀ + b₁) - b₁ + b₀ := by rw [heq]
          _ = a := by abel_nf
        have hdyson_ge_t : t ≤ #(dysonB e₀ A B) := by
          have hcard_eq : #(dysonB e₀ A B) = #((e₀ +ᵥ B) ∩ A) := by
            unfold dysonB
            rw [← card_vadd_finset e₀ (B ∩ ((-e₀) +ᵥ A)), vadd_finset_inter, vadd_neg_vadd]
          rw [hcard_eq]
          have hsub_inter' : (e₀ +ᵥ B) ∩ (A ∩ C₂) ⊆ (e₀ +ᵥ B) ∩ A := by
            intro z hz
            exact mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp (mem_inter.mp hz).2).1⟩
          have hsub_union : (e₀ +ᵥ B) ∪ (A ∩ C₂) ⊆ C₂ :=
            union_subset he₀B_sub_C₂ inter_subset_right
          have h1 := card_inter_add_card_union (e₀ +ᵥ B) (A ∩ C₂)
          rw [card_vadd_finset] at h1
          have h2 := card_le_card hsub_union
          have h3 := card_le_card hsub_inter'
          linarith only [h1, h2, h3, hB_gt, hAC₂_quarter, hC₂_card, ht_ub]
        exact (not_lt_of_ge hdyson_ge_t) (hmin e₀ hdyson_lt_B)
  let Im := S.image (fun p => p.1 + p.2)
  let R := P \ Im
  have hP_sub : P ⊆ Im ∪ R := by
    intro z hz
    by_cases h : z ∈ Im
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hz, h⟩)
  have hR_disj : ∀ z ∈ R, repCount A₀ B₀ z ≤ #{ab ∈ (A₀ ×ˢ B₀) \ S | ab.1 + ab.2 = z} := by
    intro z hz
    unfold repCount
    refine card_le_card fun ab hab => ?_
    simp only [mem_filter, mem_sdiff] at hab ⊢
    refine ⟨⟨hab.1, fun habS => ?_⟩, hab.2⟩
    have hzIm : z ∈ Im := mem_image.mpr ⟨ab, habS, hab.2⟩
    exact (mem_sdiff.mp hz).2 hzIm
  have hR_bound : #R * (b3 + 1) ≤ #(A₀ ×ˢ B₀) - #S := by
    calc #R * (b3 + 1)
      _ = ∑ _z ∈ R, (b3 + 1) := by simp
      _ ≤ ∑ z ∈ R, repCount A B z := by
        refine sum_le_sum fun z hz => ?_
        have hzP := (mem_sdiff.mp hz).1
        simp only [P, mem_filter, mem_univ, true_and] at hzP
        exact hzP
      _ ≤ ∑ z ∈ R, repCount A₀ B₀ z := sum_le_sum fun z _ => hrep_le z
      _ ≤ ∑ z ∈ R, #{ab ∈ (A₀ ×ˢ B₀) \ S | ab.1 + ab.2 = z} :=
        sum_le_sum fun z hz => hR_disj z hz
      _ = #{ab ∈ (A₀ ×ˢ B₀) \ S | ab.1 + ab.2 ∈ R} :=
        sum_card_fiberwise_eq_card_filter ((A₀ ×ˢ B₀) \ S) R (fun ab => ab.1 + ab.2)
      _ ≤ #((A₀ ×ˢ B₀) \ S) := card_filter_le _ _
      _ = #(A₀ ×ˢ B₀) - #S := card_sdiff_of_subset hS
  have hR_small : #R ≤ b3 := by
    have h1 : #R * (b3 + 1) ≤ b3 ^ 2 := hR_bound.trans hS_loss
    by_contra hgt
    have hge : b3 + 1 ≤ #R := by omega
    have : (b3 + 1) * (b3 + 1) ≤ b3 ^ 2 := (Nat.mul_le_mul_right _ hge).trans h1
    nlinarith only [this]
  have hIm_ge : #P ≤ #Im + #R := (card_le_card hP_sub).trans (card_union_le Im R)
  linarith only [hP_large, hIm_ge, hR_small, hb3_ub]

end PokrovskiyAddComb
