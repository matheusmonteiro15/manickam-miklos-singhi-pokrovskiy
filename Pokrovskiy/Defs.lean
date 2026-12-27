module

public import Mathlib

/-!
# Core definitions for the Manickam–Miklós–Singhi conjecture

This file defines the nonnegative-subset count `nonnegSubsetCount` verbatim from
`google-deepmind/formal-conjectures` and proves the elementary `k = 1` case.
-/

@[expose] public section

open Finset

namespace ManickamMiklosSinghiConjecture

/-- The number of `k`-element subsets of `Fin n` on which the real weights `x` have
nonnegative sum. -/
noncomputable def nonnegSubsetCount (n k : ℕ) (x : Fin n → ℝ) : ℕ :=
  ((univ : Finset (Fin n)).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i) |>.card

/--
**The case `k = 1`.**

With $k = 1$ the claim is that some $x_i$ is nonnegative, which is immediate since the $x_i$
sum to $0$ (and $n \ge 4 > 0$, so there is at least one $x_i$).
-/
theorem manickam_miklos_singhi_conjecture.variants.one (n : ℕ) (hn : 4 ≤ n) (x : Fin n → ℝ)
    (hx : ∑ i, x i = 0) :
    (n - 1).choose 0 ≤ nonnegSubsetCount n 1 x := by
  rw [Nat.choose_zero_right]
  -- Some `x i` is nonnegative: otherwise the total sum would be negative.
  have hne : (univ : Finset (Fin n)).Nonempty := by
    have : NeZero n := ⟨by omega⟩
    exact univ_nonempty
  obtain ⟨i, hi⟩ : ∃ i, 0 ≤ x i := by
    by_contra h
    push Not at h
    have : ∑ i, x i < 0 := Finset.sum_neg (fun i _ => h i) hne
    linarith
  -- The singleton `{i}` is a `1`-subset with nonnegative sum.
  refine Finset.card_pos.mpr ⟨{i}, ?_⟩
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨⟨Finset.subset_univ _, Finset.card_singleton i⟩, by simpa using hi⟩

end ManickamMiklosSinghiConjecture


