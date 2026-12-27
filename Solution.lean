module

public import Pokrovskiy

/-!
# Proved Solution for Pokrovskiy's linear Manickam–Miklós–Singhi bound

Connects `ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.pokrovskiy`
from `Challenge.lean` to the complete sorry-free proof in the `Pokrovskiy` library.
-/

@[expose] public section

open Finset

namespace ManickamMiklosSinghiConjecture

/--
**Pokrovskiy (2015): the conjecture holds for $n \ge C k$ with an absolute constant $C$.**

Pokrovskiy proved this with $C = 10^{46}$, the first bound linear in $k$.

*Reference:* [Po15].
-/
theorem manickam_miklos_singhi_conjecture.variants.pokrovskiy :
    ∃ C : ℕ, ∀ (n k : ℕ), 1 ≤ k → C * k ≤ n → ∀ x : Fin n → ℝ, ∑ i, x i = 0 →
      (n - 1).choose (k - 1) ≤ nonnegSubsetCount n k x :=
  OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_variants_pokrovskiy_R1.main
    OMA.npokStep1 OMA.npokStep2

end ManickamMiklosSinghiConjecture
