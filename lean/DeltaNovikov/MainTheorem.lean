import Mathlib
import DeltaNovikov.Defs
import DeltaNovikov.Necessity
import DeltaNovikov.Branch1
import DeltaNovikov.Branch2
import DeltaNovikov.Branch3

/-!
# Main characterization theorem

For a left `δ`-Novikov algebra `N` over an arbitrary field, with `δ ≠ 1`, the cubic
identity is equivalent to differential specialness.
-/

universe u

namespace DeltaNovikov

theorem main_characterization {F : Type u} [Field F] {δ : F} (hδ : δ ≠ 1)
    {α : Type u} [AddCommGroup α] [Module F α]
    (N : LeftDeltaNovikov F δ α) : DiffSpecial N ↔ SatisfiesCubic N := by
  constructor
  · exact special_implies_cubic hδ N
  · intro hc
    by_cases h0 : δ = 0
    · subst h0
      exact branch1_special N hc
    · by_cases h2 : 2 * δ = 1
      · exact branch2_special h2 N hc
      · exact branch3_special F h0 h2 N hc

end DeltaNovikov
