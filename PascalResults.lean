import DigitEncoding
import FiveDigits
import PascalOracle
import PascalRate
import PascalRows
import PascalTrees
import SearchPrinciples
import SixDigits
import SixRows
import Ternary
import TernaryBound
import TernaryRows
import ThreeDigits

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PascalOracle

/-- The first seven exact values of `T_5(d)`: `3, 5, 8, 10, 12, 15, 17`. -/
theorem pascalCost_five_first_seven :
    pascalCost 5 1 = 3 ∧
    pascalCost 5 2 = 5 ∧
    pascalCost 5 3 = 8 ∧
    pascalCost 5 4 = 10 ∧
    pascalCost 5 5 = 12 ∧
    pascalCost 5 6 = 15 ∧
    pascalCost 5 7 = 17 :=
  ⟨pascalCost_five_one, pascalCost_five_two, pascalCost_five_three,
   pascalCost_five_four, pascalCost_five_five, pascalCost_five_six,
   pascalCost_five_seven⟩

#print axioms choose_mod_prime_ne_zero_iff_digits_le
#print axioms fine_formula
#print axioms eq2_bounds
#print axioms nonAdaptive_upper_bound
#print axioms nonAdaptive_lower_bound
#print axioms pascalCost_three
#print axioms mixed_ternary_binary_lower_bound
#print axioms mixed_ternary_binary_upper_bound
#print axioms optDepth_rec
#print axioms pascalCost_eleven_two
#print axioms pascalCost_prime_two_scale
#print axioms pascalCost_five_first_seven
#print axioms pascalCost_five_asymptotic

end PascalOracle
