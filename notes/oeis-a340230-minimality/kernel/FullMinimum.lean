import RootAssembly
import PriorMembership
import AttestedSquare
import AttestedPrime
import FourCertificate
import R6Paired

namespace A340230

/-- The least positive start of seven successively doubling divisor counts. -/
theorem exact_minimum :
    IsLeast {m : ℕ | 1 ≤ m ∧ OMA.S_oeis_a340230.Good 7 m} 213536830501 :=
  minimum_of_last_cases AttestedWitness.hits AttestedSquare.lower AttestedPrime.lower
    (FourFast.exclude FourCertificate.checked) R6Paired.checked

example : type_of% @OMA.S_oeis_a340230.main := exact_minimum

#print axioms exact_minimum
end A340230
