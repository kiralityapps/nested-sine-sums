import SineSum.Cert
namespace SineSum
theorem A_checks : ∀ n ∈ Finset.Icc 2 20, chkO 8 (-1) 1 1 (An n) = true := by decide +kernel
end SineSum
