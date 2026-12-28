import SineSum.Cert
namespace SineSum
theorem M_checks : ∀ n ∈ Finset.Icc 2 20, chk 8 (-500) 501 1000 (Mn n) = true := by decide +kernel
end SineSum
