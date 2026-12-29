import GrowDepth.G6
/-! Controls: the checker must REFUSE these. Each refusal is itself proved (value `false`). -/
namespace GrowDepth
-- tail constant far too large
theorem bad1 : cell true 65536 3 5000000000000 10 62000 62050 = false := by decide +kernel
-- the same cell with an honest constant is accepted
theorem good1 : cell true 65536 3 1 10 62000 62050 = true := by decide +kernel
-- a cell much too wide
theorem bad2 : cell true 65536 3 1 10 45000 65000 = false := by decide +kernel
-- a range that skips backwards
theorem bad3 : cells true 65536 3 1 10 62050 [62000] = false := by decide +kernel
end GrowDepth
