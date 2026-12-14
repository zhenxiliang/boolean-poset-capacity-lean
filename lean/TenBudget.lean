import TenJump
open Finset
namespace Route
noncomputable section

def edge (m : ℕ) := (m+3)/4
def span (h : ℕ) := 30*(h-1)
def starts (m h : ℕ) := Icc (edge m) (m-edge m-span h)
def weight (m h j : ℕ) := min (m.choose j) (m.choose (j+span h))
def volume (m h : ℕ) := ∑ j ∈ starts m h, weight m h j
def allowance (m h : ℕ) := (1 - 12/(m:ℝ)) * volume m h

end
end Route
