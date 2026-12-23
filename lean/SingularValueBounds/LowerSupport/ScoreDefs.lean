import SingularValueBounds.LowerSupport.Statement
import SingularValueBounds.Lower.Levels

/-! Fixed-scale tests for the lower entropy bounds and the two floor choices. -/
namespace SingularValueBounds.LowerSupport
open Lower.Levels (Test)

def unit : ℕ := 10^10
def boxUnit : ℕ := 10^6

/-- Seven terms of the log ratio series with the common denominator 45045. -/
def logNumerator (a b : ℕ) : ℕ :=
  2*a*(45045*b^12 + 15015*a^2*b^10 + 9009*a^4*b^8 + 6435*a^6*b^6 +
    5005*a^8*b^4 + 4095*a^10*b^2 + 3465*a^12)

def logBound (k n m : ℕ) : ℕ :=
  let t := 2^k*m
  6931471806*k + 2001 + (logNumerator (n-t) (n+t)*unit)/(45045*(n+t)^13)

def logIndex (n m : ℕ) := Nat.log2 (n/m)

def scoreAt (r : Support) (uLo uHi vLo M g u : ℕ) : Bool :=
  let l := logBound (logIndex (2*M) (uLo+uHi)) (2*M) (uLo+uHi)
  let bonus := if r.d = 0 then (uLo+uHi)*unit + 2*u*l else 0
  let neg := (-r.bound).toNat + r.w*vLo/unit + (if r.d = 0 then 3*unit else 2*unit)
  decide (4*unit^2 + bonus + 2*u*r.bound.toNat ≤ 2*r.θ*g + 2*u*neg)

def scoreCheck (r : Support) (uLo uHi vLo M g : ℕ) : Bool :=
  let t := 2^(logIndex (2*M) (uLo+uHi))*(uLo+uHi)
  decide (0 < uLo+uHi) && decide (0 < r.θ) &&
    (decide (r.d ≠ 0) || (decide (t ≤ 2*M) && decide (2*M ≤ 2*t))) &&
    scoreAt r uLo uHi vLo M g uLo && scoreAt r uLo uHi vLo M g uHi

def entropyOrder (r : Support) := if r.d = 0 then (2:ℕ) else 1

def floorsAt (r : Support) (g : ℕ) (t₁ t₂ : Test) (u : ℕ) : Bool :=
  let h := (unit+g+u)*r.θ*boxUnit
  let k := entropyOrder r*u*boxUnit*unit
  decide (t₁.h*unit*r.θ + k ≤ h) && decide (5*t₂.h*unit*r.θ + 3*k ≤ 5*h)

def floorCheck (r : Support) (uLo uHi g : ℕ) (t₁ t₂ : Test) : Bool :=
  decide (0 < r.θ) && decide (g*boxUnit ≤ t₁.g*unit) &&
    decide (1000*g*r.θ*boxUnit + 71*entropyOrder r*uHi*boxUnit*unit ≤ 1000*t₂.g*unit*r.θ) &&
    floorsAt r g t₁ t₂ uLo && floorsAt r g t₁ t₂ uHi

end SingularValueBounds.LowerSupport
