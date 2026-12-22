import SingularValueBounds.KL.Upper.ComparisonNorms

/-! Determinant and weighted Gaussian costs for the lower shift. -/
open Real
namespace SingularValueBounds.LowerSupport
open KL
noncomputable section

def E (θ ν m x : ℝ) := 2*θ*(1+x*(m+ν-2*x))
def coef (θ ν m x : ℝ) := x*E θ ν m x

def P (d E a : ℝ) :=
  log d - 1 + (1/d)*(1/(2*(1-a)) + (1+2/E^2)/(4*(1.4*d)*(1-a)^2)+(1.4*d)/4)

variable {ι : Type*} [Fintype ι]

def J (x : ι → ℝ) (θ ν : ℝ) :=
  (∑ i, -log (1-coef θ ν (normalizedUpperMean x) (x i))/2)-θ*(∑ i,x i)

def prior (x : ι → ℝ) (θ d : ℝ) :=
  ∑ i, (x i)^2 * P d (E θ 0 (normalizedUpperMean x) (x i))
    (coef θ 0 (normalizedUpperMean x) (x i))

end
end SingularValueBounds.LowerSupport
