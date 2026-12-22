import SingularValueBounds.LowerSupport.Endpoint

/-! The determinant bound is checked at the two ends of the cubic-mean cell.
The possible interpolation cost is included in the reported height. -/
namespace SingularValueBounds.LowerSupport
open KL.GeneralUpper

structure Witness where
  left : Endpoint
  right : Endpoint

def Witness.check (r : Support) (w : Witness) : Bool :=
  let a := dec r.m0
  let b := dec r.m1
  let d := b-a
  let cost := (w.left.params.v-w.right.params.v+dec r.w*d)*d/Fr.nat 4
  let H := signed r.bound
  decide (r.d = 0 ∨ r.ν = 0) &&
  (signed w.left.height).le H && (signed w.right.height).le H &&
  (signed w.left.height + cost).le H && (signed w.right.height + cost).le H &&
  w.left.check r a && w.right.check r b

def verify : List Support → List Witness → Bool
  | [], [] => true
  | r::rs, w::ws => w.check r && verify rs ws
  | _, _ => false

end SingularValueBounds.LowerSupport
