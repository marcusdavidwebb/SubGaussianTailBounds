import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SingularValueBounds.Lower.Levels
def scale : ℕ := 1000000
structure Line where
  k : ℕ
  a : ℕ
  b : ℕ

structure Test where
  g : ℕ
  h : ℕ

structure Box where
  p : ℕ
  c : ℕ
  cap : ℕ
  w : ℕ
  tests : List Test

def passes (s : Box) (l : Line) (t : Test) : Bool :=
  let d := l.k - t.g
  let q := scale-l.a
  let r := s.p-l.a
  decide (t.g < l.k) && (
    decide (q*(s.w*scale+d*scale) ≤ d*(l.b*scale+q*t.h)) ||
    (decide (l.a < s.p) &&
     decide (r*(s.w*scale+d*scale)+d*l.a*s.c ≤ d*(l.b*s.p+r*t.h))))

def good (s : Box) (l : Line) : Bool :=
  decide (scale ≤ l.a) || decide (s.cap ≤ l.k) ||
    (decide (s.p ≤ l.a) && decide ((scale-l.a)*s.c ≤ l.b*(scale-s.p))) ||
    s.tests.any (passes s l)

inductive Tree where
  | leaf : Line → Tree
  | fork : Line → Tree → Tree → Tree

def check (s : Box) : Tree → Bool
  | .leaf l => good s l
  | .fork l left right => good s l || (check s left && check s right)

end SingularValueBounds.Lower.Levels
