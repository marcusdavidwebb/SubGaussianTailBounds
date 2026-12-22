import SingularValueBounds.Lower.Entries
import SingularValueBounds.Lower.Partition
import SingularValueBounds.LowerEntropy.Spread
import SingularValueBounds.LowerGeometry.MomentCertificate
import SingularValueBounds.LowerSupport.Data

/-! # A finite checker for the integrated general lower bound

Each strip fixes a reciprocal-logarithm interval and a tree of affine
level bounds. Its rows cover the third power sum, and each row partitions
the variance. The numerical checks here are evaluated by the kernel.
-/
namespace SingularValueBounds.Lower.Levels
open SubGaussian.UnitLower
open Partition
noncomputable section

structure Strip where
  band : LowerMomentCertificate.ExpBand
  base : ℕ
  step : ℕ
  top : ℕ
  tree : Tree

structure Witness where
  bounds : LowerMomentCertificate.Bounds
  moment : LowerMomentCertificate.Witness
  p : ℕ
  c : ℕ
  b₂ : ℕ
  w : ℕ
  cap : ℕ
  entries : List Entry

def Witness.domain (x : Witness) (d : Strip) (m0 m1 v0 : ℕ) : Domain :=
  ⟨m0,m1,v0,d.band.uLo,d.band.uHi,x.bounds.M,x.bounds.R,x.b₂,x.cap,x.w⟩

def Witness.box (x : Witness) : Box :=
  ⟨x.p,x.c,x.cap,x.w,x.entries.flatMap Entry.tests⟩

def Strip.valid (d : Strip) (i : ℕ) : Bool :=
  decide (d.band.uLo = i*250000000 ∧ d.band.uHi = (i+1)*250000000) &&
  d.band.check && ruleCheck d.base d.step d.top (i*25000) d.tree

def checkCell (d : Strip) (m0 m1 v0 v1 : ℕ) (x : Witness) : Bool :=
  decide (0 < x.bounds.M ∧ x.cap ≤ d.top) &&
  LowerMomentCertificate.check d.band ⟨m0,m1,v0,v1⟩ x.bounds x.moment &&
  LowerEntropy.spreadOK m0 m1 v0 v1 d.band.uHi x.p x.c x.b₂ &&
  residualOK x.w x.bounds.W x.b₂ x.bounds.R &&
  EntriesValid (x.domain d m0 m1 v0) (LowerSupport.lookup (m0 / 50000000)) x.entries &&
  check x.box d.tree

def accepted (d : Strip) : Partition.DataProp Witness :=
  fun m0 m1 v0 v1 w => checkCell d m0 m1 v0 v1 w = true

theorem cover_chunk (d : Strip) (start stop : ℕ) (rows : List (List (Cell Witness)))
    (h : testRows (checkCell d) start rows = true) (hs : start + rows.length = stop) :
    Covers (accepted d) start stop := by
  rw [← hs]
  exact testRows_sound (test := checkCell d) (fun _ _ _ _ _ hh => hh) start rows h

def Certified (i : ℕ) : Prop :=
  ∃ d : Strip, d.valid i = true ∧ Covers (accepted d) 0 200

end
end SingularValueBounds.Lower.Levels
