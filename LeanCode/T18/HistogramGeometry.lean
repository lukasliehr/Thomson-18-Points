import T18.HistogramShared

/-! Common geometry for the 27 non-all-contact comparisons. There are only
three ordered domain types. Build each determinant from its 11 signed terms
and evaluate its shape once for all rows. -/
noncomputable section
namespace Thomson18.Histogram.Shared
open CAP CAP.Bernstein Crossing Crossing.Bern

/-- 48 fractional bits on the integer-scaled contact grid. -/
def unitD : ℕ := 10^9 * 2^48
def geoGrid := Plain.grid 24 224 84 (2^99)

def raw (a b c : Bool) : ℕ :=
  let terms := cone (2^48) (Code.span a) (Code.span b) (Code.span c)
  2^83 * ones 224 (cube 24) + packed geoGrid posC terms - packed geoGrid negC terms

def determinant (a b c : Bool) : Array :=
  let word := raw a b c
  ⟨24,224,84,2^99,⟨224,2^99,1,14⟩,word,rootX geoGrid word⟩

def Ready (a b c : Bool) : Prop :=
  let D := determinant a b c
  rootOk D.wide D.power = true ∧
  budget D.wide D.compression = true ∧
  dominates D.wide D.compression (rootX D.wide D.power) D.narrow = true ∧
  ConeOK D.wide D.power unitD (Code.span a) (Code.span b) (Code.span c)

private theorem of_ready {a b c : Bool} (h : Ready a b c) :
    Geometry a b c (determinant a b c) unitD :=
  ⟨⟨h.1,capacity h.2.1,h.2.2.1⟩,h.2.2.2⟩

set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem free : Geometry false false false (determinant false false false) unitD :=
  of_ready (by unfold Ready ConeOK; decide +kernel)

theorem single : Geometry false false true (determinant false false true) unitD :=
  of_ready (by unfold Ready ConeOK; decide +kernel)

theorem double : Geometry false true true (determinant false true true) unitD :=
  of_ready (by unfold Ready ConeOK; decide +kernel)

theorem paired {r : Index} {a b c : Bool} {S : Array} {s : ℕ}
    (hg : Geometry a b c (determinant a b c) unitD)
    (hs : S.Verified) (he : (determinant a b c).thin = S.thin)
    (tree : Bern.Safe S.thin S.narrow (determinant a b c).narrow)
    (hp : 0 < s) (h : (Code.program r a b c).agreesR S.wide S.power s = true) :
    TripleCheck r a b c :=
  certified hg hs he tree hp h

#print axioms free
#print axioms single
#print axioms double
#print axioms paired
end Thomson18.Histogram.Shared
