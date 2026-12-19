import T18.HistogramStage52

/-! Replace each remaining real comparison by packed integer witnesses.
A free row needs four initial ordered octants, and a double-contact
row needs only the three ordered pairs of sides. -/
noncomputable section
namespace Thomson18.Histogram.Order.Numerical
open CAP.Bernstein Crossing Crossing.Bern
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

def Bound (r : Index) (contact : Bool) (d q X x : ℕ) : Prop :=
  0 < d ∧ (Code.program r false contact contact).agreesR Mixed.wide X d = true ∧
  budget Mixed.wide (Mixed.cfg q) = true ∧ rootOk Mixed.wide X = true ∧
  dominates Mixed.wide (Mixed.cfg q) (rootX Mixed.wide X) x = true

def Octant (x i j k : ℕ) : Prop :=
  ∃ t : Cut, run 0 t (region i j k)
    (Mixed.oct x i j k) (Mixed.oct Mixed.freeGrid i j k) = true
def Section (x i j : ℕ) : Prop :=
  ∃ t : Cut, run 2 t (square 1 2 i j)
    (Mixed.sector x 1 2 i j) (Mixed.sector Mixed.doubleGrid 1 2 i j) = true

def Free (r : Index) : Prop :=
  ∃ d q X x, Bound r false d q X x ∧
    Octant x 0 0 0 ∧ Octant x 1 0 0 ∧ Octant x 1 1 0 ∧ Octant x 1 1 1
def Double (r : Index) : Prop :=
  ∃ d q X x, Bound r true d q X x ∧
    Section x 0 0 ∧ Section x 1 0 ∧ Section x 1 1

theorem Octant.safe {x i j k : ℕ} (h : Octant x i j k) :
    Holds x Mixed.freeGrid i j k := by
  obtain ⟨t,ht⟩ := h
  exact sound 0 t _ _ _ ht

theorem Section.safe {x i j : ℕ} (h : Section x i j) :
    Within 2 1 2 x Mixed.doubleGrid i j := by
  obtain ⟨t,ht⟩ := h
  exact sound 2 t _ _ _ ht

theorem Free.checked {r : Index} (h : Free r) : TripleCheck r false false false := by
  obtain ⟨d,q,X,x,⟨positive,binding,bd,rt,dm⟩,a,b,c,e⟩ := h
  have regions : Four x Mixed.freeGrid := ⟨a.safe,b.safe,c.safe,e.safe⟩
  exact free (r := r) (q := q) (X := X) (x := x) (d := d)
    (Mixed.verified bd rt dm) regions.safe Mixed.freeGrid_eq positive binding

theorem Double.checked {r : Index} (h : Double r) : TripleCheck r false true true := by
  obtain ⟨d,q,X,x,⟨positive,binding,bd,rt,dm⟩,a,b,c⟩ := h
  have regions : Three 2 1 2 x Mixed.doubleGrid := ⟨a.safe,b.safe,c.safe⟩
  exact double (r := r) (q := q) (X := X) (x := x) (d := d)
    (Mixed.verified bd rt dm) regions.double_safe Mixed.doubleGrid_eq positive binding

structure Stage52Data : Prop where
  row40 : Free 4
  row72 : Double 7
  row62 : Double 6
  row82 : Double 8
  row80 : Free 8

theorem Stage52Data.triples (h : Stage52Data) : TripleChecks :=
  Stage52.Remaining.triples
    ⟨h.row40.checked,h.row72.checked,h.row62.checked,h.row82.checked,h.row80.checked⟩

#print axioms Free.checked
#print axioms Double.checked
#print axioms Stage52Data.triples
end Thomson18.Histogram.Order.Numerical

