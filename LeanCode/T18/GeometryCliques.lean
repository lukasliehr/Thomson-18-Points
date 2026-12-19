import T18.GeometryBase
import CAP.Enum.ListSound

/-!
The lists are untrusted proposals. Exhaustiveness is checked below with
CAP.Enum and a finite search over all labelled complete subgraphs.
-/

noncomputable section
open CAP.Enum
namespace Thomson18.Geometry

abbrev Pair := Label × Label
abbrev Triple := Label × Label × Label

def pairFin (p : Pair) : Finset Label := {p.1, p.2}
def triFin (t : Triple) : Finset Label := {t.1, t.2.1, t.2.2}

def pairs : List Pair :=
  [(0,2), (0,3), (0,4), (0,5), (1,14), 
    (1,15), (1,16), (1,17), (2,3), (2,5), 
    (2,6), (2,9), (2,10), (3,4), (3,6), 
    (3,7), (3,11), (4,5), (4,7), (4,8), 
    (4,12), (5,8), (5,9), (5,13), (6,10), 
    (6,11), (6,14), (7,11), (7,12), (7,15), 
    (8,12), (8,13), (8,16), (9,10), (9,13), 
    (9,17), (10,14), (10,17), (11,14), (11,15), 
    (12,15), (12,16), (13,16), (13,17), (14,15), 
    (14,17), (15,16), (16,17)]

def triples : List Triple :=
  [(0,2,3), (2,0,5), (0,3,4), (0,4,5), (14,1,15), 
    (1,14,17), (15,1,16), (16,1,17), (3,2,6), (2,5,9), 
    (6,2,10), (2,9,10), (4,3,7), (3,6,11), (7,3,11), 
    (5,4,8), (4,7,12), (8,4,12), (5,8,13), (9,5,13), 
    (6,10,14), (11,6,14), (7,11,15), (12,7,15), (8,12,16), 
    (13,8,16), (10,9,17), (9,13,17), (14,10,17), (11,14,15), 
    (12,15,16), (13,16,17)]

def pairFaces := (pairs.map pairFin).toFinset
def triFaces := (triples.map triFin).toFinset

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

theorem count_pairs : pairFaces.card = 48 := by decide +kernel
theorem count_triples : triFaces.card = 32 := by decide +kernel

theorem good_pairs : ∀ p ∈ pairs, p.1 ≠ p.2 ∧ edge p.1 p.2 = true :=
  fun p hp => of_decide_eq_true ((allList_iff (fun q : Pair =>
    decide (q.1 ≠ q.2 ∧ edge q.1 q.2 = true)) pairs).mp (by decide +kernel) p hp)

theorem good_triples : ∀ t ∈ triples, (triFin t).card = 3 :=
  fun t ht => of_decide_eq_true ((allList_iff (fun t : Triple =>
    decide ((triFin t).card = 3)) triples).mp (by decide +kernel) t ht)

def allLabels (P : Label → Bool) : Bool := allBelow (fun i => P (Fin.ofNat 18 i)) 18

theorem allLabels_of {P : Label → Bool} (h : allLabels P = true) (i : Label) :
    P i = true := by
  simpa [Fin.ofNat, Nat.mod_eq_of_lt i.isLt] using
    (allBelow_iff (fun k => P (Fin.ofNat 18 k)) 18).mp h i i.isLt

def pairsCover : Bool := allLabels fun i => allLabels fun j =>
  if edge i j then decide ({i,j} ∈ pairFaces) else true

def triplesCover : Bool := allLabels fun i => allLabels fun j =>
  if edge i j then allLabels fun k =>
    if edge i k && edge j k then decide ({i,j,k} ∈ triFaces) else true
  else true

def noFour : Bool := allLabels fun i => allLabels fun j =>
  if edge i j then allLabels fun k =>
    if edge i k && edge j k then allLabels fun l =>
      !(edge i l && edge j l && edge k l)
    else true
  else true

theorem pairsCover_ok : pairsCover = true := by decide +kernel
theorem triplesCover_ok : triplesCover = true := by decide +kernel
theorem noFour_ok : noFour = true := by decide +kernel

end Thomson18.Geometry

