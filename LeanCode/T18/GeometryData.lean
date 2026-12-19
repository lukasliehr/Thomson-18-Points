import T18.GeometryDet
import T18.GeometryCliques

/-!
A triangle certificate tests the proposed supporting plane at every other
vertex. A nonedge certificate gives an oriented basis in which xᵢ + 2xⱼ
has nonnegative coordinates of sum strictly less than three.
-/

noncomputable section
open CAP.Enum
namespace Thomson18.Geometry

def proposal : Label → Label → Triple :=
  ![![(0,0,0),(10,16,15),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,6,3),(3,7,4),(4,8,5),(2,5,9),(0,9,6),(0,6,7),(0,7,8),(0,8,9),(2,14,3),(3,15,4),(4,16,5),(2,5,17)],
   ![(0,0,0),(0,0,0),(2,17,14),(3,14,15),(4,15,16),(5,16,17),(1,11,10),(1,12,11),(1,13,12),(1,10,13),(10,17,14),(11,14,15),(12,15,16),(13,16,17),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
   ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,7,8),(0,0,0),(0,0,0),(3,7,4),(3,8,5),(0,0,0),(0,0,0),(3,6,11),(4,15,16),(5,13,9),(6,10,14),(1,12,11),(1,13,12),(9,17,10)],
   ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,8,9),(0,0,0),(0,0,0),(2,4,8),(2,4,9),(2,10,6),(0,0,0),(4,7,12),(5,16,17),(6,14,11),(7,11,15),(1,13,12),(1,10,13)],
   ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,6,3),(0,0,0),(0,0,0),(2,5,9),(2,17,14),(3,11,7),(0,0,0),(5,8,13),(1,11,10),(7,15,12),(8,12,16),(1,10,13)],
   ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,6,3),(2,7,4),(0,0,0),(0,0,0),(2,9,10),(3,14,15),(4,12,8),(0,0,0),(1,11,10),(1,12,11),(8,16,13),(9,13,17)],
   ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,11,7),(4,16,5),(2,9,10),(0,0,0),(0,0,0),(7,15,8),(8,17,9),(0,0,0),(11,14,15),(1,13,12),(10,17,14)],
   ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(4,12,8),(2,5,17),(6,9,14),(0,0,0),(0,0,0),(8,16,9),(11,14,15),(0,0,0),(12,15,16),(1,10,13)],
   ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(5,13,9),(6,9,17),(6,15,7),(0,0,0),(0,0,0),(1,11,10),(12,15,16),(0,0,0),(13,16,17)],
   ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(6,14,7),(7,16,8),(0,0,0),(10,17,14),(1,12,11),(13,16,17),(0,0,0)],
   ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(6,14,11),(4,15,16),(9,13,17),(0,0,0),(13,15,14),(11,17,16),(0,0,0)],
   ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(7,15,12),(5,16,17),(0,0,0),(0,0,0),(10,16,15),(12,14,17)],
   ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(8,16,13),(13,15,14),(0,0,0),(0,0,0),(11,17,16)],
   ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(12,14,17),(10,16,15),(0,0,0),(0,0,0)],
   ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,13,12),(0,0,0)],
   ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,10,13)],
   ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
   ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]]

def coeff (i j b c : Label) : ℤ := detI i b c + 2 * detI j b c

def excludes (i j a b c : Label) : Bool :=
  decide (54000000000000 < coeff i j b c ∧
    54000000000000 < coeff i j c a ∧ 54000000000000 < coeff i j a b ∧
    coeff i j b c + coeff i j c a + coeff i j a b + 216000000000000 < 3 * detI a b c)

def excludesAll : Bool := allLabels fun i => allLabels fun j =>
  if i < j ∧ edge i j = false then
    excludes i j (proposal i j).1 (proposal i j).2.1 (proposal i j).2.2
  else true

def faces (a b c : Label) : Bool :=
  decide (18000000000000 < detI a b c) &&
  allLabels fun i =>
    if i = a ∨ i = b ∨ i = c then true
    else decide (detI i b c + detI i c a + detI i a b + 72000000000000 < detI a b c)

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

theorem excludesAll_ok : excludesAll = true := by decide +kernel
theorem allFaces_ok : allList (fun t : Triple => faces t.1 t.2.1 t.2.2) triples = true :=
  by decide +kernel

theorem excludes_ok {i j : Label} (hij : i < j) (h : edge i j = false) :
    excludes i j (proposal i j).1 (proposal i j).2.1 (proposal i j).2.2 = true := by
  simpa [hij,h] using allLabels_of (allLabels_of excludesAll_ok i) j

theorem faces_ok (t : Triple) (ht : t ∈ triples) :
    faces t.1 t.2.1 t.2.2 = true :=
  (allList_iff (fun t : Triple => faces t.1 t.2.1 t.2.2) triples).mp allFaces_ok t ht

theorem edge_symm (i j : Label) : edge i j = edge j i := by
  simp only [edge, approx, ne_comm, mul_comm]
  exact decide_eq_decide.mpr Iff.rfl

theorem covers_pair (i j : Label) (h : edge i j = true) : ({i,j} : Finset Label) ∈ pairFaces := by
  simpa [h] using allLabels_of (allLabels_of pairsCover_ok i) j

theorem covers_tri (i j k : Label)
    (hij : edge i j = true) (hik : edge i k = true) (hjk : edge j k = true) :
    ({i,j,k} : Finset Label) ∈ triFaces := by
  have hh := allLabels_of (allLabels_of triplesCover_ok i) j
  rw [if_pos hij] at hh
  simpa [hik,hjk] using allLabels_of hh k

theorem four_impossible (i j k l : Label)
    (hij : edge i j = true) (hik : edge i k = true) (hjk : edge j k = true)
    (hil : edge i l = true) (hjl : edge j l = true) (hkl : edge k l = true) : False := by
  have hh := allLabels_of (allLabels_of noFour_ok i) j
  rw [if_pos hij] at hh
  have h' := allLabels_of hh k
  simp only [hik, hjk, Bool.and_self, ↓reduceIte] at h'
  simpa [hil,hjl,hkl] using allLabels_of h' l

end Thomson18.Geometry

