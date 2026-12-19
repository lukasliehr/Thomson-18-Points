import T18.DeleteStrata

/-!
A finite row sweep. The suggested bit index is untrusted. The checker
toggles exactly one tested bit and demands an empty mask at the end.
-/

noncomputable section
open CAP CAP.Enum Finset
open Thomson18.Queue (Vertex vertex edge)
open Thomson18.PriceScan (count18)
open Thomson18.Sweep (atRow joint)
namespace Thomson18.Deletion.Strip
open Trail (Ticket grade cheaper offer)

def pick (m : ℕ) := count18 (Nat.shiftRight (Nat.xor m (m-1)) 1)
def toggle (m j : ℕ) := Nat.xor m (Nat.shiftLeft 1 j)

def evidence (a i j u v : ℕ) :=
  (Nat.blt u 18 && Nat.blt v 18 &&
    Nat.beq (joint a i j) (Nat.lor (Nat.shiftLeft 1 u) (Nat.shiftLeft 1 v))) &&
  (Nat.blt (grade (dv a u) (dv a v)) (grade (dv a i-1) (dv a j-1)) &&
    Nat.beq (count18 (joint a u v)) 2)

def blocked (a i j : ℕ) :=
  frcN (joint a i j) fun m =>
    frcN (pick m) fun u =>
      frcN (pick (toggle m u)) fun v => evidence a i j u v

def peel (a i : ℕ) : ℕ → ℕ → Bool
  | 0,m => Nat.beq m 0
  | n+1,m => Nat.beq m 0 || frcN (pick m) fun j =>
      blocked a i j && peel a i n (toggle m j)

def Covered (g : Graph) (i j : Vertex) :=
  ∃ w : Ticket, joins w.del i j = true ∧ two g w.reply = true ∧
    cheaper g w.alt (offer g i j) = true

variable {g : Graph} {i j : Vertex}

theorem singleton (u k : Vertex) :
    ((1:ℕ) <<< u.val).testBit k.val = (k == u) :=
  have h : u.val = k.val ↔ k = u :=
    ⟨fun q => (Fin.ext q).symm,fun q => congrArg Fin.val q.symm⟩
  have bits : ((2:ℕ)^u.val).testBit k.val = decide (u.val = k.val) := Nat.testBit_two_pow
  (congrArg (fun n : ℕ => n.testBit k.val) (Nat.one_shiftLeft _)).trans
    (bits.trans (Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (h.trans beq_iff_eq.symm))))

theorem exact_two (g : Graph) (i j u v : Vertex)
    (eq : joint (unpack g) i.val j.val = ((1 <<< u.val) ||| (1 <<< v.val))) :
    two g (Ticket.reply ⟨(i,j),(u,v)⟩) = true :=
  have atBit (k : Vertex) : (edge g i k && edge g j k) = ((k == u) || (k == v)) :=
    have right : (((1:ℕ) <<< u.val) ||| (1 <<< v.val)).testBit k.val =
        ((k == u) || (k == v)) :=
      (Nat.testBit_or _ _ _).trans (congrArg₂ Bool.or (singleton u k) (singleton v k))
    (joint_eq g i j k).symm.trans ((congrArg (fun z => z.testBit k.val) eq).trans right)
  (allBelow_iff _ 18).mpr fun l _ => beq_iff_eq.mpr (atBit (vertex l))

theorem evidence_ok {u v : ℕ} (h : evidence (unpack g) i.val j.val u v = true) :
    Covered g i j :=
  have ⟨front,back⟩ := Bool.and_eq_true_iff.mp h
  have ⟨bounds,eq⟩ := Bool.and_eq_true_iff.mp front
  have ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp bounds
  let x : Vertex := ⟨u,Nat.blt_eq.mp hu⟩
  let y : Vertex := ⟨v,Nat.blt_eq.mp hv⟩
  have alt : (Nat.blt (grade (dv (unpack g) x.val) (dv (unpack g) y.val))
      (grade (dv (unpack g) i.val-1) (dv (unpack g) j.val-1)) &&
      Nat.beq (count18 (joint (unpack g) x.val y.val)) 2) = true := back
  have cheap : cheaper g (x,y) (offer g i j) = true :=
    by simpa only [cheaper,offer,degree_eq,common_eq] using alt
  ⟨⟨(i,j),(x,y)⟩,(joins_iff _ _ _).mpr (.inl ⟨rfl,rfl⟩),
    exact_two g i j x y (Nat.beq_eq.mp eq),cheap⟩

theorem blocked_ok (h : blocked (unpack g) i.val j.val = true) : Covered g i j :=
  let m := joint (unpack g) i.val j.val
  evidence_ok (u := pick m) (v := pick (toggle m (pick m))) h

theorem nonzero {m k : ℕ} (on : m.testBit k = true) : ¬Nat.beq m 0 = true :=
  fun h =>
    have hz := Nat.beq_eq.mp h
    (show (0:ℕ).testBit k ≠ true by simp) (hz ▸ on)

theorem keep {m k l : ℕ} (on : m.testBit k = true) (ne : l ≠ k) :
    (toggle m l).testBit k = true :=
  show (m ^^^ (1 <<< l)).testBit k = true from
    by simp only [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_false ne,
      Bool.xor_false,on]

theorem peel_ok : ∀ n m, peel (unpack g) i.val n m = true →
    m.testBit j.val = true → Covered g i j
  | 0,_,h,on => False.elim (nonzero on h)
  | n+1,m,h,on =>
    have sent := (Bool.or_eq_true_iff.mp h).resolve_left (nonzero on)
    have pair : blocked (unpack g) i.val (pick m) = true ∧
        peel (unpack g) i.val n (toggle m (pick m)) = true :=
      Bool.and_eq_true_iff.mp sent
    if eq : pick m = j.val then blocked_ok (eq ▸ pair.1)
    else peel_ok n _ pair.2 (keep on eq)

#print axioms peel_ok
end Thomson18.Deletion.Strip

