import T18.DeleteRangePilot

/-!
Erase one undirected graph6 bit. The 156-entry inverse address table
is checked on every pair once. No child graph is supplied by a file.
-/
noncomputable section
open Thomson18.Queue (Vertex vertex edge)
open Thomson18.Drawing
open CAP
namespace Thomson18.Deletion.Forest

def address (i j : Vertex) : ℕ :=
  let u := min i.val j.val
  let v := max i.val j.val
  155 - (u + v*(v-1)/2)

def decode (n : ℕ) : Pair :=
  let w := slot 10 0x804010460184622008120883280a1288a3290c0304c230cc4314e0384e238ce4394e640101409034110541907481214892349125499274a1405054250d445154651d48525605856258d645956659d685a56a60181609836118561987621896298b681a1689a3691a5699a76a1a96a9ab6b1c0705c270dc4715c671dc8725ca72dcc735e0785e278de4795e679de87a5ea7adec7b5ee8020180a038120581a078220982a0b8320d83a0f8822188a238922589a278a2298aa2b8b22d8ba2f8c00000000 n
  (vertex (Nat.land 31 w),vertex (Nat.shiftRight w 5))

theorem decoder : ∀ i j : Vertex, i ≠ j → joins (decode (address i j)) i j = true :=
  by decide +kernel

theorem addr_comm (i j : Vertex) : address i j = address j i :=
  by simp only [address,min_comm i.val j.val,max_comm i.val j.val]

variable {g : Graph} {i j u v : Vertex}

theorem same_bit (ij : i ≠ j) (uv : u ≠ v) :
    address i j = address u v ↔ joins (i,j) u v = true :=
  have forward (e : address i j = address u v) : joins (i,j) u v = true :=
    have h := (joins_iff _ _ _).mp (decoder i j ij)
    have k : joins (decode (address i j)) u v = true := e.symm ▸ decoder u v uv
    have k' := (joins_iff _ _ _).mp k
    (joins_iff _ _ _).mpr (show (i=u ∧ j=v) ∨ (i=v ∧ j=u) by grind)
  have reverse (h : joins (i,j) u v = true) : address i j = address u v :=
    ((joins_iff _ _ _).mp h).elim (fun e => congrArg₂ address e.1 e.2)
      (fun e => (congrArg₂ address e.1 e.2).trans (addr_comm _ _))
  ⟨forward,reverse⟩

theorem read_bit (g : Graph) (ne : i ≠ j) :
    edge g i j = g.testBit (address i j) :=
  if h : i.val < j.val then
    by simpa only [edge,Nat.blt_eq.mpr h,if_true,address,min_eq_left h.le,max_eq_right h.le]
      using Wires.upper_eq g i.val j.val
  else
    have b : j.val < i.val := lt_of_le_of_ne (le_of_not_gt h) (fun eq => ne (Fin.ext eq.symm))
    have f := Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp h)
    by simpa only [edge,f,Bool.false_eq_true,if_false,Nat.blt_eq.mpr b,Bool.true_and,
      address,min_eq_right b.le,max_eq_left b.le] using Wires.upper_eq g j.val i.val

def erase (g : Graph) (i j : Vertex) := Nat.xor g (Nat.shiftLeft 1 (address i j))

theorem erase_comm (g : Graph) (i j : Vertex) : erase g i j = erase g j i :=
  congrArg (fun n => Nat.xor g (Nat.shiftLeft 1 n)) (addr_comm i j)

theorem bit_remove (g p q : ℕ) (on : g.testBit p = true) :
    (g ^^^ (1 <<< p)).testBit q = (g.testBit q && !decide (p=q)) :=
  if e : p=q then
    by simp only [← e,Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow_self,on,
      decide_true,Bool.not_true,Bool.and_false,Bool.xor_self]
  else by simp only [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_false e,
    Bool.not_false,Bool.and_true,Bool.xor_false]

theorem no_loop (g : Graph) (i : Vertex) : edge g i i = false :=
  have f : Nat.blt i.val i.val = false :=
    Bool.eq_false_iff.mpr (fun bad => Nat.lt_irrefl _ (Nat.blt_eq.mp bad))
  by simp only [edge,f,Bool.false_eq_true,if_false,Bool.false_and]

theorem removed (adj : edge g i j = true) (u v : Vertex) :
    edge (erase g i j) u v = (edge g u v && !joins (i,j) u v) :=
  if uv : u=v then by simp only [uv,no_loop,Bool.false_and]
  else
    have ij : i ≠ j := fun e => by simp [e,edge,Nat.blt_eq] at adj
    have on := (read_bit g ij).symm.trans adj
    have overlap : decide (address i j = address u v) = joins (i,j) u v :=
      Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (same_bit ij uv))
    (read_bit (erase g i j) uv).trans ((bit_remove _ _ _ on).trans
      (congrArg₂ Bool.and (read_bit g uv).symm (congrArg Bool.not overlap)))

variable {A : Atlas} {x a y b : Label} {p : Equiv.Perm Vertex}

theorem down (s : A.Cut x a y b) (h : Reads (A.split x a y b) g p) :
    Reads A (erase g (p.symm x) (p.symm y)) p :=
  have adj := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (need_split s h)).1).1).1
  let c : Candidate := ⟨(p.symm x,p.symm y),(0,0),erase g (p.symm x) (p.symm y)⟩
  have del : Ends p c.del x y := .inl ⟨p.apply_symm_apply _,p.apply_symm_apply _⟩
  have hr : removes g c = true :=
    Trail.Row.pairs (fun u v => beq_iff_eq.mpr (removed adj u v))
  step_down s h del hr

theorem not_blocked (s : A.Cut x a y b) (least : A.Least x y)
    {n : ℕ} (e : A.Envelope n) (hn : n ≤ 5) (h : Reads (A.split x a y b) g p) :
    ¬Strip.blocked (Strip.unpack g) (p.symm x).val (p.symm y).val = true :=
  fun bad =>
    have ⟨w,join,two,cheap⟩ := Strip.blocked_ok (g := g) (i := p.symm x) (j := p.symm y) bad
    have alt := alt_ends (c := w.reply) s h (ends_of_joins join) two
    Trail.no_cheaper s least e hn h alt cheap

#print axioms down
#print axioms not_blocked
end Thomson18.Deletion.Forest

