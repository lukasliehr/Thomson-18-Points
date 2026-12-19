import T18.DeleteWalk

/-!
A representative among relabellings of the current graph can be chosen
afresh at every step. A verified automorphism may eliminate all moves
it sends to smaller pairs, provided it preserves every stored box pair.
-/

noncomputable section
open Thomson18.Drawing
open Thomson18.Queue (Vertex edge Code allPairs allPairs_sound applyCode)
open CAP.Enum
open scoped Classical
namespace Thomson18.Deletion.Refine

variable {T : Atlas} {p : Equiv.Perm Vertex} {g : Graph} {m : Marks}

def number (i j : Vertex) := 2^i.val + 2^j.val

def fixes (m : Marks) (c : Code) :=
  allList (fun e => joins e (c.fn e.1) (c.fn e.2)) m

def symmetry (g : Graph) (m : Marks) (c : Code) :=
  (fixes m c && c.valid) && allPairs fun i j => edge g i j == edge g (c.fn i) (c.fn j)

def earlier (g : Graph) (m : Marks) (i j : Vertex) (c : Code) :=
  Nat.blt (number (applyCode c.rev i) (applyCode c.rev j)) (number i j) && symmetry g m c

theorem rename (h : Reads T g p) (records : Records T p m) {c : Code}
    (ok : symmetry g m c = true) :
    ∃ q : Equiv.Perm Vertex, Reads T g q ∧ Records T q m ∧
      ∀ x, q.symm x = applyCode c.rev (p.symm x) :=
  have ⟨front,table⟩ := Bool.and_eq_true_iff.mp ok
  have ⟨fixed,valid⟩ := Bool.and_eq_true_iff.mp front
  let q := (c.perm valid).trans p
  have read : Reads T g q :=
    fun i j => (iff_of_eq (congrArg (· = true) (eq_of_beq (allPairs_sound table i j)))).trans
      (h (c.fn i) (c.fn j))
  have keep : Records T q m :=
    fun e he =>
      have ⟨a,b,box⟩ := records e he
      have ends := (joins_iff _ _ _).mp ((allList_iff _ _).mp fixed _ he)
      show ∃ a b, T.Box (p (c.fn e.1)) a (p (c.fn e.2)) b from
        ends.elim
          (fun eq => ⟨a,b,by simpa only [← eq.1,← eq.2] using box⟩)
          (fun eq => ⟨b,a,by simpa only [← eq.1,← eq.2] using box.rot.rot⟩)
  ⟨q,read,keep,fun _ => rfl⟩

/-- No group closure or completeness hypothesis is needed. -/
theorem representative (h : Reads T g p) (records : Records T p m)
    (x y : Label) (autos : List Code) :
    ∃ q : Equiv.Perm Vertex, Reads T g q ∧ Records T q m ∧
      autos.any (earlier g m (q.symm x) (q.symm y)) = false :=
  let valid (n : ℕ) := ∃ q : Equiv.Perm Vertex, Reads T g q ∧ Records T q m ∧
      n = number (q.symm x) (q.symm y)
  have ex : ∃ n, valid n := ⟨_,p,h,records,rfl⟩
  have ⟨q,read,marks,eq⟩ := Nat.find_spec ex
  have notBetter : ¬autos.any (earlier g m (q.symm x) (q.symm y)) = true :=
    fun better =>
      have ⟨c,_,cert⟩ := List.any_eq_true.mp better
      have ⟨lt,ok⟩ := Bool.and_eq_true_iff.mp cert
      have ⟨u,rd,rm,act⟩ := rename (c := c) read marks ok
      have less : number (u.symm x) (u.symm y) < Nat.find ex :=
        (congrArg₂ number (act x) (act y)).trans_lt ((Nat.blt_eq.mp lt).trans_eq eq.symm)
      Nat.find_min ex less ⟨u,rd,rm,rfl⟩
  ⟨q,read,marks,Bool.eq_false_iff.mpr notBetter⟩

#print axioms representative
end Thomson18.Deletion.Refine
