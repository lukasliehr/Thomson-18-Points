import T18.DeleteRanks

/-!
The optimized recursion computes exactly the same Boolean as the
already verified price-only and image-aware walkers.
-/

noncomputable section
open CAP CAP.Enum
open Thomson18.Queue (Vertex)
namespace Thomson18.Deletion.Speed

def keep (a : ℕ) (d e : Pair) :=
  if adj a e.1 e.2 || !(common a e == 2)
    then true else Nat.ble (costOf a d) (costOf a e)

def holds (a : ℕ) (d e : Pair) :=
  let tie := !joins d e.1 e.2 && Nat.beq (common a e) 2 && Nat.beq (costOf a d) (costOf a e)
  !tie || Nat.ble (detail a d) (detail a e)

theorem keep_eq (g : Graph) (d : Pair) : keep (Strip.unpack g) d = keeps g d :=
  funext fun e => by simp only [keep,keeps,adj_eq,common_eq,cost_eq]

theorem holds_eq (g : Graph) (d : Pair) : holds (Strip.unpack g) d = Refine.holds g d :=
  funext fun e => by simp only [holds,Refine.holds,Refine.tied,common_eq,cost_eq,detail_eq]

def relay (g : Graph) (c : Candidate) (m : Marks) (next : Funded.NextStep) (child r : ℕ) :=
  two g c && frcN (Strip.unpack child) fun a =>
    !allList (keep a c.del) (c.alt::m) ||
    !allList (holds a c.del) (c.alt::m) || next (c.extend m) child r

theorem relay_eq (g : Graph) (c : Candidate) (m : Marks) (next : Funded.NextStep) :
    relay g c m next = Funded.relay g c m next :=
  funext fun child => funext fun r =>
    by simp only [relay,Funded.relay,Strip.force,keep_eq,holds_eq]

def branch (g a cap : ℕ) (m : Marks) (next : Funded.NextStep) (i j : Vertex) :=
  Forest.action g a cap (relay g (Funded.proposal a i j) m next) i j

theorem branch_eq (g a r : ℕ) (m : Marks) (next : Funded.NextStep) :
    branch g a r m next = Funded.branch g a r m next :=
  funext fun i => funext fun j =>
    congrArg (fun k => Forest.action g a r k i j) (relay_eq g (Funded.proposal a i j) m next)

def advance (n : ℕ) (next : Funded.NextStep) (m : Marks) (g cap : ℕ) :=
  frcN (Strip.unpack g) fun a =>
    Funded.inspect n (Forest.sweep (branch g a cap m next) a)
      (Forest.peak a 18) (Strip.surplus a) (Strip.fours a)

theorem advance_eq : advance = Funded.advance :=
  funext fun n => funext fun next => funext fun m => funext fun g => funext fun cap =>
    by simp only [advance,Funded.advance,branch_eq]

def run (here : ℕ → Graph → Bool) : ℕ → Funded.NextStep
  | 0 => fun _ g _ => here 0 g
  | n+1 => fun m g r => here (n+1) g && advance n (run here n) m g r

theorem funded_eq (j : Fin 9) : ∀ n, run (Funded.current j) n = Funded.run j n
  | 0 => by rw [run,Funded.run]
  | n+1 => by simp only [run,Funded.run,advance_eq,funded_eq j n]

theorem image_eq (b : Images.Book) : ∀ n, run (Images.current b) n = Images.run b n
  | 0 => by rw [run,Images.run]
  | n+1 => by simp only [run,Images.run,advance_eq,image_eq b n]

def pay (col : Fin 9) (g : Graph) :=
  frcN g fun k => run (Funded.current col) 5 [] k (Trail.grade 11 11)
def find (book : Images.Book) (g : Graph) :=
  frcN g fun k => run (Images.current book) 5 [] k (Trail.grade 11 11)

theorem pay_eq (col : Fin 9) : pay col = Funded.check col :=
  funext fun g => by simp only [pay,Funded.check,funded_eq]

theorem find_eq (book : Images.Book) : find book = Images.check book :=
  funext fun g => by simp only [find,Images.check,image_eq]

#print axioms pay_eq
#print axioms find_eq
end Thomson18.Deletion.Speed

