import T18.DeleteRoutes
import T18.DeleteFundedOrdered

/-! Preferred deletion, with graph-keyed terminal replies shared
between all histories. Every hit is certified against the dictionary. -/

noncomputable section
open CAP CAP.Enum Finset Thomson18.Drawing
open Thomson18.Queue (Vertex)
open scoped Classical
namespace Thomson18.Deletion.Images
open Funded (NextStep advance next_ok branch_swap proposal relay relay_ok ends)

def current (book : Book) (n g : ℕ) := Funded.current 8 n g || book.seen g

def run (book : Book) : ℕ → NextStep
  | 0 => fun _ g _ => current book 0 g
  | n+1 => fun m g r => current book (n+1) g &&
      advance n (run book n) m g r

variable {T A : Atlas} {x u y v : Label} {n k : ℕ} {book : Book}
variable {p : Equiv.Perm Vertex} {xs : List Whole.Block} {g : Graph}

theorem split_run {g cap : ℕ} {m : Marks} (h : run book (n+1) m g cap = true) :
    current book (n+1) g = true ∧ advance n (run book n) m g cap = true :=
  by simpa only [run,Bool.and_eq_true] using h


def Ready (book : Book) (n : ℕ) (A : Atlas) (p : Equiv.Perm Vertex) :=
  ∃ g cap m, Reads A g p ∧ Records A p m ∧ Trail.Upper A cap ∧ run book n m g cap = true

theorem Ready.undo (s : A.Cut x u y v) (least : A.Least x y) (best : Refine.Best A x y)
    (env : A.Envelope n) (len : n+1 ≤ 5) (goal : Debt.Goal A n)
    (h : Ready book (n+1) (A.split x u y v) p) : Ready book n A p :=
  have ⟨g,cap,m,read,marks,upper,ok⟩ := h
  have ⟨z,mask⟩ := next_ok n g cap m (run book n) (split_run ok).2
  have small : n ≤ 5 := by omega
  have test := Trail.trial_ok s least env small goal read upper z
  have ⟨eligible,price,ct⟩ := Forest.required len test (Trail.budget_ok s env read)
  have act := Forest.query mask (branch_swap _ _ _ _ _) eligible
  have go := Forest.not_blocked s least env small read
  let i := p.symm x
  let j := p.symm y
  let c := proposal (Strip.unpack g) i j
  let child := Forest.erase g i j
  have step := Forest.descend (relay g c m (run book n)) act price ct go
  have rd := Forest.down s read
  have del : Ends p c.del x y := ends p (Strip.unpack g) x y
  have ⟨marked,doneB⟩ :=
    relay_ok (c := c) (next := run book n) (r := Trail.offer g i j)
      s least best read marks del rd step
  have bound : Trail.Upper A (Trail.offer g i j) :=
    .inr ⟨x,u,y,v,s.allow,(Trail.offer_eq s read).symm⟩
  ⟨child,_,_,rd,marked,bound,doneB⟩

theorem Ready.descend (path : Refine.Path T A k) :
    ∀ n, n+k ≤ 5 → A.Envelope n → Debt.Goal A n → Ready book (n+k) T p → Ready book n A p :=
  Refine.Path.rec
    (motive := fun B j _ => ∀ n, n+j ≤ 5 → B.Envelope n → Debt.Goal B n →
      Ready book (n+j) T p → Ready book n B p)
    (fun _ _ _ _ h => h)
    (fun {_ _ _ _ _ j} s hm best _ ih l len env goal h =>
      have eq : l+1+j = l+(j+1) := by omega
      Ready.undo s hm best env (by omega) goal
        (ih (l+1) (eq.trans_le len) (s.bounds env) (goal.up s hm) (eq.symm ▸ h)))
    path


theorem at_zero (book : Book) (m : Marks) (g cap : ℕ) :
    run book 0 m g cap = current book 0 g :=
  by rw [run]

theorem now_ok (book : Book) (m : Marks) (g cap n : ℕ) :
    run book n m g cap = true → current book n g = true :=
  Nat.casesOn (motive := fun k => run book k m g cap = true → current book k g = true) n
    (fun h => (at_zero book m g cap).symm.trans h)
    (fun k h => (split_run (book := book) (m := m) (g := g) (cap := cap) (n := k) h).1)



def check (b : Book) (g : Graph) :=
  frcN g fun q => run b 5 [] q (Trail.grade 11 11)

def Solved (xs : List Whole.Block) (g : Graph) : Prop :=
  ∀ (T A : Atlas) (p : Equiv.Perm Vertex) (k : ℕ), Reads T g p → Refine.Path T A k →
    k ≤ 5 → A.Envelope 0 → (univ.filter fun i => A.degree i = 4).card ≤ 4+k → Outcome xs A

theorem sound (valid : book.valid xs = true) (ok : check book g = true) : Solved xs g :=
  fun T A p k read path hd env bound =>
    have root : Ready book 5 T p :=
      ⟨g,_,[],read,by simp [Records],.inl rfl,
        Strip.force_ok g (fun q => run book 5 [] q (Trail.grade 11 11)) ok⟩
    have lift : A.Envelope (5-k) :=
      ⟨fun i => (env.1 i).trans (by omega),env.2.1,env.2.2.trans (by omega)⟩
    have self : Debt.Goal A (5-k) := ⟨A,0,Nat.zero_le _,.start,env⟩
    have start : Ready book (5-k+k) T p := (Nat.sub_add_cancel hd).symm ▸ root
    have ⟨q,cap,m,rd,_,_,proof⟩ := Ready.descend path (5-k) (by omega) lift self start
    have here := now_ok book m q cap (5-k) proof
    (Bool.or_eq_true_iff.mp here).elim
      (fun paid => Or.inl (Funded.terminal (column := 8) rd env (by omega)
        ((Funded.exposed 8 q (5-k)).symm.trans paid)))
      (Book.answer valid rd)

def Done (xs : List Whole.Block) (keys : List Graph) := ∀ g ∈ keys, Solved xs g

theorem verified {keys : List Graph}
    (valid : book.valid xs = true) (ok : allList (check book) keys = true) : Done xs keys :=
  fun g hg => sound valid ((allList_iff _ _).mp ok g hg)

theorem include_paid {keys paid : List Graph} (pays : Funded.Paid paid)
    (others : Done xs (Forest.without paid keys)) : Done xs keys :=
  fun g hg => if h : g ∈ paid then
    have ⟨j,proof⟩ := pays g h
    fun _ _ _ _ read path hd env four =>
      .inl (Funded.sound (col := j) proof read path hd env four)
  else others g (List.mem_filter.mpr ⟨hg,by simp [h]⟩)

/-- A reduction of a verified ordered prefix into a small list of
residual roots leaves only the suffix for the traversal premise. -/
theorem finish_prefix {keys rest tail : List Graph} (reduction : Forest.Reduction keys rest)
    (solved : Done xs rest)
    (generation : Generation.Priority.Reached 18 (keys++tail))
    (other : Refine.Walks xs (Funded.Ordered.remaining tail)) : Cover.Traversal xs :=
  fun _ A n hs hn path env bound =>
    if cut : Cover.CutPair A.edge then .inr (.inr cut)
    else
      have ⟨B,seed,pref⟩ := Refine.restart hs hn path env
      have conn := Generation.linked_of_no_cut seed.sphere.toRegular pref.original cut
      have ⟨g,hg,p,read⟩ := Generation.Priority.root generation seed conn
      have goal : Debt.Goal B 5 := ⟨A,n,hn,pref.original,env⟩
      have live : ¬Forest.Dead g := fun no => no B p read goal
      if hit : g ∈ keys then
        solved g ((reduction g hit).resolve_left live) B A p n read pref hn env bound
      else if paid : g ∈ Funded.Ordered.keys then
        have ⟨j,h⟩ := Funded.Ordered.paid g paid
        Or.inl (Funded.sound (col := j) h read pref hn env bound)
      else
        have ht : g ∈ tail := (List.mem_append.mp hg).resolve_left hit
        have current : g ∈ Forest.without Funded.Ordered.keys tail :=
          List.mem_filter.mpr ⟨ht,by simp [paid]⟩
        have mem := (Forest.Trial.closed.skip _ g current).resolve_left live
        have table := Forest.restore_all
          (a := Forest.without Forest.Trial.roots (Forest.without Funded.Ordered.keys tail)) other
        Refine.resolve read (table g mem) seed hn pref env bound

#print axioms sound
#print axioms finish_prefix
end Thomson18.Deletion.Images

