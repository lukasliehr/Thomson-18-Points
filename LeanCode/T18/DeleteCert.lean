import T18.DeleteFlexible

/-!
A deletion walk certified in pieces. A node carries either one Boolean
evaluation of its whole subtree, or one evaluation of its own step
against a list of child states, each of which is certified in turn.
Every piece may use its own reply dictionary and price column. The
kernel memory of a root is then bounded by its largest piece.
-/
noncomputable section
open CAP CAP.Enum Finset Thomson18.Drawing
open Thomson18.Queue (Vertex)
namespace Thomson18.Deletion.Images.Pieces
open Funded (NextStep advance next_ok branch_swap proposal relay relay_ok ends)
open Flexible (accepted answer search_hit)

/-- A child state: marks, graph and score ceiling. -/
abbrev Entry := Marks × ℕ × ℕ

def lookup (L : List Entry) : NextStep := fun m g r =>
  L.any fun e => Nat.beq e.2.1 g && (Nat.beq e.2.2 r && decide (e.1 = m))

theorem lookup_mem {L : List Entry} {m : Marks} {g r : ℕ} (h : lookup L m g r = true) :
    (m,g,r) ∈ L := by
  obtain ⟨e,he,ok⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq] at ok
  obtain ⟨hg,hr,hm⟩ := ok
  obtain ⟨a,b,c⟩ := e
  have eq : (a,b,c) = (m,g,r) := by
    simp only [Prod.mk.injEq]
    exact ⟨hm,hg,hr⟩
  exact eq ▸ he

inductive Tree (xs : List Whole.Block) : ℕ → Marks → ℕ → ℕ → Prop
  | direct {n : ℕ} {m : Marks} {g cap : ℕ} (book : Book) (col : Fin 9)
      (valid : accepted book xs = true)
      (h : Speed.run (Flexible.current book col) n m g cap = true) : Tree xs n m g cap
  | node {n : ℕ} {m : Marks} {g cap : ℕ} (book : Book) (col : Fin 9)
      (valid : accepted book xs = true)
      (here : Flexible.current book col (n+1) g = true) (L : List Entry)
      (adv : Speed.advance n (lookup L) m g cap = true)
      (kids : ∀ e ∈ L, Tree xs n e.1 e.2.1 e.2.2) : Tree xs (n+1) m g cap

variable {xs : List Whole.Block} {A T : Atlas} {x u y v : Label} {n k : ℕ}
variable {p : Equiv.Perm Vertex}

/-- One step of the walk, for an arbitrary continuation. -/
theorem step {next : NextStep} (s : A.Cut x u y v) (least : A.Least x y)
    (best : Refine.Best A x y) (env : A.Envelope n) (len : n+1 ≤ 5) (goal : Debt.Goal A n)
    {g cap : ℕ} {m : Marks} (read : Reads (A.split x u y v) g p)
    (marks : Records (A.split x u y v) p m) (upper : Trail.Upper (A.split x u y v) cap)
    (adv : advance n next m g cap = true) :
    ∃ child r m', Reads A child p ∧ Records A p m' ∧ Trail.Upper A r ∧
      next m' child r = true :=
  have ⟨z,mask⟩ := next_ok n g cap m next adv
  have small : n ≤ 5 := by omega
  have test := Trail.trial_ok s least env small goal read upper z
  have ⟨eligible,price,ct⟩ := Forest.required len test (Trail.budget_ok s env read)
  have act := Forest.query mask (branch_swap _ _ _ _ _) eligible
  have go := Forest.not_blocked s least env small read
  let i := p.symm x
  let j := p.symm y
  let c := proposal (Strip.unpack g) i j
  let child := Forest.erase g i j
  have step := Forest.descend (relay g c m next) act price ct go
  have rd := Forest.down s read
  have del : Ends p c.del x y := ends p (Strip.unpack g) x y
  have ⟨marked,doneB⟩ :=
    relay_ok (c := c) (next := next) (r := Trail.offer g i j)
      s least best read marks del rd step
  have bound : Trail.Upper A (Trail.offer g i j) :=
    .inr ⟨x,u,y,v,s.allow,(Trail.offer_eq s read).symm⟩
  ⟨child,_,_,rd,marked,bound,doneB⟩

def Ready (xs : List Whole.Block) (n : ℕ) (A : Atlas) (p : Equiv.Perm Vertex) : Prop :=
  ∃ g cap m, Reads A g p ∧ Records A p m ∧ Trail.Upper A cap ∧ Tree xs n m g cap

theorem Ready.undo (s : A.Cut x u y v) (least : A.Least x y) (best : Refine.Best A x y)
    (env : A.Envelope n) (len : n+1 ≤ 5) (goal : Debt.Goal A n)
    (h : Ready xs (n+1) (A.split x u y v) p) : Ready xs n A p := by
  obtain ⟨g,cap,m,read,marks,upper,t⟩ := h
  cases t with
  | direct book col valid run =>
    have adv := (Flexible.split_run run).2
    obtain ⟨child,r,m',rd,mk,up,ok⟩ := step s least best env len goal read marks upper adv
    exact ⟨child,r,m',rd,mk,up,.direct book col valid ok⟩
  | node book col valid here L adv kids =>
    have adv' : advance n (lookup L) m g cap = true :=
      (congrFun (congrFun (congrFun (congrFun (congrFun Speed.advance_eq n) (lookup L)) m) g) cap).symm.trans adv
    obtain ⟨child,r,m',rd,mk,up,ok⟩ := step s least best env len goal read marks upper adv'
    exact ⟨child,r,m',rd,mk,up,kids _ (lookup_mem ok)⟩

theorem Ready.descend (path : Refine.Path T A k) :
    ∀ n, n+k ≤ 5 → A.Envelope n → Debt.Goal A n → Ready xs (n+k) T p → Ready xs n A p :=
  Refine.Path.rec
    (motive := fun B j _ => ∀ n, n+j ≤ 5 → B.Envelope n → Debt.Goal B n →
      Ready xs (n+j) T p → Ready xs n B p)
    (fun _ _ _ _ h => h)
    (fun {_ _ _ _ _ j} s hm best _ ih l len env goal h =>
      have eq : l+1+j = l+(j+1) := by omega
      Ready.undo s hm best env (by omega) goal
        (ih (l+1) (eq.trans_le len) (s.bounds env) (goal.up s hm) (eq.symm ▸ h)))
    path

theorem Tree.rule {m : Marks} {g cap : ℕ} (t : Tree xs n m g cap) :
    ∃ book col, accepted book xs = true ∧ Flexible.current book col n g = true := by
  cases t with
  | direct book col valid run => exact ⟨book,col,valid,Flexible.now_ok _ m g cap _ run⟩
  | node book col valid here L adv kids => exact ⟨book,col,valid,here⟩

theorem sound {g : Graph} (t : Tree xs 5 [] g (Trail.grade 11 11)) : Solved xs g :=
  fun T A p k read path hd env bound =>
    have root : Ready xs 5 T p := ⟨g,_,[],read,by simp [Records],.inl rfl,t⟩
    have lift : A.Envelope (5-k) :=
      ⟨fun i => (env.1 i).trans (by omega),env.2.1,env.2.2.trans (by omega)⟩
    have self : Debt.Goal A (5-k) := ⟨A,0,Nat.zero_le _,.start,env⟩
    have start : Ready xs (5-k+k) T p := (Nat.sub_add_cancel hd).symm ▸ root
    have ⟨q,cap,m,rd,_,_,proof⟩ := Ready.descend path (5-k) (by omega) lift self start
    have ⟨book,col,valid,here⟩ := proof.rule
    (Bool.or_eq_true_iff.mp here).elim
      (fun paid => Or.inl (Funded.terminal (column := col) rd env (by omega)
        ((Funded.exposed col q (5-k)).symm.trans paid)))
      (fun hit => answer valid rd (search_hit book q 16 0 book.size hit))

theorem one {g : Graph} (t : Tree xs 5 [] g (Trail.grade 11 11)) : Done xs [g] :=
  fun _ h => (List.mem_singleton.mp h) ▸ sound t

theorem Kids.nil : ∀ e ∈ ([] : List Entry), Tree xs n e.1 e.2.1 e.2.2 :=
  fun _ h => nomatch h

theorem Kids.cons {m : Marks} {g r : ℕ} {L : List Entry} (h : Tree xs n m g r)
    (t : ∀ e ∈ L, Tree xs n e.1 e.2.1 e.2.2) :
    ∀ e ∈ (m,g,r)::L, Tree xs n e.1 e.2.1 e.2.2 := by
  intro e he
  rcases List.mem_cons.mp he with eq | later
  · subst eq; exact h
  · exact t e later

/-- A subtree checked by one direct evaluation. -/
structure Leaf where
  col : Fin 9
  n : ℕ
  m : Marks
  g : ℕ
  r : ℕ

def Leaf.ok (book : Book) (e : Leaf) : Bool :=
  Speed.run (Flexible.current book e.col) e.n e.m e.g e.r

theorem Leaf.tree {book : Book} (valid : accepted book xs = true) {e : Leaf}
    (h : e.ok book = true) : Tree xs e.n e.m e.g e.r :=
  .direct book e.col valid h

theorem head {α : Type} {f : α → Bool} {a : α} {l : List α}
    (h : allList f (a::l) = true) : f a = true :=
  (allList_iff f (a::l)).mp h a (List.mem_cons_self ..)

theorem tail {α : Type} {f : α → Bool} {a : α} {l : List α}
    (h : allList f (a::l) = true) : allList f l = true :=
  (allList_iff f l).mpr fun x hx => (allList_iff f (a::l)).mp h x (List.mem_cons_of_mem a hx)

#print axioms sound
#print axioms Kids.cons
#print axioms Leaf.tree
end Thomson18.Deletion.Images.Pieces
