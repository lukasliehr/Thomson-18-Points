import T18.DeleteSpeed

/-!
A terminal dictionary with a choice of coarse price on each exceptional
graph. Search by interval bisection. A hit is accepted only with its
exact key. A malformed sorting proposal can make the checker reject.
-/
noncomputable section
open CAP CAP.Enum Finset Thomson18.Drawing
open Thomson18.Queue (Vertex)
namespace Thomson18.Deletion.Images.Flexible
open Funded (NextStep advance next_ok branch_swap proposal relay relay_ok ends)

def column (record : ℕ) : Fin 9 := ⟨index (payload record) % 9,Nat.mod_lt _ (by decide)⟩

def ticket (xs : List Whole.Block) (record : ℕ) :=
  if Nat.beq (address (payload record)) 1022 then
    frcN (source record) fun g => Funded.price (column record) (Strip.unpack g)
  else review xs record

def accepted (b : Book) (xs : List Whole.Block) :=
  allBelow (fun i => frcN (b.word i) (ticket xs)) b.size

variable {xs : List Whole.Block} {g : Graph} {T : Atlas} {p : Equiv.Perm Vertex}
variable {book : Book}

theorem ticket_ok {w : ℕ} (h : ticket xs w = true)
    (read : Reads T (source w) p) : Outcome xs T :=
  if e : Nat.beq (address (payload w)) 1022 = true then
    have low : frcN (source w) (fun g => Funded.price (column w) (Strip.unpack g)) = true :=
      (if_pos e).symm.trans h
    Or.inl (Funded.priced (column := column w) read
      (Strip.force_ok _ (fun g => Funded.price (column w) (Strip.unpack g)) low))
  else
    have actual : review xs w = true := (if_neg e).symm.trans h
    response_ok read (review_ok actual)

theorem answer (checked : accepted book xs = true)
    (read : Reads T g p) (hit : book.seen g = true) : Outcome xs T :=
  have ⟨i,hi,mem⟩ := List.any_eq_true.mp hit
  have ok := (allBelow_iff _ _).mp checked i (List.mem_range.mp hi)
  have entry := Strip.force_ok (book.word i) (ticket xs) ok
  have origin : Reads T (source (book.word i)) p := (Nat.beq_eq.mp mem).symm ▸ read
  ticket_ok entry origin


def search (book : Book) (g : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | fuel+1,l,r =>
    Nat.blt l r && frcN ((l+r)/2) fun i =>
      frcN (source (book.word i)) fun key =>
        (Nat.blt i book.size && Nat.beq key g) ||
        if Nat.blt g key then search book g fuel l i else search book g fuel (i+1) r

theorem search_hit (b : Book) (g : ℕ) :
    ∀ fuel l r, search b g fuel l r = true → b.seen g = true
  | 0,_,_,h => False.elim (Bool.false_ne_true h)
  | n+1,l,r,h =>
    let i := (l+r)/2
    let x := source (b.word i)
    have step : ((Nat.blt i b.size && Nat.beq x g) ||
        if Nat.blt g x then search b g n l i else search b g n (i+1) r) = true :=
      (Bool.and_eq_true_iff.mp h).2
    (Bool.or_eq_true_iff.mp step).elim
      (fun hit =>
        have ⟨bound,e⟩ := Bool.and_eq_true_iff.mp hit
        List.any_eq_true.mpr ⟨i,List.mem_range.mpr (Nat.blt_eq.mp bound),e⟩)
      (fun more =>
        if lower : Nat.blt g x = true then
          search_hit b g n l i ((if_pos lower).symm.trans more)
        else search_hit b g n (i+1) r ((if_neg lower).symm.trans more))

abbrev Rule := ℕ → Graph → Bool
variable {x u y v : Label} {n k : ℕ} {rule : Rule}

theorem split_run {g cap : ℕ} {m : Marks} (h : Speed.run rule (n+1) m g cap = true) :
    rule (n+1) g = true ∧ advance n (Speed.run rule n) m g cap = true :=
  by simpa only [Speed.run,Speed.advance_eq,Bool.and_eq_true] using h


def Ready (rule : Rule) (n : ℕ) (A : Atlas) (p : Equiv.Perm Vertex) :=
  ∃ g cap m, Reads A g p ∧ Records A p m ∧ Trail.Upper A cap ∧ Speed.run rule n m g cap = true

theorem Ready.undo (s : A.Cut x u y v) (least : A.Least x y) (best : Refine.Best A x y)
    (env : A.Envelope n) (len : n+1 ≤ 5) (goal : Debt.Goal A n)
    (h : Ready rule (n+1) (A.split x u y v) p) : Ready rule n A p :=
  have ⟨g,cap,m,read,marks,upper,ok⟩ := h
  have ⟨z,mask⟩ := next_ok n g cap m (Speed.run rule n) (split_run ok).2
  have small : n ≤ 5 := by omega
  have test := Trail.trial_ok s least env small goal read upper z
  have ⟨eligible,price,ct⟩ := Forest.required len test (Trail.budget_ok s env read)
  have act := Forest.query mask (branch_swap _ _ _ _ _) eligible
  have go := Forest.not_blocked s least env small read
  let i := p.symm x
  let j := p.symm y
  let c := proposal (Strip.unpack g) i j
  let child := Forest.erase g i j
  have step := Forest.descend (relay g c m (Speed.run rule n)) act price ct go
  have rd := Forest.down s read
  have del : Ends p c.del x y := ends p (Strip.unpack g) x y
  have ⟨marked,doneB⟩ :=
    relay_ok (c := c) (next := Speed.run rule n) (r := Trail.offer g i j)
      s least best read marks del rd step
  have bound : Trail.Upper A (Trail.offer g i j) :=
    .inr ⟨x,u,y,v,s.allow,(Trail.offer_eq s read).symm⟩
  ⟨child,_,_,rd,marked,bound,doneB⟩

theorem Ready.descend (path : Refine.Path T A k) :
    ∀ n, n+k ≤ 5 → A.Envelope n → Debt.Goal A n → Ready rule (n+k) T p → Ready rule n A p :=
  Refine.Path.rec
    (motive := fun B j _ => ∀ n, n+j ≤ 5 → B.Envelope n → Debt.Goal B n →
      Ready rule (n+j) T p → Ready rule n B p)
    (fun _ _ _ _ h => h)
    (fun {_ _ _ _ _ j} s hm best _ ih l len env goal h =>
      have eq : l+1+j = l+(j+1) := by omega
      Ready.undo s hm best env (by omega) goal
        (ih (l+1) (eq.trans_le len) (s.bounds env) (goal.up s hm) (eq.symm ▸ h)))
    path


theorem at_zero (rule : Rule) (m : Marks) (g cap : ℕ) :
    Speed.run rule 0 m g cap = rule 0 g :=
  by rw [Speed.run]

theorem now_ok (rule : Rule) (m : Marks) (g cap n : ℕ) :
    Speed.run rule n m g cap = true → rule n g = true :=
  Nat.casesOn (motive := fun k => Speed.run rule k m g cap = true → rule k g = true) n
    (fun h => (at_zero rule m g cap).symm.trans h)
    (fun k h => (split_run (rule := rule) (m := m) (g := g) (cap := cap) (n := k) h).1)





def current (b : Book) (j : Fin 9) (n g : ℕ) :=
  Funded.current j n g || search b g 16 0 b.size

def verify (b : Book) (j : Fin 9) (g : Graph) :=
  frcN g fun q => Speed.run (current b j) 5 [] q (Trail.grade 11 11)

theorem sound {col : Fin 9} (valid : accepted book xs = true)
    (ok : verify book col g = true) : Solved xs g :=
  fun T A p k read path hd env bound =>
    let rule := current book col
    have root : Ready rule 5 T p :=
      ⟨g,_,[],read,by simp [Records],.inl rfl,
        Strip.force_ok g (fun q => Speed.run rule 5 [] q (Trail.grade 11 11)) ok⟩
    have lift : A.Envelope (5-k) :=
      ⟨fun i => (env.1 i).trans (by omega),env.2.1,env.2.2.trans (by omega)⟩
    have self : Debt.Goal A (5-k) := ⟨A,0,Nat.zero_le _,.start,env⟩
    have start : Ready rule (5-k+k) T p := (Nat.sub_add_cancel hd).symm ▸ root
    have ⟨q,cap,m,rd,_,_,proof⟩ := Ready.descend path (5-k) (by omega) lift self start
    have here := now_ok rule m q cap (5-k) proof
    (Bool.or_eq_true_iff.mp here).elim
      (fun paid => Or.inl (Funded.terminal (column := col) rd env (by omega)
        ((Funded.exposed col q (5-k)).symm.trans paid)))
      (fun hit => answer valid rd (search_hit book q 16 0 book.size hit))

theorem all_done {col : Fin 9} {roots : List Graph} (valid : accepted book xs = true)
    (ok : allList (verify book col) roots = true) : Done xs roots :=
  fun g hg => sound valid ((allList_iff _ _).mp ok g hg)

#print axioms search_hit
#print axioms all_done
end Thomson18.Deletion.Images.Flexible
