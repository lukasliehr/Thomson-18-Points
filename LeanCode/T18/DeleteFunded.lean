import T18.DeleteColumn

/-!
A whole preferred deletion subtree with a single fixed coarse column.
The graph, marks and candidates are computed rather than supplied.
-/
noncomputable section
open CAP CAP.Enum Thomson18.Drawing Finset
open Thomson18.Queue (Vertex vertex)
namespace Thomson18.Deletion.Funded

abbrev NextStep := Marks → Forest.Next

def proposal (a : ℕ) (i j : Vertex) : Candidate :=
  let m := Sweep.joint a i.val j.val
  let u := Strip.pick m
  let v := Strip.pick (Strip.toggle m u)
  ⟨(min i j,max i j),(vertex u,vertex v),0⟩

theorem proposal_swap (a : ℕ) (i j : Vertex) : proposal a i j = proposal a j i :=
  by simp only [proposal,Forest.joint_swap a i.val j.val,min_comm i j,max_comm i j]

def relay (g : ℕ) (c : Candidate) (m : Marks) (next : NextStep) (child r : ℕ) :=
  two g c &&
    (!allList (keeps child c.del) (c.alt::m) ||
      !allList (Refine.holds child c.del) (c.alt::m) || next (c.extend m) child r)

def branch (g a cap : ℕ) (m : Marks) (next : NextStep) (i j : Vertex) :=
  Forest.action g a cap (relay g (proposal a i j) m next) i j

theorem branch_swap (g a cap : ℕ) (m : Marks) (next : NextStep) (i j : Vertex) :
    branch g a cap m next i j = branch g a cap m next j i :=
  (Forest.action_swap g a cap (relay g (proposal a i j) m next) i j).trans
    (congrArg (fun c => Forest.action g a cap (relay g c m next) j i) (proposal_swap a i j))

def inspect (n : ℕ) (test : ℕ → ℕ → ℕ → Bool) (d e f : ℕ) :=
  frcN d fun x => frcN e fun eta =>
    frcN f fun four => frcN (Trail.threshold x eta four (n+1))
      (test (eta + (8-2*n)) four)

def advance (n : ℕ) (next : NextStep) (m : Marks) (g cap : ℕ) :=
  frcN (Strip.unpack g) fun a =>
    inspect n (Forest.sweep (branch g a cap m next) a)
      (Forest.peak a 18) (Strip.surplus a) (Strip.fours a)

def current (col : Fin 9) (n g : ℕ) := frcN (Strip.unpack g) (node col n)

def run (col : Fin 9) : ℕ → NextStep
  | 0 => fun _ g _ => current col 0 g
  | n+1 => fun m g r => current col (n+1) g &&
      advance n (run col n) m g r

theorem inspect_ok (n : ℕ) (test : ℕ → ℕ → ℕ → Bool) {x y z d e f bar : ℕ}
    (hx : x = d) (hy : y = e) (hz : z = f) (ht : Trail.threshold d e f (n+1) = bar)
    (ok : inspect n test x y z = true) :
    test (e+(8-2*n)) f bar = true :=
  have t : test (y+(8-2*n)) z (Trail.threshold x y z (n+1)) = true := ok
  by simpa only [hx,hy,hz,ht] using t

theorem next_ok (n g cap : ℕ) (m : Marks) (next : NextStep) (h : advance n next m g cap = true) :
    ∃ z : Vertex, Forest.sweep (branch g (Strip.unpack g) cap m next) (Strip.unpack g)
      (Trail.total g + (8-2*n)) (Deletion.fours g) (Trail.lower g (n+1) z) = true :=
  let a := Strip.unpack g
  have ⟨z,d⟩ := Forest.attains a 18
  have t := Strip.force_ok a (fun q => inspect n (Forest.sweep (branch g q cap m next) q)
    (Forest.peak q 18) (Strip.surplus q) (Strip.fours q)) h
  ⟨z,inspect_ok n (Forest.sweep (branch g a cap m next) a)
    (x := Forest.peak a 18) (y := Strip.surplus a) (z := Strip.fours a)
    (d := Rank.degree g z) (e := Trail.total g) (f := Deletion.fours g)
    (bar := Trail.lower g (n+1) z) (d.trans (Strip.degree_eq g z))
    (Strip.surplus_eq g) (Strip.fours_eq g) rfl t⟩

variable {T A : Atlas} {x u y v : Label} {n k : ℕ} {col : Fin 9}
variable {p : Equiv.Perm Vertex}

theorem ends (p : Equiv.Perm Vertex) (a : ℕ) (x y : Label) :
    Ends p (proposal a (p.symm x) (p.symm y)).del x y :=
  if h : p.symm x ≤ p.symm y then
    Or.inl ⟨(congrArg p (min_eq_left h)).trans (p.apply_symm_apply _),
      (congrArg p (max_eq_right h)).trans (p.apply_symm_apply _)⟩
  else
    have q := (lt_of_not_ge h).le
    Or.inr ⟨(congrArg p (min_eq_right q)).trans (p.apply_symm_apply _),
      (congrArg p (max_eq_left q)).trans (p.apply_symm_apply _)⟩

theorem split_run {g cap : ℕ} {m : Marks} (h : run col (n+1) m g cap = true) :
    current col (n+1) g = true ∧ advance n (run col n) m g cap = true :=
  by simpa only [run,Bool.and_eq_true] using h

theorem relay_ok (s : A.Cut x u y v) (least : A.Least x y) (best : Refine.Best A x y)
    {g child r : ℕ} {m : Marks} {next : NextStep} {c : Candidate}
    (read : Reads (A.split x u y v) g p) (marks : Records (A.split x u y v) p m)
    (del : Ends p c.del x y) (rd : Reads A child p)
    (ok : relay g c m next child r = true) :
    Records A p (c.extend m) ∧ next (c.extend m) child r = true :=
  have ⟨twoOk,later⟩ := Bool.and_eq_true_iff.mp ok
  have alt := alt_ends (c := c) s read del twoOk
  have marked := carry_marks s marks del alt
  have others : Records A p (c.alt::m) := fun w hw => marked w (List.mem_cons_of_mem _ hw)
  have chosen := rd.selected s.reg (del.least least) others
  have tied := Refine.selection rd s.reg (best.ends del) others
  ⟨marked,(Bool.or_eq_true_iff.mp later).resolve_left (by simp [chosen,tied])⟩

def Ready (col : Fin 9) (n : ℕ) (A : Atlas) (p : Equiv.Perm Vertex) :=
  ∃ g cap m, Reads A g p ∧ Records A p m ∧ Trail.Upper A cap ∧ run col n m g cap = true

theorem Ready.undo (s : A.Cut x u y v) (least : A.Least x y) (best : Refine.Best A x y)
    (env : A.Envelope n) (len : n+1 ≤ 5) (goal : Debt.Goal A n)
    (h : Ready col (n+1) (A.split x u y v) p) : Ready col n A p :=
  have ⟨g,cap,m,read,marks,upper,ok⟩ := h
  have ⟨z,mask⟩ := next_ok n g cap m (run col n) (split_run ok).2
  have small : n ≤ 5 := by omega
  have test := Trail.trial_ok s least env small goal read upper z
  have ⟨eligible,price,ct⟩ := Forest.required len test (Trail.budget_ok s env read)
  have act := Forest.query mask (branch_swap _ _ _ _ _) eligible
  have go := Forest.not_blocked s least env small read
  let i := p.symm x
  let j := p.symm y
  let c := proposal (Strip.unpack g) i j
  let child := Forest.erase g i j
  have step := Forest.descend (relay g c m (run col n)) act price ct go
  have rd := Forest.down s read
  have del : Ends p c.del x y := ends p (Strip.unpack g) x y
  have ⟨marked,doneB⟩ :=
    relay_ok (c := c) (next := run col n) (r := Trail.offer g i j)
      s least best read marks del rd step
  have bound : Trail.Upper A (Trail.offer g i j) :=
    .inr ⟨x,u,y,v,s.allow,(Trail.offer_eq s read).symm⟩
  ⟨child,_,_,rd,marked,bound,doneB⟩

theorem Ready.descend (path : Refine.Path T A k) :
    ∀ n, n+k ≤ 5 → A.Envelope n → Debt.Goal A n → Ready col (n+k) T p → Ready col n A p :=
  Refine.Path.rec
    (motive := fun B j _ => ∀ n, n+j ≤ 5 → B.Envelope n → Debt.Goal B n →
      Ready col (n+j) T p → Ready col n B p)
    (fun _ _ _ _ h => h)
    (fun {_ _ _ _ _ j} s hm best _ ih l len env goal h =>
      have eq : l+1+j = l+(j+1) := by omega
      Ready.undo s hm best env (by omega) goal
        (ih (l+1) (eq.trans_le len) (s.bounds env) (goal.up s hm) (eq.symm ▸ h)))
    path

theorem exposed (col : Fin 9) (g n : ℕ) : current col n g = node col n (Strip.unpack g) :=
  Strip.force (Strip.unpack g) (node col n)

theorem at_zero (col : Fin 9) (m : Marks) (g cap : ℕ) :
    run col 0 m g cap = current col 0 g :=
  by rw [run]

theorem now_ok (col : Fin 9) (m : Marks) (g cap n : ℕ) :
    run col n m g cap = true → current col n g = true :=
  Nat.casesOn (motive := fun k => run col k m g cap = true → current col k g = true) n
    (fun h => (at_zero col m g cap).symm.trans h)
    (fun k h => (split_run (col := col) (m := m) (g := g) (cap := cap) (n := k) h).1)

theorem here {m : Marks} {g cap : ℕ} (h : run col n m g cap = true) :
    node col n (Strip.unpack g) = true :=
  (exposed col g n).symm.trans (now_ok col m g cap n h)

def check (col : Fin 9) (g : Graph) := frcN g fun q => run col 5 [] q (Trail.grade 11 11)

theorem sound {g : Graph} (ok : check col g = true) (read : Reads T g p)
    (path : Refine.Path T A k) (hd : k ≤ 5) (env : A.Envelope 0)
    (bound : (univ.filter fun i => A.degree i = 4).card ≤ 4+k) : Cover.Priced false A.edge :=
  have root : Ready col 5 T p :=
    ⟨g,_,[],read,by simp [Records],.inl rfl,
      Strip.force_ok g (fun q => run col 5 [] q (Trail.grade 11 11)) ok⟩
  have lift : A.Envelope (5-k) :=
    ⟨fun i => (env.1 i).trans (by omega),env.2.1,env.2.2.trans (by omega)⟩
  have self : Debt.Goal A (5-k) := ⟨A,0,Nat.zero_le _,.start,env⟩
  have start : Ready col (5-k+k) T p := (Nat.sub_add_cancel hd).symm ▸ root
  have ⟨_,_,_,rd,_,_,proof⟩ := Ready.descend path (5-k) (by omega) lift self start
  terminal rd env (by omega) (here proof)

#print axioms sound
end Thomson18.Deletion.Funded
