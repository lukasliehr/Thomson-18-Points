import T18.DeleteFan

/-!
A conservative recursive deletion test. At each step it forgets the
lists of previous pairs while retaining a common score ceiling. A true
result proves the absence of every degree-envelope target. A false
result leaves that seed for the more detailed verifier.
-/

noncomputable section
open CAP
open Thomson18.Drawing
open Thomson18.Queue (Vertex vertex)
open Thomson18.Sweep (joint)
open Thomson18.PriceScan (count18)
namespace Thomson18.Deletion.Forest

abbrev Next := Graph → ℕ → Bool

def send (next : Next) (g cap score common : ℕ) (stopped : Bool) :=
  frcN score fun r =>
    Nat.blt cap r || !(Nat.beq common 2) || stopped || frcN g fun q => next q r

def action (g a cap : ℕ) (next : Next) (i j : Vertex) :=
  send next (erase g i j) cap
    (Trail.grade (Strip.dv a i.val - 1) (Strip.dv a j.val - 1))
    (count18 (joint a i.val j.val)) (Strip.blocked a i.val j.val)

theorem joint_swap (a i j : ℕ) : joint a i j = joint a j i := Nat.and_comm _ _

theorem blocked_swap (a i j : ℕ) : Strip.blocked a i j = Strip.blocked a j i :=
  by simp only [Strip.blocked,Strip.evidence,joint_swap a i j,
    Trail.grade_comm (Strip.dv a i-1) (Strip.dv a j-1)]

theorem action_swap (g a cap : ℕ) (next : Next) (i j : Vertex) :
    action g a cap next i j = action g a cap next j i :=
  by simp only [action,erase_comm g i j,joint_swap a i.val j.val,blocked_swap a i.val j.val,
    Trail.grade_comm (Strip.dv a i.val-1) (Strip.dv a j.val-1)]

theorem send_ok (next : Next) {g cap score r common : ℕ} {stopped : Bool}
    (h : send next g cap score common stopped = true)
    (eq : score = r) (le : r ≤ cap) (ct : common = 2) (go : ¬stopped = true) :
    next g r = true :=
  have chk : (Nat.blt cap score || !(Nat.beq common 2) || stopped ||
      frcN g fun q => next q score) = true := h
  have off : Nat.blt cap score = false := Bool.eq_false_iff.mpr
    (fun bad => (Nat.blt_eq.mp bad).not_ge (eq.trans_le le))
  have live := (Bool.or_eq_true_iff.mp chk).resolve_left (by simp [off,go,ct])
  (congrArg (next g) eq).symm.trans (Strip.force_ok g (fun q => next q score) live)

theorem descend (next : Next) {g cap : ℕ} {i j : Vertex}
    (h : action g (Strip.unpack g) cap next i j = true)
    (le : Trail.offer g i j ≤ cap) (ct : Rank.common g i j = 2)
    (go : ¬Strip.blocked (Strip.unpack g) i.val j.val = true) :
    next (erase g i j) (Trail.offer g i j) = true :=
  have score : Trail.grade (Strip.dv (Strip.unpack g) i.val-1)
      (Strip.dv (Strip.unpack g) j.val-1) = Trail.offer g i j :=
    congrArg₂ (fun a b => Trail.grade (a-1) (b-1)) (Strip.degree_eq g i) (Strip.degree_eq g j)
  send_ok next (g := erase g i j) (cap := cap)
    (common := count18 (joint (Strip.unpack g) i.val j.val)) h score le
    ((Strip.common_eq g i j).trans ct) go

def peak (a : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (Strip.dv a 0)
    (fun i m => Nat.max m (Strip.dv a (vertex i).val))

theorem attains (a : ℕ) : ∀ n, ∃ i : Vertex, peak a n = Strip.dv a i.val
  | 0 => ⟨0,rfl⟩
  | n+1 =>
    have ⟨i,eq⟩ := attains a n
    if e : peak a n ≤ Strip.dv a (vertex n).val then
      ⟨vertex n,max_eq_right e⟩
    else ⟨i,(max_eq_left (lt_of_not_ge e).le).trans eq⟩

def inspect (n : ℕ) (test : ℕ → ℕ → ℕ → Bool) (d e f : ℕ) :=
  frcN d fun x =>
    Nat.blt 6 x && frcN e fun eta =>
      frcN f fun four => frcN (Trail.threshold x eta four (n+1))
        (test (eta + (8-2*n)) four)

def advance (n : ℕ) (next : Next) (g cap : ℕ) :=
  frcN (Strip.unpack g) fun a =>
    inspect n (sweep (action g a cap next) a) (peak a 18) (Strip.surplus a) (Strip.fours a)

def clear : ℕ → Next
  | 0 => fun g _ => frcN (Strip.unpack g) fun a => Nat.blt 6 (peak a 18)
  | n+1 => advance n (clear n)

theorem inspect_ok (n : ℕ) (test : ℕ → ℕ → ℕ → Bool) {x y z d e f bar : ℕ}
    (hx : x = d) (hy : y = e) (hz : z = f) (ht : Trail.threshold d e f (n+1) = bar)
    (ok : inspect n test x y z = true) :
    6 < d ∧ test (e+(8-2*n)) f bar = true :=
  have t : (Nat.blt 6 x && test (y+(8-2*n)) z (Trail.threshold x y z (n+1))) = true := ok
  by simpa only [hx,hy,hz,ht,Bool.and_eq_true,Nat.blt_eq] using t

theorem next_ok (n g cap : ℕ) (next : Next) (h : advance n next g cap = true) :
    ∃ z : Vertex, 6 < Rank.degree g z ∧
      sweep (action g (Strip.unpack g) cap next) (Strip.unpack g)
        (Trail.total g + (8-2*n)) (Deletion.fours g) (Trail.lower g (n+1) z) = true :=
  let a := Strip.unpack g
  have ⟨z,d⟩ := attains a 18
  have t := Strip.force_ok a (fun q =>
    inspect n (sweep (action g q cap next) q) (peak q 18) (Strip.surplus q) (Strip.fours q)) h
  ⟨z,inspect_ok n (sweep (action g a cap next) a)
    (x := peak a 18) (y := Strip.surplus a) (z := Strip.fours a)
    (d := Rank.degree g z) (e := Trail.total g) (f := Deletion.fours g)
    (bar := Trail.lower g (n+1) z) (d.trans (Strip.degree_eq g z))
    (Strip.surplus_eq g) (Strip.fours_eq g) rfl t⟩

def Correct (n : ℕ) :=
  ∀ (T : Atlas) (p : Equiv.Perm Vertex) (g cap : ℕ), Reads T g p → Trail.Upper T cap →
    n ≤ 5 → clear n g cap = true → ¬Debt.Goal T n

theorem impossible_degree {T : Atlas} {p : Equiv.Perm Vertex} {g : Graph}
    (read : Reads T g p) (z : Vertex) (hi : 6 < Rank.degree g z) (env : T.Envelope 0) :
    False := hi.not_ge ((read.degree z).trans_le (env.1 _))

theorem base : Correct 0 :=
  fun T p g _ read _ _ ok goal =>
    have ⟨A,k,lim,path,env⟩ := goal
    have eq : 0+k = 0 := by omega
    have origin : T.Envelope 0 := eq ▸ path.bounds 0 env
    have high := Strip.force_ok (Strip.unpack g) (fun a => Nat.blt 6 (peak a 18)) ok
    have ⟨z,d⟩ := attains (Strip.unpack g) 18
    impossible_degree read z ((Nat.blt_eq.mp high).trans_eq (d.trans (Strip.degree_eq g z))) origin

theorem step {n : ℕ} (ih : Correct n) : Correct (n+1) :=
  fun T p g cap read upper len ok goal =>
    have ⟨z,hi,mask⟩ := next_ok n g cap (clear n) ok
    have ⟨A,k,budget,path,env⟩ := goal
    (Trail.first path).elim
      (fun same => impossible_degree read z hi (same.1.symm ▸ env))
      (fun rest =>
        have ⟨B,x,u,y,v,j,origin,s,least,tail,eq⟩ := rest
        have table : Reads (B.split x u y v) g p := origin ▸ read
        have old : Trail.Upper (B.split x u y v) cap := origin ▸ upper
        have left : j ≤ n := by omega
        have small : n ≤ 5 := by omega
        have target : Debt.Goal B n := ⟨A,j,left,tail,env⟩
        have lifted := tail.bounds 0 env
        have envB : B.Envelope n :=
          ⟨fun i => (lifted.1 i).trans (by omega),lifted.2.1,lifted.2.2.trans (by omega)⟩
        have test := Trail.trial_ok s least envB small target table old z
        have ⟨eligible,price,ct⟩ := required len test (Trail.budget_ok s envB table)
        have act := query mask (action_swap _ _ _ _) eligible
        have go := not_blocked s least envB small table
        have doneB := descend (clear n) act price ct go
        have nextCap : Trail.Upper B (Trail.offer g (p.symm x) (p.symm y)) :=
          .inr ⟨x,u,y,v,s.allow,(Trail.offer_eq s table).symm⟩
        ih B p _ _ (down s table) nextCap small doneB target)

theorem correct (n : ℕ) : Correct n :=
  Nat.rec (motive := Correct) base (fun _ ih => step ih) n

def Dead (g : Graph) :=
  ∀ (T : Atlas) (p : Equiv.Perm Vertex), Reads T g p → ¬Debt.Goal T 5

theorem dead {g : Graph} (h : clear 5 g (Trail.grade 11 11) = true) : Dead g :=
  fun T p read => correct 5 T p g _ read (.inl rfl) (by decide) h

#print axioms dead
end Thomson18.Deletion.Forest

