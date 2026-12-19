import T18.DeleteReceipts

/-!
Allow one additional existing coarse price column in the shared
reply dictionary. Block codes 0–1021 retain their usual meaning.
-/
noncomputable section
open CAP CAP.Enum Finset Thomson18.Drawing
open Thomson18.Queue (Vertex)
namespace Thomson18.Deletion.Images.Extra

def ticket (xs : List Whole.Block) (record : ℕ) :=
  if Nat.beq (address (payload record)) 1022 then
    frcN (source record) fun g => Funded.price 7 (Strip.unpack g)
  else review xs record

def accepted (b : Book) (xs : List Whole.Block) :=
  allBelow (fun i => frcN (b.word i) (ticket xs)) b.size

variable {xs : List Whole.Block} {g : Graph} {T : Atlas} {p : Equiv.Perm Vertex}
variable {book : Book}

theorem ticket_ok {w : ℕ} (h : ticket xs w = true)
    (read : Reads T (source w) p) : Outcome xs T :=
  if e : Nat.beq (address (payload w)) 1022 = true then
    have low : frcN (source w) (fun g => Funded.price 7 (Strip.unpack g)) = true :=
      (if_pos e).symm.trans h
    Or.inl (Funded.priced (column := 7) read
      (Strip.force_ok _ (fun g => Funded.price 7 (Strip.unpack g)) low))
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

theorem sound (valid : accepted book xs = true) (ok : check book g = true) : Solved xs g :=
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
      (answer valid rd)


theorem complete {roots : List Graph} (valid : accepted book xs = true)
    (ok : allList (check book) roots = true) : Done xs roots :=
  fun g hg => sound valid ((allList_iff _ _).mp ok g hg)

theorem combined {l r : List Graph} (left : Done xs l) (right : Done xs r) :
    Done xs (l++r) :=
  fun g hg => (List.mem_append.mp hg).elim (left g) (right g)

#print axioms complete
end Thomson18.Deletion.Images.Extra
