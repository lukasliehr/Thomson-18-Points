import T18.DeleteWalk

/-!
A compact terminal certificate for entire seeds. The only replies are
two opposite vertices for an otherwise feasible edge. There are no
child graphs or target dictionary entries in the input.
-/

noncomputable section
open Thomson18.Queue (Vertex allPairs allPairs_sound vertex)
open Thomson18.Drawing Finset CAP.Enum
open scoped Classical
namespace Thomson18.Deletion.Trail

variable {T A : Atlas} {k : ℕ} {p : Equiv.Perm Vertex}

def First (T A : Atlas) (k : ℕ) :=
  (T=A ∧ k=0) ∨ ∃ (B : Atlas) (x u y v : Label) (j : ℕ), T = B.split x u y v ∧ B.Cut x u y v ∧
      B.Least x y ∧ B.Reverse A j ∧ k=j+1

theorem first (path : T.Reverse A k) : First T A k :=
  Atlas.Reverse.rec (motive := fun B j _ => First T B j)
    (.inl ⟨rfl,rfl⟩)
    (fun s m c _ ih => ih.elim
      (fun z => .inr ⟨_,_,_,_,_,0,z.1,s,m,.start,congrArg Nat.succ z.2⟩)
      (fun w =>
        have ⟨_,_,_,_,_,j,e,f,a,b,t⟩ := w
        .inr ⟨_,_,_,_,_,j+1,e,f,a,.erase s m c b,congrArg Nat.succ t⟩))
    path

structure Ticket where
  del : Pair
  alt : Pair

def Ticket.reply (w : Ticket) : Candidate := ⟨w.del,w.alt,0⟩

structure Row where
  g : Graph
  z : Vertex
  cards : List Ticket

namespace Row
variable {b : Row}

def guard (b : Row) (i j : Vertex) : Bool :=
  trial b.g 5 (grade 11 11) b.z i j && budget b.g 4 i j

def exclude (b : Row) : Bool :=
  Nat.blt 6 (Rank.degree b.g b.z) &&
    allPairs (fun i j => !b.guard i j || b.cards.any fun w =>
      (joins w.del i j && two b.g w.reply) && cheaper b.g w.alt (offer b.g i j))

theorem no_target (ok : b.exclude = true) (h : Reads T b.g p) : ¬ Debt.Goal T 5 :=
  fun goal =>
    have ⟨A,k,len,path,env⟩ := goal
    have ⟨hi,all⟩ := Bool.and_eq_true_iff.mp ok
    (first path).elim
      (fun e =>
        have doneT : T.Envelope 0 := e.1.symm ▸ env
        (Nat.blt_eq.mp hi).not_ge ((h.degree b.z).trans_le (doneT.1 _)))
      (fun w =>
        have ⟨B,x,u,y,v,j,origin,s,m,tail,depth⟩ := w
        have read : Reads (B.split x u y v) b.g p := origin ▸ h
        have cap : j ≤ 4 := by omega
        have good : Debt.Goal B 4 := ⟨A,j,cap,tail,env⟩
        have f := tail.bounds 0 env
        have envB : B.Envelope 4 :=
          ⟨fun i => (f.1 i).trans (by omega),f.2.1,f.2.2.trans (by omega)⟩
        have on : b.guard (p.symm x) (p.symm y) = true :=
          Bool.and_eq_true_iff.mpr
            ⟨trial_ok s m envB (by decide) good read (.inl rfl) _,budget_ok s envB read⟩
        have hit := allPairs_sound all (p.symm x) (p.symm y)
        have ⟨card,_,found⟩ :=
          List.any_eq_true.mp ((Bool.or_eq_true_iff.mp hit).resolve_left (by simp [on]))
        have ⟨head,cheap⟩ := Bool.and_eq_true_iff.mp found
        have ⟨ends,evidence⟩ := Bool.and_eq_true_iff.mp head
        have alt := alt_ends (c := card.reply) s read (ends_of_joins ends) evidence
        no_cheaper s m envB (by decide) read alt cheap)

def branch (w : Ticket) : Candidate × Proof := (w.reply,.node .excess [])
def tree (b : Row) : Proof := .node (.high b.z) (b.cards.map branch)

theorem pairs {P : Vertex → Vertex → Bool} (h : ∀ i j, P i j = true) :
    allPairs P = true :=
  (allBelow_iff _ 18).mpr fun i _ => (allBelow_iff _ 18).mpr fun j _ => h (vertex i) (vertex j)

theorem walk (ok : b.exclude = true) : scan [] 5 (grade 11 11) b.g [] b.tree = true :=
  have ⟨hi,all⟩ := Bool.and_eq_true_iff.mp ok
  Bool.and_eq_true_iff.mpr ⟨hi,pairs fun i j =>
    Bool.or_eq_true_iff.mpr <| (Bool.or_eq_true_iff.mp (allPairs_sound all i j)).imp_right
      fun hits =>
        have ⟨w,mem,stamp⟩ := List.any_eq_true.mp hits
        have ⟨front,alt⟩ := Bool.and_eq_true_iff.mp stamp
        List.any_eq_true.mpr ⟨branch w,List.mem_map_of_mem mem,
          Bool.and_eq_true_iff.mpr ⟨front,Bool.or_eq_true_iff.mpr (.inl alt)⟩⟩⟩

end Row

def checked (rows : List Row) := allList Row.exclude rows

variable {rows : List Row}

theorem excluded (ok : checked rows = true) {g : Graph} (hg : g ∈ rows.map Row.g)
    (h : Reads T g p) : ¬ Debt.Goal T 5 :=
  have ⟨b,mem,eq⟩ := List.mem_map.mp hg
  Row.no_target (b := b) ((allList_iff _ _).mp ok _ mem) (eq.symm ▸ h)

theorem walks {xs : List Whole.Block} (ok : checked rows = true) : Walks xs (rows.map Row.g) :=
  fun _ hg =>
    have ⟨b,mem,eq⟩ := List.mem_map.mp hg
    have doneB := Row.walk (b := b) ((allList_iff _ _).mp ok _ mem)
    ⟨[],b.tree,by simp,Bool.or_eq_true_iff.mpr (.inr (eq ▸ doneB))⟩

#print axioms excluded
#print axioms walks
end Thomson18.Deletion.Trail
