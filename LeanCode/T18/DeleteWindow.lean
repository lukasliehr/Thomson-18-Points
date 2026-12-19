import T18.DeleteLower

/-!
Each parent computes one lower bound shared by all its edges.
An inherited upper bound filters the scores from the opposite side.
An optional second comparison uses the other diagonal of the new box.
-/

noncomputable section
open Finset Thomson18.Drawing
open Thomson18.Queue (Vertex edge)
open Thomson18.Generation (sumV sumV_eq)
open scoped Classical
namespace Thomson18.Deletion.Trail

variable {T A : Atlas} {x u y v : Label} {n k r : ℕ}
variable {g : Graph} {p : Equiv.Perm Vertex} {e : Pair}

def total (g : Graph) := sumV (Debt.need g)

theorem total_eq (read : Reads T g p) : total g = T.surplus :=
  have eq (i : Vertex) : Debt.need g i = Debt.excess T (p i) :=
    congrArg (· - 6) (read.degree i)
  (sumV_eq _).trans ((sum_congr rfl fun i _ => eq i).trans (Equiv.sum_comp p (Debt.excess T)))

def threshold (d eta four n : ℕ) : ℕ :=
  max (if Nat.blt 6 d then grade 4 (d-1) else 0)
    (max (if Nat.blt n eta then grade 6 6 else 0)
      (if Nat.blt 6 (eta+four) then grade 5 6 else 0))

def lower (g : Graph) (n : ℕ) (z : Vertex) : ℕ :=
  threshold (Rank.degree g z) (total g) (Deletion.fours g) n

theorem when_lt {a b t : ℕ} (h : a < b → t ≤ r) :
    (if Nat.blt a b then t else 0) ≤ r :=
  if e : Nat.blt a b = true then (if_pos e).trans_le (h (Nat.blt_eq.mp e))
  else (if_neg e).trans_le (Nat.zero_le r)

theorem lower_ok (read : Reads T g p) (bounds : Lower T n r) (z : Vertex) :
    lower g n z ≤ r :=
  have ok : threshold (T.degree (p z)) T.surplus (Debt.fours T) n ≤ r :=
    max_le (when_lt (bounds.point _))
      (max_le (when_lt fun h => le_of_not_gt (fun t => h.not_ge (bounds.single t)))
        (when_lt fun h => le_of_not_gt (fun t => h.not_ge (bounds.weak t))))
  by simpa only [lower,read.degree,total_eq read,read.fours_eq,Debt.fours] using ok

/-- The proof tree already provides a high vertex at nonterminal nodes.
Any vertex is safe. A highest-degree one maximizes the first term. -/
def witness (t : Proof) : Vertex :=
  match t.here with
  | .high i => i
  | _ => 0

def offer (g : Graph) (i j : Vertex) :=
  grade (Rank.degree g i - 1) (Rank.degree g j - 1)

theorem offer_eq (s : A.Cut x u y v) (h : Reads (A.split x u y v) g p) :
    offer g (p.symm x) (p.symm y) = grade (A.degree x) (A.degree y) :=
  have ex : (A.split x u y v).degree x = A.degree x + 1 := s.more_x
  have ey : (A.split x u y v).degree y = A.degree y + 1 := s.more_y
  by simp only [offer,h.degree,p.apply_symm_apply,ex,ey,Nat.add_sub_cancel]

def Upper (T : Atlas) (r : ℕ) : Prop :=
  r = grade 11 11 ∨
    ∃ a b c d, T.Allowed a b c d ∧ grade (T.degree a) (T.degree c) = r

theorem upper_ok (s : A.Cut x u y v) (m : A.Least x y) (env : A.Envelope n)
    (hn : n ≤ 5) (bound : Upper (A.split x u y v) r) :
    grade (A.degree x) (A.degree y) ≤ r :=
  bound.elim (fun top =>
    have h (i : Label) : A.degree i ≤ 11 := (env.1 i).trans (Nat.add_le_add_left hn 6)
    (grade_mono (h x) (h y)).trans_eq top.symm)
    fun h =>
      have ⟨_,_,_,_,q,eq⟩ := h
      (entry s m env hn q).trans_eq eq

def trial (g n r : ℕ) (z i j : Vertex) :=
  edge g i j && Nat.ble (lower g n z) (offer g i j) &&
    Nat.ble (offer g i j) r && needs g i j

theorem trial_ok (s : A.Cut x u y v) (m : A.Least x y) (env : A.Envelope n)
    (hn : n ≤ 5) (goal : Debt.Goal A n) (read : Reads (A.split x u y v) g p)
    (bound : Upper (A.split x u y v) r) (z : Vertex) :
    trial g (n+1) r z (p.symm x) (p.symm y) = true :=
  have ne := need_split s read
  have adj := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ne).1).1).1
  have eq := offer_eq s read
  have lo := (lower_ok read (lower_from_cut s goal hn) z).trans_eq eq.symm
  have hi := eq.trans_le (upper_ok s m env hn bound)
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨adj,Nat.ble_eq.mpr lo⟩,Nat.ble_eq.mpr hi⟩,ne⟩

/-- The parent must fit the child budget with the two lost incidences
restored. This only uses degrees in the current graph. -/
def budget (g n : ℕ) (i j : Vertex) :=
  let a := Rank.degree g i - 1
  let b := Rank.degree g j - 1
  Nat.ble (Deletion.fours g + low a + low b) 6 &&
    Nat.ble (total g) (2*n + high a + high b)

theorem budget_ok (s : A.Cut x u y v) (env : A.Envelope n)
    (h : Reads (A.split x u y v) g p) :
    budget g n (p.symm x) (p.symm y) = true :=
  have ex : (A.split x u y v).degree x = A.degree x + 1 := s.more_x
  have ey : (A.split x u y v).degree y = A.degree y + 1 := s.more_y
  have few := (fours_change s).trans env.2.1
  have spare := (surplus_change s).trans (Nat.add_le_add
    (Nat.add_le_add env.2.2 le_rfl) le_rfl)
  by simpa only [budget,h.degree,p.apply_symm_apply,ex,ey,Nat.add_sub_cancel,h.fours_eq,
    total_eq h,Bool.and_eq_true,Nat.ble_eq,Debt.fours] using And.intro few spare

def cheaper (g : Graph) (e : Pair) (r : ℕ) :=
  Nat.blt (grade (Rank.degree g e.1) (Rank.degree g e.2)) r &&
    Nat.beq (Rank.common g e.1 e.2) 2

theorem other_degree (s : A.Cut x u y v) (h : Reads (A.split x u y v) g p)
    (alt : Ends p e u v) :
    grade (Rank.degree g e.1) (Rank.degree g e.2) = grade (A.degree u) (A.degree v) ∧
    Rank.common g e.1 e.2 = (A.nbr u ∩ A.nbr v).card :=
  have dist := s.old.dist s.reg
  have eu := s.still dist.1.symm dist.2.2.2.1
  have ev := s.still dist.2.2.1.symm dist.2.2.2.2.2.symm
  alt.elim
    (fun z => by simp only [h.degree,h.common,z.1,z.2,Atlas.degree,eu,ev,and_self])
    (fun z => by simpa only [h.degree,h.common,z.1,z.2,Atlas.degree,eu,ev,inter_comm (A.nbr v),
      and_true] using grade_comm (A.degree v) (A.degree u))

theorem no_cheaper (s : A.Cut x u y v) (m : A.Least x y) (env : A.Envelope n)
    (hn : n ≤ 5) (h : Reads (A.split x u y v) g p) (alt : Ends p e u v) :
    ¬cheaper g e (offer g (p.symm x) (p.symm y)) = true :=
  fun bad =>
    have ⟨lt,joint⟩ := Bool.and_eq_true_iff.mp bad
    have ⟨dg,cm⟩ := other_degree s h alt
    have q := allowed_of_card s.reg s.old.rot (cm.symm.trans (Nat.beq_eq.mp joint))
    (Nat.blt_eq.mp lt).not_ge ((offer_eq s h).trans_le ((grade_le env hn m q).trans_eq dg.symm))

#print axioms trial_ok
#print axioms no_cheaper
end Thomson18.Deletion.Trail
