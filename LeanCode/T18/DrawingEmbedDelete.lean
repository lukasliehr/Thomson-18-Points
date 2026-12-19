import T18.DrawingEmbedSplit
import T18.MapCover

/-! C07. Finite deletion recursion. Atlas transfer adapted from T17.MapTraversal,
T17.MapSemantics and T17.MapTransfer. Explicit target and depth budgets
are those of the 18-point map traversal. -/

noncomputable section
open CAP.Enum
open Thomson18.Queue (Vertex vertex edge allV allPairs allV_sound allPairs_sound Code)
open Thomson18.Drawing Finset
open Thomson18.Generation (sumV sumV_eq edge_sym)
open scoped Classical

namespace Thomson18.Deletion

abbrev Graph := ℕ
abbrev Pair := Vertex × Vertex
abbrev Marks := List Pair

namespace Rank
def degree (g : Graph) (i : Vertex) := sumV fun j => (edge g i j).toNat
def common (g : Graph) (i j : Vertex) := sumV fun k => (edge g i k && edge g j k).toNat
end Rank

def joins (e : Pair) (i j : Vertex) : Bool :=
  ((e.1 == i) && (e.2 == j)) || ((e.1 == j) && (e.2 == i))

theorem joins_iff (e : Pair) (i j : Vertex) :
    joins e i j = true ↔ (e.1 = i ∧ e.2 = j) ∨ (e.1 = j ∧ e.2 = i) := by
  simp [joins]

def neighborCost (g : Graph) (i : Vertex) := sumV fun j =>
  if edge g i j then 2 ^ (4 * (Rank.degree g j - 4)) else 0

def cost (g : Graph) (e : Pair) :=
  2^56 * (Rank.degree g e.1 + Rank.degree g e.2) +
  2^48 * Rank.degree g e.1 * Rank.degree g e.2 + neighborCost g e.1 + neighborCost g e.2

def keeps (g : Graph) (deleted other : Pair) : Bool :=
  if edge g other.1 other.2 || !(Rank.common g other.1 other.2 == 2)
  then true else Nat.ble (cost g deleted) (cost g other)

def fitsBudget (g : Graph) (n : ℕ) : Bool :=
  Nat.ble (sumV fun i => (Rank.degree g i == 4).toNat) 6 &&
  Nat.ble (sumV fun i => Rank.degree g i - 6) (2 * n)

/-- Every potentially removable unoriented edge must have a response.
    The response may disqualify it by an adjacent common-neighbor pair,
    a budget violation, or a strictly smaller admissible score. -/
def needs (g : Graph) (x y : Vertex) : Bool :=
  edge g x y && Nat.ble 5 (Rank.degree g x) &&
  Nat.ble 5 (Rank.degree g y) && (Rank.common g x y == 2)

structure Candidate where
  del : Pair
  alt : Pair
  child : Graph

def two (g : Graph) (c : Candidate) : Bool :=
  allV fun i => (edge g c.del.1 i && edge g c.del.2 i) ==
    ((i == c.alt.1) || (i == c.alt.2))

def removes (g : Graph) (c : Candidate) : Bool :=
  allPairs fun i j => edge c.child i j == (edge g i j && !joins c.del i j)

def Candidate.extend (c : Candidate) (m : Marks) : Marks := c.del::c.alt::m

def chosen (n : Nat) (c : Candidate) (m : Marks) : Bool :=
  fitsBudget c.child n && allList (keeps c.child c.del) (c.extend m)

structure Cut where
  u : Vertex
  v : Vertex
  i : Vertex
  j : Vertex
  set : ℕ

def side (m : ℕ) (i : Vertex) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight m i.val)) 1

def apart (u v i : Vertex) : Bool := (i != u) && (i != v)

def cutOK (g : Graph) (c : Cut) : Bool :=
  (c.u != c.v) && apart c.u c.v c.i && apart c.u c.v c.j &&
  (side c.set c.i != side c.set c.j) &&
  allPairs fun i j => !(apart c.u c.v i && apart c.u c.v j && edge g i j) ||
    (side c.set i == side c.set j)

theorem apart_iff (u v i : Vertex) : apart u v i = true ↔ i ≠ u ∧ i ≠ v := by
  simp [apart]


def coarse (g : Graph) (i j : Vertex) : ℕ :=
  Prices.idx (if edge g i j then 1 else 0) (Rank.degree g i + Rank.degree g j) (Rank.common g i j) 0

def targetMatch (xs : List Whole.Block) (g b i : ℕ) (p : Code) : Bool :=
  p.valid && match xs[b]? with
    | none => false
    | some block => Nat.blt i block.n &&
      allPairs (fun j k => edge (Whole.key block i) j k == edge g (p.fn j) (p.fn k))

def fours (g : Graph) := sumV fun i => (Rank.degree g i == 4).toNat

inductive Verdict where
  | high (i : Vertex)
  | excess
  | price (k : Fin 9)
  | image (b i : ℕ) (p : Code)
  | cut (s : Cut)

/-- With n steps left, the depth is 5−n. A target at that depth can
have at most 4+(5−n) vertices of degree four. -/
def Verdict.check (xs : List Whole.Block) (n : ℕ) (g : Graph) : Verdict → Bool
  | .high i => Nat.blt 6 (Rank.degree g i)
  | .excess => Nat.blt 9 (n + fours g)
  | .price k => decide (0 ≤ Prices.score (Prices.columns k) (coarse g))
  | .image b i p => targetMatch xs g b i p
  | .cut s => cutOK g s

inductive Proof where
  | node (here : Verdict) (branches : List (Candidate × Proof))

def Proof.here : Proof → Verdict
  | .node v _ => v

def Proof.branches : Proof → List (Candidate × Proof)
  | .node _ l => l

def respond (g : Graph) (x y : Vertex) (c : Candidate) (next : Bool) : Bool :=
  joins c.del x y && two g c && (edge g c.alt.1 c.alt.2 || (removes g c && next))

def check (ts : List Whole.Block) : Nat → Graph → Marks → Proof → Bool
  | 0,g,_,t => t.here.check ts 0 g
  | n+1,g,m,t => t.here.check ts (n+1) g &&
      allPairs (fun x y => !needs g x y || t.branches.any fun r =>
        respond g x y r.1
          (!chosen n r.1 m || check ts n r.1.child (r.1.extend m) r.2))


theorem check_here {ts : List Whole.Block} {n : ℕ} {g : Graph} {m : Marks} {t : Proof}
    (h : check ts n g m t = true) : t.here.check ts n g = true :=
  by cases n with
    | zero => exact h
    | succ n => exact (Bool.and_eq_true_iff.mp h).1

theorem branch {ts : List Whole.Block} {n : ℕ} {g : Graph} {m : Marks} {t : Proof}
    (h : check ts (n+1) g m t = true) {x y : Vertex} (he : needs g x y = true) :
    ∃ (c : Candidate) (p : Proof), joins c.del x y = true ∧ two g c = true ∧
      (edge g c.alt.1 c.alt.2 = true ∨ (removes g c = true ∧
        (chosen n c m = true → check ts n c.child (c.extend m) p = true))) := by
  have ht := allPairs_sound (Bool.and_eq_true_iff.mp h).2 x y
  simp only [he,Bool.not_true,Bool.false_or,List.any_eq_true,respond,
    Bool.and_eq_true,Bool.or_eq_true] at ht
  obtain ⟨⟨c,p⟩,_,⟨ha,hb⟩,hc⟩ := ht
  refine ⟨c,p,ha,hb,hc.imp_right (fun z => ⟨z.1,fun hh => ?_⟩)⟩
  exact z.2.resolve_left (by simp [hh])

def Reads (A : Atlas) (g : Graph) (p : Equiv.Perm Vertex) : Prop :=
  ∀ i j, edge g i j = true ↔ A.edge (p i) (p j)

def Records (A : Atlas) (p : Equiv.Perm Vertex) (m : Marks) : Prop :=
  ∀ z ∈ m, ∃ u v, A.Box (p z.1) u (p z.2) v

variable {A : Atlas} {g : Graph} {p : Equiv.Perm Vertex}
variable {x u y v : Label} {i j : Vertex} {c : Candidate} {m : Marks}

theorem Reads.degree (h : Reads A g p) (i : Vertex) : Rank.degree g i = A.degree (p i) := by
  change sumV (fun t => (edge g i t).toNat) = _
  rw [sumV_eq]
  calc
    _ = ∑ t, if A.edge (p i) (p t) then 1 else 0 := by
      exact sum_congr rfl fun t _ => by by_cases e : edge g i t = true <;> simp [← h i t,e]
    _ = _ := by
      rw [Equiv.sum_comp p (fun t => if A.edge (p i) t then (1:ℕ) else 0),sum_boole]
      rfl

theorem Reads.common (h : Reads A g p) (i j : Vertex) :
    Rank.common g i j = (A.nbr (p i) ∩ A.nbr (p j)).card := by
  change sumV (fun t => (edge g i t && edge g j t).toNat) = _
  rw [sumV_eq]
  let P := fun t => A.edge (p i) t ∧ A.edge (p j) t
  calc
    _ = ∑ t, if P (p t) then 1 else 0 := sum_congr rfl (fun t _ => by
      have eq : P (p t) ↔ (edge g i t && edge g j t) = true := by simp [P,← h i t,← h j t]
      simp only [eq]; cases (edge g i t && edge g j t) <;> rfl)
    _ = _ := by
      rw [Equiv.sum_comp p (fun t => if P t then (1:ℕ) else 0),sum_boole,Nat.cast_id]
      exact congrArg card (by ext t; simp [P])

theorem Reads.cost (h : Reads A g p) (e : Pair) :
    Deletion.cost g e = A.score (p e.1) (p e.2) := by
  have ht (i : Vertex) : neighborCost g i = A.penalty (p i) := by
    rw [neighborCost,sumV_eq,Atlas.penalty,Atlas.nbr,sum_filter]
    rw [← Equiv.sum_comp p (fun t => if A.edge (p i) t then
      2 ^ (4 * (A.degree t - 4)) else (0:ℕ))]
    exact sum_congr rfl fun t _ => by simp only [h.degree,← h i t]
  simp only [Deletion.cost,Atlas.score,h.degree,ht]

theorem Reads.budget (h : Reads A g p) {n : ℕ} (he : A.Envelope n) :
    fitsBudget g n = true := by
  have n4 : sumV (fun i => (Rank.degree g i == 4).toNat) =
      (univ.filter (fun i => A.degree i = 4)).card := by
    rw [sumV_eq]
    have eq (i) : (Rank.degree g i == 4).toNat = if A.degree (p i) = 4 then 1 else 0 := by
      rw [← h.degree]; by_cases e : Rank.degree g i = 4 <;> simp [e]
    simp_rw [eq]
    rw [Equiv.sum_comp p (fun t => if A.degree t = 4 then (1:ℕ) else 0),sum_boole,Nat.cast_id]
  have ns : sumV (fun i => Rank.degree g i - 6) = A.surplus := by
    rw [sumV_eq,Atlas.surplus]
    simp_rw [h.degree]
    exact Equiv.sum_comp p (fun t => A.degree t - 6)
  rw [fitsBudget,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq,n4,ns]
  exact he.2

theorem allowed_of_card (ha : A.Regular) (b : A.Box x u y v)
    (he : (A.nbr x ∩ A.nbr y).card = 2) : A.Allowed x u y v := by
  have huv := (b.dist ha).2.2.2.2.1
  have sub : ({u,v} : Finset Label) ⊆ A.nbr x ∩ A.nbr y := by
    intro i hi
    rcases mem_insert.mp hi with t|t
    · exact t.symm ▸ mem_inter.mpr ⟨Atlas.mem_nbr.mpr b.a.edge,Atlas.mem_nbr.mpr (ha.rev b.b.edge)⟩
    · rw [mem_singleton] at t
      exact t.symm ▸ mem_inter.mpr ⟨Atlas.mem_nbr.mpr (ha.rev b.d.edge),Atlas.mem_nbr.mpr b.c.edge⟩
  have eq := eq_of_subset_of_card_le sub (by simp [he,huv])
  refine ⟨b,fun i xi yi => ?_⟩
  have hii : i ∈ A.nbr x ∩ A.nbr y := mem_inter.mpr ⟨Atlas.mem_nbr.mpr xi,Atlas.mem_nbr.mpr yi⟩
  simpa only [← eq,mem_insert,mem_singleton] using hii

theorem Reads.selected (h : Reads A g p) {del : Pair} (ha : A.Regular)
    (hm : A.Least (p del.1) (p del.2)) (hr : Records A p m) :
    allList (keeps g del) m = true := by
  refine (allList_iff _ _).mpr (fun e he => ?_)
  obtain ⟨u,v,hb⟩ := hr e he
  unfold keeps
  split
  · rfl
  · rename_i falseGuard
    have heq : Rank.common g e.1 e.2 = 2 := by
      by_contra z
      simp [z] at falseGuard
    rw [h.common] at heq
    rw [Nat.ble_eq,h.cost,h.cost]
    exact hm _ _ _ _ (allowed_of_card ha hb heq)

theorem prev_box (s : A.Cut x u y v) {a b c d : Label}
    (q : (A.split x u y v).Box a b c d) : A.Box a b c d := by
  have take {i j k l} (z : (A.split x u y v).Box i j k l) : A.Arc i j k := by
    have hn : ¬(Atlas.Side x u y v i j ∨ Atlas.Diagonal x y i j) := fun h =>
      let ⟨_,t⟩ := s.covered h; z.not_tri s.regular t
    have he : A.edge i j := Or.resolve_right z.a.edge (fun e => hn (Or.inr e))
    exact ⟨he,(s.away he (fun e => hn (Or.inl e))).symm.trans z.a.next⟩
  exact ⟨take q,take q.rot,take q.rot.rot,take q.rot.rot.rot⟩

def Ends (p : Equiv.Perm Vertex) (e : Pair) (x y : Label) :=
  (p e.1 = x ∧ p e.2 = y) ∨ (p e.1 = y ∧ p e.2 = x)

theorem ends_of_joins {e : Pair} (he : joins e (p.symm x) (p.symm y) = true) : Ends p e x y := by
  rcases (joins_iff _ _ _).mp he with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨by simp [a],by simp [b]⟩
  · exact Or.inr ⟨by simp [a],by simp [b]⟩

theorem Ends.iff_joins {e : Pair} (he : Ends p e x y) (i j : Vertex) :
    joins e i j = true ↔ Atlas.Diagonal x y (p i) (p j) := by
  rw [joins_iff]
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [Atlas.Diagonal,p.injective.eq_iff,eq_comm,and_comm,or_comm]

theorem need_split (s : A.Cut x u y v) (h : Reads (A.split x u y v) g p) :
    needs g (p.symm x) (p.symm y) = true := by
  obtain ⟨he,hx,hy,ec,_⟩ := s.can_delete
  have uv := (s.old.dist s.reg).2.2.2.2.1
  simp only [needs,Bool.and_eq_true,h (p.symm x) (p.symm y),Nat.ble_eq,beq_iff_eq,h.degree,h.common,
    p.apply_symm_apply,ec]
  exact ⟨⟨⟨he,hx⟩,hy⟩,by simp [uv]⟩

theorem alt_ends (s : A.Cut x u y v) (h : Reads (A.split x u y v) g p)
    (del : Ends p c.del x y) (twoOk : two g c = true) : Ends p c.alt u v := by
  let B := A.split x u y v
  have ec : B.nbr (p c.del.1) ∩ B.nbr (p c.del.2) = {u,v} := by
    have ht : B.nbr x ∩ B.nbr y = {u,v} := s.can_delete.2.2.2.1
    rcases del with ⟨f,g⟩|⟨f,g⟩
    · rw [f,g,ht]
    · rw [f,g,inter_comm,ht]
  have mem (z : Label) (hz : z ∈ ({u,v} : Finset Label)) : p c.alt.1 = z ∨ p c.alt.2 = z := by
    rw [← ec,mem_inter,Atlas.mem_nbr,Atlas.mem_nbr] at hz
    have t := eq_of_beq (allV_sound twoOk (p.symm z))
    have a : edge g c.del.1 (p.symm z) = true := (h _ _).mpr (by simpa using hz.1)
    have b : edge g c.del.2 (p.symm z) = true := (h _ _).mpr (by simpa using hz.2)
    have pz : p.symm z = c.alt.1 ∨ p.symm z = c.alt.2 := by
      simpa [a,b] using t.symm
    rcases pz with e|e
    · exact Or.inl (by rw [← e,p.apply_symm_apply])
    · exact Or.inr (by rw [← e,p.apply_symm_apply])
  have eu := mem u (by simp)
  have ev := mem v (by simp)
  have ne := (s.old.dist s.reg).2.2.2.2.1
  rcases eu with a|a <;> rcases ev with b|b
  · exact False.elim (ne (a.symm.trans b))
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨b,a⟩
  · exact False.elim (ne (a.symm.trans b))

theorem step_down (s : A.Cut x u y v) (h : Reads (A.split x u y v) g p)
    (del : Ends p c.del x y) (hr : removes g c = true) : Reads A c.child p := by
  intro i j
  have ne : (!joins c.del i j) = true ↔ ¬ Atlas.Diagonal x y (p i) (p j) := by
    simp [← del.iff_joins]
  rw [eq_of_beq (allPairs_sound hr i j),Bool.and_eq_true,h,ne]
  change (A.edge (p i) (p j) ∨ Atlas.Diagonal x y (p i) (p j)) ∧
    ¬ Atlas.Diagonal x y (p i) (p j) ↔ _
  exact ⟨fun e => e.1.resolve_right e.2, fun e => ⟨Or.inl e,s.not_diag e⟩⟩

theorem carry_marks (s : A.Cut x u y v) (hm : Records (A.split x u y v) p m)
    (del : Ends p c.del x y) (alt : Ends p c.alt u v) : Records A p (c.extend m) := by
  intro z hz
  simp only [Candidate.extend,List.mem_cons] at hz
  rcases hz with rfl|rfl|hz
  · rcases del with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]; exact ⟨_,_,s.old⟩
    · rw [a,b]; exact ⟨_,_,s.old.rot.rot⟩
  · rcases alt with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]; exact ⟨_,_,s.old.rot⟩
    · rw [a,b]; exact ⟨_,_,s.old.rot.rot.rot⟩
  · obtain ⟨_,_,q⟩ := hm z hz
    exact ⟨_,_,prev_box s q⟩

theorem symm_score (A : Atlas) (x y : Label) : A.score x y = A.score y x := by
  unfold Atlas.score; ring

theorem Ends.least {e : Pair} (he : Ends p e x y) (hm : A.Least x y) : A.Least (p e.1) (p e.2) := by
  rcases he with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]; exact hm
  · rw [a,b]
    exact fun i j k l h => (symm_score _ _ _).le.trans (hm i j k l h)

variable {T : Atlas} {n k : ℕ} {ts : List Whole.Block}

def Checked (ts : List Whole.Block) (n : ℕ) (A : Atlas) (p : Equiv.Perm Vertex) :=
  ∃ g m t, Reads A g p ∧ Records A p m ∧ check ts n g m t = true

theorem Checked.undo (s : A.Cut x u y v) (min : A.Least x y) (env : A.Envelope n)
    (h : Checked ts (n+1) (A.split x u y v) p) : Checked ts n A p := by
  obtain ⟨g,m,t,read,marks,ok⟩ := h
  obtain ⟨c,w,joinsC,hc,left⟩ := branch ok (need_split s read)
  have del := ends_of_joins joinsC
  have alt := alt_ends s read del hc
  have ne : ¬edge g c.alt.1 c.alt.2 = true := by
    rw [read]
    have z := s.can_delete.2.2.2.2
    rcases alt with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]; exact z
    · rw [a,b]; exact fun e => z (s.rev e)
  obtain ⟨hr,child⟩ := left.resolve_left ne
  have read' := step_down s read del hr
  have marks' := carry_marks s marks del alt
  have ch : chosen n c m = true :=
    Bool.and_eq_true_iff.mpr ⟨read'.budget env,read'.selected s.reg (del.least min) marks'⟩
  exact ⟨c.child,c.extend m,w,read',marks',child ch⟩

theorem Checked.descend (path : T.Reverse A k) (env : A.Envelope n)
    (h : Checked ts (n+k) T p) : Checked ts n A p := by
  induction path generalizing n with
  | start => exact h
  | @erase A x u y v k s hm _ _ ih =>
    rw [show n+(k+1) = n+1+k by omega] at h
    exact Checked.undo s hm env (ih (s.bounds env) h)

end Thomson18.Deletion
