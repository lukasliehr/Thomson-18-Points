import T18.Drawing
import T18.QueueKernel

/- Ported for 18 labels from the 17-point proofs in MapLayers, MapArcs, MapSplitOrder, MapFamilies. -/

/-! C07. Verification of the split layers starting at the octahedron.
    Link permutations and matrix coincidences are witnesses.  Every legal
    pair of non-consecutive positions in the certified link is checked. -/

noncomputable section
open CAP.Enum
open Thomson18.Queue (Vertex edge vertex allV allPairs allV_sound allPairs_sound Code applyCode)
namespace Thomson18.Generation

abbrev Graph := ℕ

theorem edge_sym (g : Graph) (i j : Vertex) : edge g i j = edge g j i := by
  rcases lt_trichotomy i.val j.val with h|h|h
  · simp [edge,Nat.blt_eq,h,h.not_gt]
  · rw [Fin.ext h]
  · simp [edge,Nat.blt_eq,h,h.not_gt]

def sumAux (f : Vertex → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i n => Nat.add n (f (vertex i)))

def sumV (f : Vertex → ℕ) := sumAux f 18

private theorem sumAux_eq (f : Vertex → ℕ) (n : ℕ) :
    sumAux f n = ∑ i : Fin n, f (vertex i.val) := by
  induction n with
  | zero => simp [sumAux]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (· + f (vertex n)) ih

theorem sumV_eq (f : Vertex → ℕ) : sumV f = ∑ i, f i := by
  simp [sumV,sumAux_eq,vertex,Nat.mod_eq_of_lt (Fin.isLt _)]

structure Reply where
  s : Nat
  r : Nat
  idx : Nat
  perm : Code

structure Ring where
  d : Nat
  order : Code
  replies : List Reply

structure Row where
  g : Graph
  rings : List Ring

def octahedral (i j : Vertex) : Bool :=
  Nat.blt i.val 6 && Nat.blt j.val 6 && !(Nat.beq (i.val / 2) (j.val / 2))

def pos (R : Ring) (i : Vertex) := (applyCode R.order.rev i).val

def cycles (q : Graph) (n : Nat) (i : Vertex) (R : Ring) : Bool :=
  R.order.valid && Nat.ble 4 R.d && Nat.blt R.d n &&
  allV (fun j => (edge q i (R.order.fn j) == Nat.blt j.val R.d)) &&
  allBelow (fun j => edge q (R.order.fn (vertex j))
    (R.order.fn (vertex ((j+1)%R.d)))) R.d

def legal (R : Ring) (s r : Nat) : Bool :=
  Nat.ble (s+2) r && !((s == 0) && (r+1 == R.d))

def newEdge (q : Graph) (n : Nat) (i : Vertex) (R : Ring) (s r : Nat)
    (a b : Vertex) : Bool :=
  let near := fun z => (z == i) || (Nat.ble s (pos R z) && Nat.ble (pos R z) r)
  let move := fun z => Nat.blt s (pos R z) && Nat.blt (pos R z) r
  if a.val == n then near b
  else if b.val == n then near a
  else edge q a b && !(((a == i) && move b) || ((b == i) && move a))

def eligible (n : Nat) (edge : Vertex → Vertex → Bool) :=
  if Nat.beq n 17 then
    let d := fun i => sumV fun j => (edge i j).toNat
    allV (fun i => Nat.ble (d i) 11) &&
      Nat.ble (sumV fun i => (d i == 4).toNat) 6 &&
      Nat.ble (sumV fun i => d i - 6) 10
  else true

def response (targets : List Graph) (q : Graph) (n : Nat) (i : Vertex)
    (R : Ring) (s r : Nat) (a : Reply) : Bool :=
  (s == a.s) && (r == a.r) && a.perm.valid &&
    (match targets[a.idx]? with
    | none => false
    | some t => allPairs (fun u v => newEdge q n i R s r u v ==
         edge t (a.perm.fn u) (a.perm.fn v)))

def allSplits (targets : List Graph) (q : Graph) (n : Nat) (i : Vertex) (R : Ring) : Bool :=
  cycles q n i R && allBelow (fun r => allBelow (fun s =>
    !legal R s r || !eligible n (newEdge q n i R s r) ||
      R.replies.any (response targets q n i R s r)) r) R.d

def checkRow (targets : List Graph) (n : Nat) (r : Row) : Bool :=
  allBelow (fun i => match r.rings[i]? with
    | none => false
    | some R => allSplits targets r.g n (vertex i) R) n

def level (n : Nat) (src : List Row) (dst : List Graph) :=
  allList (checkRow dst n) src

theorem allSplits_sound {targets : List Graph} {q : Graph} {n : Nat} {i : Vertex}
    {R : Ring} (h : allSplits targets q n i R = true) {s r : ℕ}
    (hs : s+2 ≤ r) (hr : r < R.d) (hne : ¬ (s = 0 ∧ r+1 = R.d))
    (hc : eligible n (newEdge q n i R s r) = true) :
    ∃ t ∈ targets, ∃ p : Equiv.Perm Vertex,
      ∀ u v, newEdge q n i R s r u v = edge t (p u) (p v) := by
  have x := (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp h).2 r hr
  have y := (allBelow_iff _ _).mp x s (by omega)
  have e : legal R s r = true := by simp [legal,Nat.ble_eq,hs]; omega
  simp only [hc,e,Bool.not_true,Bool.false_or,List.any_eq_true] at y
  obtain ⟨a,_,ha⟩ := y
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ha
  have hp := (Bool.and_eq_true_iff.mp h₁).2
  split at h₂
  · contradiction
  · rename_i t he
    exact ⟨t,List.mem_of_getElem? he,a.perm.perm hp,fun u v => eq_of_beq (allPairs_sound h₂ u v)⟩

def Exhausts (n : Nat) (src dst : List Graph) : Prop :=
  ∀ q ∈ src, ∀ i : Vertex, i.val < n →
    ∃ (R : Ring) (p : Equiv.Perm Vertex), 4 ≤ R.d ∧ R.d < n ∧
      (∀ j : Vertex, p j = R.order.fn j) ∧
      (∀ j : Vertex, edge q i (p j) = true ↔ j.val < R.d) ∧
      (∀ j < R.d, edge q (p (vertex j)) (p (vertex ((j+1)%R.d))) = true) ∧
      ∀ s r, s+2 ≤ r → r < R.d → ¬(s = 0 ∧ r+1 = R.d) →
        eligible n (newEdge q n i R s r) = true →
        ∃ t ∈ dst, ∃ m : Equiv.Perm Vertex,
          ∀ u v, newEdge q n i R s r u v = edge t (m u) (m v)

theorem level_sound {n : Nat} {src : List Row} {dst : List Graph}
    (h : level n src dst = true) : Exhausts n (src.map Row.g) dst := by
  intro q hq i hi
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  have t := (allList_iff _ _).mp h r hr
  have e := (allBelow_iff _ _).mp t i.val hi
  rw [show vertex i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at e
  split at e
  · contradiction
  · rename_i R he
    have c := (Bool.and_eq_true_iff.mp e).1
    simp only [cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at c
    obtain ⟨⟨⟨⟨hp,hlo⟩,hhi⟩,adj⟩,link⟩ := c
    refine ⟨R,R.order.perm hp,hlo,hhi,fun _ => rfl,?_,(allBelow_iff _ _).mp link,?_⟩
    · intro j
      change edge _ _ (R.order.fn j) = true ↔ _
      rw [eq_of_beq (allV_sound adj j),Nat.blt_eq]
    · exact fun _ _ hs hr hne hc => allSplits_sound e hs hr hne hc

end Thomson18.Generation

end

/-! A checked link works for every split of its two open arcs.
The order in the certificate need not be canonical.  Removing the two
shared neighbors leaves two intervals, one of which can wrap around zero. -/

noncomputable section
open Thomson18.Queue (Vertex edge vertex Code)
namespace Thomson18.Generation

abbrev AdjTable := Vertex → Vertex → Bool

structure Link (G : AdjTable) (i : Vertex) (d : ℕ) (p : Equiv.Perm Vertex) : Prop where
  size : d < 18
  nbr : ∀ j, G i (p j) = true ↔ j.val < d
  step : ∀ j < d, G (p (vertex j)) (p (vertex ((j+1)%d))) = true

def ActiveCut (G : AdjTable) (i u v : Vertex) (C : Vertex → Bool) : Prop :=
  G i u = true ∧ G i v = true ∧ u ≠ v ∧ G u v = false ∧
    (∀ a b, G i a = true → G i b = true → a ≠ u → a ≠ v → b ≠ u → b ≠ v →
      G a b = true → C a = C b) ∧
    (∃ a, G i a = true ∧ a ≠ u ∧ a ≠ v ∧ C a = true) ∧
    (∃ b, G i b = true ∧ b ≠ u ∧ b ≠ v ∧ C b = false)

private theorem interval {f : ℕ → Bool} {s r : ℕ} (le : s ≤ r)
    (step : ∀ k, s ≤ k → k < r → f k = f (k+1)) : f s = f r := by
  induction r, le using Nat.le_induction with
  | base => rfl
  | succ r h ih => exact (ih (fun k a b => step k a (by omega))).trans (step r h (by omega))

def between (s r k : ℕ) := Nat.blt s k && Nat.blt k r

theorem two_arcs {f : ℕ → Bool} {s r d : ℕ} (sr : s < r) (rd : r < d)
    (step : ∀ k < d, k ≠ s → k ≠ r → (k+1)%d ≠ s → (k+1)%d ≠ r →
      f k = f ((k+1)%d)) (a b : ℕ) (ad : a < d) (bd : b < d)
    (as' : a ≠ s) (ar : a ≠ r) (bs : b ≠ s) (br : b ≠ r)
    (eq : between s r a = between s r b) : f a = f b := by
  have adv (k : ℕ) (l : k+1 < d) (a : k ≠ s) (b : k ≠ r)
      (c : k+1 ≠ s) (e : k+1 ≠ r) : f k = f (k+1) := by
    have z := step k (by omega) a b
    rw [Nat.mod_eq_of_lt l] at z
    exact z c e
  have mid (k) (h : s < k) (t : k < r) : f (s+1) = f k :=
    interval h (fun i hi ii => adv i (by omega) (by omega) (by omega) (by omega) (by omega))
  have left (k) (h : k < s) : f 0 = f k :=
    interval (Nat.zero_le _) (fun i _ ii => adv i (by omega) (by omega) (by omega) (by omega) (by omega))
  have right (k) (h : r < k) (t : k < d) : f k = f (d-1) :=
    interval (by omega) (fun i hi ii => adv i (by omega) (by omega) (by omega) (by omega) (by omega))
  have wrap (hs : 0 < s) (ht : r < d-1) : f (d-1) = f 0 := by
    have z := step (d-1) (by omega) (by omega) (by omega)
    rw [show d-1+1 = d by omega,Nat.mod_self] at z
    exact z (by omega) (by omega)
  have et : between s r a = true ↔ between s r b = true := by rw [eq]
  simp only [between,Bool.and_eq_true,Nat.blt_eq] at et
  rcases lt_or_gt_of_ne as' with h|h
  · rcases lt_or_gt_of_ne bs with k|k
    · exact (left _ h).symm.trans (left _ k)
    · exact (left _ h).symm.trans ((wrap (by omega) (by omega)).symm.trans (right _ (by omega) bd).symm)
  rcases lt_or_gt_of_ne ar with l|l
  · exact (mid _ h l).symm.trans (mid _ (by omega) (by omega))
  rcases lt_or_gt_of_ne bs with k|k
  · exact (right _ l ad).trans ((wrap (by omega) (by omega)).trans (left _ k))
  · exact (right _ l ad).trans (right _ (by omega) bd).symm

def off (G : AdjTable) (i u v x : Vertex) := G i x = true ∧ x ≠ u ∧ x ≠ v

theorem color_choice {E : Type} {p : E → Prop} (f g : E → Bool)
    (h : ∀ i j, p i → p j → f i = f j → g i = g j)
    (a : ∃ i, p i ∧ g i = true) (b : ∃ j, p j ∧ g j = false) :
    ∃ c : Bool, ∀ i, p i → f i = (g i == c) := by
  obtain ⟨i,pi,gi⟩ := a
  obtain ⟨j,pj,gj⟩ := b
  have ne : f i ≠ f j := fun e => (by decide : true ≠ false) (gi.symm.trans ((h i j pi pj e).trans gj))
  refine ⟨f i,fun x px => ?_⟩
  by_cases e : f x = f i
  · rw [h x i px pi e,gi,e]; cases f i <;> rfl
  have z : f x = f j := by
    cases a : f x <;> cases b : f i <;> cases c : f j <;> simp_all
  rw [h x j px pj z,gj]
  cases a : f x <;> cases b : f i <;> simp_all

variable {G : AdjTable} {i u v : Vertex} {d : ℕ} {p : Equiv.Perm Vertex} {C : Vertex → Bool}

theorem ActiveCut.swap (h : ActiveCut G i u v C) (sym : ∀ a b, G a b = G b a) :
    ActiveCut G i v u C := by
  obtain ⟨a,b,ne,no,step,⟨j,hj,ju,jv,cj⟩,⟨k,hk,ku,kv,ck⟩⟩ := h
  exact ⟨b,a,ne.symm,(sym _ _).trans no,
    fun x y hx hy xv xu yv yu e => step x y hx hy xu xv yu yv e,
    ⟨j,hj,jv,ju,cj⟩,⟨k,hk,kv,ku,ck⟩⟩

theorem choice_in_order (sym : ∀ a b, G a b = G b a) (link : Link G i d p) (cut : ActiveCut G i u v C)
    (lt : (p.symm u).val < (p.symm v).val) :
    let s := (p.symm u).val
    let r := (p.symm v).val
    s+2 ≤ r ∧ r < d ∧ ¬(s = 0 ∧ r+1 = d) ∧ ∃ c : Bool, ∀ a,
      off G i u v a → between s r (p.symm a).val = (C a == c) := by
  obtain ⟨x,y,ne,no,jump,⟨j,hj,ju,jv,cj⟩,⟨k,hk,ku,kv,ck⟩⟩ := cut
  let s := (p.symm u).val
  let r := (p.symm v).val
  let q (m) := p (vertex m)
  have index (m) (hm : m < d) : (p.symm (q m)).val = m := by
    simp [q, vertex, Nat.mod_eq_of_lt (hm.trans link.size)]
  have recov (a : Vertex) : q (p.symm a).val = a := by
    unfold q
    rw [show vertex (p.symm a).val = p.symm a by
      exact Fin.ext (Nat.mod_eq_of_lt (p.symm a).isLt), p.apply_symm_apply]
  have adj (a) : G i a = true ↔ (p.symm a).val < d := by
    simpa using link.nbr (p.symm a)
  have sr : s < r := lt
  have rd : r < d := (adj _).mp y
  have valid (m) (hm : m < d) (ms : m ≠ s) (mr : m ≠ r) : off G i u v (q m) :=
    ⟨(adj _).mpr ((index m hm).trans_lt hm),
      fun e => ms ((index m hm).symm.trans (congrArg (fun a => (p.symm a).val) e)),
      fun e => mr ((index m hm).symm.trans (congrArg (fun a => (p.symm a).val) e))⟩
  have step (m) (hm : m < d) (ms : m ≠ s) (mr : m ≠ r)
      (ms' : (m+1)%d ≠ s) (mr' : (m+1)%d ≠ r) :
      C (q m) = C (q ((m+1)%d)) :=
    have a := valid m hm ms mr
    have b := valid _ (Nat.mod_lt _ (by omega)) ms' mr'
    jump _ _ a.1 b.1 a.2.1 a.2.2 b.2.1 b.2.2 (link.step m hm)

  change s+2 ≤ r ∧ r < d ∧ ¬(s = 0 ∧ r+1 = d) ∧ ∃ c : Bool, ∀ a,
      off G i u v a → between s r (p.symm a).val = (C a == c)
  refine ⟨?_,rd,?_,color_choice _ _ ?_ ⟨j,⟨hj,ju,jv⟩,cj⟩ ⟨k,⟨hk,ku,kv⟩,ck⟩⟩
  · by_contra bad
    have e : s+1 = r := by omega
    have a : G (q s) (q ((s+1)%d)) = true := link.step s (by omega)
    rw [e, Nat.mod_eq_of_lt rd,show q s = u from recov _,show q r = v from recov _,no] at a
    contradiction
  · rintro ⟨hs,hr⟩
    have a : G (q r) (q ((r+1)%d)) = true := link.step r rd
    rw [hr,Nat.mod_self,← hs,show q s = u from recov _,show q r = v from recov _,sym,no] at a
    contradiction
  · intro a b ha hb e
    have inj {x y} (ne : x ≠ y) : (p.symm x).val ≠ (p.symm y).val :=
      fun t => ne (p.symm.injective (Fin.ext t))
    have tt := two_arcs (f := fun l => C (q l)) sr rd step _ _
      ((adj a).mp ha.1) ((adj b).mp hb.1)
      (inj ha.2.1) (inj ha.2.2) (inj hb.2.1) (inj hb.2.2) e
    simpa only [recov] using tt

end Thomson18.Generation

end

/-! Convert an unoriented split of a vertex link into one of the split
    positions actually enumerated by the CAP checker. -/
noncomputable section
open CAP.Enum
open Thomson18.Queue (Vertex edge vertex allV allPairs allV_sound allPairs_sound Code applyCode)
namespace Thomson18.Generation

def Same (G H : AdjTable) := ∃ σ : Equiv.Perm Vertex, ∀ i j, G i j = H (σ i) (σ j)

def innerArc (G : AdjTable) (i u v : Vertex) (C : Vertex → Bool) (c : Bool) (a : Vertex) :=
  G i a && (a != u) && (a != v) && (C a == c)

def detached (G : AdjTable) (n : ℕ) (i u v : Vertex) (C : Vertex → Bool) (c : Bool)
    (a b : Vertex) : Bool :=
  let near := fun j => (j == i) || (j == u) || (j == v) || innerArc G i u v C c j
  let move := innerArc G i u v C c
  if a.val == n then near b
  else if b.val == n then near a
  else G a b && !(((a == i) && move b) || ((b == i) && move a))

def SplitOf (q : Graph) (n : ℕ) (H : AdjTable) : Prop :=
  ∃ (i u v : Vertex) (C : Vertex → Bool), i.val < n ∧ ActiveCut (edge q) i u v C ∧
    ∀ c, Same (detached (edge q) n i u v C c) H

variable {q : Graph} {n d : ℕ} {i u v : Vertex} {p : Equiv.Perm Vertex}
variable {C : Vertex → Bool} {R : Ring} {H : AdjTable}

theorem detached_swap (G : AdjTable) (n : ℕ) (i u v : Vertex) (C : Vertex → Bool) (c : Bool) :
    detached G n i u v C c = detached G n i v u C c := by
  funext a b
  have h (j) : innerArc G i u v C c j = innerArc G i v u C c j := by
    simp only [innerArc,Bool.and_comm,Bool.and_left_comm]
  simp only [detached,h,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]

theorem convert_in_order (link : Link (edge q) i d p)
    (inv : ∀ j, pos R j = (p.symm j).val)
    (cut : ActiveCut (edge q) i u v C) (lt : (p.symm u).val < (p.symm v).val)
    (graphs : ∀ c, Same (detached (edge q) n i u v C c) H) :
    ∃ s r, s+2 ≤ r ∧ r < d ∧ ¬(s=0 ∧ r+1=d) ∧ Same (newEdge q n i R s r) H := by
  obtain ⟨le,ltd,non,bit,hb⟩ := choice_in_order (edge_sym q) link cut lt
  let s := (p.symm u).val
  let r := (p.symm v).val
  have sr : s < r := lt
  have ord (j : Vertex) : edge q i j = true ↔ pos R j < d := by
    rw [inv]; simpa using link.nbr (p.symm j)
  have js (j) : pos R j = s ↔ j = u := by
    rw [inv]; exact ⟨fun e => p.symm.injective (Fin.ext e),fun e => by rw [e]⟩
  have jr (j) : pos R j = r ↔ j = v := by
    rw [inv]; exact ⟨fun e => p.symm.injective (Fin.ext e),fun e => by rw [e]⟩
  have inside (j : Vertex) : (Nat.blt s (pos R j) && Nat.blt (pos R j) r) =
      innerArc (edge q) i u v C bit j := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Nat.blt_eq,innerArc,bne_iff_ne]
    have e (a : edge q i j = true) (ju : j ≠ u) (jv : j ≠ v) :
        s < pos R j ∧ pos R j < r ↔ (C j == bit) = true := by
      rw [← hb j ⟨a,ju,jv⟩,inv]
      simp [s,r,between,Nat.blt_eq]
    constructor
    · intro m
      have a := (ord j).mpr (m.2.trans ltd)
      have ju := mt (js j).mpr m.1.ne'
      have jv := mt (jr j).mpr m.2.ne
      exact ⟨⟨⟨a,ju⟩,jv⟩,(e a ju jv).mp m⟩
    · rintro ⟨⟨⟨a,ju⟩,jv⟩,he⟩
      exact (e a ju jv).mpr he

  have near (j : Vertex) : ((j == i) || (Nat.ble s (pos R j) && Nat.ble (pos R j) r)) =
      ((j == i) || (j == u) || (j == v) || innerArc (edge q) i u v C bit j) := by
    rw [← inside]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Nat.blt_eq,Nat.ble_eq,
      ← js j,← jr j]
    by_cases e : j = i <;> simp [e]; omega
  refine ⟨s,r,le,ltd,non,?_⟩
  have eq : newEdge q n i R s r = detached (edge q) n i u v C bit := by
    funext a b
    simp only [newEdge,detached,near,inside]
  rw [eq]
  exact graphs bit

theorem convert_cut (link : Link (edge q) i d p)
    (inv : ∀ j, pos R j = (p.symm j).val) (cut : ActiveCut (edge q) i u v C)
    (graphs : ∀ c, Same (detached (edge q) n i u v C c) H) :
    ∃ s r, s+2 ≤ r ∧ r < d ∧ ¬(s=0 ∧ r+1=d) ∧ Same (newEdge q n i R s r) H := by
  have ne : (p.symm u).val ≠ (p.symm v).val := fun e => cut.2.2.1 (p.symm.injective (Fin.ext e))
  rcases lt_or_gt_of_ne ne with f|f
  · exact convert_in_order link inv cut f graphs
  · exact convert_in_order link inv (cut.swap (edge_sym q)) f
      (fun c => by rw [detached_swap]; exact graphs c)

end Thomson18.Generation

end

/-! C07.  Every choice of open arcs is covered, even if the link
    orientations of the submitted certificates are changed. -/
noncomputable section
open CAP.Enum Thomson18.Drawing
open Thomson18.Queue (Vertex edge vertex allPairs_sound)
open scoped Classical

namespace Thomson18.Generation

variable {n : ℕ} {q : Graph} {G H : AdjTable} {src : List Row} {dst : List Graph}

theorem split_sound (hn : n < 18) (e : level n src dst = true)
    (hq : q ∈ src.map Row.g) (hs : SplitOf q n H)
    (fit : ∀ G, Same G H → eligible n G = true) : ∃ g ∈ dst, Same (edge g) H := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
  obtain ⟨i,u,v,C,hi,c,graphs⟩ := hs
  have h := (allList_iff _ _).mp e a ha
  have t := (allBelow_iff _ _).mp h i.val hi
  rw [show vertex i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at t
  split at t
  · contradiction
  · rename_i R hr
    have hc := (Bool.and_eq_true_iff.mp t).1
    simp only [cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨hp,_⟩,hcard⟩,adj⟩,link⟩ := hc
    let p := R.order.perm hp
    have hl : Link (edge a.g) i R.d p := by
      refine ⟨hcard.trans hn,fun j => ?_,(allBelow_iff _ _).mp link⟩
      change edge _ _ (R.order.fn j) = true ↔ _
      rw [eq_of_beq (Thomson18.Queue.allV_sound adj j),Nat.blt_eq]
    obtain ⟨s,r,h₁,h₂,h₃,h₄⟩ := convert_cut (R := R) hl (fun _ => rfl) c graphs
    obtain ⟨g,hg,f,hf⟩ := allSplits_sound t h₁ h₂ h₃ (fit _ h₄)
    obtain ⟨j,hj⟩ := h₄
    refine ⟨g,hg,f.symm.trans j,fun x y => ?_⟩
    simpa [Equiv.trans_apply] using
      (hf (f.symm x) (f.symm y)).symm.trans (hj (f.symm x) (f.symm y))

/-- The first n positions are active.  The graph may be supplied in any
    order on these positions, while index n must remain available for the
    new vertex. -/
def Prefix (n : ℕ) (q : Graph) : Prop :=
  ∀ i : Vertex, i.val < n → ∃ j, edge q i j = true

theorem prefix_of_level (e : level n src dst = true) (hq : q ∈ src.map Row.g) :
    Prefix n q := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
  intro i hi
  have h := (allList_iff _ _).mp e a ha
  have t := (allBelow_iff _ _).mp h i.val hi
  rw [show vertex i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at t
  split at t
  · contradiction
  · rename_i R hr
    have hc := (Bool.and_eq_true_iff.mp t).1
    simp only [cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨_,hd⟩,_⟩,adj⟩,_⟩ := hc
    refine ⟨R.order.fn 0,?_⟩
    rw [eq_of_beq (Thomson18.Queue.allV_sound adj 0),Nat.blt_eq]
    change 0 < R.d
    omega

/-- The contraction argument provides this inductive witness.  The
    predecessor can be supplied in any active labeling.  The detached side and
    the orientation of the link are not prescribed. -/
inductive Built : ℕ → AdjTable → Prop where
  | start {G : AdjTable} (h : Same octahedral G) : Built 6 G
  | grow {n : ℕ} {G H : AdjTable} (prev : Built n G)
      (split : ∀ q, Same (edge q) G → Prefix n q → SplitOf q n H)
      (fit : ∀ R, Same R H → eligible n R = true) : Built (n+1) H

def Covers (n : ℕ) (l : List Graph) : Prop :=
  ∀ H, Built n H → ∃ q ∈ l, Same (edge q) H

theorem Covers.extend (h : Covers n (src.map Row.g))
    (hn : 6 ≤ n ∧ n < 18) (e : level n src dst = true) : Covers (n+1) dst := by
  intro H he
  cases he with
  | start => omega
  | grow prev split fit =>
    obtain ⟨q,hq,hp⟩ := h _ prev
    exact split_sound hn.2 e hq (split q hp (prefix_of_level e hq)) fit

end Thomson18.Generation

end
