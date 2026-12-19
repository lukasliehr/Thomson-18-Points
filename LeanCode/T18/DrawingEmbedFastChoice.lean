import T18.DrawingEmbedShort

/-!
Packed checking of the short preferred-contraction witness. Each
successful reply is either a fully verified image or two strict rank
comparisons, one for each orientation of the contracting edge.
-/
noncomputable section
open CAP.Enum
open Thomson18.Queue (Vertex Code vertex applyCode edge allPairs allV allV_sound allPairs_sound digit upper)
open Thomson18.Generation.Packed

namespace Thomson18.Generation.Priority.Fast

def masked (q n : Nat) (i : Vertex) (R : Ring) (s r z : Nat) :=
  quick (newEdge q n i R s r)
    (fun k => population (splitRow q n i R s r k.val)) i (vertex n) z

def reply (b : Bank) (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) (a : Reply) :=
  ((s == a.s) && (r == a.r) && (a.perm.fwd == 0) && masked q n i R s r a.idx) ||
    answer b q n i R s r a

def optionsOK (b : Bank) (q n : Nat) (i : Vertex) (R : Ring) : Bool :=
  cycles q n i R && prefixOK R && allBelow (fun r => allBelow (fun s =>
    !legal R s r || R.replies.any (reply b q n i R s r) ||
      !bounded q n i R s r) r) R.d

def row (b : Bank) (n : Nat) (z : Row) :=
  layout z.g && allBelow (fun i => match z.rings[i]? with
    | none => false
    | some R => optionsOK b z.g n (vertex i) R) n

def complete (b : Bank) (n : ℕ) (src : List Row) : Bool :=
  Nat.blt n 18 && b.good && b.layouts && allList (row b n) src

variable {b : Bank} {q : Graph} {n : Nat} {i : Vertex}
    {R : Ring} {s r : Nat} {a : Reply}

theorem masked_ok (hq : layout q = true) (hn : n < 18) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true) (hs : s+2 ≤ r) (hr : r < R.d)
    {z : ℕ} (h : masked q n i R s r z = true) :
    reject false (newEdge q n i R s r) i (vertex n) z = true :=
  have eq (k : Vertex) : population (splitRow q n i R s r k.val) =
      degree (newEdge q n i R s r) k := by
    simp only [degree,pop18,splitRow_bit hq hn hi hc hp hs hr]
  quick_ok (by simpa only [masked,eq] using h)

theorem reply_ok (hb : b.good = true) (hl : b.layouts = true) (hq : layout q = true)
    (hn : n < 18) (hi : i.val < n) (hc : cycles q n i R = true)
    (hp : prefixOK R = true) (hs : s+2 ≤ r) (hr : r < R.d)
    (h : reply b q n i R s r a = true) : respond false b.list q n i R s r a = true :=
  Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h).imp
    (fun h₁ => Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp h₁).1,
        masked_ok hq hn hi hc hp hs hr (Bool.and_eq_true_iff.mp h₁).2⟩)
    (fun h₂ => answer_sound hb hl hq h₂))

theorem options_ok (hb : b.good = true) (hl : b.layouts = true)
    (hn : n < 18) (hi : i.val < n) (hq : layout q = true)
    (h : optionsOK b q n i R = true) : options false b.list q n i R = true := by
  obtain ⟨op,c⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hc,hp⟩ := Bool.and_eq_true_iff.mp op
  refine Bool.and_eq_true_iff.mpr ⟨hc,(allBelow_iff _ _).mpr (fun r hr => ?_)⟩
  have ht := (allBelow_iff _ _).mp c r hr
  refine (allBelow_iff _ _).mpr (fun s hs => ?_)
  have he := (allBelow_iff _ _).mp ht s hs
  by_cases leg : legal R s r = true
  · have hsr := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp leg).1
    rw [eligibility hq hn hi hc hp hsr hr] at he
    simp only [leg,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.any_eq_true] at he ⊢
    exact he.imp_left (fun ⟨a,m,t⟩ => ⟨a,m,reply_ok hb hl hq hn hi hc hp hsr hr t⟩)
  · simp [Bool.eq_false_iff.mpr leg]

theorem row_ok (hb : b.good = true) (hl : b.layouts = true)
    (hn : n < 18) {z : Row} (h : row b n z = true) : verifyRow false b.list n z = true := by
  obtain ⟨hq,ht⟩ := Bool.and_eq_true_iff.mp h
  refine (allBelow_iff _ _).mpr fun i hi => ?_
  have e := (allBelow_iff _ _).mp ht i hi
  split at e
  · contradiction
  · rename_i R hr
    rw [hr]
    exact options_ok hb hl hn (by rw [vertex];simpa [Nat.mod_eq_of_lt (hi.trans hn)]) hq e

theorem sound {src : List Row} (h : complete b n src = true) :
    checked false n src b.list = true :=
  have ⟨a,l⟩ := Bool.and_eq_true_iff.mp h
  have ⟨c,hb⟩ := Bool.and_eq_true_iff.mp a
  have ⟨lim,hg⟩ := Bool.and_eq_true_iff.mp c
  (allList_iff _ _).mpr fun z hz =>
    row_ok hg hb (Nat.blt_eq.mp lim) ((allList_iff _ _).mp l z hz)

theorem advance {src : List Row} (lo : 6 ≤ n) (hc : complete b n src = true)
    (prev : Reached n ((src.map Row.g).map plain)) : Reached (n+1) (b.list.map plain) :=
  have c : Reached n (src.map Row.g) := fun G m conn sep size w f =>
    have ⟨_,hq,p,hp⟩ := prev G m conn sep size w f
    have ⟨j,hj,e⟩ := List.mem_map.mp hq
    ⟨j,hj,p,fun i k => (plain_edge j i k).symm.trans ((congrArg
      (fun x => edge x i k) e).trans (hp i k))⟩
  have hi := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp hc).1).1).1
  have pack : Priority.Layer false n (src.map Row.g) b.list :=
    fun _ h => ⟨src,b.list,h,sound hc,fun _ t => t⟩
  fun G m conn sep size w f =>
    have ⟨q,hq,p,hp⟩ := c.step lo hi pack G m conn sep size w f
    ⟨plain q,List.mem_map.mpr ⟨q,hq,rfl⟩,p,fun i j => (plain_edge q i j).trans (hp i j)⟩

#print axioms sound
#print axioms advance
end Thomson18.Generation.Priority.Fast
