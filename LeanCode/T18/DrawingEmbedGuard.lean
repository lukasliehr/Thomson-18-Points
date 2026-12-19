import T18.DrawingEmbedChoice

/-!
The reply at a split may give four small labels. Two labels disqualify
the old pivot as the preferred contraction endpoint, and two disqualify
the new one. No candidate is dropped merely because of a tied score.
-/

noncomputable section
open CAP.Enum
open Thomson18.Queue (Vertex vertex edge applyCode allPairs allPairs_sound)
open Thomson18.Drawing Finset
open scoped Classical
namespace Thomson18.Generation.Priority

def reject (high : Bool) (G : AdjTable) (i j : Vertex) (z : ℕ) : Bool :=
  cheaper high G i j (applyCode z 0) (applyCode z 1) &&
  cheaper high G j i (applyCode z 2) (applyCode z 3)

theorem must_keep {high : Bool} {G H : AdjTable} {i : Vertex} {n : ℕ}
    (h : Keeps high i n G H) (z : ℕ) : reject high G i (vertex n) z ≠ true :=
  fun e => h.2.elim (fun f => not_cheaper f _ _ (Bool.and_eq_true_iff.mp e).1)
    (fun f => not_cheaper f _ _ (Bool.and_eq_true_iff.mp e).2)

def respond (high : Bool) (targets : List Graph) (q : Graph) (n : Nat)
    (i : Vertex) (R : Ring) (s r : Nat) (a : Reply) :=
  ((s == a.s) && (r == a.r) && (a.perm.fwd == 0) && reject high (newEdge q n i R s r) i (vertex n) a.idx) ||
    response targets q n i R s r a

def options (high : Bool) (targets : List Graph) (q : Graph) (n : Nat) (i : Vertex) (R : Ring) : Bool :=
  cycles q n i R && allBelow (fun r => allBelow (fun s =>
    !legal R s r || R.replies.any (respond high targets q n i R s r) ||
      !eligible n (newEdge q n i R s r)) r) R.d

def verifyRow (high : Bool) (targets : List Graph) (n : Nat) (r : Row) : Bool :=
  allBelow (fun i => match r.rings[i]? with
    | none => false
    | some R => options high targets r.g n (vertex i) R) n

def checked (high : Bool) (n : Nat) (src : List Row) (dst : List Graph) :=
  allList (verifyRow high dst n) src

variable {high : Bool} {n : ℕ} {q : Graph} {G H : AdjTable} {src : List Row} {dst : List Graph}

theorem options_sound {i : Vertex} {R : Ring} (h : options high dst q n i R = true) {s r : ℕ}
    (hs : s+2 ≤ r) (hr : r < R.d) (hne : ¬ (s = 0 ∧ r+1 = R.d))
    (hc : eligible n (newEdge q n i R s r) = true)
    (hk : Keeps high i n (newEdge q n i R s r) H) :
    ∃ t ∈ dst, ∃ p : Equiv.Perm Vertex,
      ∀ u v, newEdge q n i R s r u v = edge t (p u) (p v) := by
  have x := (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp h).2 r hr
  have y := (allBelow_iff _ _).mp x s (by omega)
  have e : legal R s r = true := by simp [legal,Nat.ble_eq,hs]; omega
  simp only [hc,e,Bool.not_true,Bool.false_or,Bool.or_false,List.any_eq_true] at y
  obtain ⟨a,_,ha⟩ := y
  have pass : response dst q n i R s r a = true :=
    (Bool.or_eq_true_iff.mp ha).resolve_left
      (fun t => must_keep hk _ (Bool.and_eq_true_iff.mp t).2)
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp pass
  have hp := (Bool.and_eq_true_iff.mp h₁).2
  split at h₂
  · contradiction
  · rename_i t he
    exact ⟨t,List.mem_of_getElem? he,a.perm.perm hp,fun u v => eq_of_beq (allPairs_sound h₂ u v)⟩


theorem split_sound (hn : n < 18) (e : checked high n src dst = true)
    (hq : q ∈ src.map Row.g) (hs : Split high q n H)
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
    obtain ⟨g,hg,f,hf⟩ := options_sound t h₁ h₂ h₃ (fit _ h₄.1) h₄
    obtain ⟨j,hj⟩ := h₄.1
    refine ⟨g,hg,f.symm.trans j,fun x y => ?_⟩
    simpa [Equiv.trans_apply] using
      (hf (f.symm x) (f.symm y)).symm.trans (hj (f.symm x) (f.symm y))

theorem prefix_of_level (e : checked high n src dst = true) (hq : q ∈ src.map Row.g) :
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


end Thomson18.Generation.Priority
#print axioms Thomson18.Generation.Priority.split_sound
