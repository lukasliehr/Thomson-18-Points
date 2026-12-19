import T18.TreeNumeric
import T18.WholeRoutes

/-! Merge a sorted list of shorter decompositions into the initial cover.
Only a matching target graph can be changed. The source graph of the new
ticket sets the grid. A direct strong ticket needs no label transport. -/
noncomputable section
namespace Thomson18.Faster
open Queue _root_.Thomson18.Tree

def merge : List Ticket → List Ticket → List Ticket :=
  List.rec (motive := fun _ => List Ticket → List Ticket) (fun _ => [])
    (fun s _ rest w =>
      match w with
      | [] => s :: rest []
      | t :: ts => if Nat.beq s.target t.target then t :: rest ts else s :: rest w)

theorem merge_keys (xs ys : List Ticket) :
    (merge xs ys).map Ticket.target = xs.map Ticket.target := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact congrArg (List.cons x.target) (ih [])
    | cons y ys =>
      change (if Nat.beq x.target y.target then y :: merge xs ys
        else x :: merge xs (y :: ys)).map Ticket.target = _
      by_cases h : Nat.beq x.target y.target = true
      · rw [if_pos h, List.map_cons, List.map_cons, ih, Nat.beq_eq.mp h]
      · rw [if_neg h, List.map_cons, List.map_cons, ih]

theorem checked_cons {t : Ticket} {ts : List Ticket} :
    Checked (t::ts) ↔ valid t = true ∧ Checked ts :=
  ⟨fun h => ⟨h _ (List.mem_cons_self), fun _ ht => h _ (List.mem_cons_of_mem _ ht)⟩,
   fun h _ ht => (List.mem_cons.mp ht).elim (fun e => e.symm ▸ h.1) (h.2 _)⟩

theorem merge_valid {xs ys : List Ticket} (hx : Checked xs) (hy : Checked ys) :
    Checked (merge xs ys) := by
  induction xs generalizing ys with
  | nil => exact fun _ h => nomatch h
  | cons x xs ih =>
    have hs := checked_cons.mp hx
    cases ys with
    | nil => exact checked_cons.mpr ⟨hs.1, ih hs.2 hy⟩
    | cons y ys =>
      change Checked (if Nat.beq x.target y.target then y :: merge xs ys
        else x :: merge xs (y :: ys))
      have ht := checked_cons.mp hy
      split
      · exact checked_cons.mpr ⟨ht.1, ih hs.2 ht.2⟩
      · exact checked_cons.mpr ⟨hs.1, ih hs.2 hy⟩

def Numeric (s : Ticket) : Prop :=
  Leaves (fun _ c => Ordered.D6.Numeric (intGrid s) c) 96 s.leaves s.tree full 0

theorem rejected (hd : DomainConditions) (s : Ticket) (hv : valid s = true)
    (h : Numeric s) : Whole.Rejects s.target :=
  have hp : Priced s (grid s) chord :=
    leaf_mono (P := fun _ c => Ordered.D6.Numeric (intGrid s) c)
      (Q := fun _ c => ∀ Y, Admissible Y → Contains (grid s) (chord Y) c → U < energy Y)
      (fun _ _ hn _ ha hc => Ordered.D6.numerical_sound hn ha ((intGrid_eq s).symm ▸ hc)) h
  fun X hx hr =>
    let ⟨π,he⟩ := relabel hv
    let hz := competitive_perm hx π.symm
    let hm := realizes_move (s := s) hr he
    ordinary hv hp ⟨hz.1,hz.2.2⟩ (grid_cover hz.1 (hd _ hz) hm)

theorem finish (hd : DomainConditions) {ys : List Ticket} (hv : Checked ys)
    (hp : ∀ t ∈ merge archive ys, Numeric t) : Whole.FirstCut :=
  fun s hs =>
    have hk : s.target ∈ (merge archive ys).map Ticket.target :=
      (merge_keys archive ys).symm ▸ List.mem_map_of_mem hs
    let ⟨t,ht,he⟩ := List.mem_map.mp hk
    he ▸ rejected hd t (merge_valid archive_valid hv _ ht) (hp _ ht)

#print axioms finish
end Thomson18.Faster
