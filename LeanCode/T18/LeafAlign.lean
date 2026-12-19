import T18.LeafShort
import T18.ShortCover

/-! Match a sorted subfamily against any archive in linear time.
The selected entries must appear with the same complete graph words,
labels, family and split plans. -/
namespace Thomson18.Leaf.Short
noncomputable section
open _root_.Thomson18.Tree

def matched : List Ticket → List Record → Bool :=
  List.rec (motive := fun _ => List Record → Bool) (fun ys => ys.isEmpty)
    (fun s _ f ys =>
      match ys with
      | [] => true
      | r :: rs => if Nat.beq s.target r.key then agrees r s && f rs else f ys)

theorem matched_sound {ts : List Ticket} {rs : List Record} (h : matched ts rs = true) :
    ∀ r ∈ rs, ∃ s ∈ ts, agrees r s = true := by
  induction ts generalizing rs
  case nil =>
    cases rs
    case nil => exact fun _ h => nomatch h
    case cons r rs => exact False.elim (Bool.false_ne_true h)
  case cons s ts ih =>
    cases rs
    case nil => exact fun _ h => nomatch h
    case cons r rs =>
      by_cases e : Nat.beq s.target r.key = true
      · exact let hh : agrees r s = true ∧ matched ts rs = true :=
                Bool.and_eq_true_iff.mp (by simpa only [matched,if_pos e] using h)
              fun q hq =>
                (List.mem_cons.mp hq).elim
                  (fun eq => ⟨s,List.mem_cons_self,eq.symm ▸ hh.1⟩)
                  (fun hm =>
                    let ⟨u,hu,hv⟩ := ih hh.2 q hm
                    ⟨u,List.mem_cons_of_mem _ hu,hv⟩)
      · exact fun q hq =>
          let h' : matched ts (r :: rs) = true := by simpa only [matched,if_neg e] using h
          let ⟨u,hu,hv⟩ := ih h' q hq
          ⟨u,List.mem_cons_of_mem _ hu,hv⟩

theorem active_nodup : (Faster.tickets.map Ticket.target).Nodup :=
  Faster.same_keys.symm ▸ (List.nodup_append.mp unique_use).1

def Covered (rs : List Record) := ∀ r ∈ rs, Accepted r
theorem join {rs ss : List Record} (hr : Covered rs) (hs : Covered ss) : Covered (rs ++ ss) :=
  fun r h => (List.mem_append.mp h).elim (hr r) (hs r)

theorem covered_of {rs : List Record} (hr : Covered rs) (hm : matched Faster.tickets rs = true)
    {s : Ticket} (hs : s ∈ Faster.tickets) (hk : s.target ∈ rs.map Record.key) :
    Faster.Numeric s :=
  let ⟨r,h,e⟩ := List.mem_map.mp hk
  let ⟨t,ht,he⟩ := matched_sound hm r h
  let eq : t = s := List.inj_on_of_nodup_map active_nodup ht hs ((names he).1.trans e)
  eq ▸ proved (hr r h) he

def Pending (rs : List Record) : Prop :=
  ∀ s ∈ Faster.tickets, s.target ∉ rs.map Record.key → Faster.Numeric s

theorem finish {rs : List Record} (hr : Covered rs) (hm : matched Faster.tickets rs = true)
    (hp : Pending rs) : Faster.IntegerPrices :=
  fun s hs =>
    if hk : s.target ∈ rs.map Record.key then covered_of hr hm hs hk else hp s hs hk

end
end Thomson18.Leaf.Short

