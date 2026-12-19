import T18.PriorCatalog
import T18.OrderedFused

/-! A small certificate interface for ordinary packets with earlier
positions. Both types of packet reuse the same original slot map. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Prior.Packets
open OrdinaryBatch
set_option Elab.async false

noncomputable def combined (u : Packet) :=
  ids u.batches ++ Catalog.slots u.parameters.b

noncomputable def markedAll (u : Packet) := marked u.parameters.b (combined u)

inductive Certified (u : Packet) : Prop where
  | standard (hp : Paid u) (hm : markedAll u = true)
  | fused (hp : OrdinaryBatch.Fused.Paid u) (hm : markedAll u = true)

noncomputable def blocks (us : List Packet) := us.map (fun u => u.parameters.b)

noncomputable def Accepted (us : List Packet) := ∀ u ∈ us, Certified u

theorem empty : Accepted [] := fun _ h => nomatch h

theorem insert {u : Packet} {us : List Packet}
    (h : Certified u) (hs : Accepted us) : Accepted (u :: us) :=
  insertPacket (P := Certified) h hs

end Thomson18.Whole.Factor.Permute.Vector.Prior.Packets
