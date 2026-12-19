import T18.WholeParts.Part052
import CAP.Enum.ListSound
import CAP.Core.Packed

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Block225
open CAP CAP.Enum
set_option Elab.async false
set_option maxRecDepth 44000
set_option maxHeartbeats 22000000

noncomputable def input := blocks52.getD 1 ⟨0,0,0⟩

noncomputable def slab (w n x : Nat) : List Nat :=
  (List.range n).map (slot w x)

theorem add {f : Nat → Bool} {a b : List Nat}
    (l : allList f a = true) (r : allList f b = true) :
    allList f (a ++ b) = true :=
  (allList_iff _ _).mpr fun i hi =>
    (List.mem_append.mp hi).elim ((allList_iff _ _).mp l i) ((allList_iff _ _).mp r i)
end Thomson18.Whole.Factor.Permute.Vector.Block225
