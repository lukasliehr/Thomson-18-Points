import T18.LeafShared6
import T18.LeafShared7
import T18.LeafPilotTables
namespace Thomson18.Leaf.Shared
open CAP
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 30000
set_option Elab.async false

def cat (t : Nat) : Nat → Nat :=
  if t = 6 then w6 else if t = 7 then w7 else Pilot.cat t

def cuts (t : Nat) : Nat → ℤ :=
  if t = 6 then g6 else if t = 7 then g7 else Pilot.cuts t

theorem cells (t : Nat) : ∃ B, ValidTable (cat t) (cuts t) B :=
  if e : t = 6 then by
    simp only [cat,cuts,if_pos e]
    exact ⟨_,ok6⟩
  else if f : t = 7 then by
    simp only [cat,cuts,if_neg e,if_pos f]
    exact ⟨_,ok7⟩
  else by simpa only [cat,cuts,if_neg e,if_neg f] using Pilot.cells t

theorem affine (t k : Nat) :
    32 * cuts t k = (32-(k:ℤ)) * cuts t 0 + (k:ℤ) * cuts t 32 :=
  if e : t = 6 then by simp only [cuts,if_pos e,g6]; ring
  else if f : t = 7 then by simp only [cuts,if_neg e,if_pos f,g7]; ring
  else by simpa only [cuts,if_neg e,if_neg f] using Pilot.affine t k

end
end Thomson18.Leaf.Shared
