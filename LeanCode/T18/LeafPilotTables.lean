import T18.LeafPilotTable5
import T18.LeafResult
namespace Thomson18.Leaf.Pilot
open CAP
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 30000
set_option Elab.async false
noncomputable def cuts : Nat → Nat → ℤ
  | 0 => g0
  | 1 => g1
  | 2 => g2
  | 3 => g3
  | 4 => g4
  | 5 => g5
  | _ => g0

theorem cells (t : Nat) : ∃ B, ValidTable (cat t) (cuts t) B := by
  match t with
  | 0 => exact ⟨_,ok0⟩
  | 1 => exact ⟨_,ok1⟩
  | 2 => exact ⟨_,ok2⟩
  | 3 => exact ⟨_,ok3⟩
  | 4 => exact ⟨_,ok4⟩
  | 5 => exact ⟨_,ok5⟩
  | t+6 => exact ⟨_,ok0⟩

def pilotGrid : Ordered.D6.Grid := fun p => cuts (slot 8 types p.val)
theorem valid : Tables cat types pilotGrid := fun p => cells (slot 8 types p.val)

theorem affine (t k : Nat) :
    32 * cuts t k = (32-(k:ℤ)) * cuts t 0 + (k:ℤ) * cuts t 32 := by
  match t with
  | 0 => simp only [cuts, g0]; ring
  | 1 => simp only [cuts, g1]; ring
  | 2 => simp only [cuts, g2]; ring
  | 3 => simp only [cuts, g3]; ring
  | 4 => simp only [cuts, g4]; ring
  | 5 => simp only [cuts, g5]; ring
  | _+6 => simp only [cuts, g0]; ring

end
end Thomson18.Leaf.Pilot
