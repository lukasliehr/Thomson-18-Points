import T18.LeafProfile
import T18.LeafPilotData
import CAP.Enum.ListSound

/-! The proof fragments contain eight leaves each (the last has seven).
Each fragment is accepted by kernel reduction. The range induction then
reassembles them without recomputing earlier fragments. -/
namespace Thomson18.Leaf.Pilot
open CAP.Enum
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option Elab.async false

def tested (j : ℕ) : Bool :=
  Layout.thirty.check 540 cat types (pointBox j) (record j)

def PriceRange (n : ℕ) : Prop := ∀ j, j < n → tested j = true

theorem step {m n : ℕ} (left : PriceRange m)
    (right : allBelow (fun j => tested (m+j)) n = true) : PriceRange (m+n) :=
  fun j hj =>
    if h : j < m then left j h else
      have h' := (allBelow_iff _ _).mp right (j-m) (by omega)
      by simpa only [Nat.add_sub_of_le (le_of_not_gt h)] using h'

theorem upto0 : PriceRange 0 := fun _ h => (Nat.not_lt_zero _ h).elim
theorem upto8 : PriceRange 8 :=
  step (m := 0) (n := 8) upto0 (by decide +kernel)
theorem upto16 : PriceRange 16 :=
  step (m := 8) (n := 8) upto8 (by decide +kernel)
theorem upto24 : PriceRange 24 :=
  step (m := 16) (n := 8) upto16 (by decide +kernel)
theorem upto32 : PriceRange 32 :=
  step (m := 24) (n := 8) upto24 (by decide +kernel)
theorem upto40 : PriceRange 40 :=
  step (m := 32) (n := 8) upto32 (by decide +kernel)
theorem upto48 : PriceRange 48 :=
  step (m := 40) (n := 8) upto40 (by decide +kernel)
theorem upto56 : PriceRange 56 :=
  step (m := 48) (n := 8) upto48 (by decide +kernel)
theorem upto64 : PriceRange 64 :=
  step (m := 56) (n := 8) upto56 (by decide +kernel)
theorem upto72 : PriceRange 72 :=
  step (m := 64) (n := 8) upto64 (by decide +kernel)
theorem upto80 : PriceRange 80 :=
  step (m := 72) (n := 8) upto72 (by decide +kernel)
theorem upto88 : PriceRange 88 :=
  step (m := 80) (n := 8) upto80 (by decide +kernel)
theorem upto96 : PriceRange 96 :=
  step (m := 88) (n := 8) upto88 (by decide +kernel)
theorem upto104 : PriceRange 104 :=
  step (m := 96) (n := 8) upto96 (by decide +kernel)
theorem upto112 : PriceRange 112 :=
  step (m := 104) (n := 8) upto104 (by decide +kernel)
theorem upto120 : PriceRange 120 :=
  step (m := 112) (n := 8) upto112 (by decide +kernel)
theorem upto128 : PriceRange 128 :=
  step (m := 120) (n := 8) upto120 (by decide +kernel)
theorem upto136 : PriceRange 136 :=
  step (m := 128) (n := 8) upto128 (by decide +kernel)
theorem upto144 : PriceRange 144 :=
  step (m := 136) (n := 8) upto136 (by decide +kernel)
theorem upto152 : PriceRange 152 :=
  step (m := 144) (n := 8) upto144 (by decide +kernel)
theorem upto160 : PriceRange 160 :=
  step (m := 152) (n := 8) upto152 (by decide +kernel)
theorem upto168 : PriceRange 168 :=
  step (m := 160) (n := 8) upto160 (by decide +kernel)
theorem upto176 : PriceRange 176 :=
  step (m := 168) (n := 8) upto168 (by decide +kernel)
theorem upto184 : PriceRange 184 :=
  step (m := 176) (n := 8) upto176 (by decide +kernel)
theorem upto192 : PriceRange 192 :=
  step (m := 184) (n := 8) upto184 (by decide +kernel)
theorem upto200 : PriceRange 200 :=
  step (m := 192) (n := 8) upto192 (by decide +kernel)
theorem upto208 : PriceRange 208 :=
  step (m := 200) (n := 8) upto200 (by decide +kernel)
theorem upto216 : PriceRange 216 :=
  step (m := 208) (n := 8) upto208 (by decide +kernel)
theorem upto224 : PriceRange 224 :=
  step (m := 216) (n := 8) upto216 (by decide +kernel)
theorem upto232 : PriceRange 232 :=
  step (m := 224) (n := 8) upto224 (by decide +kernel)
theorem upto240 : PriceRange 240 :=
  step (m := 232) (n := 8) upto232 (by decide +kernel)
theorem upto248 : PriceRange 248 :=
  step (m := 240) (n := 8) upto240 (by decide +kernel)
theorem upto255 : PriceRange 255 :=
  step (m := 248) (n := 7) upto248 (by decide +kernel)
end
end Thomson18.Leaf.Pilot

