import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 161797 through 161797 of forest segment 79 (1 roots,
walk cost 333). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S079.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "8f0410d1b845519270ae2c0ba0a600472b486445691bc5280a415431a022150540a00d7009a009680ba200b90000000000000000000000000000000000000000000000001ffe415431a022150540a00d7009a009680ba000b902015188f8a189389601b4ae5c580124af428ee0b46681217c2c415431a022150540a00d7009a009680b2200b900000000000000000000000000000000000000000000000023fe415431a022150540a00d7009a0096809a200b90000000000000000000000000000000000000000000000001ffe415431a022150540a00d7009a008680ba200b901634c0ce6aa20209050b0ef4b80c58a2a7942d21e061a16a88a415430a022150540a00d7009a009682ba000b9008f0410d1b845519270ae2c0ba0a600472b486445691bc6cc5c415430a022150540a00d7009a009682b2200b900e933a0208ca8531ed592200b4ae218678222f4894c580ec427415430a022150540a00d7009a0096829a200b900000000000000000000000000000000000000000000000023fe415411a023150540a00d7009a009600b2200b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6415431a023150540a00d7009a009682ba200b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S079.C000
