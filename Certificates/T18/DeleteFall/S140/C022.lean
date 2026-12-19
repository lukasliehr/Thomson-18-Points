import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 288607 through 288607 of forest segment 140 (1 roots,
walk cost 199). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S140.C022
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "18923cc01850582dd151da221dc50c4c38244d43d60532ab039495430a122150540a00d1284a8803c01c14a8401d1385ac5a1242c04f1a806818916b1624a9e03a0657061788c495430a122150540a00d1204ac803c01c14a84016170d2f698472a911201902018f586266950a38dc9809a4dbf495430a122150540a00d1204ac803c01c14a0400f15952060d440c1e8708cd818a302de969221721423b1965b4495430a122150540a00d12042c803c01c14a840000000000000000000000000000000000000000000000001ffe495430a122140540a00d1204ac803c01c14a8400000000000000000000000000000000000000000000000017fe4954302122150540a00d1284a8803c11c14a8401401c16d730822a4c80bcf10384b629b1310253a5e81c0fac3d4954302122150540a00d1204ac803c11c14a8400486a8ce8a585584e02406f5880c7a4ee540ad40c313132e9794954302122140540a00d1204ac803c11c14a840000000000000000000000000000000000000000000000001bfe495030a122150540a00d1284a8803c11c14a8400000000000000000000000000000000000000000000000013fe495030a122150540a00d1204ac803c11c14a8401b1385cc5a1242c1e01a846818ad8b1624a9e03a061713aa9ba495030a122150540a00d1204ac803c01c14a840048628d08ada748ca02382f5b0024bd4e3c10d28cd1093c94b6495030a122150540a00d1204a4803c11c14a840"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8495430a122150540a00d1284ac807c11c14a840"⟩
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
end Thomson18.Deletion.Images.Fall.S140.C022
