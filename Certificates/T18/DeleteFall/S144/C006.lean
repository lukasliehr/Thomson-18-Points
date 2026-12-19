import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 295111 through 295120 of forest segment 144 (3 roots,
walk cost 236). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S144.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "131514073120c72da378448824672a0cf8818b728811351a88b4954112022150540a00d38037011d0060501f800b0604e21b62a711287acc04c06753c48291a18996c703455b04954112022150540a00d38037011c0060501f800000000000000000000000000000000000000000000000023fe495410a022150540a00d3c036011d002e20058822f08d2e6a0b01118a598078a20c594646a802499c7786b6c8b495410a022150540a00d34036811d202b8025080a442da008cc962a0e79e220946469dc643c498c1405b052830495410a022150540a00d34036811d202b80052812233980185475a20d796240946e234e98990f101705328c427495410a022150540a00d34036011d202b802528"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "5495411a022150540a00d3c036811d202b8025288495411a022150540a00d38037011d0070501fa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6495411a022150540a00d3c036811d202e200788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S144.C006
