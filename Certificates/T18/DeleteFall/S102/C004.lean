import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 209181 through 209200 of forest segment 102 (6 roots,
walk cost 413). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S102.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1ac02151740eb10c24324af6280b8c10d13923090c72bef7063495441a021140540a00e8a842a27800aa008788191119ed3b8b00246a20568821aa644243016e48caf11c1a575495441a021140540a00e0a842a27800aa0087880064414561223789c16a4eb4b8e51ac0d13c30629062449f858491451a021140560a00a8a842a278048180aa880000000000000000000000000000000000000000000000023fe491451a021140560a00a0a842a278048180aa8806f3056924011130ed415ca42a01219a060caf12e277272b8724914512020140540a40e8a842a27804aa8155000000000000000000000000000000000000000000000000023fe491441a021140560a00a8a842a278048180aa88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "84914512020140560a40e8a842a37805aa815500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74914512020140540a40e8a842a37805aa815580"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "8491451a021140560a00e8a842a378058380aa087491451a021140560a00e8a842a378058180aa88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "84954512020148540a00e8a842a37801aa0157807495451a021140540a00e8a842a37800aa018788"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S102.C004
