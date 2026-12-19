import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 244055 through 244056 of forest segment 119 (2 roots,
walk cost 230). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "4443a0008d457c567625a6334ee08ca913c80441515b11a1a949d410a023140540200e2a88a830211ad000b800ee50a064a0af6c4646040b3351038c0f5aa2c490ae1057ddaf49d410a023140540200e2a88a830210ad000b880f0509e64a0ae6c4646040b341a838c0f5aa2c490ae1040827b49d410a023140540200e2a88a830210ad000b800000000000000000000000000000000000000000000000023fe499410a023140540200eaa88a824211ad000b80004321e250d70645c9684e5321a519d2b2382f0414c145311ae499410a023140540200e2a88a834211ad000b800000000000000000000000000000000000000000000000023fe499410a023140540200e2a88a834011ad000b800000000000000000000000000000000000000000000000023fe499410a023140540200e2a88a830211ad000b800000000000000000000000000000000000000000000000023fe499410a022140540200e2a88a834211ad000b80000000000000000000000000000000000000000302a820227ff48d410a023140540200eaa88a824210ad000b880ee50a064a0af6c4646040b3351038c0f5aa2c490ae1057d9af48d410a023140540200e2a88a834210ad000b880f0509e64a0ae6c4646040b341a838c0f5aa2c490ae10407e7b48d410a023140540200e2a88a834210ad000b8000a4986d1302b84504794ee31c60629107942e111ab4c42f5a508d410a023140540200eaa88a834210ad000b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "449d410a023140540a00eaa88a834211ad000b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "849d410a023140540a00eaa88a834211ac000f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S119.C016
