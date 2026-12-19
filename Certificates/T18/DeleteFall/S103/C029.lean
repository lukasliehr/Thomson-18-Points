import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 212326 through 212347 of forest segment 103 (10 roots,
walk cost 996). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S103.C029
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "23fe49d460a020140540a00a8a88aa240902a8035880e28c08850de0705ab315897b9272848b032231355032336d1049d460a020140440a00e8a88aa240902a8035880664a22e7b4ec12c050a8906816c520c27b930206271957bc7b49d450a021140540a00e8a8808340912b8454200000000000000000000000000000000000000000000000023fe49d450a021140540a00e8a8808240912b8454200000000000000000000000000000000000000000000000023fe49d450a021140540a00e0a8808340912b8454200000000000000000000000000000000000000000000000017fe49d450a021140440a00e8a880a340912b84542004c201cb2c0313b5093286f4280d34182214e35bc314ba26d4649d450a021140440a00e8a8808340912b84542004783ca350121419cc6ae240bdc51904b49e066819142ab908549d450a020140540a00e8a88aa34011a80017880000000000000000000000000000000000000000000000023fe49d450a020140440a00e8a88aa240902a813580000000000000000000000000000000000000000000000001bfe49d4502020140540a00e8a88aa340102f8174001a252c81300e36220e8a5e51942489dcf1192b0351062bb305849d4502020140540200e8a88aa340902f817400000000000000000000000000000000000000000000000001bfe49d4502020140440a00e8a88aa340902f8174000000000000000000000000000000000000000000000000023fe49d410a021140540a00e8a8808340912b84542008b101cc3c4302bd493206d520cd03205209633c42f4ba420d3495450a021140540a00e8a8808340912b8454200000000000000000000000000000000000000000000000023fe48d450a021140540a00e8a8808340912b8454200000000000000000000000000000000000000000000000023fe09d450a021140540a00e8a8808340912b845420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "849d450a020140540a00e8a88aa34091be000788649d450a020140540a00e8a88aa34091b8001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d450a020140540a00e8a88aa34091ba001788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "649d470a020140540a00e8a88aa340902a813588"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "849d470a020140540a00e8a88aa340902f813408849d4702020140540a00e8a88aa340912b815508849d470a020140540a00e8a88aa340902b813508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "749d4702020140540a00e8a88aa340902f817408"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "749d470a021140540a00e8a880a340912f845420749d470a021140540a00e8a88a8340912f800530"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S103.C029
