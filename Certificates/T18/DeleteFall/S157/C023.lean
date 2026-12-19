import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 322538 through 322693 of forest segment 157 (11 roots,
walk cost 627). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S157.C023
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1e812a2d5ba07484650188c6a62a6016e3c102204af30f6a8c349d4712020100540a82a00e9a00b8001c100f480000000000000000000000000000000000000000000000023fe49d4712020100540a82a00e9a00b8001c1007480000000000000000000000000000000000000000000000023fe49d4712020100540a82a00e9a00b0001c100f4814520a0d7c52b1b0073202e53560619114888383cee0960105449d4302122100540a8aa00eda002e014810075016a2a22d7b2064848201c6e6a56062a303b8487942430dbfcc04954712020100540a82a00eda00b8001c100f480000000000000000000000000000000000000000000000023fe4954702022100540a82a00eda00be0007400e0813019a2e63d485888101cad6c14c02ce98a04e095e620fd5d914954702022100540a82a00eda00ba0007400e180000000000000000000000000000000000000000000000023fe4954702022100540a82a00eda00ba0003400e180000000000000000000000000000000000000000000000017fe4954702022100540a82a00eda003e0007400e18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d4712022100540a8aa00eda00bc001c100f48"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "849d4712022100540a8aa00eda00bc001d100b48"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "749d4712022100540a8aa00eda00be0007400e18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨8,hex% "74954712122100540a8aa00e9e0118115e00074874954712122100540a8aa00e9e0118100f415c088495451a023100540a8aa00e9e011811ae0007488491451a123100540a8aa00e9e011815a8010f40749d4712122100540a8aa00eda002f0148100750749d4712122100540a8aa00eda002d0148101750749d4712122100540a8aa00eda0005a148105518849d4712022100540a8aa00eda00be000f400c18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S157.C023
