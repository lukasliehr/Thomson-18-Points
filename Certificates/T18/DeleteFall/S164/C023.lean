import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 336424 through 336644 of forest segment 164 (17 roots,
walk cost 1022). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S164.C023
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "82434b15c14f1b8074982c62906701691bc826c4f0095a6083719050a121148500a0a9905441254055010554016a884e040e04795cc499a27a4e5092301ada232140731b78097190502021108520a0ab155441268011e00b8181447a182300a35a60e0b627095e4134f13380b4c10c1a87046a7190502021108520a0ab155441268011e00b8101444b84d0b00b1c5102bce63104e62911794201c0ed5a5a9c867190502021108520a0ab155441268011e00a818163819c140124515ec136270bcad112274ac0e32203629f00e47190502021108520a0ab155441268011e0098100000000000000000000000000000000000000000000000023fe7190502021108520a0ab155441268011e0088180e6140915b4ae0bc086246a638c850d60112304b42f395ef0b57190502021108520a0ab155441268011600a8181648a0c908caa641af01dc27988129e286384d4c14058fe64727190502021108520a0ab155441268010e00b8181648a0c908caa641af01dc27988129e286384d4c14058cf4d687190502021108520a0ab155441268010e0098180000000000000000000000000000000000000000000000023fe7190502021108520a0ab155441268010e0038180000000000000000000000000000000000000000000000023fe7190502021108520a0ab15544126801060098180000000000000000000000000000000000000000000000023fe7110502021108520a0ab155441268010e009818"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "7719050a021148520a0ab955441274015a0048187719050a021148520a0ab955441274011a0058188719050a021148520a0ab955441270015a0068188719050a021148520a0ab955441270011a0078187719050a021148520a0ab95544122c04a8111a10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "87190502021148520a0ab955441268012e00b418"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "77190502021148520a0ab955441268011e00b818"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨5,hex% "8719050a121148520a0ab815441274015814544087994502120148520a0ab9054412d401550055407719050a121148520a0ab90544125405581055408719050a121148520a0ab815441254055814544087190502021148520a0ab955441278011e003818"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "7719010a021140520a0ab8155414ad045444e8108719010a021140520a0ab81554148d045444f8108719010a021140520a0ab81554149505f01454407719050a121148520a0ab8054412fc0441405508"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "8719010a021140520a0ab8155416a9045444aa10"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 17 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S164.C023
