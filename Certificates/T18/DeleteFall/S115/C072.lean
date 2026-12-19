import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 236588 through 236697 of forest segment 115 (23 roots,
walk cost 2177). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S115.C072
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1bfe69dc30a020140540a00e2084aa017c13400aa40000000000000000000000000000000000000000000000001bfe69dc30a020140540a00e2084aa015c13410aa400e5629118396d218610244f62c0a43d2e1362681ca120c9803169dc20a020140540a00e2084aa017c13400aa4000c5bc4a80e24695c1320e94adc53c1ec008233214d2471f43b69dc20a020140540a00e2084aa015c13410aa401c6601eb2c031134693910a429b133d8020470588a74bbd7c8669dc10a020140540a00e2084aa015c13410aa401c4186291280b2b0d069de8690311990a600453c1eb7261c06e69dc102020140540a00eaa80aa017c1340150081d1524a31120b7b106684e0824f11990f714246a98b1003bcc369dc102020140540200eaa80aa017c1340150080000000000000000000000000000000000000000000000017fe29dc102020140540a00eaa84aa017c1340150080000000000000000000000000000000000000000000000023fe29dc102020140540a00eaa84a8017c134015008"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "769dc302020140540a00eaa84aa0150174100798769dc302020140540a00eaa84aa0150170101798869dc30a020140540a00eaa84aa0150136100788769dc30a020140540a00eaa84aa0150130101798"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869dc30a020140540a00eaa84aa0950116100788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769dc302020140540a00eaa84aa015c125115408"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "869dc30a020140540a00eaa84aa005c135102818869dc302020140540a00eaa84aa015c035117008869dc30a021140540a00ea084aa015c12510aa40869dc30a021140540a00eaa84aa005c125102818"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769dc30a020140540a00ea084aa015c13510aa40"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "769dc302020140540a00eaa84aa017c124115408869dc202020140540a00ea284aa015c17511a840"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨4,hex% "869dc302020140540a00eaa84aa017c034117008869dc30a021140540a00eaa84aa0160124100f90869dc30a021140540a00eaa84aa0168124100b90869dc30a021140540a00eaa84aa007c124102818"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "769dc302020140540a00eaa84aa017c134115008"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "769dc20a020140540a00ea284aa017c13411a840"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "769dc30a020140540a00eaa84aa007c134102818"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "769dc30a020140540a00ea084aa017c13410aa40"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "769dc302020140540a00ea084aa017c17410aa40"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "769dc302020140540a00eaa84aa0168174100b90"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append (single data12 hit12)))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 23 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S115.C072
