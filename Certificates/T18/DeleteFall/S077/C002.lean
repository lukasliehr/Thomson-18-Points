import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 157775 through 157891 of forest segment 77 (26 roots,
walk cost 942). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S077.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "12a0c48f3c10b1300d198ae72980219108a5620b4677955747761dc30a120140500a00d70115412a801a0017881c8340716bce90a80b1148c63951580864412f105a33955587761dc302120140500a00d70115412a811e00078812e402032322d3bcc22a82b4b4d0428028bce51ad840bb549a461d0102020140560a40950155422a80aa8155401c902070119e76c5842a96133131394228390a191ab03f549a461d0102020140560a40950115432a81aa80554012e402032322d3bcc22a82b4b4d0428028bce51ad840bb54da461d0102020140460a40d50155422a80aa81554016d03d8914071238a7504c8429c6836236008129d2b13d814a261d0102020140460a40d50115432a81aa8055401ab7812c395c488e0250506395e98b20368560520c4139814a260d0102020140560a40970155422a80aa8155401c902070119e76c5842a96133131394228390a191ab03f54da460d0102020140560a40970115432a81aa80554000872561119e76c584514703012f395a37410a1102b647549a460d0102020140460a40d70155422a80aa8155401004b82b2322d3bcc251603484ce429837c4e512c046c3549a460d0102020140460a40d70115432a81aa805540"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "761dc30a020140540a00d70155412a813e000788761dc30a020140540a00d70155412a8138001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨5,hex% "861dc30a120140540a00d70155412a800b811d08861dc302020140540a00d70155412a817c000f88861dc302020140540a00d70155412a8178001f88861dc302020140540a00d70155412a817a001788761dc30a020140540a00d70155412a813a001788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "661dc30a120140540a00d70155412a811a001788861dc302120140540a00d70155412a800f815c08761dc30a120140540a00d70155412a800f811c08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨5,hex% "861d8302120148540a00d70155412a8007815648861dc302120140540a00d70155412a815e000788861dc302120140540a00d70155412a815a001788861dc302120140540a00d70155412a814a805588761dc30a120140540a00d70155412a811e000788"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "861d410a020148540a00d70155432a81aa011780761d0102020148540a40d70155432a81aa0155c0861d8302120148540a00d70155412a8142c05588761d8302120148540a00d70155412a8017815248"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "761d0102021140560a40d30155432a81aa81d440761d410a021140540a00d70155432a81aa010788761d410a020140540a00d70155432a81aa011788"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "661d0102020140560a40d70155432a81aa815540"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨3,hex% "761d410a021140540a00d70154432a81af802a20861d4102021140560a00d70155432a81ab815400861d4102021140560a40d70155432a81aa815400"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 26 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S077.C002
