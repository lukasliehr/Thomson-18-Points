import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 155977 through 157063 of forest segment 76 (18 roots,
walk cost 2579). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S076.C039
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨20,hex% "1bfe615410a021140500a00d70155432a81a5002b880000000000000000000000000000000000000000000000023fe415c310122140540a00d70145427010580017880000000000000000000000000000000000000000000000023fe415c310122140540a00d70145027011580017880000000000000000000000000000000000000000000000023fe415c310122140540a00d70144427011580017880000000000000000000000000000000000000000000000023fe415c310122140540a00d701444270105a0017880000000000000000000000000000000000000000000000023fe415c310122140540a00d70141427011580017880c15b44f3a505645438100e30d8071de5525714088d807489b6415c310122140540a00d701414270105a0017880a18a4c020968641af3a9c37988129d227206d8ac0a831bac074158312122148540a00d7014542701102c05588000000000000000000000000000000000000000000000001bfe4158312122148540a00d7010543701102c055c00015b92629c8f1c0514314d2190e009e168d4c5a4e5846af0054158312122148540a00d7010543701102c05588000000000000000000000000000000000000000000000001bfe4158312122148540a00d70105437010178150481864a82b8162468ce20390f4ac023c58e784b0520c468f030774158312122108540a00d7010543701102c05588000000000000000000000000000000000000000000000001bfe4150312122148540a00d70145437010178150480c253d8819c0e0c0b169169219c81b42f03151289703a55c02f4150312122148540a00d701054370101781504815011c916adc6785202a06c640e958151289c81b42f311458da4150312122148540a00d70105437010078150480000000000000000000000000000000000000000000000023fe4150312122148540a00d70105436010178150480000000000000000000000000000000000000000000000023fe4110312122148540a00d7010543701017815048000000000000000000000000000000000000000000000001bfe015c310122140540a00d701454270105a001788144685634820679dcc2a2220a4e5791b1588c81c18072b700180158312122148540a00d7014543700102c055880cf48cee230ab0a8518010d20e0c02906785b14adc5389ddc310158312122148540a00d7014542701102c05588"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "4415c312122140540a00d701454370115a0017888415c312122140540a00d701454370114a805588"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8415c312122140540a00d701454370115e000788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74158312122148540a00d7014543701017815248"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "74158312122148540a00d7014543701142c05588"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "74158312122148540a00d7014543701102c055c8"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "84158312122148540a40d7014543701141c0550884158312122148540a40d70145437010558140c884158312122148540a00d7014543701143c05508"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "74158312122148540a40d7014543701101c05548"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "861d4102020140520a40d70155472a81aa815500861d0102020148520a40d70155472a81aa015540"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "761d410a021140500a00d70155472a81a5002b88"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "861d410a021140500a00d70155472a81ad000b88"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "761d410a021140500a00d70155472a81ac000f88"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "861d410a020140500a00d70155472a81b4002f88"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "861d410a020140500a00d70155472a81bc000f88"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "861d410a020140500a00d70155472a81b8001f88"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append (single data13 hit13))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 18 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S076.C039
