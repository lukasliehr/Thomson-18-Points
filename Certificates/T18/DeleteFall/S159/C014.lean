import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 326733 through 326805 of forest segment 159 (11 roots,
walk cost 1237). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S159.C014
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "17fe51d0302120148420a0aa85544136824c10055081ac521e3309c0812250a56729da98c02f1380b2198a1a23bd1651d0302120148420a0aa85544136804c10055081ae015268322859d43209e14ac308a8e56a0cc70c8203e0b9a451d0202120148420a0aa85554136804c10055080000000000000000000000000000000000000000000000023fe51d0202120148420a0aa85454136804c10055080000000000000000000000000000000000000000000000023fe51d0102120148420a0aa85544136804c10055080000000000000000000000000000000000000000000000017fe11d0302120148420a0aa85544136824c10055080000000000000000000000000000000000000000000000023fe11d0202120148420a0aa85554136824c1005508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7519010a121148520a0aa85554136824e8015808"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "65194102120148520a0aa85554136825e8015500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7519010a121148520a0aa85554136824e0017808"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "651d0302120148520a0aa85554136825c1005508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨5,hex% "7519411a021140520a0aa855541368094a04e8088599411a021140520a0aa8555413680d0a04a80875990112020140520a0aa8555413680daa055500759d0112020140520a0aa85554136809aa055500859d0312020140520a0aa855541368092a055500"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "759d0112020148520a0aa85554136801aa055500"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7519011a021148520a0aa85554136804aa055208"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S159.C014
