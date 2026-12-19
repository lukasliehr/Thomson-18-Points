import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 258071 through 258146 of forest segment 126 (15 roots,
walk cost 1986). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S126.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1ae824b1531e7418611100b63d308a80b71d06688a3207e2813695c30a120140540a00faa04aa003c01c100a181a6381e81b84c0c4b059149311aa8a061031f0289693bbd1453695c302120140540a00f2a04aa003c11c100a18000000000000000000000000000000000000000000000001bfe695830a120140540a00faa04aa003c11c100a1814979d9072d0208cc4034b1031eb13551825c5090c838e2ac5d695830a120140540a00faa04aa003c01c100a180262c524581826a20f3a9c3714813a562698707b0088a80746b695830a120140540a00f2a04aa003c11c100a180000000000000000000000000000000000000000000000023fe695830a120140540a00f2a04aa003c118100a180262c524581826a20f3a9c3714813a562698707b0088a9c90fd695830a120140540200f2a04aa003c11c100a1808a1bcc2401258322d59dc129dc1218704ac4d445ec0283103d695430a120140540a00faa04aa003c01c100a18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7695c302020140540a00faa84aa0be0007800e18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "8695c30a120140540a00faa84aa005c11c1005188695c30a121140540a00fa084aa005c10d10aa408695c302120140540a00faa84aa005c10d1154087695c302020140540a00faa84aa0be000f800c18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7695c30a120140540a00f8284aa005c11d14a840"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7695c30a120140540a00f8084aa005c11d14aa40"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7695c302120140540a00f8084aa005c15d14aa40"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7695c302120140540a00f8284aa085c15514a840"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7695c302120140540a00f8084aa085c15514aa40"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7695c302120140540a00faa84aa007c10c115408"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "7695c302120140540a00faa84aa007c01c115808"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "8695c302120140540a00faa84aa007c11c115008"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "7695c30a120140540a00faa84aa003c11c100a18"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "7695c30a120140540a00f8284aa007c11c14a840"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append (single data11 hit11))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 15 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S126.C006
