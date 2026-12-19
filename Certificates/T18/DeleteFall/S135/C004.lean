import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 276912 through 276966 of forest segment 135 (15 roots,
walk cost 1673). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S135.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨27,hex% "265b920110e56a9908a1e31902e395e6689304280b8b0f3d4369d4302022150540a00c2a88a80b40054100b88000000000000000000000000000000000000000000000001bfe695430a020150540a00caa8ca809c000b801d1808053501289835a62f81dc628c81724ef334405c50a642f7476695430a020150540a00caa8ca809c000b8015181702a4f17b54c218610204e6416052229709a679ca120f58d5f695430a020150540a00caa8ca809c000b8014180a163c67309c06922a5a608285c93bc641018b899aa82282852695430a020150540a00caa8ca8098000b801d180000000000000000000000000000000000000000000000013fe695430a020150140a00caa8ca809c000b801d180000000000000000000000000000000000000000000000023fe695430a020150140a00caa8ca809c000b801d08144289d14bc6b0302d320f06014d21911588237c12e29cd7d576954302022150140a00caa88a80b4005c100f800000000000000000000000000000000000000000000000017fe6954302022150140a00caa88a80b4005c100b880000000000000000000000000000000000000000000000023fe6954302022150140a00caa88a8094005c100f800000000000000000000000000000000000000000000000023fe6954302022150140200caa88a80b4005c100f800000000000000000000000000000000000000000000000023fe6944302022150140a00caa88a80b4005c100f800855a5a601c6c53a2878a01284666a1e77114c8452202ef405449d430a022150540a00c2a8ca809c000b800d1817030d117b54c29c820a40e6416052229134cf395c41877e4e249d430a022050540a00c2a8ca809c0007801c18000000000000000000000000000000000000000000000001bfe49d430a020150540a00caa8ca809c000b801d1810d38d717412c118050a88f6280b821a24c5e6205c7194b0c2249d430a020150540a00caa8ca809c000b8015181034b0a2381a472a2b79a01284674b8867c5626a20c02adcd2149d430a020150540a00caa8ca809c000b8005180000000000000000000000000000000000000000000000013fe49d430a020150140a00caa8ca809c000b801d1806c025b05c544115060b8ef530026c16971424322271bd0156349d430a020150140a00c2a8ca809c000b801d18000000000000000000000000000000000000000000000001bfe49d4302022150540a00c2a8ca80b4005c100f8816a2402c719e58812219d0d3b92b032302844a43c6469b4a04d49d4302022150540a00c2a8ca80b4005c100f80000000000000000000000000000000000000000000000001bfe49d4302022150540a00c2a8ca80b4005c100b8818628a116bceb0a8092206e635405c5062093078c2e395d241a49d4302022150540a00c2a8ca80b40058100f8820b50511638cf2a48219c0d6450a02e0f334493946470580d6949d4302022150540a00c2a8ca80b40054100b880000000000000000000000000000000000000000000000023fe49d4302022150540a00c2a8ca80b0005c100f800000000000000000000000000000000000000000000000023fe49d4302022150540a00c2a8ca80940054100b8816a23c2c71a258012219d0d49dcb032302844a43c64698d693949d4302020150540a00c2a8ca80b4005c100b88"⟩
def reply (i : ℕ) : Bool := frcN (table.word i) (Flexible.ticket Whole.census)
theorem v : allBelow reply 0 = true := by decide +kernel
theorem v0 : allBelow (fun i => reply (0+i)) 25 = true := by decide +kernel
theorem v25 : allBelow (fun i => reply (25+i)) 2 = true := by decide +kernel
theorem valid : Flexible.accepted table Whole.census = true :=
  show allBelow reply 27 = true from
  (Slices.join 25 2 27 rfl (Slices.join 0 25 25 rfl v v0) v25)

def data0 : Packet := ⟨2,hex% "869d4302022150540a00caa8ca801d0170101790769d4302022150540a00caa8ca801c0170101f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4302022150540a00caa8ca809e0150100f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d430a022150540a00caa8ca809c000b801d18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "669d430a022150540a00caa8ca809c000f801c18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "769d4302022150540a00caa8ca803e0160100f90769d4302022150540a00caa8ca803c0160101f90769d430a022150540a00caa8ca809c001e100788"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "869d4202022150540a00ca28ca80be01a8400f90769d4202022150540a00ca28ca80bc01a8401f90"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "669d4302022150540a00caa8ca80b40058101f88"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "769d4302022150540a00caa8ca80b4005c100f88"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "769d4302022150540a00caa8ca80bc001f801818869d4302022150540a00caa8ca80b4005d100b88"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "669d4302022150540a00caa8ca80bc001e100788"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 15 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S135.C004
