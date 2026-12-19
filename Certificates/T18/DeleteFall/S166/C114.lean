import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 340491 through 340542 of forest segment 166 (12 roots,
walk cost 855). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S166.C114
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "10a78ca75b62e809206048649de850d702c580685c611399c14519050a101148500a8aba049c008c045540783004603da9628a30a0f0245cb111c16ac0a618b048d113bd38c2b519050a101148500a8aba049c008c04554078101678944a43db0610c070c297a14349e2c02e057184d0938986d519050a101148500a8aba049c008c045540383008f1a9a5704e042d31132062060b688ce29d20645e35210e44e519050a101148500a8aba049c008c0415407830106708a95c18f68ce08902a1a90f3a560644b0688ce09101880519050a101148500a8ab8049c008c04554078300e37848d5452e418458300b50de86080b49e262360570501449519050a101148500a8ab2049c008c045540783012170cb0344ef428446ac0c5310f1804689d2b691c58058c843519050a101148500a8aaa049c008c045540783010a78ca75b62e809206048649de850d702c580685c611376c7f519050a10114850088aba049c008c045540783004e0a223611a0324f02a9eb690304ac02338a71a9917a1df446519050a100148520a8ab2149c008c04544078301e28382c02c714b506514e443e2e3314339424101306afbb055519010a101148500a8aba049c008c0455407830046021ca6aca30a4f0245ec1102d5814c338b048d113bdd3464518050a101148500a8aba049c008c045540783010d3bd63600a2325d00aa24091c582da2345e7481881a937046119050a101148500a8aba049c008c0455407830"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8519050a121148520a8aba04bd00a814414055088519050a121148520a8aaa04bd00a81454048548"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8519450a121148520a8aaa04bd022a0085448418"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "7519050a121148520a8aba049e008c10283455407519450a121148520a8aaa04bd02020485545410"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "8519050a121148520a8aba049e008c04554038306519050a121148520a8aba149c008c0454407830"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7519050a121148520a8aba049c008c0455407830"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "75190502121148520a8aaa049e008e102834d54075190502121148520a8aaa149e008e102834d4407519050a121148520a8abb049c008c0055407830"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "75190502121148520a8aba149e008e1028345440"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S166.C114
