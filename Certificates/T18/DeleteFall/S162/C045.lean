import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 333017 through 333077 of forest segment 162 (12 roots,
walk cost 1152). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S162.C045
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨17,hex% "ce609e5829ab38500890691adb04bd0a014f16082e313844487198502101148520a8aa1049e00860055403c10000000000000000000000000000000000000000000000001bfe7198502101148520a0aa9049e00860055403c30166890e96bd902a823708087a1435a626601b03b882286681307198502101048520a8aa1049e00860055403c1010e88d265320d79c82584057a4f04286b6c4cc015c4104ac01e7198500121148520a8aa1549c008e001810702810980dc56ae2a790e0604464bced58d48844a0619c11113bc757198500121148520a82a1549c008e00381070280ce609e5829ab38500890691adb04bd0a014f16082e312ddd037198500101148520a8aa1049e00860055403c100cb685488bd8e29c8280c0958d487a60d030d139444704e78147198102121148520a8aa9049a0086005540ac3012f445c4300e3829ab1158171e0d284868bd2b13103029788537198102121148520a8a89049a0086005540ac30166890e96bd902a823708087a1435a626601b03b88228466029719810212114852028aa9049a0086005540ac300d02b1225016189ded221c33c0a12392b688d178c0c4290c4687198102121148420a8aa9049a0086005540ac30000000000000000000000000000000000000000000000001bfe3198502121148520a8aa9549c008e0038105028000000000000000000000000000000000000000000000001bfe3198502121148520a8aa9149c008e00381050281a80b96a28cc23a58f042240888e895ac340e95814878db2c543198502121148520a8aa8549c008e003810502810f80cc5629a9710e08844b1be074ac0a444ad619c1113b783e3198502121148520a8aa8549c008e00181070281c91bceb09444429b003226091d12898681da0521e958e615223198502121148520a8aa8549c008e00181060281870b54928cc25a20e03e2409444744ed61a095814878e651223198502121148520a8aa8549c008600381050280000000000000000000000000000000000000000000000023fe3198502101048520a8aa8549a008600b4202c18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77198502121148520a8aa9549c008e0038107028"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "87198502121148520a8aa9049a008a005541b830"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "77198502121148520a8aa9549a8086002810a4388719850a121148520a8aa9049a002aa1b800902877198502121148520a8aa9549a008a013810b02877198502121148520a8aa9049e008a0055413830"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "67198502121148520a8aa9049a8086005540ac3087198502121148520a8aa9549e0086002810343867198502121148520a8aa9549a0086002810b438"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "67198502121148520a8aa9049a0086005540bc30"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "77198502121148520a8aa9049e00860055403c30"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "57198502121148520a8aa9549a008600b4202c18"⟩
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
end Thomson18.Deletion.Images.Fall.S162.C045
