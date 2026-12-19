import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 91281 through 91296 of forest segment 44 (7 roots,
walk cost 874). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S044.C106
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1bfe3198112021108520a40a8554552740156004a180000000000000000000000000000000000000000000000023fe3198112021108520a40a85545527401160048180000000000000000000000000000000000000000000000023fe3198112021108520a40a85545527401060058180000000000000000000000000000000000000000000000023fe3198112021108520a40a8554552700154002a180000000000000000000000000000000000000000000000023fe3198112021108520a40a8554552700146002a180000000000000000000000000000000000000000000000023fe3198112021108520a40a8554452740116004a180000000000000000000000000000000000000000000000023fe3198102021108520a40a8555452740116004a180000000000000000000000000000000000000000000000023fe3198102021108520a40a8554552700154002a18144720e230ca95b5f103201204af308f1439ab4c14c00cec9113198102021108520a40a8554552700116006a18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "87198112021108520a40a8555552700116007a18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "67198112021108520a40a855555270015e006818"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "67198112021108520a40a8555552700156006a18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "67198112021108520a40a855555274011e005818"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "67198112021108520a40a8555552740116005a18"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "87198112021100520a40a85555520504a815569077198112021108520a40a8555552740156004a18"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S044.C106
