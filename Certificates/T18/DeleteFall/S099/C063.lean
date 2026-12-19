import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 203826 through 203849 of forest segment 99 (6 roots,
walk cost 679). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S099.C063
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "13fe495c71a021140500a00e82942a270002d000b8800162143110e579a0d72e29094e323c4d039264298b8460e862495c71a021140500a00e82902a370002d000b880a188dab230061390f3a60a784866a980114688adc782492874495c71a020140500a00e8a902a370010d000b880eb13a3041989695432040f6b00e3a60542e2a30c8f105cf1a5495c71a020140500a00e82942a270010d000b880000000000000000000000000000000000000000000000023fe495c71a020140500a00e82902a370010d000b88000000000000000000000000000000000000000000000001bfe495c71a001140500a00e8a942a270002d000b8808a6a02348205799cc59e220a4e5790705b846445806ab26473495c71a001140500a00e8a902a370002d000b880000000000000000000000000000000000000000000000017fe495c70a021140500a00e82942a370002d000b880000000000000000000000000000000000000000000000017fe495c70a001140500a00e8a942a370002d000b88000000000000000000000000000000000000000000000001bfe495471a021140500a00e82942a370002d000b88000000000000000000000000000000000000000000000001bfe495471a020140500a00e8a942a370010d000b881c8129907c52d29c232180b531714340e4c0c238c8f2878e912495471a020140500a00e82942a370010d000b88000000000000000000000000000000000000000000000001bfe495471a001140500a00e8a942a370002d000b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8495c71a020140500a00e8a942a370012a8115888495c71a021140500a00e8a942a370002a812588"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495c712020140500a00e8a942a370012a815588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8495c712020140500a40e8a942a370012a815580"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7495c71a021140500a00e8a942a370012d000b88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7495c71a020140500a00e8a942a370013d000b88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S099.C063
