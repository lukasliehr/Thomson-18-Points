import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 101948 through 102009 of forest segment 49 (11 roots,
walk cost 1240). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S049.C147
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "23fe7198312120108500a40a0545550d084540485080000000000000000000000000000000000000000000000023fe7198312120108500a40a054555090845404851821119d21519e5711ab02182845272848b689ca419e060f4cd927198312120108500a40a0544554d084540485080000000000000000000000000000000000000000000000013fe7198312120108500a40a0544550d084540485180000000000000000000000000000000000000000000000023fe7198312120108500a40a0544550d084540485080000000000000000000000000000000000000000000000023fe7198312120108500a40a0544550d08454040518000000000000000000000000000000000000000000000001ffe7198312120108400a40a0545554d08454048508000000000000000000000000000000000000000000000001ffe7198312120108400a40a0544554d084540485180000000000000000000000000000000000000000000000017fe6198312120108500a40a0544554d084550481180000000000000000000000000000000000000000000000013fe6198312120108500a40a0544554d08454048518"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "77198312120108500ac0a854555490845504a118871d8112020100500ac0a8545556c081aa845510"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "87198312120108500ac0a854555490845404a518"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "7198312120108500ac0a8545554d084d400851857198312120108500ac0a85455549084d400a518"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "77198312120108500ac0a8545554d08455048118"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "17198312120108500ac0a8545554d08454048518"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "87198112120108500ac0a85455549484f4002518"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "77198112120108500ac0a854555494845404a518"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "57198112120108500ac0a85455549484d400a518"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "77198112120108500ac0a8545554d48454048518"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S049.C147
