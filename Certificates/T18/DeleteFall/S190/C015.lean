import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 390384 through 390546 of forest segment 190 (12 roots,
walk cost 804). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S190.C015
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "2205b14e10467240af321a98988c0b9ed0090329d2b5430783d4154702328158500d702850980018305700a03022473d0b004664b54c29e02885cf311853b4481c12052eef01e4154700328158500d7028509a0018305700a0300cf389a4829cb405202b07102e096890a29df11b02e3103803c4154100308158500d7028509e0118305703a800000000000000000000000000000000000000000000000001bfe4150502228158520d3028509a0118312a01d480"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "8415050a229158520d3028509e011831aa01d08074150702328158500d7028509e0018322051578084154510229050520d7028509e011811ab01546074150512228158520d7028509e011811aa0155808415c71a228150500d702850dc009c0017100a18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74150502228158520d3028509e011831aa01d580"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "74150702328158500d7028509e011831570140888415470a228150500d7028509a0118313f00a030"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "74154502308158500d7028509e0118315703a800"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "64154702328158500d7028509a0118315700a030"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "74154702328158500d7028509e0110315700107084154702328158500d7028109c01103157005470"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S190.C015
