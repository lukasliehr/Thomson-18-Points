import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 101494 through 101495 of forest segment 49 (2 roots,
walk cost 270). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S049.C106
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "a448a2869d818016333d4e69c405a4a17b1438c08e4184cc195118112120108520ac0a85415536044ec010d001075c40a1c04f0b8cd4958472906205ec1c605101693b40844e5118112120108520ac0a85415536014ec010d0006969d66205428a20e031e539424789a9819cc02e2850c30c6c5118112120108520ac0a85415526054ec010d00109291e1382038a9ab139863a5a228486845607b9036292304a5118112120108520a40a85415536054ec010d00109291e1382038a9ab139863a5a228486845607b90362ba71075118112120108520a40a85415536044ec010d000000000000000000000000000000000000000000000000023fe51181121201085208c0a85415536044ec010d0020b009a17a229628a33988e4c56069e06428622848e63f6498651181121201085208c0a85415526054ec010d000000000000000000000000000000000000000000000000023fe5118112120108500a40a85415536044ec010d0000a7218621c625a62f0b6052848f134f03394c02d281c5df8c55110112120108520ac0a85415536014ec010d00000000000000000000000000000000000000000000000001ffe4118112120108520a40a85415536054ec010d000000000000000000000000000000000000000000000000023fe1118112120108520ac0a85415536044ec010d001075c40a1c04f0b8cd4958472906205ec1c605101693b6c01141118112120108520ac0a85415536014ec010d00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "55118112120108520ac0a85415536054e0017d08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "65118112120108520ac0a85415536054fc010d08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S049.C106
