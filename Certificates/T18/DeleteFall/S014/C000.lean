import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 29773 through 30247 of forest segment 14 (38 roots,
walk cost 876). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S014.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "2e60e241400f32d2d51d056a91023cc328447031cb8a4a35a9499c112020108500ac0200742a05545aa0055c01ab11a053bdc34018a206290b5498960401d6e60d0f119f69a2499c112020100500ac0a40542a05544aa815540"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "4699c112020108500ac0a40742a15545aa01554086998112020108500ac0a40742a15545aa0555408699c112120108500ac0a00742a15545a80155c0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "7699c11a021108500a80a00742a15545aa0107c08699c112020108500ac0a00742a15545aa0155c0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨5,hex% "8699c11a021100500a80a00742a155458540aac88699c11a021100520a80a00742a155458140aac88699c11a021100520a80a00742a15545a1402ac88699c11a021100520a80a40742a15545a0402ac88699c112020100500ac0a40742a15545aa815540"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨6,hex% "869dc11a021100500a80a00742a15541ad000bc8869dc11a021100500a80a00742a15541a5002bc8869dc11a021100500a80a00742a15541a5402ac8869dc11a021100520a80a00742a15541a9400ac8869dc11a021100520a80a00742a15541a1402ac8869dc112020100500a80a40742a15541aac15540"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨8,hex% "869dc31a120100500a80a00742a155411e0007c8769dc312120100500a80a00742a155400fc15c08869dc31a020100500a80a00742a155413e0007c8869dc31a021100500a80a00742a155412e0007c8769dc312020100500a80a40742a155412ac15540869dc31a021100500a80a00742a155402ac12548869dc11a021100500a80a00742a15541ae0007c8869dc11a021100500a80a00742a15541ac000fc8"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨7,hex% "8691c112120108500ac0a00742a35545a80155c08691c112120108500ac0a40742a35545a8015540769dc312120108500a80a00742a1554142c05548769dc312120108500a80a00742a1554007c15608869dc312120100500a80a00742a155415e0007c8869dc312120100500a80a00742a155415a0017c8569dc312120100500a80a00742a155414ac05548"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨7,hex% "8691c112020108520ac0a40742a35545aa01550086918112020108500ac0a40742a35545aa05554086918112020108520ac0a40742a35545aa0555008691c11a021100520a80a00742a35545a8010bc88691c11a121100500a80a00742a35545a8010fc08691c11a121108500a80a00742a35545a80107c08691c112120108500a80a00742a35545a80157c0"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 38 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S014.C000
