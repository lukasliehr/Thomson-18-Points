import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 32313 through 32361 of forest segment 15 (14 roots,
walk cost 1497). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S015.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨17,hex% "23fe495c11a021110500a00a00702a35500aac185400070b46b125c6521f02162c090a97018751a0810dab7c5ba5a8495c11a020118500ac0200742a27500aa0015c0000000000000000000000000000000000000000000000001bfe495c112020118500ac0a00742a27501aa0055c0000000000000000000000000000000000000000000000001ffe495c112020118500ac0a00742a27500aa0115c0000000000000000000000000000000000000000000000001ffe495c112020118500ac0a00702a27501aa0055c0123521ee3b0c0588302922d091ac028ef8b96918a062a147c8d495c112020118500ac0200742a27501aa0055c0123521ee3b0c0588302922d091ac028ef8b96918a062a05bdb0495c112020118500ac0200742a27500aa0055c0123521ee3b0c0588302922d091ac028ef8b96918a062a05c1b0495c112020118500ac0200702a27501aa0055c008069a30428ee488a3585ec6b0287806a3ad2e2c4861435ac91495c112020118500a80a00742a27501aa0115c012369a0f59191500222a1c7435817a5678880e1aa0429aa1c8a495c112020118500a40a00742a27501aa0055c018a11e2478d0b30029695d0681611c510225c71314f2987308a495c112020110500ac0a00742a27501aa0055c012262221328e080dcd291eb69c2523c0a8b92b188d06225a889495c110020118500ac0a00742a27501aa0055c014708dac024468a1cf2160b384856b01151a0810dc97afd31be495c110020118500ac0200742a27501aa0055c012262221328e080dcd291eb69c2523c0a8b92b188d0620ce1a2495c110020118500a40a00742a27501aa0055c00070b46b125c6521f02162c090a97018751a0810dab7c4ffe76495c10a020118500ac0200742a27500aa0015c0123521ee3b0c0588302922d091ac028ef8b96918a062a05c5b0495c102020118500ac0200742a27501aa0055c0123521ee3b0c0588302922d091ac028ef8b96918a062a05c9b0095c112020118500ac0200742a27501aa0055c0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "7495c11a020118500ac0a00742a37501aa0115c08495c11a020118500a80a00742a37501aa0117c08495c11a021118500a80a00742a37501aa0107c08495c11a021110500a80a00742a37501aa0107c88495c11a021110520a80a00742a37500aa0183c8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8495c112020118500ac0a40742a37501aa0155408495c112020118500ac0a00742a37501aa0155c0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7495c11a021110500a80a00742a37500aa8185c8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "6495c112020110500ac0a40742a37501aa8155408495c112020110500ac0a00742a37501aa8155c0"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "5495c11a021110500a80a00742a37500aac18548"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "8495c112020110500a80a40742a37501aac15540"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "8495c11a021110520a80a40742a32501aac4a810"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "8495c11a021110520a80a00742a37501a1402ac8"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 14 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S015.C012
