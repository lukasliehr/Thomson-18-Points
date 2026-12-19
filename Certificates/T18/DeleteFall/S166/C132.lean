import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 341229 through 341869 of forest segment 166 (23 roots,
walk cost 1327). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S166.C132
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "186889c5429eb684e08106978d2d3c50a02cb06082e310294657198502001148560a0a81549c008f0078201818186888ae4bd4d59c238100878d4c444e9580d06888e284294657198500021148560a0a81549c008f007820181822f6c0e3090cc72d0a289208ba077a0c4095a91a9825808d51a7198500021148520a0a89549c008f00582018180000000000000000000000000000000000000000000000023fe7198500021148520a0a89549c008e00582018180000000000000000000000000000000000000000000000023fe7198500021148120a0a89549c008f005820181804579c89641a870cc08a82b1a9e74ac02621c5834d10905a819511050a021108520a8aba848a4089145504a8200c22b5311ac0c0bcee2410a608c472140684b178d703a797446511050a021108520a8aba809d00890455405a1016160d103c4ca2a4826bc0e530401be2833569395c48055d882511050a021108520a8aaa849d00890455405a100000000000000000000000000000000000000000000000023fe511050a021108520a8aa8949d008904c4405a1012f62c44315ca88e08680e1396091bdc88902b530cd00975053411050a021148520a8aba848a4089145504a8200000000000000000000000000000000000000000000000023fe411050a021148520a8aaa849d00890415405a1012178cb1340ea42c447300d629e3008c889d2b691c5805e1967411050a021148120a8aaa849d00890455405a1022f6c0670188e62169289418ba0879ca12198a1a5a202c8d51a3198502001148560a8a81549c008f00382018180000000000000000000000000000000000000000000000023fe3198502001148560a8a81549c008d00382018180000000000000000000000000000000000000000000000023fe3198502001048560a8a81549c008f0038201818"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "8511450a021148520a8aba849d022a8401514a208511440a021148520a8aa884ad426a84a06081587511050a021148520a8aaa84bd40a814540485488511050a021148520a8aaa84bd40a814550481487511050a021148520a8aaa849d00a804d5414a307511050a021148520a8aaa949d00a804d4414a30"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6511050a021148520a8aaa949d008904d4405a30"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6511050a021148520a8aaa849d008904d5405a30"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6511050a021148520a8aba848b4089145544a820"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "6511050a021148520a8aba849d00890455405a30"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨4,hex% "8719850a021148560a8a89549c008d0078201818871d8502020140540a8a895535468085801455107511050a021148520a8aaa84bf420204855454107511050a021148520a8aaa849d026a2005515a20"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "67198502021148560a8a89549c008f0078201818"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨5,hex% "771c0502021140560a8a9154b80b00a9aa015420871c4502020140560a8a9154b80b00a9aa015500871c4502020140540a8a9154b80b00a9aa0955008718450a021140560a8a9154980b00a92a01e0288718050a121148560a8a9804180a4031f8205560"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "87180502121148560a8a9154980b00a1a82154287718050a021148560a8a9154980b00a17a00e028"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "7718050a121148560a8a9154980b00a0e8215808"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 23 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S166.C132
