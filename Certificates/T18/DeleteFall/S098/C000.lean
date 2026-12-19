import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 200829 through 201063 of forest segment 98 (41 roots,
walk cost 1626). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S098.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "23fe69d410a023100540000e8a9007a2a00aa8085880000000000000000000000000000000000000000000000023fe699410a023100540000e8a9007a2a00aa81858002b01d2879951715a31119040167286096b1ca308838bc7348c49d470a023100540000e8a9007a2a0484102f80023038f07a166625a5510510316e29d23329a820a018bcfec8949d450a023100560000e8a9007a2a048410ab800000000000000000000000000000000000000000000000023fe49d410a023100540000e8a9007b2a00aa8085880000000000000000000000000000000000000000000000023fe49d410a023100540000e8a9007b2a002a8185880000000000000000000000000000000000000000000000023fe49d410a022100540800e8a9007b2a00aa8114880000000000000000000000000000000000000000000000023fe495450a021100540800e8a9007a2a06a4112b80145240f14bc0e1998d105686394821431581a683ce312530905491450a023100560000e8a9007a2a04a411aa800000000000000000000000000000000000000000000000023fe491410a023100560000e8a9007a2a06a411aa80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨9,hex% "849d470a123100540800e8a9007a2a0684110f80849d470a022100540800e8a9007a2a0684113f80849d470a023100540800e8a9007a2a0684112f80849d470a023100560800e8a9007a2a0684112b80849d450a023100560800e8a9007a2a068411ab80849d450a023100560840e8a9007a2a068411aa805499450a023100560840e8a9007a2a068415aa808499450a023108560840e8a9007a2a068415aa00861c470a023100540800e8a9007b2a05c0112f80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d470a122100540800e8a9007a2a0684111f80"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "7491450a023100560840e8a9007a2a06a415aa80749d4702122108540840e8a9007a2a0684115580849d4702122108540800e8a9007a2a0684115780849d4702122100540800e8a9007a2a0684115f80"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "8495470a022100540800e8a9007a2a06a4113f808495470a023100540800e8a9007a2a06a4112f807495450a023100560800e8a9007a2a06a411ab805495450a023100560840e8a9007a2a06a411aa80"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7495470a122100540800e8a9007a2a06a4111f80"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨9,hex% "86994502122108540840e8a9007b2a05a801558084954702122108540840e8a9007b2a06a011558084954702122100540800e8a9007b2a06a0115f808495470a122100540800e8a9007b2a06a0111f808495470a023100540800e8a9007b2a06a0112f808495450a023100540800e8a9007b2a06a011af808495450a023100560840e8a9007b2a06a011aa8074954702122108540840e8a9007a2a06a411558074954702122100540800e8a9007a2a06a4115f80"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨9,hex% "869d450a022100540800e8a9007b2a01aa0117888699450a023100540800e8a9007b2a058580aa887699450a023100560800e8a9007b2a058180aa888699450a022100540840e8a9007b2a05aa8115808699450a022108540840e8a9007b2a05aa01158076994502022108540840e8a9007b2a05aa0155808699450a122100540800e8a9007b2a05a8011f808699450a122108540800e8a9007b2a05a801178086994502122108540800e8a9007b2a05a8015780"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "669d450a023100540800e8a9007b2a00aa818588"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "769d450a022100540800e8a9007b2a00aa819588"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "769d450a022100540800e8a9007b2a01aa811588"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "769d450a022100540840e8a9007b2a01aa811580"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 41 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S098.C000
