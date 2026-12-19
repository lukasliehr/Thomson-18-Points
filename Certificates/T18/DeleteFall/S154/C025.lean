import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 315947 through 315977 of forest segment 154 (10 roots,
walk cost 793). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C025
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "c523822381a362a305a5e82902e49c661017183d0c6ab6380769d470a120100540a8aa00e8aa00d00161007481b182dc72bd88489401848683d4d8a5c53a1805846611372c7269d470a120100540a8a200e8aa00d00161007480000000000000000000000000000000000000000000000023fe69d470a120100540a8a200e8aa00d0016100648000000000000000000000000000000000000000000000001bfe69d470a120100540a88200e8aa00d002ac017500072ad0f10466239906aa2909186195c20360879d2b5440584f69d470a120100540a88200e8aa00d002ac0171012302d07889412198e2bdb058044095c98b58619e0a43e0303669d470a12010054028aa00e8aa00d00161007481ee6860a444ec32ca320809536307a0cc02d2728c827043b94e69d470a12010054028a200e8aa00d00161007480000000000000000000000000000000000000000000000023fe69d470a12010014028aa00e8aa00d00161007480013208b1944c3c5d06a5ea310251a180138ef535698442d00869d470a020100540a8aa00e8aa08d001610074820f3922c5392d418611140b6c60a4300b49de6138a32079a43369d470a020100540a8aa00e8aa08d00161006480045a4261146c5360e8a1e719424321e77080c5412b6c7c881b69d470a020100540a8aa00e8aa08d000610074810f3c060489c169a2b615442ba0938c815c5e6101aa430c382469d470a020100540a8aa00e8a808d04052007501f1625c64360558540208678262d53ce572c0c40c223135ec4669d470a02010054028aa00e8aa08d0016100748083485702a80f144ee434cc33104101aa78ca15c6077271446b69d450a120100540a8aa00e8aa00d001610074802743003288c96aa2f72e04284833b84643e095818a8b74957069d450a12010054028aa00e8aa00d0016100748"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "869d470a120100540a88200ecaa08d202ac01550869d470a120100540a88200e8a808fa02ac60520769d4702120100540a8aa00ecaa08d0150101750"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "769d470a120100540a8aa00e8a808d2605201550769d470a120100540a88200ecaa08d002ac01750"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "869d470a120100540a8aa00ecaa08d0015401258669d470a120100540a8aa00ecaa08d0015500258769d470a120100540a8aa00e8a808d0605201750"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d470a120100540a8aa00ecaa08d0016100748"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d4702120100540a8aa00ecaa02d2148101550"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S154.C025
