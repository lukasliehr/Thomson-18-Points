import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 236848 through 236933 of forest segment 115 (17 roots,
walk cost 2408). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S115.C091
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨22,hex% "1bfe69dc30a120140540a00e2084aa007c01c10aa40229401a70b84f1c08c515668990a6902383d80114e95bab881c69dc30a120140140a00ea080aa007c01c10aa4004e34405605a77a2034ad44714f04ac411990f600915351588269dc30a120140140a00e2084aa007c01c10aa40000000000000000000000000000000000000000000000001bfe69dc302120140540a00e2084aa00fc15800aa400e5629117b606584820246e6256053cee136288142430e4b41069dc302120140540a00e2084aa00bc15810aa401e11120952067038ad32d91036262044b629032b92f81d3fc6069dc302120140540a00e2084aa00bc11810aa40000000000000000000000000000000000000000000000001bfe69dc302120140540a00e2084aa007c11c10aa4000a5b82c6962480de249d0649cae5b1f018440520c46c40b41f69dc302120140540a00e2084aa003c11c10aa4000a5b82c6962480de249d0649cae5b1f018440520c46c48c46969dc302120140540a00e2084aa003c05c10aa400000000000000000000000000000000000000000000000023fe69dc302120140540a00e2084a8003c05c10aa400000000000000000000000000000000000000000000000023fe69dc302120140540a00e2080aa003c05c10aa401a138e2f438460308b2a5506818a8988112de8195c981cc806969dc302120140140a00ea080aa007c15c00aa401e11120952067038ad32d91036262044b629032b92f81e8781969dc302120140140a00e2084aa00fc15800aa401ea581cc2b4911c0474850641a2d531f0184805a4e5139c846669dc302120140140a00e2084aa007c15c00aa4004e34005605a78a1e34ad443b8b04ac411990f600915350f88269dc302120140140a00e2084aa007c11c10aa401ea581cc2b4911c0474850641a2d531f0184805a4e513b4743369dc302120140140a00e2084aa007c05c10aa4002d3bc08489c68960462963395c980c225b1e83100a8b43a50969dc302120140140a00e2084aa007c05c00aa4010a230e008ca95c1af899c2198812b8f0445a24bd405b30b54a69dc302120140140a00e2084a8007c15c00aa400000000000000000000000000000000000000000000000023fe69dc302120140140a00e2080aa007c15c00aa40000000000000000000000000000000000000000000000001ffe29dc302120140540a00ea084aa003c05c10aa401477157163da832423110106014f4adb132207708832871e42d29dc302120140140a00ea084aa007c15c00aa400091a981308a8235f172e07204a33344e8200b49dea6449082029dc300120140540a00eaa04aa00d0158101790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769dc302020140540a00eaa84aa0be0007800e18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "769dc302120140540a00eaa84aa007c10c115408869dc30a120140540a00ea084aa005c11d10aa40869dc302120140540a00eaa84aa005c10d115408769dc302020140540a00eaa84aa0be000f800c18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769dc302120140540a00eaa84aa007c01c115808"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "769dc30a120140540a00eaa84aa003c11c100a18869dc302120140540a00eaa84aa007c11c115008"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769dc30a120140540a00ea084aa007c11c10aa40"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "769dc302120140540200eaa84a2007c15c101530769dc302120140540a00eaa84aa003c15c100a18"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "669dc302120140540a00ea084aa007c15c10aa40"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "669dc302120140540a00eaa84aa007015c100790"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "769dc30a120140540a00eaa84aa00f0118100790769dc302120140540a00eaa84aa0870154100790"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "769dc302120140540a00ea084aa00fc15810aa40"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "669dc302120140540a00eaa84aa00d0158101790"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 17 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S115.C091
