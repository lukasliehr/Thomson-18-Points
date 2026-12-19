import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 147707 through 148105 of forest segment 72 (30 roots,
walk cost 2626). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S072.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "5180ccf0354c215090acee83d80520492142d31dd11ac59c8d415471a221140540a00d70141426800b0102f801b11bd88338302904b52407821ca8b4831300b399e54851e089415471a023140540a00d70141426800b0102f8012c0422659c2f535c3290486b905341678814c188814be2f9c4415461a223140500a00d70141426800b0102f800000000000000000000000000000000000000000000000023fe415431a022140540a00d70141426802a8110f800e458da888a00785c5329895a4e5685e203223241ca323afd31415431a022140540a00d701414268022831278000f839241944659d480b22d0be0e008e5690c8531691c5ce03d415431a022140540a00d70141426800b8310f80046695e35012161e0e42e24095a479c4b48cd07019142beeca3415431a022140540a00d70141426000b8310f800000000000000000000000000000000000000000000000023fe415431a022140540a00d70101426802a8310f801420b0f07822b48d05238cd4b16203911395a120cd07aa899bf4154318022140540a00d70141426800b8310f800000000000000000000000000000000000000000000000023fe4154312122140540a00d70141426802a8111780000000000000000000000000000000000000000000000001bfe4154312122140540a00d70141426800b831178004a811c1300e3625af42e250bc8d29c5030d2b0391162adfc66415430a222140540a00d70141426802b8110f800000000000000000000000000000000000000000000000023fe415430a022140540a00d70141426802b8210f801271c42e7b54c320442ac107016c5204989a07191e56877050d415430a022140540a00d70141426802b8110f800000000000000000000000000000000000000000000000023fe415411a023140540a00d70141426802a8112b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "84150312322148540a40d70141422806b81155c08415411a223140560a00d70141422806b811ab80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "84150312122148540a40d70141432806a83155c0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨7,hex% "8415431a023140560a00d70141426802b8312b808415411a023140560a00d70141426802b831ab808415411a023140560a40d70141426802b831aa8084150312322148540a40d70141426802b81155c084154312322148540a00d70141426802b81157807415431a223140540a00d70141426802b8112f807415471a223140540a00d70141426802b0112f80"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7415431a023140540a00d70141426802b8312f80"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨5,hex% "84154312122148540a00d70141426802b831578084154312122140540a00d70141426802b8315f808415431a122140540a00d70141426802b8311f808415431a123140540a00d70141426802b8310f808415431a022140540a00d70141426802b8313f80"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "64150312122148540a40d70141426802b83155c0"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "8415411a023140560a00d70141436802a831ab80"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "5415431a023140540a00d70141436802a8312f80"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨3,hex% "8415431a122148540a00d70141436802a83117807415431a122140540a00d70141436802a8311f808415431a022140540a00d70141436802a8313f80"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "54154312122148540a00d70141436802a8315780"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "74150312122148540a40d70141436802a83155c0"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨4,hex% "84154312322148540a00d70141427802381157808415431a223140540a00d7014142780238112f807415411a223140560a00d701414278023811ab80841d471a223140540a00d701414368002a812588"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "84150312322148540a40d70141427802381155c0"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "8415411a023140560a40d701414278023831aa80"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append (single data13 hit13))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 30 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S072.C010
