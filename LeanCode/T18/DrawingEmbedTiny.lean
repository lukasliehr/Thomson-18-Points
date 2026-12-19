import T18.DrawingEmbedFuse

/-!
A small lookup table contains every legal switch mask for a stage.
For orders through 16 we need 56 switch bits and a 15-bit bank address.
On 18 labels we use 68 switch bits and a 19-bit bank address.
-/
noncomputable section
open CAP CAP.Enum
open Thomson18.Queue (Vertex vertex edge allV_sound)
namespace Thomson18.Generation.Packed.Tiny
open Switch (stage validMask StageOK commonArea common_bit general_slot_bit)
open Wire (LinkData Item address)
set_option maxRecDepth 18000

def lut : ℕ → ℕ
  | 1 => 0xaaaad5552aaa35550aaa2d5512aa835540aa8ad5452aa235510aa82d5412aa035500aa2ad5152a8a35450aa22d5112a8835440aa0ad5052a8235410aa02d5012a8035400a8aad4552a2a35150a8a2d4512a2835140a88ad4452a2235110a882d4412a2035100a82ad4152a0a35050a822d4112a0835040a80ad4052a0235010a802d4012a0035000a2aad15528aa34550a2a2d15128a834540a28ad14528a234510a282d14128a034500a22ad115288a34450a222d111288834440a20ad105288234410a202d101288034400a0aad055282a34150a0a2d051282834140a08ad045282234110a082d041282034100a02ad015280a34050a022d011280834040a00ad005280234010a002d0012800340008aaac55522aa315508aa2c55122a8315408a8ac54522a2315108a82c54122a0315008a2ac515228a314508a22c5112288314408a0ac5052282314108a02c50122803140088aac455222a3115088a2c451222831140888ac4452222311108882c441222031100882ac415220a310508822c411220831040880ac4052202310108802c40122003100082aac15520aa3055082a2c15120a830540828ac14520a2305108282c14120a030500822ac115208a304508222c111208830440820ac1052082304108202c10120803040080aac055202a3015080a2c051202830140808ac0452022301108082c041202030100802ac015200a300508022c011200830040800ac0052002300108002c0012000300002aaa95550aaa255502aa295510aa8255402a8a95450aa2255102a8295410aa0255002a2a95150a8a254502a2295110a88254402a0a95050a82254102a0295010a802540028aa94550a2a2515028a294510a2825140288a94450a2225110288294410a2025100282a94150a0a25050282294110a0825040280a94050a0225010280294010a002500022aa915508aa2455022a2915108a824540228a914508a2245102282914108a024500222a9115088a2445022229111088824440220a91050882244102202910108802440020aa9055082a2415020a29051082824140208a904508222411020829041082024100202a9015080a2405020229011080824040200a9005080224010200290010800240000aaa855502aa215500aa2855102a8215400a8a854502a2215100a82854102a0215000a2a8515028a214500a2285110288214400a0a85050282214100a02850102802140008aa8455022a2115008a28451022821140088a844502222111008828441022021100082a8415020a2105008228411020821040080a84050202210100802840102002100002aa815500aa2055002a2815100a820540028a814500a2205100282814100a020500022a8115008a2045002228111008820440020a81050082204100202810100802040000aa8055002a2015000a28051002820140008a804500222011000828041002020100002a8015000a2005000228011000820040000a800500022001000028001000020000
  | 2 => 0x19998ccc86662333019918cc886642332019898cc486622331019818cc086602330019198c8c86462323019118c8886442322019098c8486422321019018c8086402320018998c4c86262313018918c4886242312018898c4486222311018818c4086202310018198c0c86062303018118c0886042302018098c0486022301018018c00860023000119988cc846622330119188c8846422320118988c4846222310118188c08460223001119888c8446222301111888884442222011098884844222210110188808440222001099884c8426221301091884884242212010898844842222110108188408420221001019880c840622030101188088404220201009880484022201010018800840022000099984cc826621330099184c8826421320098984c4826221310098184c08260213000919848c8246212300911848882442122009098484824221210090184808240212000899844c8226211300891844882242112008898444822221110088184408220211000819840c820621030081184088204210200809840482022101008018400820021000019980cc806620330019180c8806420320018980c4806220310018180c08060203000119808c8046202300111808880442022001098084804220210010180808040202000099804c8026201300091804880242012000898044802220110008180408020201000019800c800620030001180088004200200009800480022001000018000800020000
  | 4 => 0x78783c381e1a0f0c078583c281e120f08078383c181e0a0f04078183c081e020f000707838381c1a0e0c0705838281c120e080703838181c0a0e040701838081c020e000687834381a1a0d0c0685834281a120d080683834181a0a0d040681834081a020d00060783038181a0c0c06058302818120c08060383018180a0c0406018300818020c00058782c38161a0b0c058582c2816120b08058382c18160a0b04058182c0816020b00050782838141a0a0c05058282814120a08050382818140a0a0405018280814020a00048782438121a090c04858242812120908048382418120a090404818240812020900040782038101a080c04058202810120808040382018100a080404018200810020800038781c380e1a070c038581c280e120708038381c180e0a0704038181c080e0207000307818380c1a060c0305818280c1206080303818180c0a06040301818080c0206000287814380a1a050c0285814280a1205080283814180a0a05040281814080a020500020781038081a040c02058102808120408020381018080a040402018100808020400018780c38061a030c018580c2806120308018380c18060a0304018180c0806020300010780838041a020c01058082804120208010380818040a020401018080804020200008780438021a010c00858042802120108008380418020a010400818040802020100000780038001a000c00058002800120008000380018000a000400018000800020000
  | 8 => 0x7f803f801fa00fc007d803e801f200f8007b803d801ea00f40079803c801e200f00077803b801da00ec0075803a801d200e800738039801ca00e400718038801c200e0006f8037801ba00dc006d8036801b200d8006b8035801aa00d400698034801a200d0006780338019a00cc006580328019200c8006380318018a00c4006180308018200c0005f802f8017a00bc005d802e8017200b8005b802d8016a00b40059802c8016200b00057802b8015a00ac0055802a8015200a8005380298014a00a4005180288014200a0004f80278013a009c004d8026801320098004b80258012a009400498024801220090004780238011a008c00458022801120088004380218010a008400418020801020080003f801f800fa007c003d801e800f20078003b801d800ea00740039801c800e200700037801b800da006c0035801a800d2006800338019800ca006400318018800c20060002f8017800ba005c002d8016800b20058002b8015800aa005400298014800a20050002780138009a004c00258012800920048002380118008a004400218010800820040001f800f8007a003c001d800e800720038001b800d8006a00340019800c8006200300017800b8005a002c0015800a800520028001380098004a002400118008800420020000f80078003a001c000d8006800320018000b80058002a001400098004800220010000780038001a000c00058002800120008000380018000a000400018000800020000
  | 16 => 0x18000800020000
  | _ => 0

def masks (d : ℕ × ℕ) :=
  allBelow (fun j => validMask d.1 (slot 17 (lut d.1) j)) (Nat.succ (mask d.2))

structure Plan where
  width : Nat
  addr : Nat
  stages : List (ℕ × ℕ)
  approved : allList masks stages = true

set_option maxHeartbeats 2000000 in
def short : Plan :=
  ⟨71,15,[(1,8),(2,8),(4,8),(8,8),(4,8),(2,8),(1,8)],by decide +kernel⟩

set_option maxHeartbeats 2000000 in
def broad : Plan :=
  ⟨87,19,[(1,9),(2,8),(4,8),(8,8),(16,2),(8,8),(4,8),(2,8),(1,9)],by decide +kernel⟩

def pick (d : ℕ × ℕ) (p : ℕ) := slot 17 (lut d.1) (Nat.land (mask d.2) p)

def route : List (ℕ × ℕ) → Nat → Nat → Nat
  | [], _, x => x
  | d::l, p, x => frcN (stage x d.1 (pick d p)) (route l (Nat.shiftRight p d.2))

theorem route_perm (l : List (ℕ × ℕ)) (p x : ℕ) (h : allList masks l = true) :
    ∃ f : Equiv.Perm Vertex, ∀ i j : Vertex,
      (route l p x).testBit (18*i.val+j.val) = x.testBit (18*(f i).val+(f j).val) := by
  induction l generalizing p x with
  | nil => exact ⟨Equiv.refl _,fun _ _ => rfl⟩
  | cons d l ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    have lt : Nat.land (mask d.2) p < Nat.succ (mask d.2) :=
      Nat.lt_succ_of_le Nat.and_le_left
    have ok : StageOK d.1 (pick d p) :=
      ⟨slot_lt _ _ _,(allBelow_iff _ _).mp ha _ lt⟩
    obtain ⟨g,hg⟩ := ih _ (stage x d.1 (pick d p)) hb
    exact ⟨g.trans ok.perm,fun i j => (hg i j).trans (ok.transform _ _ _)⟩

variable {cfg : Plan}
section
def compare (cfg : Plan) (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) (t code : Nat) :=
  frcN (route cfg.stages code (matrix t)) fun y =>
  let z := commonArea i.val n
  Nat.beq (Nat.land (matrix q) z) (Nat.land y z) &&
  Nat.beq (slot 18 y i.val) (activeRow i n R s r) &&
  Nat.beq (slot 18 y n) (freshRow i R s r)

variable {q : Graph} {n : Nat} {i : Vertex} {R : Ring} {s r : Nat} {t p : Nat}

theorem compare_sound (hq : layout q = true) (ht : layout t = true)
    (hn : n < 18) (hi : i.val < n) (hc : cycles q n i R = true)
    (hp : prefixOK R = true) (hs : s+2 ≤ r) (hr : r < R.d)
    (h : compare cfg q n i R s r t p = true) :
    ∃ f : Equiv.Perm Vertex, ∀ a b, newEdge q n i R s r a b = edge t (f a) (f b) := by
  have he : ∀ (x : ℕ) (f : ℕ → Bool), frcN x f = f x := fun _ _ => rfl
  unfold compare at h
  rw [he] at h
  simp only [Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨maskEq,pivot⟩,new⟩ := h
  obtain ⟨f,eq⟩ := route_perm cfg.stages p (matrix t) cfg.approved
  have px (j) : newEdge q n i R s r i j = edge t (f i) (f j) := by
    rw [← active_eq hn hi hc hp hs hr,← pivot,slot_bit,eq,layout_bit ht]
  have nx (j) : newEdge q n i R s r (vertex n) j = edge t (f (vertex n)) (f j) := by
    have v : (vertex n).val = n := Nat.mod_eq_of_lt hn
    have y := eq (vertex n) j
    rw [v] at y
    rw [← fresh_eq hn hc hp hs hr,←new,general_slot_bit j.isLt,y,layout_bit ht]
  refine ⟨f,fun a b => ?_⟩
  by_cases ai : a = i
  · rw [ai]; exact px b
  by_cases an : a.val = n
  · have ae : a = vertex n := Fin.ext (by rw [← an];exact (Nat.mod_eq_of_lt a.isLt).symm)
    rw [ae]; exact nx b
  by_cases bi : b = i
  · rw [bi,newEdge_sym,edge_sym]; exact px a
  by_cases bn : b.val = n
  · have be : b = vertex n := Fin.ext (by rw [← bn];exact (Nat.mod_eq_of_lt b.isLt).symm)
    rw [be,newEdge_sym,edge_sym]; exact nx a
  have mm := congrArg (fun y : ℕ => y.testBit (18*a.val+b.val)) maskEq
  change ((matrix q) &&& commonArea i.val n).testBit (18*a.val+b.val) =
    ((route cfg.stages p (matrix t)) &&& commonArea i.val n).testBit (18*a.val+b.val) at mm
  rw [Nat.testBit_and,Nat.testBit_and,common_bit hi hn (mt Fin.ext (Ne.symm ai)) (Ne.symm an)
    (mt Fin.ext (Ne.symm bi)) (Ne.symm bn),Bool.and_true,Bool.and_true,
    layout_bit hq,eq,layout_bit ht] at mm
  simpa [newEdge,an,bn,show (a == i) = false by simp [ai],
    show (b == i) = false by simp [bi]] using mm

end

def attempt (cfg : Plan) (b : Bank) (q n : ℕ) (i : Vertex) (d : LinkData) (s r ticket : ℕ) :=
  match b.lookup (Nat.land (mask cfg.addr) ticket) with
  | none => false
  | some t => compare cfg q n i d.ring s r t (Nat.shiftRight ticket cfg.addr)

def choices (cfg : Plan) (b : Bank) (q n : ℕ) (i : Vertex) (d : LinkData) :=
  Fuse.checkLink q n i d.ring &&
    allBelow (fun r => allBelow (fun s => !legal d.ring s r ||
      frcN (slot cfg.width d.codes (address s r)) (attempt cfg b q n i d s r) ||
      !bounded q n i d.ring s r) (Nat.sub r 1)) d.size

def verify (cfg : Plan) (b : Bank) (n : ℕ) (w : Item) :=
  Unpack.valid w.key && allBelow (fun j =>
    match w.links[j]? with
    | none => false
    | some d => choices cfg b w.key n (vertex j) d) n

variable {b : Bank} {q : Graph} {n : ℕ} {d : LinkData} {i : Vertex} {s r : ℕ}
variable {H : AdjTable} {w : Item}

theorem choice_sound (hb : b.good = true) (hl : b.layouts = true) (hn : n < 18)
    (hi : i.val < n) (hq : layout q = true) (h : choices cfg b q n i d = true)
    (hs : s+2 ≤ r) (hr : r < d.ring.d) (hne : ¬ (s = 0 ∧ r+1 = d.ring.d))
    (hc : eligible n (newEdge q n i d.ring s r) = true) :
    ∃ g ∈ b.list, ∃ p : Equiv.Perm Vertex,
      ∀ u v, newEdge q n i d.ring s r u v = edge g (p u) (p v) := by
  obtain ⟨top,all⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨cy,pref⟩ := Fuse.links_ok hn hq top
  have test := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp all r hr) s
    (by change s < r - 1; omega)
  have leg : legal d.ring s r = true := by simp [legal,Nat.ble_eq,hs];omega
  have ha : attempt cfg b q n i d s r (slot cfg.width d.codes (address s r)) = true := by
    rw [eligibility hq hn hi cy pref hs hr,hc,leg] at test
    simp only [Bool.not_true,Bool.false_or,Bool.or_false] at test
    exact test
  unfold attempt at ha
  split at ha
  · contradiction
  · rename_i t ht
    have mem := List.mem_of_getElem? ((b.correct hb _).symm.trans ht)
    have data := (allList_iff _ _).mp (b.layouts_sound hl) _ mem
    exact ⟨t,mem,compare_sound hq data hn hi cy pref hs hr ha⟩

theorem verify_sound (hb : b.good = true) (hl : b.layouts = true) (hn : n < 18)
    (h : verify cfg b n w = true)
    (split : ∀ q, Same (edge q) (edge w.key) → Prefix n q → SplitOf q n H)
    (fit : ∀ G, Same G H → eligible n G = true) : ∃ q ∈ b.list, Same (edge q) H := by
  obtain ⟨v,ht⟩ := Bool.and_eq_true_iff.mp h
  have hq := Unpack.sound v
  have keys (i : Vertex) (hi : i.val < n) : ∃ d, choices cfg b w.key n i d = true := by
    have e := (allBelow_iff _ _).mp ht i.val hi
    rw [show vertex i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at e
    split at e
    · contradiction
    · exact ⟨_,e⟩
  have act : Prefix n w.key := by
    intro i hi
    obtain ⟨d,hd⟩ := keys _ hi
    have x := (Fuse.links_ok hn hq (Bool.and_eq_true_iff.mp hd).1).1
    simp only [cycles,Bool.and_eq_true,Nat.ble_eq] at x
    obtain ⟨⟨⟨⟨_,lo⟩,_⟩,adj⟩,_⟩ := x
    refine ⟨d.ring.order.fn 0,?_⟩
    rw [eq_of_beq (allV_sound adj 0),Nat.blt_eq]
    change 0 < d.ring.d
    omega
  obtain ⟨i,u,v,C,hi,cut,graphs⟩ := split w.key ⟨Equiv.refl _,fun _ _ => rfl⟩ act
  obtain ⟨d,hd⟩ := keys _ hi
  have hc := (Fuse.links_ok hn hq (Bool.and_eq_true_iff.mp hd).1).1
  simp only [cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hc
  obtain ⟨⟨⟨⟨hp,_⟩,hcard⟩,adj⟩,link⟩ := hc
  let R := d.ring
  let p := R.order.perm hp
  have e : Link (edge w.key) i R.d p := by
    refine ⟨hcard.trans hn,fun j => ?_,(allBelow_iff _ _).mp link⟩
    change edge _ _ (R.order.fn j) = true ↔ _
    rw [eq_of_beq (allV_sound adj j),Nat.blt_eq]
  obtain ⟨s,k,h₁,h₂,h₃,h₄⟩ := convert_cut (R := R) e (fun _ => rfl) cut graphs
  obtain ⟨t,mem,f,hf⟩ := choice_sound hb hl hn hi hq hd h₁ h₂ h₃ (fit _ h₄)
  obtain ⟨j,hj⟩ := h₄
  refine ⟨t,mem,f.symm.trans j,fun x y => ?_⟩
  simpa [Equiv.trans_apply] using
    (hf (f.symm x) (f.symm y)).symm.trans (hj (f.symm x) (f.symm y))

def Checked (cfg : Plan) (b : Bank) (n : ℕ) (src : List Item) : Prop :=
  ∀ w ∈ src, verify cfg b n w = true

theorem Checked.of_bool {src : List Item} (h : allList (verify cfg b n) src = true) :
    Checked cfg b n src := (allList_iff _ _).mp h

theorem Checked.concat {xs ys : List Item} (a : Checked cfg b n xs) (c : Checked cfg b n ys) :
    Checked cfg b n (xs ++ ys) :=
  fun w hw => (List.mem_append.mp hw).elim (a w) (c w)

theorem Checked.cover {src : List Item} (h : Checked cfg b n src)
    (lo : 6 ≤ n) (hi : n < 18) (good : b.good = true) (hl : b.layouts = true)
    (prev : Covers n (src.map fun w => plain w.key)) :
    Covers (n+1) (b.list.map plain) := by
  intro H e
  cases e with
  | start => omega
  | grow old split fit =>
    obtain ⟨g,hg,p,hp⟩ := prev _ old
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
    have read (i j : Vertex) : edge r.key i j = _ :=
      (plain_edge r.key i j).symm.trans (hp i j)
    obtain ⟨t,mem,f,ef⟩ := verify_sound good hl hi (h r hr)
      (fun q ⟨j,hj⟩ => split q ⟨j.trans p,fun a b => (hj a b).trans (read _ _)⟩) fit
    exact ⟨plain t,List.mem_map.mpr ⟨t,mem,rfl⟩,f,
      fun i j => (plain_edge t i j).trans (ef i j)⟩


/-! Compact numeral inputs for large layers. Their interpretation supplies
ordinary Items and Banks to the same checked predicates. -/
def unpackLink (w x : Nat) : LinkData :=
  frcN (Nat.land 31 x) fun d =>
  frcN (Nat.add 108 (Nat.mul 18 d)) fun b =>
  frcN (Nat.div (Nat.mul (Nat.sub d 1) (Nat.sub d 2)) 2) fun k =>
  frcN (slot 90 (Nat.shiftRight x 5) 0) fun back =>
  frcN (slot b (Nat.shiftRight x 95) 0) fun front =>
  frcN (slot (Nat.mul w k) (Nat.shiftRight x (Nat.add 95 b)) 0) fun codes =>
  ⟨d,front,back,codes⟩

def unpack (n w x : Nat) : Item :=
  ⟨slot 480 x 0,(List.range n).map fun j =>
    frcN (Nat.shiftRight x (slot 16 (Nat.shiftRight x 480) j)) (unpackLink w)⟩

def chunk (x : Nat) : Nat → Nat → Nat → Bank
  | 0,i,_ => .leaf (slot 480 x i)
  | k+1,i,n =>
    if Nat.ble n 1 then .leaf (slot 480 x i)
    else let z := Nat.div n 2
         .branch z (chunk x k i z) (chunk x k (Nat.add i z) (Nat.sub n z))

#print axioms Checked.cover
end Thomson18.Generation.Packed.Tiny
