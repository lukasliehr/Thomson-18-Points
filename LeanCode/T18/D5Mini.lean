import T18.D5Kernel

/-! Degree-five arithmetic on the actual 153 unordered pairs. The
addresses are offsets in bits in the Gram words and the class matrix,
respectively. No candidate score or factor is stored in this lookup. -/
noncomputable section
namespace Thomson18.Whole.Factor.Direct.Mini
open CAP Queue FamilyArithmetic
open FactorReplay (bad biasedGram S6)
set_option Elab.async false

def gsh : Nat := 0x34f8d3431d8d2a31b0bae3480c622e90ae63458c582e68adc2878d0c3138b902b48a142558d023110b862b20a0a253088e33e0c3a2df0abe280094222107c633b8c302dc8ab427d893821e87bc1bf8ce43098b682aa89ec24b88701ec86f418d8cda3070b5e2a809e224908661ea06ea18b056e3340c122d50a96276091a217079e1b8062215904a63318c082d28a8c273891021487941b58618156849c0f78cbc2ff8b402a089c424188481e286cc183855012483d40c58cb22fd0b3629e09ba23f083e1e006c2181054612203ca0c3024e32a0bea2cb0a6e26c08f220d07761ae05fa14f047e0f0030209101863278be02c88a6426988e820a876c1ab85f014c84740ed82f808e817c02f8
def tsh : Nat := 0x16a3aa6d4ea7ef3e49e8ca8651d27b934452e27112588943fdfeafe27e7bef1f52f9674fba31cf2e66729b901c5ad4969b348da20cfd675335d988bf35f02f35774ba75ca2e056dcb5b54eaa294eea64528a8f9456a18502a7c928e934490a4391f68e846aa30915e89c4449fc4fbc7cb3dc1e94f2477f3b61d64e8c7333901a6cd10675331193cc7862930b180cbe05dd2e516dca8a53228f94309f24e6269930095a49a24391d08c244e1f78f707923b61d18e406fa36a1ab8d1066231e1858be05ca29914309cc4c024d11d089c4282010f7076c3901b50d1063c2f814309804742140f7072034417c0ab04c02140e405f02600e404c013
def both : Nat := 0x5a8f4f8aa6e9a153ac7627efa544f931b09e8dd712a1d20251d8c449eee90934573114bd1622718b04496e6888956e10ffa1e1feba183f8b1387e7dc80fbcad21f534283e5a55874fe810e8cc441cf370c399ab20729d050e4094c1c5b11c35273e069b61d0d23b7c1a2157c33f68006754a10cd78841988f8c2fcf3b85f06180bcdb7217755682e9e7d85ca49c0b8187a16dcf782d6dbf854ee720a8ac2614ef6d02992aa8528cf60a3e92e14570e02861ec8502b7a09f2636128f9b424d3070490daf090eaa011f73c423a249046ac3308c27a8115edd422718b0444ab707f1cd00fbd8241f2ed503dc54b07a59d80f252341dfe1703b63cf07596e00e8cc441ccd590390253069bcc60d1181019d6d28331546064f9ce0c7922018a614830b3ca06036d60be0c3017755682e524e05b73de0a8b97814caff828fda0050ca8209f3388139a418269c2404c078a095ad981269838243aa8047449208c27a81138c581f7e5903dcbf4079366c0eda9e01d1cdd03908fc06fb07c0da9e001abb6103446040662a8c0c792201859e502f830c05ca49c0a672a01435f50273b2c04c14dc09366c011d47902278340428eec0805ae00f72fd01db53c03908fc06d4f000d1181018f24402f830c050f2780985f0011db2202154c803de69807247400d182a017ced802adab804c2f8008553200e48e8017ced802617c003923a004c2f8004c2f8
def gi (p : Nat) := Nat.land 16383 (Nat.shiftRight gsh (Nat.mul 14 p))
def ti (p : Nat) := Nat.land 8191 (Nat.shiftRight tsh (Nat.mul 13 p))

def addresses (i j : Vertex) : Bool :=
  if Nat.blt i.val j.val then
    let p := pairNo i j
    let a := (i.val+19*j.val)*40
    let q := (18*i.val+j.val)*19
    Nat.beq (gi p) a && Nat.beq (ti p) q && Nat.beq (slot 27 both p) (a+16384*q)
  else true

theorem address_ok : allPairs addresses = true := by decide +kernel

def read (w p : Nat) := Nat.land (Nat.shiftRight w p) 1099511627775
def getCode (T q : Nat) := FamilyCheck.classify (Nat.shiftRight T q)
def hint (H p : Nat) := Nat.land (Nat.shiftRight H (Nat.mul 8 p)) 255

/-- Direct packed lookup using the original price check. -/
def plain (T H a b c d e p : Nat) : Nat :=
  frcN (getCode T (ti p)) fun k =>
   if Nat.blt k 15 then
     frcN (gi p) fun r =>
     FactorReplay.value 192 (col k) (read a r) (read b r) (read c r)
       (read d r) (read e r) 17179869184 (hint H p)
   else bad

/-- The same fifth-degree comparison, specializing the sixth coefficient to zero. -/
def packed (T H a b c d e p : Nat) : Nat :=
  frcN (slot 27 both p) fun off =>
  frcN (getCode T (Nat.shiftRight off 14)) fun k =>
   if Nat.blt k 15 then
     frcN (Nat.land off 16383) fun r =>
     FactorReplay.value 192 (col k) (read a r) (read b r) (read c r)
       (read d r) (read e r) 17179869184 (hint H p)
   else bad

def unitWord := ones 64 192
def flags := Nat.mul 9223372036854775808 unitWord
def base (k : Nat) := Nat.add (Nat.mul 31993571752840003584 unitWord) (Nat.mul 1073741824 (col k 0))
def corr (k : Nat) :=
  Nat.mul 17179869184 (S6 (col k 1) (col k 2) (col k 3) (col k 4) (col k 5) 0)

def combine (k a b c d e s : Nat) : Nat :=
  Nat.sub
    (Nat.add (base k) (S6 (Nat.mul a (col k 1)) (Nat.mul b (col k 2))
      (Nat.mul c (col k 3)) (Nat.mul d (col k 4)) (Nat.mul e (col k 5)) 0))
    (Nat.add (corr k) (Nat.mul (Nat.mul 268435456 s) unitWord))

def finish (w h neg : Nat) :=
  frcN (Nat.land (Nat.shiftRight w (Nat.mul 64 h)) 18446744073709551615) fun x =>
    if Nat.blt h 192 && Nat.blt x 9223372036854775808 &&
      Nat.beq (Nat.land (Nat.add w (Nat.mul (Nat.sub 9223372036854775808 x) unitWord)) flags) flags
    then Nat.sub (Nat.add x 17179869184) neg else bad

def credit (k h a b c d e : Nat) :=
  frcN (FactorFast.neg5 a b c d e) fun neg =>
  frcN (S6 a b c d e 17179869184) fun s =>
    if Nat.blt (Nat.add s (Nat.mul 2 neg)) 119185342464 then
      frcN (combine k a b c d e s) fun w => finish w h neg
    else bad

def short (T H a b c d e p : Nat) : Nat :=
  frcN (getCode T (ti p)) fun k =>
   if Nat.blt k 15 then
     frcN (gi p) fun r =>
     credit k (hint H p) (read a r) (read b r) (read c r) (read d r) (read e r)
   else bad

def forced (T H a b c d e p : Nat) : Nat :=
  frcN (getCode T (ti p)) fun k =>
   if Nat.blt k 15 then
     frcN (gi p) fun r =>
     frcN (read a r) fun f =>
     frcN (read b r) fun g =>
     frcN (read c r) fun h =>
     frcN (read d r) fun l =>
     frcN (read e r) fun m =>
       credit k (hint H p) f g h l m
   else bad

abbrev Method := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

def sumCheck (f : Method) (T H n : Nat) :=
  frcN (biasedGram n 0 9) fun a =>
  frcN (biasedGram n 9 3) fun b =>
  frcN (biasedGram n 12 4) fun c =>
  frcN (biasedGram n 16 3) fun d =>
  frcN (biasedGram n 19 2) fun e =>
  frcN (FactorFast.addUp 153 (f T H a b c d e)) fun z =>
    FactorReplay.totalOK z (Nat.add (Kron.traces a b c d e) 309237645312)

def execute (f : Nat → Nat → Nat → Bool) (B : Block) (x : Nat) :=
  frcN (Kron.expand (Nat.land x (mask 6048))) fun n =>
  frcN (PriceMatrix.table (key B (pos x))) fun T =>
  frcN (Nat.land (Nat.shiftRight x 6048) (mask 1224)) fun H =>
    f T H n

def run (f : Method) (B : Block) := execute (sumCheck f) B

end Thomson18.Whole.Factor.Direct.Mini
