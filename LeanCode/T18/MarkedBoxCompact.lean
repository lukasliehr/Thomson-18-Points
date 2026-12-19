import T18.MarkedBoxLayer

/-! A compact witness consists of a width, a bias and a split tree.
The upper reciprocal below is only a proposal. The checker always
revalidates both lower enclosures and the entire tree. -/
namespace Thomson18.Marked.Box12.Compact
open CAP CAP.Bernstein Thomson18.Crossing.Bern
noncomputable section

/-- Make a candidate compressed array. Reserve twelve low zero bits
for each level to make the CAP child shifts exact. -/
def narrow (P : Params) (r : Compression) (d : ℕ) : ℕ :=
  let reserve := Nat.sub (Nat.log2 r.bias) 61
  let den := Nat.shiftLeft r.scale reserve
  let cut := Nat.add (Nat.log2 den) 180
  let recip := Nat.div (Nat.add (Nat.shiftLeft 1 cut) (Nat.sub den 1)) den
  let numerator := Nat.sub (Nat.add (rootX P d) (Nat.mul (Nat.mul r.scale r.bias) (binomJ P)))
    (Nat.mul P.A (binomJ P))
  let shift := Nat.shiftRight (Nat.mul numerator recip) cut
  let lanes := Nat.land shift (Nat.mul (mask (Nat.sub r.width reserve)) (ones P.V (cube P.n)))
  repack P.V r.width 12 (cube P.n) (Nat.shiftLeft lanes reserve)

structure Proposal where
  width : ℕ
  bias : ℕ
  tree : Cut

def generate (D : Endpoint) (X d : ℕ) (p q s : Patch) (g : Proposal) : Tree.Cell :=
  let c : Tree.Cell := ⟨g.width,g.bias,0,0,g.tree⟩
  let a := Cache.correction D p q s
  let b := Bind.guard p q s
  let lo := narrow (Cache.rect p q s) (Cache.compression c d a) (Cache.joined X d a)
  let hi := narrow Bind.wide (Bind.compression c b) (Bind.payload c b)
  ⟨g.width,g.bias,lo,hi,g.tree⟩

def test (D : Endpoint) (X d : ℕ) (p q s : Patch) (g : Proposal) :=
  let c := generate D X d p q s g
  Tree.accepts c && Layer.checked D X d p q s c

end
end Thomson18.Marked.Box12.Compact
