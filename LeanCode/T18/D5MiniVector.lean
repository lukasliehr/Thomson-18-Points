import T18.VectorBlocks
import T18.D5MiniB057Proof

/-! The direct 153-pair fallback can pay either selected slots alongside
permuted templates, or a whole block on its own. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector
open CAP CAP.Enum
set_option Elab.async false

theorem miniDirect {b : Block} {xs : List ℕ}
    (h : allList (Direct.Mini.run Direct.Mini.plain b) xs = true) :
    Covers b (xs.map Direct.pos) :=
  fun _ hi => simple (Direct.Mini.from_slot h hi)

theorem positiveDirect {b : Block} {xs : List ℕ} (h : Direct.Mini.Positive.Valid b xs) :
    Covers b (xs.map Direct.pos) :=
  fun _ hi => simple (Direct.Mini.Positive.from_slot h hi)

namespace MiniBlocks

def blocks := [Direct.Mini.B057.b]

theorem done57 : Complete Direct.Mini.B057.b :=
  fun i hi ht => simple (Direct.Mini.B057.checked i hi ht)

theorem ready : Ready blocks := chunk done57

#print axioms miniDirect
#print axioms positiveDirect
#print axioms ready
end MiniBlocks
end Thomson18.Whole.Factor.Permute.Vector
