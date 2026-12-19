module

public meta import Lean.Elab.Term

/-!
Thomson 18 extension to the local Lean4CAP numeral library. Standard
base-64 digits are interpreted most significant first, without padding.
The only output is a Nat literal. A split combines two subwords.
-/
public meta section
open Lean Elab Term

namespace Thomson18.Transport

@[inline] def value (b : UInt8) : UInt64 :=
  if 65 ≤ b && b ≤ 90 then (b - 65).toUInt64
  else if 97 ≤ b && b ≤ 122 then (b - 71).toUInt64
  else if 48 ≤ b && b ≤ 57 then (b + 4).toUInt64
  else if b == 43 then 62 else if b == 47 then 63 else 64

def limb (s : ByteArray) (first stop : Nat) : Option Nat := Id.run do
  let mut x : UInt64 := 0
  for i in [first:stop] do
    let b := value (s.get! i)
    if b == 64 then return none
    x := (x <<< 6) ||| b
  return some x.toNat

partial def decode (s : ByteArray) (first stop : Nat) : Option Nat := do
  if stop - first ≤ 10 then return ← limb s first stop
  let cut := (first + stop) / 2
  let hi ← decode s first cut
  let lo ← decode s cut stop
  return (hi <<< (6 * (stop-cut))) ||| lo

syntax (name := encodedNat) "word64% " str : term
@[term_elab encodedNat] def elaborate : TermElab := fun stx _ => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  let b := s.toUTF8
  if b.size == 0 then throwError "empty word"
  let some n := decode b 0 b.size | throwError "bad digit in word"
  return mkRawNatLit n

end Thomson18.Transport

