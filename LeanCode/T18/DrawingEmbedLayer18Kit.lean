import T18.DrawingEmbedThrough17

/-!
The last split layer. Each piece is a checked interval of order-17
addresses, against the complete destination bank of order 18.
-/
noncomputable section
namespace Thomson18.Generation.Layer18
open Thomson18.Generation.Packed
open Thomson18.Generation.Packed.Wire (Item)
open Thomson18.Generation.Through15 (BankOK Window)
set_option autoImplicit false

def Piece (dst : Bank) (lo hi : ℕ) : Prop :=
  ∃ rows : List Item, Window Through17.dictionary lo hi rows ∧
    Tiny.Checked Tiny.broad dst 17 rows

theorem Piece.append {dst : Bank} {lo mid hi : ℕ}
    (a : Piece dst lo mid) (b : Piece dst mid hi) :
    Piece dst lo hi := by
  obtain ⟨u,e,h⟩ := a
  obtain ⟨v,f,k⟩ := b
  exact ⟨u ++ v,Through15.Window.concat e f,Tiny.Checked.concat h k⟩

theorem Piece.finish {dst : Bank} {n : ℕ} (h : Piece dst 0 158428)
    (ok : BankOK dst n) : Covers 18 (dst.list.map plain) := by
  obtain ⟨xs,matched,cert⟩ := h
  exact cert.cover (by decide) (by decide) ok.1 ok.2.1
    (matched.cover Through17.valid Through17.count Through17.covered)

#print axioms Piece.append
#print axioms Piece.finish
end Thomson18.Generation.Layer18
