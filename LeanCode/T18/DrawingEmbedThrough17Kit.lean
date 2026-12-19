import T18.DrawingEmbedThrough16

/-!
Each order-17 piece is a self-contained checked interval of order-16
addresses. The existential hides the witness list from every subsequent
join, retaining the exact source and destination dictionaries.
-/
noncomputable section
namespace Thomson18.Generation.Through17
open Thomson18.Generation.Packed
open Thomson18.Generation.Packed.Wire (Item)
open Thomson18.Generation.Through15 (BankOK Window)
set_option autoImplicit false

def Piece (dst : Bank) (lo hi : ℕ) : Prop :=
  ∃ rows : List Item, Window Through16.dictionary lo hi rows ∧
    Tiny.Checked Tiny.broad dst 16 rows

theorem Piece.append {dst : Bank} {lo mid hi : ℕ}
    (a : Piece dst lo mid) (b : Piece dst mid hi) :
    Piece dst lo hi := by
  obtain ⟨u,e,h⟩ := a
  obtain ⟨v,f,k⟩ := b
  exact ⟨u ++ v,Through15.Window.concat e f,Tiny.Checked.concat h k⟩

theorem Piece.finish {dst : Bank} (h : Piece dst 0 30926)
    (ok : BankOK dst 158428) : Covers 17 (dst.list.map plain) := by
  obtain ⟨xs,matched,cert⟩ := h
  exact cert.cover (by decide) (by decide) ok.1 ok.2.1
    (matched.cover Through16.valid Through16.count Through16.covered)

#print axioms Piece.append
#print axioms Piece.finish
end Thomson18.Generation.Through17

