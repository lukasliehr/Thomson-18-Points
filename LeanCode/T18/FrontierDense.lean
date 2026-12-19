import T18.FrontierPaid17
import T18.DrawingEmbedThrough18Prefix

/-! Reuse the initial deletion words as genuine entries of the final
generation bank. The suffix requires its own generation and deletion
certificates. No additional key list or numerical alignment is used. -/
noncomputable section
namespace Thomson18.Generation.Resume.Rows
open _root_.Thomson18.Generation.Packed (Bank plain)
open _root_.Thomson18.Generation.Packed.Wire (Item)
open Deletion
set_option Elab.async false
set_option maxHeartbeats 1200000

def Suffix (lo count : ℕ) (head : Bank) : Prop :=
  Through17.Piece Through17.dictionary lo 30926 ∧
    ∃ (tail : Bank) (cfg : Packed.Tiny.Plan) (items : List Item),
      Through15.Window Through17.dictionary 0 158428 items ∧
      Packed.Tiny.Checked cfg (.branch count head tail) 17 items ∧
      tail.good = true ∧ tail.layouts = true ∧
      Refine.Walks Whole.census (Funded.Ordered.remaining (tail.list.map plain))

theorem reusable {lo count : ℕ} {head : Bank} {front : List Graph}
    (proof : Through18.Represents head front count)
    (h : Suffix lo count head) : Rest lo front := by
  obtain ⟨mid,tail,cfg,items,w,checks,gt,lt,deletions⟩ := h
  have tailOK : Through15.BankOK tail tail.count := ⟨gt,lt,rfl⟩
  have finalOK := Through15.BankOK.join proof.valid tailOK
  refine ⟨tail.list.map plain, ⟨mid,.branch count head tail,cfg,items,w,checks,
    finalOK.1,finalOK.2.1,?_⟩,deletions⟩
  rw [Bank.list,List.map_append,proof.keys]

theorem linked {lo : ℕ} (h : Suffix lo 16384 Through18.prefix16384) :
    Rest lo Forest.Front16384.keys :=
  reusable Through18.represents16384 h

theorem prefix_cover (h : Suffix 5184 16384 Through18.prefix16384) :
    Cover.Traversal Whole.census := cover5184 (linked h)

#print axioms reusable
#print axioms linked
#print axioms prefix_cover
end Thomson18.Generation.Resume.Rows

