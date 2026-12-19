import T18.DrawingEmbedThrough17Dict0
import T18.DrawingEmbedThrough17Dict1
import T18.DrawingEmbedThrough17Dict2
import T18.DrawingEmbedThrough17Dict3

noncomputable section
namespace Thomson18.Generation.Through17
open _root_.Thomson18.Generation.Packed
open _root_.Thomson18.Generation.Packed.Wire (Item)
open _root_.Thomson18.Generation.Through15 (BankOK)
set_option autoImplicit false
set_option maxErrors 4
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
set_option Elab.async false


/-- Discovery order from the original 18-site generator, before the last split. -/
noncomputable def dictionary : Bank :=
  .branch 79214 (.branch 39607 section0 section1) (.branch 39607 section2 section3)
theorem bookOK : BankOK dictionary 158428 :=
  Through15.BankOK.join (Through15.BankOK.join verified0 verified1)
    (Through15.BankOK.join verified2 verified3)
noncomputable def frontier : List Graph := dictionary.list.map plain
theorem valid : dictionary.good = true := bookOK.1
theorem layouts : dictionary.layouts = true := bookOK.2.1
theorem count : frontier.length = 158428 := by
  rw [frontier,List.length_map,Bank.length]
  exact bookOK.2.2

#print axioms count
#print axioms bookOK

end Thomson18.Generation.Through17
