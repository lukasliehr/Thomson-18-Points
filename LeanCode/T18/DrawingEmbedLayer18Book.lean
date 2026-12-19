import T18.DrawingEmbedLayer18Dict00
import T18.DrawingEmbedLayer18Dict01
import T18.DrawingEmbedLayer18Dict02
import T18.DrawingEmbedLayer18Dict03
import T18.DrawingEmbedLayer18Dict04
import T18.DrawingEmbedLayer18Dict05
import T18.DrawingEmbedLayer18Dict06
import T18.DrawingEmbedLayer18Dict07
import T18.DrawingEmbedLayer18Dict08
import T18.DrawingEmbedLayer18Dict09
import T18.DrawingEmbedLayer18Dict10
import T18.DrawingEmbedLayer18Dict11
import T18.DrawingEmbedLayer18Dict12
import T18.DrawingEmbedLayer18Dict13
import T18.DrawingEmbedLayer18Dict14
import T18.DrawingEmbedLayer18Dict15

noncomputable section
namespace Thomson18.Generation.Layer18
open _root_.Thomson18.Generation.Packed
open _root_.Thomson18.Generation.Packed.Wire (Item)
open _root_.Thomson18.Generation.Through15 (BankOK Window)
set_option autoImplicit false
set_option maxErrors 4
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
set_option Elab.async false


/-- Discovery order of the original 18-site generator, padded to full 64-key words. -/
noncomputable def dictionary : Bank :=
  (.branch 210784 (.branch 105392 (.branch 52696 (.branch 26348 section0 section1) (.branch 26348 section2 section3)) (.branch 52696 (.branch 26348 section4 section5) (.branch 26348 section6 section7))) (.branch 105392 (.branch 52696 (.branch 26348 section8 section9) (.branch 26348 section10 section11)) (.branch 52696 (.branch 26348 section12 section13) (.branch 26348 section14 section15))))
theorem bookOK : BankOK dictionary 421568 :=
  (Through15.BankOK.join (Through15.BankOK.join (Through15.BankOK.join (Through15.BankOK.join verified0 verified1) (Through15.BankOK.join verified2 verified3)) (Through15.BankOK.join (Through15.BankOK.join verified4 verified5) (Through15.BankOK.join verified6 verified7))) (Through15.BankOK.join (Through15.BankOK.join (Through15.BankOK.join verified8 verified9) (Through15.BankOK.join verified10 verified11)) (Through15.BankOK.join (Through15.BankOK.join verified12 verified13) (Through15.BankOK.join verified14 verified15))))
noncomputable def frontier : List Graph := dictionary.list.map plain
theorem valid : dictionary.good = true := bookOK.1
theorem layouts : dictionary.layouts = true := bookOK.2.1
theorem count : frontier.length = 421568 := by
  rw [frontier,List.length_map,Bank.length]
  exact bookOK.2.2

#print axioms count
#print axioms bookOK

end Thomson18.Generation.Layer18
