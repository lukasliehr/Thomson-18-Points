import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S034

/-! Forest segment 34 occupies addresses 69632 to 71679 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S034
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 69632 71680 Forest.Seg.S034.here :=
  interval Forest.Seg.S034.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S034
