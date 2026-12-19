import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S148

/-! Forest segment 148 occupies addresses 303104 to 305151 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S148
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 303104 305152 Forest.Seg.S148.here :=
  interval Forest.Seg.S148.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S148
