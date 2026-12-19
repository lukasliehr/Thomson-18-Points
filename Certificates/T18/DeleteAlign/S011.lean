import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S011

/-! Forest segment 11 occupies addresses 22528 to 24575 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S011
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 22528 24576 Forest.Seg.S011.here :=
  interval Forest.Seg.S011.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S011
