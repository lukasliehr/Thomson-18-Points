import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S016

/-! Forest segment 16 occupies addresses 32768 to 34815 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S016
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 32768 34816 Forest.Seg.S016.here :=
  interval Forest.Seg.S016.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S016
