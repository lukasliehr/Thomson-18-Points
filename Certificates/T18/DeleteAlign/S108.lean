import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S108

/-! Forest segment 108 occupies addresses 221184 to 223231 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S108
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 221184 223232 Forest.Seg.S108.here :=
  interval Forest.Seg.S108.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S108
