import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S187

/-! Forest segment 187 occupies addresses 382976 to 385023 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S187
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 382976 385024 Forest.Seg.S187.here :=
  interval Forest.Seg.S187.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S187
