import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S201

/-! Forest segment 201 occupies addresses 411648 to 413695 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S201
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 411648 413696 Forest.Seg.S201.here :=
  interval Forest.Seg.S201.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S201
