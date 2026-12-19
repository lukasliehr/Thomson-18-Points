import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S118

/-! Forest segment 118 occupies addresses 241664 to 243711 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S118
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 241664 243712 Forest.Seg.S118.here :=
  interval Forest.Seg.S118.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S118
