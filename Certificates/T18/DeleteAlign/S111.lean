import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S111

/-! Forest segment 111 occupies addresses 227328 to 229375 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S111
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 227328 229376 Forest.Seg.S111.here :=
  interval Forest.Seg.S111.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S111
