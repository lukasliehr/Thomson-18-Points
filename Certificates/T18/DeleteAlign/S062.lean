import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S062

/-! Forest segment 62 occupies addresses 126976 to 129023 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S062
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 126976 129024 Forest.Seg.S062.here :=
  interval Forest.Seg.S062.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S062
