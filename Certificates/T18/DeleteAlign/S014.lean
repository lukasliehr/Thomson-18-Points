import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S014

/-! Forest segment 14 occupies addresses 28672 to 30719 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S014
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 28672 30720 Forest.Seg.S014.here :=
  interval Forest.Seg.S014.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S014
