import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S084

/-! Forest segment 84 occupies addresses 172032 to 174079 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S084
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 172032 174080 Forest.Seg.S084.here :=
  interval Forest.Seg.S084.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S084
