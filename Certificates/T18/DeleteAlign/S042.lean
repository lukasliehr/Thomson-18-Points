import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S042

/-! Forest segment 42 occupies addresses 86016 to 88063 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S042
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 86016 88064 Forest.Seg.S042.here :=
  interval Forest.Seg.S042.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S042
