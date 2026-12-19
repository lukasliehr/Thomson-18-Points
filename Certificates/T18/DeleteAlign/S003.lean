import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S003

/-! Forest segment 3 occupies addresses 6144 to 8191 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S003
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 6144 8192 Forest.Seg.S003.here :=
  interval Forest.Seg.S003.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S003
