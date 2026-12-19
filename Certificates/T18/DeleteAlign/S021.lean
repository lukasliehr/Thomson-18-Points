import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S021

/-! Forest segment 21 occupies addresses 43008 to 45055 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S021
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 43008 45056 Forest.Seg.S021.here :=
  interval Forest.Seg.S021.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S021
