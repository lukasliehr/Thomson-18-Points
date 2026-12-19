import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S018

/-! Forest segment 18 occupies addresses 36864 to 38911 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S018
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 36864 38912 Forest.Seg.S018.here :=
  interval Forest.Seg.S018.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S018
