import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S043

/-! Forest segment 43 occupies addresses 88064 to 90111 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S043
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 88064 90112 Forest.Seg.S043.here :=
  interval Forest.Seg.S043.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S043
