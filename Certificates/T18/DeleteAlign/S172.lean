import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S172

/-! Forest segment 172 occupies addresses 352256 to 354303 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S172
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 352256 354304 Forest.Seg.S172.here :=
  interval Forest.Seg.S172.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S172
