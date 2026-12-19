import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S179

/-! Forest segment 179 occupies addresses 366592 to 368639 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S179
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 366592 368640 Forest.Seg.S179.here :=
  interval Forest.Seg.S179.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S179
