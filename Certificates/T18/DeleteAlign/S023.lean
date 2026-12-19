import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S023

/-! Forest segment 23 occupies addresses 47104 to 49151 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S023
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 47104 49152 Forest.Seg.S023.here :=
  interval Forest.Seg.S023.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S023
