import T18.MarkedR15Data

/-! All remaining roots of the ordinary endpoint 15. -/
namespace Thomson18.Marked.Box12.R15
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option Elab.async false

private theorem put {v : Family.Triple} {l : List Family.Triple}
    (h : passes v = true) (ht : l.all passes = true) :
    (v::l).all passes = true := Family.step h ht

theorem h000 : passes (0,0,0) = true := by decide +kernel
theorem h100 : passes (1,0,0) = true := by decide +kernel
theorem h110 : passes (1,1,0) = true := by decide +kernel
theorem h200 : passes (2,0,0) = true := by decide +kernel
theorem h210 : passes (2,1,0) = true := by decide +kernel
theorem h211 : passes (2,1,1) = true := by decide +kernel
theorem h220 : passes (2,2,0) = true := by decide +kernel
theorem h221 : passes (2,2,1) = true := by decide +kernel
theorem h222 : passes (2,2,2) = true := by decide +kernel
theorem h300 : passes (3,0,0) = true := by decide +kernel
theorem h310 : passes (3,1,0) = true := by decide +kernel
theorem h311 : passes (3,1,1) = true := by decide +kernel
theorem h320 : passes (3,2,0) = true := by decide +kernel
theorem h321 : passes (3,2,1) = true := by decide +kernel
theorem h322 : passes (3,2,2) = true := by decide +kernel
theorem h330 : passes (3,3,0) = true := by decide +kernel
theorem h331 : passes (3,3,1) = true := by decide +kernel
theorem h332 : passes (3,3,2) = true := by decide +kernel
theorem h333 : passes (3,3,3) = true := by decide +kernel
theorem h400 : passes (4,0,0) = true := by decide +kernel
theorem h410 : passes (4,1,0) = true := by decide +kernel
theorem h411 : passes (4,1,1) = true := by decide +kernel
theorem h420 : passes (4,2,0) = true := by decide +kernel
theorem h421 : passes (4,2,1) = true := by decide +kernel
theorem h422 : passes (4,2,2) = true := by decide +kernel
theorem h430 : passes (4,3,0) = true := by decide +kernel
theorem h431 : passes (4,3,1) = true := by decide +kernel
theorem h432 : passes (4,3,2) = true := by decide +kernel
theorem h433 : passes (4,3,3) = true := by decide +kernel
theorem h440 : passes (4,4,0) = true := by decide +kernel
theorem h441 : passes (4,4,1) = true := by decide +kernel
theorem h442 : passes (4,4,2) = true := by decide +kernel
theorem h443 : passes (4,4,3) = true := by decide +kernel
theorem h444 : passes (4,4,4) = true := by decide +kernel
theorem h500 : passes (5,0,0) = true := by decide +kernel
theorem h510 : passes (5,1,0) = true := by decide +kernel
theorem h511 : passes (5,1,1) = true := by decide +kernel
theorem h520 : passes (5,2,0) = true := by decide +kernel
theorem h521 : passes (5,2,1) = true := by decide +kernel
theorem h522 : passes (5,2,2) = true := by decide +kernel
theorem h530 : passes (5,3,0) = true := by decide +kernel
theorem h531 : passes (5,3,1) = true := by decide +kernel
theorem h532 : passes (5,3,2) = true := by decide +kernel
theorem h533 : passes (5,3,3) = true := by decide +kernel
theorem h540 : passes (5,4,0) = true := by decide +kernel
theorem h541 : passes (5,4,1) = true := by decide +kernel
theorem h542 : passes (5,4,2) = true := by decide +kernel
theorem h543 : passes (5,4,3) = true := by decide +kernel
theorem h544 : passes (5,4,4) = true := by decide +kernel
theorem h551 : passes (5,5,1) = true := by decide +kernel
theorem h552 : passes (5,5,2) = true := by decide +kernel
theorem h553 : passes (5,5,3) = true := by decide +kernel
theorem h554 : passes (5,5,4) = true := by decide +kernel
theorem h555 : passes (5,5,5) = true := by decide +kernel
theorem h600 : passes (6,0,0) = true := by decide +kernel
theorem h610 : passes (6,1,0) = true := by decide +kernel
theorem h611 : passes (6,1,1) = true := by decide +kernel
theorem h620 : passes (6,2,0) = true := by decide +kernel
theorem h621 : passes (6,2,1) = true := by decide +kernel
theorem h622 : passes (6,2,2) = true := by decide +kernel
theorem h630 : passes (6,3,0) = true := by decide +kernel
theorem h631 : passes (6,3,1) = true := by decide +kernel
theorem h632 : passes (6,3,2) = true := by decide +kernel
theorem h633 : passes (6,3,3) = true := by decide +kernel
theorem h640 : passes (6,4,0) = true := by decide +kernel
theorem h641 : passes (6,4,1) = true := by decide +kernel
theorem h642 : passes (6,4,2) = true := by decide +kernel
theorem h643 : passes (6,4,3) = true := by decide +kernel
theorem h644 : passes (6,4,4) = true := by decide +kernel
theorem h650 : passes (6,5,0) = true := by decide +kernel
theorem h651 : passes (6,5,1) = true := by decide +kernel
theorem h652 : passes (6,5,2) = true := by decide +kernel
theorem h653 : passes (6,5,3) = true := by decide +kernel
theorem h654 : passes (6,5,4) = true := by decide +kernel
theorem h655 : passes (6,5,5) = true := by decide +kernel
theorem h660 : passes (6,6,0) = true := by decide +kernel
theorem h661 : passes (6,6,1) = true := by decide +kernel
theorem h662 : passes (6,6,2) = true := by decide +kernel
theorem h663 : passes (6,6,3) = true := by decide +kernel
theorem h664 : passes (6,6,4) = true := by decide +kernel
theorem h665 : passes (6,6,5) = true := by decide +kernel
theorem h666 : passes (6,6,6) = true := by decide +kernel
theorem h700 : passes (7,0,0) = true := by decide +kernel
theorem h710 : passes (7,1,0) = true := by decide +kernel
theorem h711 : passes (7,1,1) = true := by decide +kernel
theorem h720 : passes (7,2,0) = true := by decide +kernel
theorem h721 : passes (7,2,1) = true := by decide +kernel
theorem h722 : passes (7,2,2) = true := by decide +kernel
theorem h730 : passes (7,3,0) = true := by decide +kernel
theorem h731 : passes (7,3,1) = true := by decide +kernel
theorem h732 : passes (7,3,2) = true := by decide +kernel
theorem h733 : passes (7,3,3) = true := by decide +kernel
theorem h740 : passes (7,4,0) = true := by decide +kernel
theorem h741 : passes (7,4,1) = true := by decide +kernel
theorem h742 : passes (7,4,2) = true := by decide +kernel
theorem h743 : passes (7,4,3) = true := by decide +kernel
theorem h744 : passes (7,4,4) = true := by decide +kernel
theorem h750 : passes (7,5,0) = true := by decide +kernel
theorem h751 : passes (7,5,1) = true := by decide +kernel
theorem h752 : passes (7,5,2) = true := by decide +kernel
theorem h753 : passes (7,5,3) = true := by decide +kernel
theorem h754 : passes (7,5,4) = true := by decide +kernel
theorem h755 : passes (7,5,5) = true := by decide +kernel
theorem h760 : passes (7,6,0) = true := by decide +kernel
theorem h761 : passes (7,6,1) = true := by decide +kernel
theorem h762 : passes (7,6,2) = true := by decide +kernel
theorem h763 : passes (7,6,3) = true := by decide +kernel
theorem h764 : passes (7,6,4) = true := by decide +kernel
theorem h765 : passes (7,6,5) = true := by decide +kernel
theorem h766 : passes (7,6,6) = true := by decide +kernel
theorem h770 : passes (7,7,0) = true := by decide +kernel
theorem h771 : passes (7,7,1) = true := by decide +kernel
theorem h772 : passes (7,7,2) = true := by decide +kernel
theorem h773 : passes (7,7,3) = true := by decide +kernel
theorem h774 : passes (7,7,4) = true := by decide +kernel
theorem h775 : passes (7,7,5) = true := by decide +kernel
theorem h776 : passes (7,7,6) = true := by decide +kernel
theorem h777 : passes (7,7,7) = true := by decide +kernel
theorem h800 : passes (8,0,0) = true := by decide +kernel
theorem h810 : passes (8,1,0) = true := by decide +kernel
theorem h811 : passes (8,1,1) = true := by decide +kernel
theorem h820 : passes (8,2,0) = true := by decide +kernel
theorem h821 : passes (8,2,1) = true := by decide +kernel
theorem h822 : passes (8,2,2) = true := by decide +kernel
theorem h830 : passes (8,3,0) = true := by decide +kernel
theorem h831 : passes (8,3,1) = true := by decide +kernel
theorem h832 : passes (8,3,2) = true := by decide +kernel
theorem h833 : passes (8,3,3) = true := by decide +kernel
theorem h840 : passes (8,4,0) = true := by decide +kernel
theorem h841 : passes (8,4,1) = true := by decide +kernel
theorem h842 : passes (8,4,2) = true := by decide +kernel
theorem h843 : passes (8,4,3) = true := by decide +kernel
theorem h844 : passes (8,4,4) = true := by decide +kernel
theorem h850 : passes (8,5,0) = true := by decide +kernel
theorem h851 : passes (8,5,1) = true := by decide +kernel
theorem h852 : passes (8,5,2) = true := by decide +kernel
theorem h853 : passes (8,5,3) = true := by decide +kernel
theorem h854 : passes (8,5,4) = true := by decide +kernel
theorem h855 : passes (8,5,5) = true := by decide +kernel
theorem h860 : passes (8,6,0) = true := by decide +kernel
theorem h861 : passes (8,6,1) = true := by decide +kernel
theorem h862 : passes (8,6,2) = true := by decide +kernel
theorem h863 : passes (8,6,3) = true := by decide +kernel
theorem h864 : passes (8,6,4) = true := by decide +kernel
theorem h865 : passes (8,6,5) = true := by decide +kernel
theorem h866 : passes (8,6,6) = true := by decide +kernel
theorem h870 : passes (8,7,0) = true := by decide +kernel
theorem h871 : passes (8,7,1) = true := by decide +kernel
theorem h872 : passes (8,7,2) = true := by decide +kernel
theorem h873 : passes (8,7,3) = true := by decide +kernel
theorem h874 : passes (8,7,4) = true := by decide +kernel
theorem h875 : passes (8,7,5) = true := by decide +kernel
theorem h876 : passes (8,7,6) = true := by decide +kernel
theorem h877 : passes (8,7,7) = true := by decide +kernel
theorem h880 : passes (8,8,0) = true := by decide +kernel
theorem h881 : passes (8,8,1) = true := by decide +kernel
theorem h882 : passes (8,8,2) = true := by decide +kernel
theorem h883 : passes (8,8,3) = true := by decide +kernel
theorem h884 : passes (8,8,4) = true := by decide +kernel
theorem h885 : passes (8,8,5) = true := by decide +kernel
theorem h886 : passes (8,8,6) = true := by decide +kernel
theorem h887 : passes (8,8,7) = true := by decide +kernel
theorem h888 : passes (8,8,8) = true := by decide +kernel
theorem all_ok : Family.triples.all passes = true :=
  put h000 (put h100 (put h110 (put h111 (put h200 (put h210 (put h211 (put h220 (put h221 (put h222 (put h300 (put h310 (put h311 (put h320 (put h321 (put h322 (put h330 (put h331 (put h332 (put h333 (put h400 (put h410 (put h411 (put h420 (put h421 (put h422 (put h430 (put h431 (put h432 (put h433 (put h440 (put h441 (put h442 (put h443 (put h444 (put h500 (put h510 (put h511 (put h520 (put h521 (put h522 (put h530 (put h531 (put h532 (put h533 (put h540 (put h541 (put h542 (put h543 (put h544 (put h550 (put h551 (put h552 (put h553 (put h554 (put h555 (put h600 (put h610 (put h611 (put h620 (put h621 (put h622 (put h630 (put h631 (put h632 (put h633 (put h640 (put h641 (put h642 (put h643 (put h644 (put h650 (put h651 (put h652 (put h653 (put h654 (put h655 (put h660 (put h661 (put h662 (put h663 (put h664 (put h665 (put h666 (put h700 (put h710 (put h711 (put h720 (put h721 (put h722 (put h730 (put h731 (put h732 (put h733 (put h740 (put h741 (put h742 (put h743 (put h744 (put h750 (put h751 (put h752 (put h753 (put h754 (put h755 (put h760 (put h761 (put h762 (put h763 (put h764 (put h765 (put h766 (put h770 (put h771 (put h772 (put h773 (put h774 (put h775 (put h776 (put h777 (put h800 (put h810 (put h811 (put h820 (put h821 (put h822 (put h830 (put h831 (put h832 (put h833 (put h840 (put h841 (put h842 (put h843 (put h844 (put h850 (put h851 (put h852 (put h853 (put h854 (put h855 (put h860 (put h861 (put h862 (put h863 (put h864 (put h865 (put h866 (put h870 (put h871 (put h872 (put h873 (put h874 (put h875 (put h876 (put h877 (put h880 (put h881 (put h882 (put h883 (put h884 (put h885 (put h886 (put h887 (put h888 (rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem signed : Cover.EndpointTest 15 := assemble all_ok
#print axioms signed
end
end Thomson18.Marked.Box12.R15
