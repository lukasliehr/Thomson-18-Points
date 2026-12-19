import T18.MarkedBoxCases
namespace Thomson18.Marked.Box12.E4
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option Elab.async false


theorem stepOK {x : Triple} {t : List Triple} (h : accepted x = true)
    (ht : t.all accepted = true) : (x :: t).all accepted = true :=
  by simp only [List.all_cons,h,ht,Bool.and_true]

theorem h211 : accepted (2,1,1) = true := by decide +kernel
theorem h220 : accepted (2,2,0) = true := by decide +kernel
theorem h221 : accepted (2,2,1) = true := by decide +kernel
theorem h222 : accepted (2,2,2) = true := by decide +kernel
theorem h310 : accepted (3,1,0) = true := by decide +kernel
theorem h311 : accepted (3,1,1) = true := by decide +kernel
theorem h320 : accepted (3,2,0) = true := by decide +kernel
theorem h321 : accepted (3,2,1) = true := by decide +kernel
theorem h322 : accepted (3,2,2) = true := by decide +kernel
theorem h330 : accepted (3,3,0) = true := by decide +kernel
theorem h331 : accepted (3,3,1) = true := by decide +kernel
theorem h332 : accepted (3,3,2) = true := by decide +kernel
theorem h333 : accepted (3,3,3) = true := by decide +kernel
theorem h400 : accepted (4,0,0) = true := by decide +kernel
theorem h410 : accepted (4,1,0) = true := by decide +kernel
theorem h411 : accepted (4,1,1) = true := by decide +kernel
theorem h420 : accepted (4,2,0) = true := by decide +kernel
theorem h421 : accepted (4,2,1) = true := by decide +kernel
theorem h422 : accepted (4,2,2) = true := by decide +kernel
theorem h430 : accepted (4,3,0) = true := by decide +kernel
theorem h431 : accepted (4,3,1) = true := by decide +kernel
theorem h432 : accepted (4,3,2) = true := by decide +kernel
theorem h433 : accepted (4,3,3) = true := by decide +kernel
theorem h440 : accepted (4,4,0) = true := by decide +kernel
theorem h441 : accepted (4,4,1) = true := by decide +kernel
theorem h442 : accepted (4,4,2) = true := by decide +kernel
theorem h443 : accepted (4,4,3) = true := by decide +kernel
theorem h444 : accepted (4,4,4) = true := by decide +kernel
theorem h500 : accepted (5,0,0) = true := by decide +kernel
theorem h510 : accepted (5,1,0) = true := by decide +kernel
theorem h511 : accepted (5,1,1) = true := by decide +kernel
theorem h520 : accepted (5,2,0) = true := by decide +kernel
theorem h521 : accepted (5,2,1) = true := by decide +kernel
theorem h522 : accepted (5,2,2) = true := by decide +kernel
theorem h530 : accepted (5,3,0) = true := by decide +kernel
theorem h531 : accepted (5,3,1) = true := by decide +kernel
theorem h532 : accepted (5,3,2) = true := by decide +kernel
theorem h533 : accepted (5,3,3) = true := by decide +kernel
theorem h540 : accepted (5,4,0) = true := by decide +kernel
theorem h541 : accepted (5,4,1) = true := by decide +kernel
theorem h542 : accepted (5,4,2) = true := by decide +kernel
theorem h543 : accepted (5,4,3) = true := by decide +kernel
theorem h544 : accepted (5,4,4) = true := by decide +kernel
theorem h550 : accepted (5,5,0) = true := by decide +kernel
theorem h551 : accepted (5,5,1) = true := by decide +kernel
theorem h552 : accepted (5,5,2) = true := by decide +kernel
theorem h553 : accepted (5,5,3) = true := by decide +kernel
theorem h554 : accepted (5,5,4) = true := by decide +kernel
theorem h555 : accepted (5,5,5) = true := by decide +kernel
theorem h600 : accepted (6,0,0) = true := by decide +kernel
theorem h610 : accepted (6,1,0) = true := by decide +kernel
theorem h611 : accepted (6,1,1) = true := by decide +kernel
theorem h620 : accepted (6,2,0) = true := by decide +kernel
theorem h621 : accepted (6,2,1) = true := by decide +kernel
theorem h622 : accepted (6,2,2) = true := by decide +kernel
theorem h630 : accepted (6,3,0) = true := by decide +kernel
theorem h631 : accepted (6,3,1) = true := by decide +kernel
theorem h632 : accepted (6,3,2) = true := by decide +kernel
theorem h633 : accepted (6,3,3) = true := by decide +kernel
theorem h640 : accepted (6,4,0) = true := by decide +kernel
theorem h641 : accepted (6,4,1) = true := by decide +kernel
theorem h642 : accepted (6,4,2) = true := by decide +kernel
theorem h643 : accepted (6,4,3) = true := by decide +kernel
theorem h644 : accepted (6,4,4) = true := by decide +kernel
theorem h650 : accepted (6,5,0) = true := by decide +kernel
theorem h651 : accepted (6,5,1) = true := by decide +kernel
theorem h652 : accepted (6,5,2) = true := by decide +kernel
theorem h653 : accepted (6,5,3) = true := by decide +kernel
theorem h654 : accepted (6,5,4) = true := by decide +kernel
theorem h655 : accepted (6,5,5) = true := by decide +kernel
theorem h661 : accepted (6,6,1) = true := by decide +kernel
theorem h662 : accepted (6,6,2) = true := by decide +kernel
theorem h663 : accepted (6,6,3) = true := by decide +kernel
theorem h664 : accepted (6,6,4) = true := by decide +kernel
theorem h665 : accepted (6,6,5) = true := by decide +kernel
theorem h666 : accepted (6,6,6) = true := by decide +kernel
theorem h700 : accepted (7,0,0) = true := by decide +kernel
theorem h710 : accepted (7,1,0) = true := by decide +kernel
theorem h711 : accepted (7,1,1) = true := by decide +kernel
theorem h720 : accepted (7,2,0) = true := by decide +kernel
theorem h721 : accepted (7,2,1) = true := by decide +kernel
theorem h722 : accepted (7,2,2) = true := by decide +kernel
theorem h730 : accepted (7,3,0) = true := by decide +kernel
theorem h731 : accepted (7,3,1) = true := by decide +kernel
theorem h732 : accepted (7,3,2) = true := by decide +kernel
theorem h733 : accepted (7,3,3) = true := by decide +kernel
theorem h740 : accepted (7,4,0) = true := by decide +kernel
theorem h741 : accepted (7,4,1) = true := by decide +kernel
theorem h742 : accepted (7,4,2) = true := by decide +kernel
theorem h743 : accepted (7,4,3) = true := by decide +kernel
theorem h744 : accepted (7,4,4) = true := by decide +kernel
theorem h751 : accepted (7,5,1) = true := by decide +kernel
theorem h752 : accepted (7,5,2) = true := by decide +kernel
theorem h753 : accepted (7,5,3) = true := by decide +kernel
theorem h754 : accepted (7,5,4) = true := by decide +kernel
theorem h755 : accepted (7,5,5) = true := by decide +kernel
theorem h761 : accepted (7,6,1) = true := by decide +kernel
theorem h762 : accepted (7,6,2) = true := by decide +kernel
theorem h763 : accepted (7,6,3) = true := by decide +kernel
theorem h764 : accepted (7,6,4) = true := by decide +kernel
theorem h765 : accepted (7,6,5) = true := by decide +kernel
theorem h766 : accepted (7,6,6) = true := by decide +kernel
theorem h772 : accepted (7,7,2) = true := by decide +kernel
theorem h773 : accepted (7,7,3) = true := by decide +kernel
theorem h774 : accepted (7,7,4) = true := by decide +kernel
theorem h775 : accepted (7,7,5) = true := by decide +kernel
theorem h776 : accepted (7,7,6) = true := by decide +kernel
theorem h777 : accepted (7,7,7) = true := by decide +kernel
theorem h800 : accepted (8,0,0) = true := by decide +kernel
theorem h810 : accepted (8,1,0) = true := by decide +kernel
theorem h811 : accepted (8,1,1) = true := by decide +kernel
theorem h820 : accepted (8,2,0) = true := by decide +kernel
theorem h821 : accepted (8,2,1) = true := by decide +kernel
theorem h822 : accepted (8,2,2) = true := by decide +kernel
theorem h830 : accepted (8,3,0) = true := by decide +kernel
theorem h831 : accepted (8,3,1) = true := by decide +kernel
theorem h832 : accepted (8,3,2) = true := by decide +kernel
theorem h833 : accepted (8,3,3) = true := by decide +kernel
theorem h840 : accepted (8,4,0) = true := by decide +kernel
theorem h842 : accepted (8,4,2) = true := by decide +kernel
theorem h843 : accepted (8,4,3) = true := by decide +kernel
theorem h844 : accepted (8,4,4) = true := by decide +kernel
theorem h851 : accepted (8,5,1) = true := by decide +kernel
theorem h852 : accepted (8,5,2) = true := by decide +kernel
theorem h853 : accepted (8,5,3) = true := by decide +kernel
theorem h854 : accepted (8,5,4) = true := by decide +kernel
theorem h855 : accepted (8,5,5) = true := by decide +kernel
theorem h862 : accepted (8,6,2) = true := by decide +kernel
theorem h863 : accepted (8,6,3) = true := by decide +kernel
theorem h864 : accepted (8,6,4) = true := by decide +kernel
theorem h865 : accepted (8,6,5) = true := by decide +kernel
theorem h866 : accepted (8,6,6) = true := by decide +kernel
theorem h872 : accepted (8,7,2) = true := by decide +kernel
theorem h873 : accepted (8,7,3) = true := by decide +kernel
theorem h874 : accepted (8,7,4) = true := by decide +kernel
theorem h875 : accepted (8,7,5) = true := by decide +kernel
theorem h876 : accepted (8,7,6) = true := by decide +kernel
theorem h877 : accepted (8,7,7) = true := by decide +kernel
theorem h883 : accepted (8,8,3) = true := by decide +kernel
theorem h884 : accepted (8,8,4) = true := by decide +kernel
theorem h885 : accepted (8,8,5) = true := by decide +kernel
theorem h886 : accepted (8,8,6) = true := by decide +kernel
theorem h887 : accepted (8,8,7) = true := by decide +kernel
theorem h888 : accepted (8,8,8) = true := by decide +kernel
theorem allOK : pending.all accepted = true :=
  stepOK h211 (stepOK h220 (stepOK h221 (stepOK h222 (stepOK h310 (stepOK h311 (stepOK h320 (stepOK h321 (stepOK h322 (stepOK h330 (stepOK h331 (stepOK h332 (stepOK h333 (stepOK h400 (stepOK h410 (stepOK h411 (stepOK h420 (stepOK h421 (stepOK h422 (stepOK h430 (stepOK h431 (stepOK h432 (stepOK h433 (stepOK h440 (stepOK h441 (stepOK h442 (stepOK h443 (stepOK h444 (stepOK h500 (stepOK h510 (stepOK h511 (stepOK h520 (stepOK h521 (stepOK h522 (stepOK h530 (stepOK h531 (stepOK h532 (stepOK h533 (stepOK h540 (stepOK h541 (stepOK h542 (stepOK h543 (stepOK h544 (stepOK h550 (stepOK h551 (stepOK h552 (stepOK h553 (stepOK h554 (stepOK h555 (stepOK h600 (stepOK h610 (stepOK h611 (stepOK h620 (stepOK h621 (stepOK h622 (stepOK h630 (stepOK h631 (stepOK h632 (stepOK h633 (stepOK h640 (stepOK h641 (stepOK h642 (stepOK h643 (stepOK h644 (stepOK h650 (stepOK h651 (stepOK h652 (stepOK h653 (stepOK h654 (stepOK h655 (stepOK h661 (stepOK h662 (stepOK h663 (stepOK h664 (stepOK h665 (stepOK h666 (stepOK h700 (stepOK h710 (stepOK h711 (stepOK h720 (stepOK h721 (stepOK h722 (stepOK h730 (stepOK h731 (stepOK h732 (stepOK h733 (stepOK h740 (stepOK h741 (stepOK h742 (stepOK h743 (stepOK h744 (stepOK h751 (stepOK h752 (stepOK h753 (stepOK h754 (stepOK h755 (stepOK h761 (stepOK h762 (stepOK h763 (stepOK h764 (stepOK h765 (stepOK h766 (stepOK h772 (stepOK h773 (stepOK h774 (stepOK h775 (stepOK h776 (stepOK h777 (stepOK h800 (stepOK h810 (stepOK h811 (stepOK h820 (stepOK h821 (stepOK h822 (stepOK h830 (stepOK h831 (stepOK h832 (stepOK h833 (stepOK h840 (stepOK h842 (stepOK h843 (stepOK h844 (stepOK h851 (stepOK h852 (stepOK h853 (stepOK h854 (stepOK h855 (stepOK h862 (stepOK h863 (stepOK h864 (stepOK h865 (stepOK h866 (stepOK h872 (stepOK h873 (stepOK h874 (stepOK h875 (stepOK h876 (stepOK h877 (stepOK h883 (stepOK h884 (stepOK h885 (stepOK h886 (stepOK h887 (stepOK h888 (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

#print axioms allOK
end
end Thomson18.Marked.Box12.E4
