import T18.GraphBoundsRadial
import CAP.UniPos.PolySound

/-! Exact power basis of the Chebyshev polynomials through degree 24. -/
noncomputable section
namespace Thomson18.Crossing.Price
open Finset CAP.Wsos CAP.UniPos
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem ch0 (x : ℝ) : tV x 0 = 1 := rfl
theorem ch1 (x : ℝ) : tV x 1 = x := rfl

theorem ch2 (x : ℝ) : tV x 2 = (-1)*x^0 + (2)*x^2 :=
  (show tV x 2 = 2*x*tV x 1 - tV x 0 from rfl).trans
    (by rw [ch1,ch0]; ring)

theorem ch3 (x : ℝ) : tV x 3 = (-3)*x^1 + (4)*x^3 :=
  (show tV x 3 = 2*x*tV x 2 - tV x 1 from rfl).trans
    (by rw [ch2,ch1]; ring)

theorem ch4 (x : ℝ) : tV x 4 = (1)*x^0 + (-8)*x^2 + (8)*x^4 :=
  (show tV x 4 = 2*x*tV x 3 - tV x 2 from rfl).trans
    (by rw [ch3,ch2]; ring)

theorem ch5 (x : ℝ) : tV x 5 = (5)*x^1 + (-20)*x^3 + (16)*x^5 :=
  (show tV x 5 = 2*x*tV x 4 - tV x 3 from rfl).trans
    (by rw [ch4,ch3]; ring)

theorem ch6 (x : ℝ) : tV x 6 = (-1)*x^0 + (18)*x^2 + (-48)*x^4 + (32)*x^6 :=
  (show tV x 6 = 2*x*tV x 5 - tV x 4 from rfl).trans
    (by rw [ch5,ch4]; ring)

theorem ch7 (x : ℝ) : tV x 7 = (-7)*x^1 + (56)*x^3 + (-112)*x^5 + (64)*x^7 :=
  (show tV x 7 = 2*x*tV x 6 - tV x 5 from rfl).trans
    (by rw [ch6,ch5]; ring)

theorem ch8 (x : ℝ) : tV x 8 = (1)*x^0 + (-32)*x^2 + (160)*x^4 + (-256)*x^6 + (128)*x^8 :=
  (show tV x 8 = 2*x*tV x 7 - tV x 6 from rfl).trans
    (by rw [ch7,ch6]; ring)

theorem ch9 (x : ℝ) : tV x 9 = (9)*x^1 + (-120)*x^3 + (432)*x^5 + (-576)*x^7 + (256)*x^9 :=
  (show tV x 9 = 2*x*tV x 8 - tV x 7 from rfl).trans
    (by rw [ch8,ch7]; ring)

theorem ch10 (x : ℝ) : tV x 10 = (-1)*x^0 + (50)*x^2 + (-400)*x^4 + (1120)*x^6 + (-1280)*x^8 + (512)*x^10 :=
  (show tV x 10 = 2*x*tV x 9 - tV x 8 from rfl).trans
    (by rw [ch9,ch8]; ring)

theorem ch11 (x : ℝ) : tV x 11 = (-11)*x^1 + (220)*x^3 + (-1232)*x^5 + (2816)*x^7 + (-2816)*x^9 + (1024)*x^11 :=
  (show tV x 11 = 2*x*tV x 10 - tV x 9 from rfl).trans
    (by rw [ch10,ch9]; ring)

theorem ch12 (x : ℝ) : tV x 12 = (1)*x^0 + (-72)*x^2 + (840)*x^4 + (-3584)*x^6 + (6912)*x^8 + (-6144)*x^10 + (2048)*x^12 :=
  (show tV x 12 = 2*x*tV x 11 - tV x 10 from rfl).trans
    (by rw [ch11,ch10]; ring)

theorem ch13 (x : ℝ) : tV x 13 = (13)*x^1 + (-364)*x^3 + (2912)*x^5 + (-9984)*x^7 + (16640)*x^9 + (-13312)*x^11 + (4096)*x^13 :=
  (show tV x 13 = 2*x*tV x 12 - tV x 11 from rfl).trans
    (by rw [ch12,ch11]; ring)

theorem ch14 (x : ℝ) : tV x 14 = (-1)*x^0 + (98)*x^2 + (-1568)*x^4 + (9408)*x^6 + (-26880)*x^8 + (39424)*x^10 + (-28672)*x^12 + (8192)*x^14 :=
  (show tV x 14 = 2*x*tV x 13 - tV x 12 from rfl).trans
    (by rw [ch13,ch12]; ring)

theorem ch15 (x : ℝ) : tV x 15 = (-15)*x^1 + (560)*x^3 + (-6048)*x^5 + (28800)*x^7 + (-70400)*x^9 + (92160)*x^11 + (-61440)*x^13 + (16384)*x^15 :=
  (show tV x 15 = 2*x*tV x 14 - tV x 13 from rfl).trans
    (by rw [ch14,ch13]; ring)

theorem ch16 (x : ℝ) : tV x 16 = (1)*x^0 + (-128)*x^2 + (2688)*x^4 + (-21504)*x^6 + (84480)*x^8 + (-180224)*x^10 + (212992)*x^12 + (-131072)*x^14 + (32768)*x^16 :=
  (show tV x 16 = 2*x*tV x 15 - tV x 14 from rfl).trans
    (by rw [ch15,ch14]; ring)

theorem ch17 (x : ℝ) : tV x 17 = (17)*x^1 + (-816)*x^3 + (11424)*x^5 + (-71808)*x^7 + (239360)*x^9 + (-452608)*x^11 + (487424)*x^13 + (-278528)*x^15 + (65536)*x^17 :=
  (show tV x 17 = 2*x*tV x 16 - tV x 15 from rfl).trans
    (by rw [ch16,ch15]; ring)

theorem ch18 (x : ℝ) : tV x 18 = (-1)*x^0 + (162)*x^2 + (-4320)*x^4 + (44352)*x^6 + (-228096)*x^8 + (658944)*x^10 + (-1118208)*x^12 + (1105920)*x^14 + (-589824)*x^16 + (131072)*x^18 :=
  (show tV x 18 = 2*x*tV x 17 - tV x 16 from rfl).trans
    (by rw [ch17,ch16]; ring)

theorem ch19 (x : ℝ) : tV x 19 = (-19)*x^1 + (1140)*x^3 + (-20064)*x^5 + (160512)*x^7 + (-695552)*x^9 + (1770496)*x^11 + (-2723840)*x^13 + (2490368)*x^15 + (-1245184)*x^17 + (262144)*x^19 :=
  (show tV x 19 = 2*x*tV x 18 - tV x 17 from rfl).trans
    (by rw [ch18,ch17]; ring)

theorem ch20 (x : ℝ) : tV x 20 = (1)*x^0 + (-200)*x^2 + (6600)*x^4 + (-84480)*x^6 + (549120)*x^8 + (-2050048)*x^10 + (4659200)*x^12 + (-6553600)*x^14 + (5570560)*x^16 + (-2621440)*x^18 + (524288)*x^20 :=
  (show tV x 20 = 2*x*tV x 19 - tV x 18 from rfl).trans
    (by rw [ch19,ch18]; ring)

theorem ch21 (x : ℝ) : tV x 21 = (21)*x^1 + (-1540)*x^3 + (33264)*x^5 + (-329472)*x^7 + (1793792)*x^9 + (-5870592)*x^11 + (12042240)*x^13 + (-15597568)*x^15 + (12386304)*x^17 + (-5505024)*x^19 + (1048576)*x^21 :=
  (show tV x 21 = 2*x*tV x 20 - tV x 19 from rfl).trans
    (by rw [ch20,ch19]; ring)

theorem ch22 (x : ℝ) : tV x 22 = (-1)*x^0 + (242)*x^2 + (-9680)*x^4 + (151008)*x^6 + (-1208064)*x^8 + (5637632)*x^10 + (-16400384)*x^12 + (30638080)*x^14 + (-36765696)*x^16 + (27394048)*x^18 + (-11534336)*x^20 + (2097152)*x^22 :=
  (show tV x 22 = 2*x*tV x 21 - tV x 20 from rfl).trans
    (by rw [ch21,ch20]; ring)

theorem ch23 (x : ℝ) : tV x 23 = (-23)*x^1 + (2024)*x^3 + (-52624)*x^5 + (631488)*x^7 + (-4209920)*x^9 + (17145856)*x^11 + (-44843008)*x^13 + (76873728)*x^15 + (-85917696)*x^17 + (60293120)*x^19 + (-24117248)*x^21 + (4194304)*x^23 :=
  (show tV x 23 = 2*x*tV x 22 - tV x 21 from rfl).trans
    (by rw [ch22,ch21]; ring)

theorem ch24 (x : ℝ) : tV x 24 = (1)*x^0 + (-288)*x^2 + (13728)*x^4 + (-256256)*x^6 + (2471040)*x^8 + (-14057472)*x^10 + (50692096)*x^12 + (-120324096)*x^14 + (190513152)*x^16 + (-199229440)*x^18 + (132120576)*x^20 + (-50331648)*x^22 + (8388608)*x^24 :=
  (show tV x 24 = 2*x*tV x 23 - tV x 22 from rfl).trans
    (by rw [ch23,ch22]; ring)

end Thomson18.Crossing.Price
