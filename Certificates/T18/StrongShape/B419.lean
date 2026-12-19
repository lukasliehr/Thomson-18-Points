import T18.StrongShape.B416

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4482 leaf positions. -/
theorem part485_ok : Verified part485 (above (below (above (below (below (below (below (below (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 54 22) 105 23) 146 23) 152 22) 17 23) 142 23) 81 22) :=
  Verified.batch (n := 142) (t := part485Word) (b := (above (below (above (below (below (below (below (below (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 54 22) 105 23) 146 23) 152 22) 17 23) 142 23) 81 22)) (by decide +kernel)
theorem part169_ok : Verified part169 (above (below (above (below (above (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 22) 48 23) 17 23) 1 22) :=
  Verified.batch (n := 133) (t := part169Word) (b := (above (below (above (below (above (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 22) 48 23) 17 23) 1 22)) (by decide +kernel)
theorem part84_ok : Verified part84 (above (below (above full 138 22) 117 16) 117 9) :=
  Verified.batch (n := 133) (t := part84Word) (b := (above (below (above full 138 22) 117 16) 117 9)) (by decide +kernel)
theorem part495_ok : Verified part495 (above (above (below (above (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 105 23) 17 23) 45 8) :=
  Verified.batch (n := 122) (t := part495Word) (b := (above (above (below (above (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 105 23) 17 23) 45 8)) (by decide +kernel)
theorem part553_ok : Verified part553 (above (below (below (above (below (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 17 23) 152 22) 75 22) 62 22) :=
  Verified.batch (n := 118) (t := part553Word) (b := (above (below (below (above (below (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 17 23) 152 22) 75 22) 62 22)) (by decide +kernel)
theorem part17_ok : Verified part17 (above (below (below (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) 104 10) 117 9) :=
  Verified.batch (n := 115) (t := part17Word) (b := (above (below (below (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) 104 10) 117 9)) (by decide +kernel)
theorem part661_ok : Verified part661 (above (below full 103 9) 17 9) :=
  Verified.batch (n := 115) (t := part661Word) (b := (above (below full 103 9) 17 9)) (by decide +kernel)
theorem part346_ok : Verified part346 (above full 108 11) :=
  Verified.batch (n := 107) (t := part346Word) (b := (above full 108 11)) (by decide +kernel)
theorem part633_ok : Verified part633 (above (below (below (below full 10 9) 146 9) 118 8) 48 8) :=
  Verified.batch (n := 107) (t := part633Word) (b := (above (below (below (below full 10 9) 146 9) 118 8) 48 8)) (by decide +kernel)
theorem part289_ok : Verified part289 (above full 8 22) :=
  Verified.batch (n := 102) (t := part289Word) (b := (above full 8 22)) (by decide +kernel)
theorem part636_ok : Verified part636 (above full 10 9) :=
  Verified.batch (n := 100) (t := part636Word) (b := (above full 10 9)) (by decide +kernel)
theorem part283_ok : Verified part283 (above full 125 10) :=
  Verified.batch (n := 99) (t := part283Word) (b := (above full 125 10)) (by decide +kernel)
theorem part768_ok : Verified part768 (above (below full 92 11) 117 10) :=
  Verified.batch (n := 97) (t := part768Word) (b := (above (below full 92 11) 117 10)) (by decide +kernel)
theorem part298_ok : Verified part298 (above (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) :=
  Verified.batch (n := 95) (t := part298Word) (b := (above (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23)) (by decide +kernel)
theorem part358_ok : Verified part358 (above (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) :=
  Verified.batch (n := 94) (t := part358Word) (b := (above (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9)) (by decide +kernel)
theorem part729_ok : Verified part729 (above (below (below (below (below (below full 112 11) 69 11) 104 10) 33 10) 138 10) 97 9) :=
  Verified.batch (n := 94) (t := part729Word) (b := (above (below (below (below (below (below full 112 11) 69 11) 104 10) 33 10) 138 10) 97 9)) (by decide +kernel)
theorem part818_ok : Verified part818 (above (below (below (above (above (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 17 23) 136 9) 113 22) 20 22) :=
  Verified.batch (n := 92) (t := part818Word) (b := (above (below (below (above (above (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 17 23) 136 9) 113 22) 20 22)) (by decide +kernel)
theorem part198_ok : Verified part198 (above full 117 11) :=
  Verified.batch (n := 87) (t := part198Word) (b := (above full 117 11)) (by decide +kernel)
theorem part805_ok : Verified part805 (above (below (below (above (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 136 9) 62 22) 20 22) :=
  Verified.batch (n := 87) (t := part805Word) (b := (above (below (below (above (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 136 9) 62 22) 20 22)) (by decide +kernel)
theorem part886_ok : Verified part886 (above (below (below (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 123 22) :=
  Verified.batch (n := 80) (t := part886Word) (b := (above (below (below (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 123 22)) (by decide +kernel)
theorem part361_ok : Verified part361 (above (below full 8 11) 139 12) :=
  Verified.batch (n := 77) (t := part361Word) (b := (above (below full 8 11) 139 12)) (by decide +kernel)
theorem part832_ok : Verified part832 (above (below (below (above (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 6 9) 62 22) 20 22) :=
  Verified.batch (n := 75) (t := part832Word) (b := (above (below (below (above (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 6 9) 62 22) 20 22)) (by decide +kernel)
theorem part319_ok : Verified part319 (above (below full 123 17) 123 9) :=
  Verified.batch (n := 75) (t := part319Word) (b := (above (below full 123 17) 123 9)) (by decide +kernel)
theorem part357_ok : Verified part357 (above (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) :=
  Verified.batch (n := 73) (t := part357Word) (b := (above (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9)) (by decide +kernel)
theorem part424_ok : Verified part424 (above (below (below (below (below (above (above (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 59 9) 141 22) 150 22) 152 22) 117 22) :=
  Verified.batch (n := 69) (t := part424Word) (b := (above (below (below (below (below (above (above (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 59 9) 141 22) 150 22) 152 22) 117 22)) (by decide +kernel)
theorem part767_ok : Verified part767 (above (below (below full 92 11) 117 10) 48 9) :=
  Verified.batch (n := 67) (t := part767Word) (b := (above (below (below full 92 11) 117 10) 48 9)) (by decide +kernel)
theorem part26_ok : Verified part26 (above full 87 10) :=
  Verified.batch (n := 67) (t := part26Word) (b := (above full 87 10)) (by decide +kernel)
theorem part471_ok : Verified part471 (above full 103 10) :=
  Verified.batch (n := 64) (t := part471Word) (b := (above full 103 10)) (by decide +kernel)
theorem part329_ok : Verified part329 (above (below full 87 11) 115 10) :=
  Verified.batch (n := 61) (t := part329Word) (b := (above (below full 87 11) 115 10)) (by decide +kernel)
theorem part20_ok : Verified part20 (above (below (below (below full 112 12) 138 11) 8 9) 69 9) :=
  Verified.batch (n := 61) (t := part20Word) (b := (above (below (below (below full 112 12) 138 11) 8 9) 69 9)) (by decide +kernel)
theorem part221_ok : Verified part221 (above full 37 9) :=
  Verified.batch (n := 60) (t := part221Word) (b := (above full 37 9)) (by decide +kernel)
theorem part490_ok : Verified part490 (above (above (below (below (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 54 22) 105 23) 45 8) :=
  Verified.batch (n := 60) (t := part490Word) (b := (above (above (below (below (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 54 22) 105 23) 45 8)) (by decide +kernel)
theorem part420_ok : Verified part420 (above (above (below (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 117 22) :=
  Verified.batch (n := 59) (t := part420Word) (b := (above (above (below (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 117 22)) (by decide +kernel)
theorem part18_ok : Verified part18 (above (below (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) 104 10) :=
  Verified.batch (n := 58) (t := part18Word) (b := (above (below (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) 104 10)) (by decide +kernel)
theorem part215_ok : Verified part215 (above (above (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) 145 21) :=
  Verified.batch (n := 55) (t := part215Word) (b := (above (above (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) 145 21)) (by decide +kernel)
theorem part650_ok : Verified part650 (above full 33 10) :=
  Verified.batch (n := 55) (t := part650Word) (b := (above full 33 10)) (by decide +kernel)
theorem part785_ok : Verified part785 (above (below (below (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 122 8) 20 22) :=
  Verified.batch (n := 54) (t := part785Word) (b := (above (below (below (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 122 8) 20 22)) (by decide +kernel)
theorem part220_ok : Verified part220 (above (below full 37 9) 104 9) :=
  Verified.batch (n := 52) (t := part220Word) (b := (above (below full 37 9) 104 9)) (by decide +kernel)
theorem part619_ok : Verified part619 (above (below full 137 13) 99 11) :=
  Verified.batch (n := 50) (t := part619Word) (b := (above (below full 137 13) 99 11)) (by decide +kernel)
theorem part359_ok : Verified part359 (above (below (below (below full 8 11) 139 12) 113 11) 117 10) :=
  Verified.batch (n := 49) (t := part359Word) (b := (above (below (below (below full 8 11) 139 12) 113 11) 117 10)) (by decide +kernel)
theorem part731_ok : Verified part731 (above (below (below (below full 112 11) 69 11) 104 10) 33 10) :=
  Verified.batch (n := 49) (t := part731Word) (b := (above (below (below (below full 112 11) 69 11) 104 10) 33 10)) (by decide +kernel)
theorem part25_ok : Verified part25 (above (below full 87 10) 73 10) :=
  Verified.batch (n := 43) (t := part25Word) (b := (above (below full 87 10) 73 10)) (by decide +kernel)
theorem part345_ok : Verified part345 (above (below full 108 11) 20 12) :=
  Verified.batch (n := 38) (t := part345Word) (b := (above (below full 108 11) 20 12)) (by decide +kernel)
theorem part19_ok : Verified part19 (above (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) :=
  Verified.batch (n := 38) (t := part19Word) (b := (above (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9)) (by decide +kernel)
theorem part711_ok : Verified part711 (above (below full 117 13) 48 12) :=
  Verified.batch (n := 35) (t := part711Word) (b := (above (below full 117 13) 48 12)) (by decide +kernel)
theorem part891_ok : Verified part891 (above (below (below (below (above (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 92 23) 117 23) 123 22) 108 22) :=
  Verified.batch (n := 33) (t := part891Word) (b := (above (below (below (below (above (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 92 23) 117 23) 123 22) 108 22)) (by decide +kernel)
theorem part355_ok : Verified part355 (above (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) :=
  Verified.batch (n := 31) (t := part355Word) (b := (above (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8)) (by decide +kernel)
theorem part612_ok : Verified part612 (above (below (below full 74 12) 132 10) 92 10) :=
  Verified.batch (n := 31) (t := part612Word) (b := (above (below (below full 74 12) 132 10) 92 10)) (by decide +kernel)
theorem part734_ok : Verified part734 (above full 112 11) :=
  Verified.batch (n := 31) (t := part734Word) (b := (above full 112 11)) (by decide +kernel)
theorem part640_ok : Verified part640 (above (below (below full 20 11) 49 10) 81 9) :=
  Verified.batch (n := 30) (t := part640Word) (b := (above (below (below full 20 11) 49 10) 81 9)) (by decide +kernel)
theorem part211_ok : Verified part211 (below (above (below (above (below (above (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) 145 21) 10 8) 97 21) 79 11) 40 11) :=
  Verified.batch (n := 27) (t := part211Word) (b := (below (above (below (above (below (above (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) 145 21) 10 8) 97 21) 79 11) 40 11)) (by decide +kernel)
theorem part656_ok : Verified part656 (above (below (below (below (above (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9) 60 22) 7 8) 10 22) :=
  Verified.batch (n := 27) (t := part656Word) (b := (above (below (below (below (above (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9) 60 22) 7 8) 10 22)) (by decide +kernel)
theorem part629_ok : Verified part629 (above full 17 10) :=
  Verified.batch (n := 25) (t := part629Word) (b := (above full 17 10)) (by decide +kernel)
theorem part908_ok : Verified part908 (above (below (below (above (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 92 23) 108 22) :=
  Verified.batch (n := 24) (t := part908Word) (b := (above (below (below (above (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 92 23) 108 22)) (by decide +kernel)
theorem part745_ok : Verified part745 (above full 123 11) :=
  Verified.batch (n := 24) (t := part745Word) (b := (above full 123 11)) (by decide +kernel)
theorem part698_ok : Verified part698 (above (below (below (below full 117 14) 23 8) 37 8) 5 21) :=
  Verified.batch (n := 23) (t := part698Word) (b := (above (below (below (below full 117 14) 23 8) 37 8) 5 21)) (by decide +kernel)
theorem part362_ok : Verified part362 (above full 8 11) :=
  Verified.batch (n := 23) (t := part362Word) (b := (above full 8 11)) (by decide +kernel)
theorem part327_ok : Verified part327 (above (below (below (below full 87 11) 115 10) 136 9) 131 10) :=
  Verified.batch (n := 23) (t := part327Word) (b := (above (below (below (below full 87 11) 115 10) 136 9) 131 10)) (by decide +kernel)
theorem part695_ok : Verified part695 (above (below (below (below (below (below (below full 117 14) 23 8) 37 8) 5 21) 112 8) 104 8) 97 21) :=
  Verified.batch (n := 22) (t := part695Word) (b := (above (below (below (below (below (below (below full 117 14) 23 8) 37 8) 5 21) 112 8) 104 8) 97 21)) (by decide +kernel)
theorem part43_ok : Verified part43 (above (above (below full 17 12) 21 22) 33 10) :=
  Verified.batch (n := 21) (t := part43Word) (b := (above (above (below full 17 12) 21 22) 33 10)) (by decide +kernel)
theorem part625_ok : Verified part625 (above (below (below (below (below full 17 10) 133 9) 103 8) 60 23) 49 23) :=
  Verified.batch (n := 21) (t := part625Word) (b := (above (below (below (below (below full 17 10) 133 9) 103 8) 60 23) 49 23)) (by decide +kernel)
theorem part674_ok : Verified part674 (above full 122 12) :=
  Verified.batch (n := 20) (t := part674Word) (b := (above full 122 12)) (by decide +kernel)
theorem part769_ok : Verified part769 (above full 92 11) :=
  Verified.batch (n := 20) (t := part769Word) (b := (above full 92 11)) (by decide +kernel)
theorem part794_ok : Verified part794 (above (below (below (below (below (above (above (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 17 23) 122 8) 93 22) 39 22) 81 22) 20 22) :=
  Verified.batch (n := 20) (t := part794Word) (b := (above (below (below (below (below (above (above (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 17 23) 122 8) 93 22) 39 22) 81 22) 20 22)) (by decide +kernel)
theorem part202_ok : Verified part202 (above (below (below (below full 59 9) 37 10) 117 9) 8 22) :=
  Verified.batch (n := 17) (t := part202Word) (b := (above (below (below (below full 59 9) 37 10) 117 9) 8 22)) (by decide +kernel)
theorem part217_ok : Verified part217 (above (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) :=
  Verified.batch (n := 16) (t := part217Word) (b := (above (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21)) (by decide +kernel)
theorem part330_ok : Verified part330 (above full 87 11) :=
  Verified.batch (n := 15) (t := part330Word) (b := (above full 87 11)) (by decide +kernel)
theorem part351_ok : Verified part351 (above (below (below (below (below (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) 116 23) 52 22) 23 23) 145 23) :=
  Verified.batch (n := 14) (t := part351Word) (b := (above (below (below (below (below (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) 116 23) 52 22) 23 23) 145 23)) (by decide +kernel)
theorem part900_ok : Verified part900 (above (below (below (below (below (below (below (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 114 22) 4 22) 20 22) 151 22) 38 22) 108 21) :=
  Verified.batch (n := 14) (t := part900Word) (b := (above (below (below (below (below (below (below (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 114 22) 4 22) 20 22) 151 22) 38 22) 108 21)) (by decide +kernel)
theorem part728_ok : Verified part728 (above (below (below (below (below (below (below full 112 11) 69 11) 104 10) 33 10) 138 10) 97 9) 23 22) :=
  Verified.batch (n := 14) (t := part728Word) (b := (above (below (below (below (below (below (below full 112 11) 69 11) 104 10) 33 10) 138 10) 97 9) 23 22)) (by decide +kernel)
theorem part31_ok : Verified part31 (above (below (below (below (below full 17 12) 21 22) 19 22) 48 22) 33 10) :=
  Verified.batch (n := 14) (t := part31Word) (b := (above (below (below (below (below full 17 12) 21 22) 19 22) 48 22) 33 10)) (by decide +kernel)
theorem part304_ok : Verified part304 (above full 121 22) :=
  Verified.batch (n := 13) (t := part304Word) (b := (above full 121 22)) (by decide +kernel)
theorem part607_ok : Verified part607 (above (below (below (below (below (below (below (below full 74 12) 132 10) 92 10) 10 8) 82 8) 48 15) 141 9) 29 23) :=
  Verified.batch (n := 12) (t := part607Word) (b := (above (below (below (below (below (below (below (below full 74 12) 132 10) 92 10) 10 8) 82 8) 48 15) 141 9) 29 23)) (by decide +kernel)
theorem part204_ok : Verified part204 (above (below full 59 9) 37 10) :=
  Verified.batch (n := 12) (t := part204Word) (b := (above (below full 59 9) 37 10)) (by decide +kernel)
theorem part710_ok : Verified part710 (above (below (below full 117 13) 48 12) 9 10) :=
  Verified.batch (n := 10) (t := part710Word) (b := (above (below (below full 117 13) 48 12) 9 10)) (by decide +kernel)
theorem part730_ok : Verified part730 (above (below (below (below (below full 112 11) 69 11) 104 10) 33 10) 138 10) :=
  Verified.batch (n := 10) (t := part730Word) (b := (above (below (below (below (below full 112 11) 69 11) 104 10) 33 10) 138 10)) (by decide +kernel)
theorem part626_ok : Verified part626 (above (below (below (below full 17 10) 133 9) 103 8) 60 23) :=
  Verified.batch (n := 10) (t := part626Word) (b := (above (below (below (below full 17 10) 133 9) 103 8) 60 23)) (by decide +kernel)
theorem part923_ok : Verified part923 (above (below full 126 9) 18 21) :=
  Verified.batch (n := 9) (t := part923Word) (b := (above (below full 126 9) 18 21)) (by decide +kernel)
theorem part706_ok : Verified part706 (above (below (below (below (below (below (below full 117 13) 48 12) 9 10) 142 10) 92 9) 133 8) 6 23) :=
  Verified.batch (n := 9) (t := part706Word) (b := (above (below (below (below (below (below (below full 117 13) 48 12) 9 10) 142 10) 92 9) 133 8) 6 23)) (by decide +kernel)
theorem part709_ok : Verified part709 (above (below (below (below full 117 13) 48 12) 9 10) 142 10) :=
  Verified.batch (n := 9) (t := part709Word) (b := (above (below (below (below full 117 13) 48 12) 9 10) 142 10)) (by decide +kernel)
theorem part63_ok : Verified part63 (above (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) :=
  Verified.batch (n := 9) (t := part63Word) (b := (above (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10)) (by decide +kernel)
theorem part733_ok : Verified part733 (above (below full 112 11) 69 11) :=
  Verified.batch (n := 9) (t := part733Word) (b := (above (below full 112 11) 69 11)) (by decide +kernel)
theorem part14_ok : Verified part14 (above (below (below (below (below (below (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) 104 10) 117 9) 33 8) 59 8) 115 23) :=
  Verified.batch (n := 9) (t := part14Word) (b := (above (below (below (below (below (below (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) 104 10) 117 9) 33 8) 59 8) 115 23)) (by decide +kernel)
theorem part287_ok : Verified part287 (above (below (below full 8 22) 148 21) 5 22) :=
  Verified.batch (n := 8) (t := part287Word) (b := (above (below (below full 8 22) 148 21) 5 22)) (by decide +kernel)
theorem part680_ok : Verified part680 (above (below (below (below (below (below (below full 7 9) 88 8) 141 9) 67 24) 129 8) 95 24) 9 23) :=
  Verified.batch (n := 7) (t := part680Word) (b := (above (below (below (below (below (below (below full 7 9) 88 8) 141 9) 67 24) 129 8) 95 24) 9 23)) (by decide +kernel)
theorem part44_ok : Verified part44 (above full 17 12) :=
  Verified.batch (n := 7) (t := part44Word) (b := (above full 17 12)) (by decide +kernel)
theorem part9_ok : Verified part9 (above (below full 75 22) 87 11) :=
  Verified.batch (n := 7) (t := part9Word) (b := (above (below full 75 22) 87 11)) (by decide +kernel)
theorem part13_ok : Verified part13 (above (below (below (below (below (below (below (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) 104 10) 117 9) 33 8) 59 8) 115 23) 23 23) :=
  Verified.batch (n := 7) (t := part13Word) (b := (above (below (below (below (below (below (below (below (below (below (below full 112 12) 138 11) 8 9) 69 9) 97 9) 104 10) 117 9) 33 8) 59 8) 115 23) 23 23)) (by decide +kernel)
theorem part219_ok : Verified part219 (above (below (below full 37 9) 104 9) 6 21) :=
  Verified.batch (n := 7) (t := part219Word) (b := (above (below (below full 37 9) 104 9) 6 21)) (by decide +kernel)
theorem part296_ok : Verified part296 (above (below (below (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) 53 22) 52 22) :=
  Verified.batch (n := 7) (t := part296Word) (b := (above (below (below (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) 53 22) 52 22)) (by decide +kernel)
theorem part469_ok : Verified part469 (above (below (below full 103 10) 94 9) 135 23) :=
  Verified.batch (n := 6) (t := part469Word) (b := (above (below (below full 103 10) 94 9) 135 23)) (by decide +kernel)
theorem part677_ok : Verified part677 (above (below (below (below (below (below (below (below (below (below full 7 9) 88 8) 141 9) 67 24) 129 8) 95 24) 9 23) 97 24) 121 22) 144 24) :=
  Verified.batch (n := 6) (t := part677Word) (b := (above (below (below (below (below (below (below (below (below (below full 7 9) 88 8) 141 9) 67 24) 129 8) 95 24) 9 23) 97 24) 121 22) 144 24)) (by decide +kernel)
theorem part35_ok : Verified part35 (above (below (below (below (above (below (below full 17 12) 21 22) 19 22) 48 22) 150 23) 54 23) 33 10) :=
  Verified.batch (n := 6) (t := part35Word) (b := (above (below (below (below (above (below (below full 17 12) 21 22) 19 22) 48 22) 150 23) 54 23) 33 10)) (by decide +kernel)
theorem part72_ok : Verified part72 (above (below full 138 22) 117 13) :=
  Verified.batch (n := 6) (t := part72Word) (b := (above (below full 138 22) 117 13)) (by decide +kernel)
theorem part201_ok : Verified part201 (above (below (below (below (below full 59 9) 37 10) 117 9) 8 22) 73 21) :=
  Verified.batch (n := 6) (t := part201Word) (b := (above (below (below (below (below full 59 9) 37 10) 117 9) 8 22) 73 21)) (by decide +kernel)
theorem part658_ok : Verified part658 (above (below (above (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9) 60 22) :=
  Verified.batch (n := 6) (t := part658Word) (b := (above (below (above (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9) 60 22)) (by decide +kernel)
theorem part679_ok : Verified part679 (above (below (below (below (below (below (below (below full 7 9) 88 8) 141 9) 67 24) 129 8) 95 24) 9 23) 97 24) :=
  Verified.batch (n := 5) (t := part679Word) (b := (above (below (below (below (below (below (below (below full 7 9) 88 8) 141 9) 67 24) 129 8) 95 24) 9 23) 97 24)) (by decide +kernel)
theorem part704_ok : Verified part704 (above (below (below (below (below (below (below (below (below full 117 13) 48 12) 9 10) 142 10) 92 9) 133 8) 6 23) 60 7) 129 23) :=
  Verified.batch (n := 5) (t := part704Word) (b := (above (below (below (below (below (below (below (below (below full 117 13) 48 12) 9 10) 142 10) 92 9) 133 8) 6 23) 60 7) 129 23)) (by decide +kernel)
theorem part613_ok : Verified part613 (above (below full 74 12) 132 10) :=
  Verified.batch (n := 5) (t := part613Word) (b := (above (below full 74 12) 132 10)) (by decide +kernel)
theorem part614_ok : Verified part614 (above full 74 12) :=
  Verified.batch (n := 5) (t := part614Word) (b := (above full 74 12)) (by decide +kernel)
theorem part642_ok : Verified part642 (above full 20 11) :=
  Verified.batch (n := 5) (t := part642Word) (b := (above full 20 11)) (by decide +kernel)
theorem part648_ok : Verified part648 (above (below (below full 33 10) 69 18) 138 10) :=
  Verified.batch (n := 5) (t := part648Word) (b := (above (below (below full 33 10) 69 18) 138 10)) (by decide +kernel)
theorem part295_ok : Verified part295 (above (above (below (below (below (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) 53 22) 52 22) 60 8) 41 24) :=
  Verified.batch (n := 5) (t := part295Word) (b := (above (above (below (below (below (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) 53 22) 52 22) 60 8) 41 24)) (by decide +kernel)
theorem part678_ok : Verified part678 (above (below (below (below (below (below (below (below (below full 7 9) 88 8) 141 9) 67 24) 129 8) 95 24) 9 23) 97 24) 121 22) :=
  Verified.batch (n := 4) (t := part678Word) (b := (above (below (below (below (below (below (below (below (below full 7 9) 88 8) 141 9) 67 24) 129 8) 95 24) 9 23) 97 24) 121 22)) (by decide +kernel)
theorem part683_ok : Verified part683 (above (below (below (below full 7 9) 88 8) 141 9) 67 24) :=
  Verified.batch (n := 4) (t := part683Word) (b := (above (below (below (below full 7 9) 88 8) 141 9) 67 24)) (by decide +kernel)
theorem part687_ok : Verified part687 (above (below (above (below (below full 7 9) 88 8) 141 9) 129 8) 67 24) :=
  Verified.batch (n := 4) (t := part687Word) (b := (above (below (above (below (below full 7 9) 88 8) 141 9) 129 8) 67 24)) (by decide +kernel)
theorem part354_ok : Verified part354 (above (below (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) 116 23) :=
  Verified.batch (n := 4) (t := part354Word) (b := (above (below (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) 116 23)) (by decide +kernel)
theorem part77_ok : Verified part77 (above (below (below (above (below (below (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) 112 23) 73 8) 121 23) 125 10) :=
  Verified.batch (n := 4) (t := part77Word) (b := (above (below (below (above (below (below (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) 112 23) 73 8) 121 23) 125 10)) (by decide +kernel)
theorem part722_ok : Verified part722 (above full 49 22) :=
  Verified.batch (n := 4) (t := part722Word) (b := (above full 49 22)) (by decide +kernel)
theorem part214_ok : Verified part214 (above (above (below (above (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) 145 21) 10 8) 97 21) :=
  Verified.batch (n := 4) (t := part214Word) (b := (above (above (below (above (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) 145 21) 10 8) 97 21)) (by decide +kernel)
theorem part686_ok : Verified part686 (above (below (below (above (below (below full 7 9) 88 8) 141 9) 129 8) 67 24) 121 22) :=
  Verified.batch (n := 3) (t := part686Word) (b := (above (below (below (above (below (below full 7 9) 88 8) 141 9) 129 8) 67 24) 121 22)) (by decide +kernel)
theorem part701_ok : Verified part701 (above full 117 14) :=
  Verified.batch (n := 3) (t := part701Word) (b := (above full 117 14)) (by decide +kernel)
theorem part851_ok : Verified part851 (above (below (above (below full 87 9) 75 22) 38 23) 115 13) :=
  Verified.batch (n := 3) (t := part851Word) (b := (above (below (above (below full 87 9) 75 22) 38 23) 115 13)) (by decide +kernel)
theorem part352_ok : Verified part352 (above (below (below (below (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) 116 23) 52 22) 23 23) :=
  Verified.batch (n := 3) (t := part352Word) (b := (above (below (below (below (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) 116 23) 52 22) 23 23)) (by decide +kernel)
theorem part360_ok : Verified part360 (above (below (below full 8 11) 139 12) 113 11) :=
  Verified.batch (n := 3) (t := part360Word) (b := (above (below (below full 8 11) 139 12) 113 11)) (by decide +kernel)
theorem part601_ok : Verified part601 (above full 20 12) :=
  Verified.batch (n := 3) (t := part601Word) (b := (above full 20 12)) (by decide +kernel)
theorem part22_ok : Verified part22 (above (below full 112 12) 138 11) :=
  Verified.batch (n := 3) (t := part22Word) (b := (above (below full 112 12) 138 11)) (by decide +kernel)
theorem part23_ok : Verified part23 (above full 112 12) :=
  Verified.batch (n := 3) (t := part23Word) (b := (above full 112 12)) (by decide +kernel)
theorem part624_ok : Verified part624 (above (below (below (below (below (below full 17 10) 133 9) 103 8) 60 23) 49 23) 37 23) :=
  Verified.batch (n := 3) (t := part624Word) (b := (above (below (below (below (below (below full 17 10) 133 9) 103 8) 60 23) 49 23) 37 23)) (by decide +kernel)
theorem part809_ok : Verified part809 (above (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) :=
  Verified.batch (n := 3) (t := part809Word) (b := (above (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13)) (by decide +kernel)
theorem part297_ok : Verified part297 (above (below (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) 53 22) :=
  Verified.batch (n := 3) (t := part297Word) (b := (above (below (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) 53 22)) (by decide +kernel)
theorem part299_ok : Verified part299 (above (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) :=
  Verified.batch (n := 3) (t := part299Word) (b := (above (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24)) (by decide +kernel)
theorem part919_ok : Verified part919 (above (below (below (above (below (below (below full 126 9) 18 21) 92 8) 11 8) 142 8) 135 22) 5 24) :=
  Verified.batch (n := 2) (t := part919Word) (b := (above (below (below (above (below (below (below full 126 9) 18 21) 92 8) 11 8) 142 8) 135 22) 5 24)) (by decide +kernel)
theorem part920_ok : Verified part920 (above (below (above (below (below (below full 126 9) 18 21) 92 8) 11 8) 142 8) 135 22) :=
  Verified.batch (n := 2) (t := part920Word) (b := (above (below (above (below (below (below full 126 9) 18 21) 92 8) 11 8) 142 8) 135 22)) (by decide +kernel)
theorem part681_ok : Verified part681 (above (below (below (below (below (below full 7 9) 88 8) 141 9) 67 24) 129 8) 95 24) :=
  Verified.batch (n := 2) (t := part681Word) (b := (above (below (below (below (below (below full 7 9) 88 8) 141 9) 67 24) 129 8) 95 24)) (by decide +kernel)
theorem part712_ok : Verified part712 (above full 117 13) :=
  Verified.batch (n := 2) (t := part712Word) (b := (above full 117 13)) (by decide +kernel)
theorem part835_ok : Verified part835 (above (above (below (below full 87 9) 75 22) 4 23) 115 14) :=
  Verified.batch (n := 2) (t := part835Word) (b := (above (above (below (below full 87 9) 75 22) 4 23) 115 14)) (by decide +kernel)
theorem part350_ok : Verified part350 (above (above (below (below (below (below (below (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) 116 23) 52 22) 23 23) 145 23) 55 8) 136 22) :=
  Verified.batch (n := 2) (t := part350Word) (b := (above (above (below (below (below (below (below (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) 116 23) 52 22) 23 23) 145 23) 55 8) 136 22)) (by decide +kernel)
theorem part353_ok : Verified part353 (above (below (below (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) 116 23) 52 22) :=
  Verified.batch (n := 2) (t := part353Word) (b := (above (below (below (below (below (below (below (below (below (below full 8 11) 139 12) 113 11) 117 10) 33 9) 60 9) 105 9) 69 8) 116 23) 52 22)) (by decide +kernel)
theorem part620_ok : Verified part620 (above full 137 13) :=
  Verified.batch (n := 2) (t := part620Word) (b := (above full 137 13)) (by decide +kernel)
theorem part85_ok : Verified part85 (above (above full 138 22) 117 16) :=
  Verified.batch (n := 2) (t := part85Word) (b := (above (above full 138 22) 117 16)) (by decide +kernel)
theorem part726_ok : Verified part726 (above (below (below (below (below (below (below (below (below full 112 11) 69 11) 104 10) 33 10) 138 10) 97 9) 23 22) 8 9) 135 24) :=
  Verified.batch (n := 2) (t := part726Word) (b := (above (below (below (below (below (below (below (below (below full 112 11) 69 11) 104 10) 33 10) 138 10) 97 9) 23 22) 8 9) 135 24)) (by decide +kernel)
theorem part210_ok : Verified part210 (below (below (above (below (above (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) 145 21) 10 8) 97 21) 79 11) :=
  Verified.batch (n := 2) (t := part210Word) (b := (below (below (above (below (above (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) 145 21) 10 8) 97 21) 79 11)) (by decide +kernel)
theorem part655_ok : Verified part655 (above (below (below (below (below (above (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9) 60 22) 7 8) 10 22) 129 23) :=
  Verified.batch (n := 2) (t := part655Word) (b := (above (below (below (below (below (above (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9) 60 22) 7 8) 10 22) 129 23)) (by decide +kernel)
theorem part288_ok : Verified part288 (above (below full 8 22) 148 21) :=
  Verified.batch (n := 2) (t := part288Word) (b := (above (below full 8 22) 148 21)) (by decide +kernel)
theorem part574_ok : Verified part574 (above (below (below (below full 149 9) 9 9) 144 8) 115 22) :=
  Verified.batch (n := 2) (t := part574Word) (b := (above (below (below (below full 149 9) 9 9) 144 8) 115 22)) (by decide +kernel)
theorem part694_ok : Verified part694 (above (below (below (below (below (below (below (below full 117 14) 23 8) 37 8) 5 21) 112 8) 104 8) 97 21) 73 21) :=
  Verified.batch (n := 1) (t := part694Word) (b := (above (below (below (below (below (below (below (below full 117 14) 23 8) 37 8) 5 21) 112 8) 104 8) 97 21) 73 21)) (by decide +kernel)
theorem part609_ok : Verified part609 (above (below (below (below (below (below full 74 12) 132 10) 92 10) 10 8) 82 8) 48 15) :=
  Verified.batch (n := 1) (t := part609Word) (b := (above (below (below (below (below (below full 74 12) 132 10) 92 10) 10 8) 82 8) 48 15)) (by decide +kernel)
theorem part320_ok : Verified part320 (above full 123 17) :=
  Verified.batch (n := 1) (t := part320Word) (b := (above full 123 17)) (by decide +kernel)
theorem part53_ok : Verified part53 (above full 131 17) :=
  Verified.batch (n := 1) (t := part53Word) (b := (above full 131 17)) (by decide +kernel)
theorem part649_ok : Verified part649 (above (below full 33 10) 69 18) :=
  Verified.batch (n := 1) (t := part649Word) (b := (above (below full 33 10) 69 18)) (by decide +kernel)

end
end Thomson18.Strong
