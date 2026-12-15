module

public import Defect.LargeStart

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace Spectrum.Records.Large
open Arithmetic (Order Tests Residue certifyOrder)
theorem prime_68771 : Prime 68771 := lucas (a:=10) (k:=68770) (by decide) rfl ord_10_68771_68770

theorem test_80_68771 : Case 720719999 Allowed 68771 80 131 := by
  exact composite_q (nonprime (a:=47) (b:=223) (by decide) (by decide) rfl)

theorem node_80_9009000_1 : Node 720719999 26847 Allowed 80 9009000 1 :=
  leaf (split_factor (a:=68771) (b:=131) (major (b:=131) prime_68771 rfl test_80_68771) (tiny (r:=131) (by decide) (by decide)))
theorem node_80_693000_13 : Node 720719999 26847 Allowed 80 693000 13 :=
  fork (r:=13) (m:=1) (a:=80) (b:=693000) Spectrum.Records.prime_13 node_1040_693000_1 node_80_9009000_1
theorem node_80_63000_143 : Node 720719999 26847 Allowed 80 63000 143 :=
  fork (r:=11) (m:=13) (a:=80) (b:=63000) Spectrum.Records.prime_11 node_880_63000_13 node_80_693000_13
theorem node_80_9000_1001 : Node 720719999 26847 Allowed 80 9000 1001 :=
  fork (r:=7) (m:=143) (a:=80) (b:=9000) Spectrum.Records.prime_7 node_560_9000_143 node_80_63000_143
theorem node_80_1800_5005 : Node 720719999 26847 Allowed 80 1800 5005 :=
  fork (r:=5) (m:=1001) (a:=80) (b:=1800) five_prime node_400_1800_1001 node_80_9000_1001
theorem node_80_360_25025 : Node 720719999 26847 Allowed 80 360 25025 :=
  fork (r:=5) (m:=5005) (a:=80) (b:=360) five_prime node_400_360_5005 node_80_1800_5005
theorem node_80_72_125125 : Node 720719999 26847 Allowed 80 72 125125 :=
  fork (r:=5) (m:=25025) (a:=80) (b:=72) five_prime node_400_72_25025 node_80_360_25025
theorem node_16016_45000_1 : Node 720719999 26847 Allowed 16016 45000 1 :=
  leaf (split_factor (a:=11) (b:=4091) (tiny (r:=11) (by decide) (by decide)) (tiny (r:=4091) (by decide) (by decide)))
theorem node_1232_585000_1 : Node 720719999 26847 Allowed 1232 585000 1 :=
  leaf (split_factor (a:=3503) (b:=167) (tiny (r:=3503) (by decide) (by decide)) (tiny (r:=167) (by decide) (by decide)))
theorem node_1232_45000_13 : Node 720719999 26847 Allowed 1232 45000 13 :=
  fork (r:=13) (m:=1) (a:=1232) (b:=45000) Spectrum.Records.prime_13 node_16016_45000_1 node_1232_585000_1
theorem node_1456_495000_1 : Node 720719999 26847 Allowed 1456 495000 1 :=
  leaf (split_factor (a:=4901) (b:=101) (tiny (r:=4901) (by decide) (by decide)) (tiny (r:=101) (by decide) (by decide)))
theorem test_112_6435001 : Case 720719999 Allowed 6435001 112 1 := by
  exact fun _ => ⟨11,by decide,rfl⟩

theorem node_112_6435000_1 : Node 720719999 26847 Allowed 112 6435000 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_6435001 rfl test_112_6435001)
theorem node_112_495000_13 : Node 720719999 26847 Allowed 112 495000 13 :=
  fork (r:=13) (m:=1) (a:=112) (b:=495000) Spectrum.Records.prime_13 node_1456_495000_1 node_112_6435000_1
theorem node_112_45000_143 : Node 720719999 26847 Allowed 112 45000 143 :=
  fork (r:=11) (m:=13) (a:=112) (b:=45000) Spectrum.Records.prime_11 node_1232_45000_13 node_112_495000_13
theorem node_2288_315000_1 : Node 720719999 26847 Allowed 2288 315000 1 :=
  leaf (split_factor (a:=1121) (b:=281) (tiny (r:=1121) (by decide) (by decide)) (tiny (r:=281) (by decide) (by decide)))
theorem ord_29_4095001_4095000 : Order 29 4095001 4095000 := by
  have h0 := Residue.one 29 4095001
  have h1 : Residue 29 4095001 1 29 := h0.bit (t:=0) rfl
  have h3 : Residue 29 4095001 3 24389 := h1.bit (t:=0) rfl
  have h7 : Residue 29 4095001 7 1732097 := h3.bit (t:=4212) rfl
  have h15 : Residue 29 4095001 15 1103312 := h7.bit (t:=21246549) rfl
  have h31 : Residue 29 4095001 31 105313 := h15.bit (t:=8620663) rfl
  have h62 : Residue 29 4095001 62 1565261 := h31.sq (t:=2708) rfl
  have h124 : Residue 29 4095001 124 2899821 := h62.sq (t:=598300) rfl
  have h249 : Residue 29 4095001 249 3728559 := h124.bit (t:=59550630) rfl
  have h499 : Residue 29 4095001 499 4000614 := h249.bit (t:=98452335) rfl
  have h999 : Residue 29 4095001 999 559210 := h499.bit (t:=113343674) rfl
  have h1999 : Residue 29 4095001 1999 2444308 := h999.bit (t:=2214592) rfl
  have h3999 : Residue 29 4095001 3999 3495808 := h1999.bit (t:=42311248) rfl
  have h7998 : Residue 29 4095001 7998 3038574 := h3999.sq (t:=2984290) rfl
  have h15996 : Residue 29 4095001 15996 2813793 := h7998.sq (t:=2254683) rfl
  have h31992 : Residue 29 4095001 31992 503411 := h15996.sq (t:=1933438) rfl
  have h63984 : Residue 29 4095001 63984 3498036 := h31992.sq (t:=61885) rfl
  have h127968 : Residue 29 4095001 127968 3844201 := h63984.sq (t:=2988095) rfl
  have h255937 : Residue 29 4095001 255937 364550 := h127968.bit (t:=104654079) rfl
  have h511875 : Residue 29 4095001 511875 2371352 := h255937.bit (t:=941148) rfl
  have h1023750 : Residue 29 4095001 1023750 1699691 := h511875.sq (t:=1373213) rfl
  have h2047500 : Residue 29 4095001 2047500 4095000 := h1023750.sq (t:=705481) rfl
  have h4095000 : Residue 29 4095001 4095000 1 := h2047500.sq (t:=4094999) rfl
  have f2 : Tests 29 4095001 4095000 2 := Tests.leaf primeTwo.arith (t:=2047500) rfl
    (h2047500.miss (by decide) (by decide) (by decide))
  have h2 : Residue 29 4095001 2 841 := h1.sq (t:=0) rfl
  have h5 : Residue 29 4095001 5 36144 := h2.bit (t:=5) rfl
  have h10 : Residue 29 4095001 10 83417 := h5.sq (t:=319) rfl
  have h20 : Residue 29 4095001 20 989190 := h10.sq (t:=1699) rfl
  have h41 : Residue 29 4095001 41 1117376 := h20.bit (t:=6929524) rfl
  have h83 : Residue 29 4095001 83 994064 := h41.bit (t:=8841840) rfl
  have h166 : Residue 29 4095001 166 2639787 := h83.sq (t:=241309) rfl
  have h333 : Residue 29 4095001 333 1736315 := h166.bit (t:=49349386) rfl
  have h666 : Residue 29 4095001 666 903013 := h333.sq (t:=736212) rfl
  have h1333 : Residue 29 4095001 1333 362167 := h666.bit (t:=5774734) rfl
  have h2666 : Residue 29 4095001 2666 2053859 := h1333.sq (t:=32030) rfl
  have h5332 : Residue 29 4095001 5332 2551763 := h2666.sq (t:=1030118) rfl
  have h10664 : Residue 29 4095001 10664 558061 := h5332.sq (t:=1590108) rfl
  have h21328 : Residue 29 4095001 21328 3158670 := h10664.sq (t:=76051) rfl
  have h42656 : Residue 29 4095001 42656 597467 := h21328.sq (t:=2436433) rfl
  have h85312 : Residue 29 4095001 85312 1483918 := h42656.sq (t:=87171) rfl
  have h170625 : Residue 29 4095001 170625 3416772 := h85312.bit (t:=15594224) rfl
  have h341250 : Residue 29 4095001 341250 3114111 := h170625.sq (t:=2850873) rfl
  have h682500 : Residue 29 4095001 682500 137144 := h341250.sq (t:=2368177) rfl
  have h1365000 : Residue 29 4095001 1365000 137143 := h682500.sq (t:=4593) rfl
  have f3 : Tests 29 4095001 4095000 3 := Tests.leaf primeThree.arith (t:=1365000) rfl
    (h1365000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 29 4095001 6 1048176 := h3.sq (t:=145) rfl
  have h12 : Residue 29 4095001 12 538680 := h6.sq (t:=268296) rfl
  have h24 : Residue 29 4095001 24 276539 := h12.sq (t:=70861) rfl
  have h49 : Residue 29 4095001 49 2855537 := h24.bit (t:=541572) rfl
  have h99 : Residue 29 4095001 99 992012 := h49.bit (t:=57745689) rfl
  have h199 : Residue 29 4095001 199 1257058 := h99.bit (t:=6969118) rfl
  have h399 : Residue 29 4095001 399 414924 := h199.bit (t:=11190632) rfl
  have h799 : Residue 29 4095001 799 1013287 := h399.bit (t:=1219217) rfl
  have h1599 : Residue 29 4095001 1599 2050454 := h799.bit (t:=7271247) rfl
  have h3199 : Residue 29 4095001 3199 2152894 := h1599.bit (t:=29774470) rfl
  have h6398 : Residue 29 4095001 6398 1123380 := h3199.sq (t:=1131856) rfl
  have h12796 : Residue 29 4095001 12796 1596224 := h6398.sq (t:=308176) rfl
  have h25593 : Residue 29 4095001 25593 3298153 := h12796.bit (t:=18043951) rfl
  have h51187 : Residue 29 4095001 51187 3371306 := h25593.bit (t:=77034555) rfl
  have h102375 : Residue 29 4095001 102375 1853740 := h51187.bit (t:=80489704) rfl
  have h204750 : Residue 29 4095001 204750 3233443 := h102375.sq (t:=839157) rfl
  have h409500 : Residue 29 4095001 409500 1831099 := h204750.sq (t:=2553150) rfl
  have h819000 : Residue 29 4095001 819000 2249017 := h409500.sq (t:=818784) rfl
  have f5 : Tests 29 4095001 4095000 5 := Tests.leaf five_prime.arith (t:=819000) rfl
    (h819000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 29 4095001 4 707281 := h2.sq (t:=0) rfl
  have h8 : Residue 29 4095001 8 1090801 := h4.sq (t:=122160) rfl
  have h17 : Residue 29 4095001 17 2415166 := h8.bit (t:=8426263) rfl
  have h35 : Residue 29 4095001 35 1910764 := h17.bit (t:=41308360) rfl
  have h71 : Residue 29 4095001 71 1421378 := h35.bit (t:=25855806) rfl
  have h142 : Residue 29 4095001 142 1630523 := h71.sq (t:=493361) rfl
  have h285 : Residue 29 4095001 285 3744617 := h142.bit (t:=18827724) rfl
  have h571 : Residue 29 4095001 571 3231799 := h285.bit (t:=99302182) rfl
  have h1142 : Residue 29 4095001 1142 3595847 := h571.sq (t:=2550554) rfl
  have h2285 : Residue 29 4095001 2285 816299 := h1142.bit (t:=91568562) rfl
  have h4570 : Residue 29 4095001 4570 1399680 := h2285.sq (t:=162721) rfl
  have h9140 : Residue 29 4095001 9140 2388987 := h4570.sq (t:=478413) rfl
  have h18281 : Residue 29 4095001 18281 2161205 := h9140.bit (t:=40417696) rfl
  have h36562 : Residue 29 4095001 36562 3866414 := h18281.sq (t:=1140611) rfl
  have h73125 : Residue 29 4095001 73125 2500463 := h36562.bit (t:=105867021) rfl
  have h146250 : Residue 29 4095001 146250 2167553 := h73125.sq (t:=1526816) rfl
  have h292500 : Residue 29 4095001 292500 1270487 := h146250.sq (t:=1147322) rfl
  have h585000 : Residue 29 4095001 585000 2482997 := h292500.sq (t:=394172) rfl
  have f7 : Tests 29 4095001 4095000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=585000) rfl
    (h585000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 29 4095001 9 2968222 := h4.bit (t:=3542647) rfl
  have h19 : Residue 29 4095001 19 34110 := h9.bit (t:=62393126) rfl
  have h38 : Residue 29 4095001 38 511816 := h19.sq (t:=284) rfl
  have h76 : Residue 29 4095001 76 2498887 := h38.sq (t:=63969) rfl
  have h153 : Residue 29 4095001 153 4007420 := h76.bit (t:=44221881) rfl
  have h307 : Residue 29 4095001 307 2060949 := h153.bit (t:=113729651) rfl
  have h615 : Residue 29 4095001 615 2377385 := h307.bit (t:=30080044) rfl
  have h1230 : Residue 29 4095001 1230 2203016 := h615.sq (t:=1380209) rfl
  have h2460 : Residue 29 4095001 2460 3066085 := h1230.sq (t:=1185171) rfl
  have h4921 : Residue 29 4095001 4921 2724343 := h2460.bit (t:=66575182) rfl
  have h9843 : Residue 29 4095001 9843 1886345 := h4921.bit (t:=52561476) rfl
  have h19687 : Residue 29 4095001 19687 4057556 := h9843.bit (t:=25199169) rfl
  have h39375 : Residue 29 4095001 39375 2447796 := h19687.bit (t:=116593148) rfl
  have h78750 : Residue 29 4095001 78750 2169441 := h39375.sq (t:=1463175) rfl
  have h157500 : Residue 29 4095001 157500 3608160 := h78750.sq (t:=1149321) rfl
  have h315000 : Residue 29 4095001 315000 3691403 := h157500.sq (t:=3179197) rfl
  have f13 : Tests 29 4095001 4095000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=315000) rfl
    (h315000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h4095000 (((f2.pair f2).pair (f2.pair (f3.pair f3))).pair ((f5.pair (f5.pair f5)).pair (f5.pair (f7.pair f13))))

theorem prime_4095001 : Prime 4095001 := lucas (a:=29) (k:=4095000) (by decide) rfl ord_29_4095001_4095000

theorem test_176_4095001 : Case 720719999 Allowed 4095001 176 1 := by
  exact composite_q (nonprime (a:=3) (b:=59) (by decide) (by decide) rfl)

theorem node_176_4095000_1 : Node 720719999 26847 Allowed 176 4095000 1 :=
  leaf (major (b:=1) prime_4095001 rfl test_176_4095001)
theorem node_176_315000_13 : Node 720719999 26847 Allowed 176 315000 13 :=
  fork (r:=13) (m:=1) (a:=176) (b:=315000) Spectrum.Records.prime_13 node_2288_315000_1 node_176_4095000_1
theorem node_208_3465000_1 : Node 720719999 26847 Allowed 208 3465000 1 :=
  leaf (split_factor (a:=9047) (b:=383) (tiny (r:=9047) (by decide) (by decide)) (tiny (r:=383) (by decide) (by decide)))
theorem ord_23_45045001_45045000 : Order 23 45045001 45045000 := by
  have h0 := Residue.one 23 45045001
  have h1 : Residue 23 45045001 1 23 := h0.bit (t:=0) rfl
  have h2 : Residue 23 45045001 2 529 := h1.sq (t:=0) rfl
  have h5 : Residue 23 45045001 5 6436343 := h2.bit (t:=0) rfl
  have h10 : Residue 23 45045001 10 20188980 := h5.sq (t:=919669) rfl
  have h21 : Residue 23 45045001 21 13541034 := h10.bit (t:=208118166) rfl
  have h42 : Residue 23 45045001 42 6303569 := h21.sq (t:=4070587) rfl
  have h85 : Residue 23 45045001 85 32334802 := h42.bit (t:=20288701) rfl
  have h171 : Residue 23 45045001 171 2118742 := h85.bit (t:=533852950) rfl
  have h343 : Residue 23 45045001 343 8546852 := h171.bit (t:=2292120) rfl
  have h687 : Residue 23 45045001 687 1089100 := h343.bit (t:=37298692) rfl
  have h1374 : Residue 23 45045001 1374 13843668 := h687.sq (t:=26332) rfl
  have h2749 : Residue 23 45045001 2749 11397025 := h1374.bit (t:=97855127) rfl
  have h5498 : Residue 23 45045001 5498 8562016 := h2749.sq (t:=2883609) rfl
  have h10997 : Residue 23 45045001 10997 28961727 := h5498.bit (t:=37431161) rfl
  have h21994 : Residue 23 45045001 21994 18551559 := h10997.sq (t:=18620970) rfl
  have h43989 : Residue 23 45045001 43989 4982621 := h21994.bit (t:=175728442) rfl
  have h87978 : Residue 23 45045001 87978 4773492 := h43989.sq (t:=551149) rfl
  have h175957 : Residue 23 45045001 175957 13858814 := h87978.bit (t:=11634658) rfl
  have h351914 : Residue 23 45045001 351914 21397711 := h175957.sq (t:=4263885) rfl
  have h703828 : Residue 23 45045001 703828 6259974 := h351914.sq (t:=10164547) rfl
  have h1407656 : Residue 23 45045001 1407656 15500718 := h703828.sq (t:=869958) rfl
  have h2815312 : Residue 23 45045001 2815312 15976475 := h1407656.sq (t:=5334049) rfl
  have h5630625 : Residue 23 45045001 5630625 15109745 := h2815312.bit (t:=130329630) rfl
  have h11261250 : Residue 23 45045001 11261250 22606663 := h5630625.sq (t:=5068362) rfl
  have h22522500 : Residue 23 45045001 22522500 45045000 := h11261250.sq (t:=11345569) rfl
  have h45045000 : Residue 23 45045001 45045000 1 := h22522500.sq (t:=45044999) rfl
  have f2 : Tests 23 45045001 45045000 2 := Tests.leaf primeTwo.arith (t:=22522500) rfl
    (h22522500.miss (by decide) (by decide) (by decide))
  have h3 : Residue 23 45045001 3 12167 := h1.bit (t:=0) rfl
  have h7 : Residue 23 45045001 7 26450372 := h3.bit (t:=75) rfl
  have h14 : Residue 23 45045001 14 25191757 := h7.sq (t:=15531627) rfl
  have h28 : Residue 23 45045001 28 16058369 := h14.sq (t:=14088680) rfl
  have h57 : Residue 23 45045001 57 4259532 := h28.bit (t:=131669171) rfl
  have h114 : Residue 23 45045001 114 26996236 := h57.sq (t:=402788) rfl
  have h229 : Residue 23 45045001 229 26273020 := h114.bit (t:=372123988) rfl
  have h458 : Residue 23 45045001 458 2616356 := h229.sq (t:=15324044) rfl
  have h916 : Residue 23 45045001 916 10096770 := h458.sq (t:=151966) rfl
  have h1832 : Residue 23 45045001 1832 44294725 := h916.sq (t:=2263175) rfl
  have h3665 : Residue 23 45045001 3665 9384624 := h1832.bit (t:=1001809751) rfl
  have h7331 : Residue 23 45045001 7331 7132466 := h3665.bit (t:=44969182) rfl
  have h14663 : Residue 23 45045001 14663 43891284 := h7331.bit (t:=25975304) rfl
  have h29326 : Residue 23 45045001 29326 28181540 := h14663.sq (t:=42767116) rfl
  have h58652 : Residue 23 45045001 58652 18385361 := h29326.sq (t:=17631239) rfl
  have h117304 : Residue 23 45045001 117304 27816237 := h58652.sq (t:=7504084) rfl
  have h234609 : Residue 23 45045001 234609 43060305 := h117304.bit (t:=395073582) rfl
  have h469218 : Residue 23 45045001 469218 13054970 := h234609.sq (t:=41163055) rfl
  have h938437 : Residue 23 45045001 938437 31682913 := h469218.bit (t:=87022787) rfl
  have h1876875 : Residue 23 45045001 1876875 8828744 := h938437.bit (t:=512544343) rfl
  have h3753750 : Residue 23 45045001 3753750 40077118 := h1876875.sq (t:=1730418) rfl
  have h7507500 : Residue 23 45045001 7507500 20768796 := h3753750.sq (t:=35657128) rfl
  have h15015000 : Residue 23 45045001 15015000 20768795 := h7507500.sq (t:=9575821) rfl
  have f3 : Tests 23 45045001 45045000 3 := Tests.leaf primeThree.arith (t:=15015000) rfl
    (h15015000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 23 45045001 4 279841 := h2.sq (t:=0) rfl
  have h8 : Residue 23 45045001 8 22773543 := h4.sq (t:=1738) rfl
  have h17 : Residue 23 45045001 17 21920615 := h8.bit (t:=264814912) rfl
  have h34 : Residue 23 45045001 34 2995818 := h17.sq (t:=10667407) rfl
  have h68 : Residue 23 45045001 68 24354881 := h34.sq (t:=199243) rfl
  have h137 : Residue 23 45045001 137 37327795 := h68.bit (t:=302867908) rfl
  have h274 : Residue 23 45045001 274 11364308 := h137.sq (t:=30932717) rfl
  have h549 : Residue 23 45045001 549 4471096 := h274.bit (t:=65942776) rfl
  have h1099 : Residue 23 45045001 1099 5195707 := h549.bit (t:=10207261) rfl
  have h2199 : Residue 23 45045001 2199 1252677 := h1099.bit (t:=13783850) rfl
  have h4398 : Residue 23 45045001 4398 12011493 := h2199.sq (t:=34836) rfl
  have h8797 : Residue 23 45045001 8797 13325748 := h4398.bit (t:=73667379) rfl
  have h17595 : Residue 23 45045001 17595 21193423 := h8797.bit (t:=90670169) rfl
  have h35191 : Residue 23 45045001 35191 43722446 := h17595.bit (t:=229341921) rfl
  have h70382 : Residue 23 45045001 70382 9294194 := h35191.sq (t:=42438722) rfl
  have h140765 : Residue 23 45045001 140765 37329915 := h70382.bit (t:=44106713) rfl
  have h281531 : Residue 23 45045001 281531 34337864 := h140765.bit (t:=711533311) rfl
  have h563062 : Residue 23 45045001 563062 11951697 := h281531.sq (t:=26175799) rfl
  have h1126125 : Residue 23 45045001 1126125 15989869 := h563062.bit (t:=72935738) rfl
  have h2252250 : Residue 23 45045001 2252250 34511151 := h1126125.sq (t:=5676010) rfl
  have h4504500 : Residue 23 45045001 4504500 32249142 := h2252250.sq (t:=26440659) rfl
  have h9009000 : Residue 23 45045001 9009000 23502983 := h4504500.sq (t:=23088181) rfl
  have f5 : Tests 23 45045001 45045000 5 := Tests.leaf five_prime.arith (t:=9009000) rfl
    (h9009000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 23 45045001 6 12900886 := h3.sq (t:=3) rfl
  have h12 : Residue 23 45045001 12 4305183 := h6.sq (t:=3694813) rfl
  have h24 : Residue 23 45045001 24 24192021 := h12.sq (t:=411468) rfl
  have h49 : Residue 23 45045001 49 16116220 := h24.bit (t:=298830923) rfl
  have h98 : Residue 23 45045001 98 8262332 := h49.sq (t:=5766068) rfl
  have h196 : Residue 23 45045001 196 25657715 := h98.sq (t:=1515509) rfl
  have h392 : Residue 23 45045001 392 18761544 := h196.sq (t:=14614681) rfl
  have h785 : Residue 23 45045001 785 1066433 := h392.bit (t:=179729095) rfl
  have h1571 : Residue 23 45045001 1571 18044552 := h785.bit (t:=580695) rfl
  have h3142 : Residue 23 45045001 3142 4087247 := h1571.sq (t:=7228457) rfl
  have h6284 : Residue 23 45045001 6284 18788145 := h3142.sq (t:=370864) rfl
  have h12568 : Residue 23 45045001 12568 7969542 := h6284.sq (t:=7836483) rfl
  have h25136 : Residue 23 45045001 25136 13144761 := h12568.sq (t:=1410003) rfl
  have h50273 : Residue 23 45045001 50273 18084808 := h25136.bit (t:=88223975) rfl
  have h100546 : Residue 23 45045001 100546 14611119 := h50273.sq (t:=7260745) rfl
  have h201093 : Residue 23 45045001 201093 29954259 := h100546.bit (t:=109005444) rfl
  have h402187 : Residue 23 45045001 402187 44628669 := h201093.bit (t:=458140194) rfl
  have h804375 : Residue 23 45045001 804375 25963649 := h402187.bit (t:=1016972254) rfl
  have h1608750 : Residue 23 45045001 1608750 16829921 := h804375.sq (t:=14965280) rfl
  have h3217500 : Residue 23 45045001 3217500 31338169 := h1608750.sq (t:=6288072) rfl
  have h6435000 : Residue 23 45045001 6435000 39795346 := h3217500.sq (t:=21802215) rfl
  have f7 : Tests 23 45045001 45045000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=6435000) rfl
    (h6435000.miss (by decide) (by decide) (by decide))
  have h15 : Residue 23 45045001 15 38870399 := h7.bit (t:=357227433) rfl
  have h31 : Residue 23 45045001 31 22006286 := h15.bit (t:=771470337) rfl
  have h62 : Residue 23 45045001 62 24967845 := h31.sq (t:=10750951) rfl
  have h124 : Residue 23 45045001 124 19624681 := h62.sq (t:=13839344) rfl
  have h249 : Residue 23 45045001 249 16353901 := h124.bit (t:=196646602) rfl
  have h499 : Residue 23 45045001 499 14114280 := h249.bit (t:=136560143) rfl
  have h999 : Residue 23 45045001 999 7134994 := h499.bit (t:=101718206) rfl
  have h1999 : Residue 23 45045001 1999 17302107 := h999.bit (t:=25993721) rfl
  have h3999 : Residue 23 45045001 3999 26647478 := h1999.bit (t:=152854849) rfl
  have h7998 : Residue 23 45045001 7998 39346514 := h3999.sq (t:=15763970) rfl
  have h15996 : Residue 23 45045001 15996 38093274 := h7998.sq (t:=34368922) rfl
  have h31992 : Residue 23 45045001 31992 24004680 := h15996.sq (t:=32214396) rfl
  have h63984 : Residue 23 45045001 63984 110200 := h31992.sq (t:=12792200) rfl
  have h127968 : Residue 23 45045001 127968 26934731 := h63984.sq (t:=269) rfl
  have h255937 : Residue 23 45045001 255937 18413989 := h127968.bit (t:=370430314) rfl
  have h511875 : Residue 23 45045001 511875 28731924 := h255937.bit (t:=173131859) rfl
  have h1023750 : Residue 23 45045001 1023750 29705138 := h511875.sq (t:=18326638) rfl
  have h2047500 : Residue 23 45045001 2047500 5324851 := h1023750.sq (t:=19589193) rfl
  have h4095000 : Residue 23 45045001 4095000 11842741 := h2047500.sq (t:=629460) rfl
  have f11 : Tests 23 45045001 45045000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=4095000) rfl
    (h4095000.miss (by decide) (by decide) (by decide))
  have h13 : Residue 23 45045001 13 8929207 := h6.bit (t:=84980701) rfl
  have h26 : Residue 23 45045001 26 4798825 := h13.sq (t:=1770024) rfl
  have h52 : Residue 23 45045001 52 5159387 := h26.sq (t:=511238) rfl
  have h105 : Residue 23 45045001 105 31740873 := h52.bit (t:=13591814) rfl
  have h211 : Residue 23 45045001 211 18087635 := h105.bit (t:=514421332) rfl
  have h422 : Residue 23 45045001 422 21955210 := h211.sq (t:=7263015) rfl
  have h845 : Residue 23 45045001 845 42458906 := h422.bit (t:=246125394) rfl
  have h1691 : Residue 23 45045001 1691 27902737 := h845.bit (t:=920489491) rfl
  have h3383 : Residue 23 45045001 3383 32207368 := h1691.bit (t:=397534519) rfl
  have h6767 : Residue 23 45045001 6767 40797424 := h3383.bit (t:=529653328) rfl
  have h13535 : Residue 23 45045001 13535 19959159 := h6767.bit (t:=849858689) rfl
  have h27070 : Residue 23 45045001 27070 39133503 := h13535.sq (t:=8843778) rfl
  have h54140 : Residue 23 45045001 54140 31963207 := h27070.sq (t:=33997802) rfl
  have h108281 : Residue 23 45045001 108281 41138263 := h54140.bit (t:=521653264) rfl
  have h216562 : Residue 23 45045001 216562 4111814 := h108281.sq (t:=37570355) rfl
  have h433125 : Residue 23 45045001 433125 44085979 := h216562.bit (t:=8632729) rfl
  have h866250 : Residue 23 45045001 866250 39411067 := h433125.sq (t:=43147374) rfl
  have h1732500 : Residue 23 45045001 1732500 27136701 := h866250.sq (t:=34481788) rfl
  have h3465000 : Residue 23 45045001 3465000 45000294 := h1732500.sq (t:=16348107) rfl
  have f13 : Tests 23 45045001 45045000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=3465000) rfl
    (h3465000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h45045000 (((f2.pair (f2.pair f2)).pair (f3.pair (f3.pair f5))).pair ((f5.pair (f5.pair f5)).pair (f7.pair (f11.pair f13))))

theorem prime_45045001 : Prime 45045001 := lucas (a:=23) (k:=45045000) (by decide) rfl ord_23_45045001_45045000

theorem test_16_45045001 : Case 720719999 Allowed 45045001 16 1 := by
  have h0 := Residue.one 45045001 17
  have h1 : Residue 45045001 17 1 16 := h0.bit (t:=2649705) rfl
  have h2 : Residue 45045001 17 2 1 := h1.sq (t:=15) rfl
  have h4 : Residue 45045001 17 4 1 := h2.sq (t:=0) rfl
  have h8 : Residue 45045001 17 8 1 := h4.sq (t:=0) rfl
  exact early (i:=8) (by decide) (by decide) h8

theorem node_16_45045000_1 : Node 720719999 26847 Allowed 16 45045000 1 :=
  leaf (major (b:=1) prime_45045001 rfl test_16_45045001)
theorem node_16_3465000_13 : Node 720719999 26847 Allowed 16 3465000 13 :=
  fork (r:=13) (m:=1) (a:=16) (b:=3465000) Spectrum.Records.prime_13 node_208_3465000_1 node_16_45045000_1
theorem node_16_315000_143 : Node 720719999 26847 Allowed 16 315000 143 :=
  fork (r:=11) (m:=13) (a:=16) (b:=315000) Spectrum.Records.prime_11 node_176_315000_13 node_16_3465000_13
theorem node_16_45000_1001 : Node 720719999 26847 Allowed 16 45000 1001 :=
  fork (r:=7) (m:=143) (a:=16) (b:=45000) Spectrum.Records.prime_7 node_112_45000_143 node_16_315000_143
theorem node_16_9000_5005 : Node 720719999 26847 Allowed 16 9000 5005 :=
  fork (r:=5) (m:=1001) (a:=16) (b:=9000) five_prime node_80_9000_1001 node_16_45000_1001
theorem node_16_1800_25025 : Node 720719999 26847 Allowed 16 1800 25025 :=
  fork (r:=5) (m:=5005) (a:=16) (b:=1800) five_prime node_80_1800_5005 node_16_9000_5005
theorem node_16_360_125125 : Node 720719999 26847 Allowed 16 360 125125 :=
  fork (r:=5) (m:=25025) (a:=16) (b:=360) five_prime node_80_360_25025 node_16_1800_25025
theorem node_16_72_625625 : Node 720719999 26847 Allowed 16 72 625625 :=
  fork (r:=5) (m:=125125) (a:=16) (b:=72) five_prime node_80_72_125125 node_16_360_125125
theorem node_16_24_1876875 : Node 720719999 26847 Allowed 16 24 1876875 :=
  fork (r:=3) (m:=625625) (a:=16) (b:=24) primeThree node_48_24_625625 node_16_72_625625
theorem node_16_8_5630625 : Node 720719999 26847 Allowed 16 8 5630625 :=
  fork (r:=3) (m:=1876875) (a:=16) (b:=8) primeThree node_48_8_1876875 node_16_24_1876875
theorem node_16_4_11261250 : Node 720719999 26847 Allowed 16 4 11261250 :=
  fork (r:=2) (m:=5630625) (a:=16) (b:=4) primeTwo node_32_4_5630625 node_16_8_5630625
theorem node_16_2_22522500 : Node 720719999 26847 Allowed 16 2 22522500 :=
  fork (r:=2) (m:=11261250) (a:=16) (b:=2) primeTwo node_32_2_11261250 node_16_4_11261250
theorem node_16_1_45045000 : Node 720719999 26847 Allowed 16 1 45045000 :=
  fork (r:=2) (m:=22522500) (a:=16) (b:=1) primeTwo node_32_1_22522500 node_16_2_22522500
theorem node_45000_16_1001 : Node 720719999 26847 Allowed 45000 16 1001 :=
  prune (by decide) (by decide)
theorem node_63000_80_143 : Node 720719999 26847 Allowed 63000 80 143 :=
  prune (by decide) (by decide)
theorem node_99000_560_13 : Node 720719999 26847 Allowed 99000 560 13 :=
  prune (by decide) (by decide)
theorem node_117000_6160_1 : Node 720719999 26847 Allowed 117000 6160 1 :=
  prune (by decide) (by decide)
theorem node_9000_80080_1 : Node 720719999 26847 Allowed 9000 80080 1 :=
  leaf (split_factor (a:=73) (b:=1097) (tiny (r:=73) (by decide) (by decide)) (tiny (r:=1097) (by decide) (by decide)))
theorem node_9000_6160_13 : Node 720719999 26847 Allowed 9000 6160 13 :=
  fork (r:=13) (m:=1) (a:=9000) (b:=6160) Spectrum.Records.prime_13 node_117000_6160_1 node_9000_80080_1
theorem node_9000_560_143 : Node 720719999 26847 Allowed 9000 560 143 :=
  fork (r:=11) (m:=13) (a:=9000) (b:=560) Spectrum.Records.prime_11 node_99000_560_13 node_9000_6160_13
theorem node_9000_80_1001 : Node 720719999 26847 Allowed 9000 80 1001 :=
  fork (r:=7) (m:=143) (a:=9000) (b:=80) Spectrum.Records.prime_7 node_63000_80_143 node_9000_560_143
theorem node_9000_16_5005 : Node 720719999 26847 Allowed 9000 16 5005 :=
  fork (r:=5) (m:=1001) (a:=9000) (b:=16) five_prime node_45000_16_1001 node_9000_80_1001
theorem node_138600_400_13 : Node 720719999 26847 Allowed 138600 400 13 :=
  prune (by decide) (by decide)
theorem node_163800_4400_1 : Node 720719999 26847 Allowed 163800 4400 1 :=
  prune (by decide) (by decide)
theorem node_12600_57200_1 : Node 720719999 26847 Allowed 12600 57200 1 :=
  leaf (split_factor (a:=69) (b:=829) (tiny (r:=69) (by decide) (by decide)) (tiny (r:=829) (by decide) (by decide)))
theorem node_12600_4400_13 : Node 720719999 26847 Allowed 12600 4400 13 :=
  fork (r:=13) (m:=1) (a:=12600) (b:=4400) Spectrum.Records.prime_13 node_163800_4400_1 node_12600_57200_1
theorem node_12600_400_143 : Node 720719999 26847 Allowed 12600 400 143 :=
  fork (r:=11) (m:=13) (a:=12600) (b:=400) Spectrum.Records.prime_11 node_138600_400_13 node_12600_4400_13
theorem node_257400_2800_1 : Node 720719999 26847 Allowed 257400 2800 1 :=
  prune (by decide) (by decide)
theorem node_19800_36400_1 : Node 720719999 26847 Allowed 19800 36400 1 :=
  leaf (split_factor (a:=89) (b:=409) (tiny (r:=89) (by decide) (by decide)) (tiny (r:=409) (by decide) (by decide)))
theorem node_19800_2800_13 : Node 720719999 26847 Allowed 19800 2800 13 :=
  fork (r:=13) (m:=1) (a:=19800) (b:=2800) Spectrum.Records.prime_13 node_257400_2800_1 node_19800_36400_1
theorem node_23400_30800_1 : Node 720719999 26847 Allowed 23400 30800 1 :=
  leaf (split_factor (a:=3) (b:=10267) (tiny (r:=3) (by decide) (by decide)) (tiny (r:=10267) (by decide) (by decide)))
theorem node_1800_400400_1 : Node 720719999 26847 Allowed 1800 400400 1 :=
  leaf (split_factor (a:=153) (b:=2617) (tiny (r:=153) (by decide) (by decide)) (tiny (r:=2617) (by decide) (by decide)))
theorem node_1800_30800_13 : Node 720719999 26847 Allowed 1800 30800 13 :=
  fork (r:=13) (m:=1) (a:=1800) (b:=30800) Spectrum.Records.prime_13 node_23400_30800_1 node_1800_400400_1
theorem node_1800_2800_143 : Node 720719999 26847 Allowed 1800 2800 143 :=
  fork (r:=11) (m:=13) (a:=1800) (b:=2800) Spectrum.Records.prime_11 node_19800_2800_13 node_1800_30800_13
theorem node_1800_400_1001 : Node 720719999 26847 Allowed 1800 400 1001 :=
  fork (r:=7) (m:=143) (a:=1800) (b:=400) Spectrum.Records.prime_7 node_12600_400_143 node_1800_2800_143
theorem node_1800_80_5005 : Node 720719999 26847 Allowed 1800 80 5005 :=
  fork (r:=5) (m:=1001) (a:=1800) (b:=80) five_prime node_9000_80_1001 node_1800_400_1001
theorem node_1800_16_25025 : Node 720719999 26847 Allowed 1800 16 25025 :=
  fork (r:=5) (m:=5005) (a:=1800) (b:=16) five_prime node_9000_16_5005 node_1800_80_5005
theorem node_27720_2000_13 : Node 720719999 26847 Allowed 27720 2000 13 :=
  prune (by decide) (by decide)
theorem node_32760_22000_1 : Node 720719999 26847 Allowed 32760 22000 1 :=
  prune (by decide) (by decide)
theorem test_2520_286001 : Case 720719999 Allowed 286001 2520 1 := by
  exact fun _ => ⟨5,by decide,rfl⟩

theorem node_2520_286000_1 : Node 720719999 26847 Allowed 2520 286000 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_286001 rfl test_2520_286001)
theorem node_2520_22000_13 : Node 720719999 26847 Allowed 2520 22000 13 :=
  fork (r:=13) (m:=1) (a:=2520) (b:=22000) Spectrum.Records.prime_13 node_32760_22000_1 node_2520_286000_1
theorem node_2520_2000_143 : Node 720719999 26847 Allowed 2520 2000 143 :=
  fork (r:=11) (m:=13) (a:=2520) (b:=2000) Spectrum.Records.prime_11 node_27720_2000_13 node_2520_22000_13
theorem node_51480_14000_1 : Node 720719999 26847 Allowed 51480 14000 1 :=
  prune (by decide) (by decide)
theorem node_3960_182000_1 : Node 720719999 26847 Allowed 3960 182000 1 :=
  leaf (split_factor (a:=1767) (b:=103) (tiny (r:=1767) (by decide) (by decide)) (tiny (r:=103) (by decide) (by decide)))
theorem node_3960_14000_13 : Node 720719999 26847 Allowed 3960 14000 13 :=
  fork (r:=13) (m:=1) (a:=3960) (b:=14000) Spectrum.Records.prime_13 node_51480_14000_1 node_3960_182000_1
theorem ord_3_154001_154000 : Order 3 154001 154000 := by
  have h0 := Residue.one 3 154001
  have h1 : Residue 3 154001 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 154001 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 154001 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 154001 9 19683 := h4.bit (t:=0) rfl
  have h18 : Residue 3 154001 18 107974 := h9.sq (t:=2515) rfl
  have h37 : Residue 3 154001 37 140919 := h18.bit (t:=227109) rfl
  have h75 : Residue 3 154001 75 130839 := h37.bit (t:=386844) rfl
  have h150 : Residue 3 154001 150 92761 := h75.sq (t:=111160) rfl
  have h300 : Residue 3 154001 300 105248 := h150.sq (t:=55873) rfl
  have h601 : Residue 3 154001 601 10725 := h300.bit (t:=215787) rfl
  have h1203 : Residue 3 154001 1203 114635 := h601.bit (t:=2240) rfl
  have h2406 : Residue 3 154001 2406 123894 := h1203.sq (t:=85331) rfl
  have h4812 : Residue 3 154001 4812 135564 := h2406.sq (t:=99672) rfl
  have h9625 : Residue 3 154001 9625 128286 := h4812.bit (t:=358002) rfl
  have h19250 : Residue 3 154001 19250 134932 := h9625.sq (t:=106864) rfl
  have h38500 : Residue 3 154001 38500 30400 := h19250.sq (t:=118224) rfl
  have h77000 : Residue 3 154001 77000 154000 := h38500.sq (t:=6000) rfl
  have h154000 : Residue 3 154001 154000 1 := h77000.sq (t:=153999) rfl
  have f2 : Tests 3 154001 154000 2 := Tests.leaf primeTwo.arith (t:=77000) rfl
    (h77000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 154001 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 154001 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 154001 15 26814 := h7.bit (t:=93) rfl
  have h30 : Residue 3 154001 30 113928 := h15.sq (t:=4668) rfl
  have h60 : Residue 3 154001 60 76902 := h30.sq (t:=84282) rfl
  have h120 : Residue 3 154001 120 125203 := h60.sq (t:=38401) rfl
  have h240 : Residue 3 154001 240 29419 := h120.sq (t:=101790) rfl
  have h481 : Residue 3 154001 481 129824 := h240.bit (t:=16859) rfl
  have h962 : Residue 3 154001 962 93534 := h481.sq (t:=109442) rfl
  have h1925 : Residue 3 154001 1925 53042 := h962.bit (t:=170426) rfl
  have h3850 : Residue 3 154001 3850 9495 := h1925.sq (t:=18269) rfl
  have h7700 : Residue 3 154001 7700 64440 := h3850.sq (t:=585) rfl
  have h15400 : Residue 3 154001 15400 30636 := h7700.sq (t:=26964) rfl
  have h30800 : Residue 3 154001 30800 82402 := h15400.sq (t:=6094) rfl
  have f5 : Tests 3 154001 154000 5 := Tests.leaf five_prime.arith (t:=30800) rfl
    (h30800.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 154001 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 154001 10 59049 := h5.sq (t:=0) rfl
  have h21 : Residue 3 154001 21 143280 := h10.bit (t:=67923) rfl
  have h42 : Residue 3 154001 42 55095 := h21.sq (t:=133305) rfl
  have h85 : Residue 3 154001 85 143944 := h42.bit (t:=59131) rfl
  have h171 : Residue 3 154001 171 47777 := h85.bit (t:=403631) rfl
  have h343 : Residue 3 154001 343 116721 := h171.bit (t:=44466) rfl
  have h687 : Residue 3 154001 687 126127 := h343.bit (t:=265396) rfl
  have h1375 : Residue 3 154001 1375 74493 := h687.bit (t:=309894) rfl
  have h2750 : Residue 3 154001 2750 89016 := h1375.sq (t:=36033) rfl
  have h5500 : Residue 3 154001 5500 34803 := h2750.sq (t:=51453) rfl
  have h11000 : Residue 3 154001 11000 30944 := h5500.sq (t:=7865) rfl
  have h22000 : Residue 3 154001 22000 106919 := h11000.sq (t:=6217) rfl
  have f7 : Tests 3 154001 154000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=22000) rfl
    (h22000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 3 154001 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 154001 13 54313 := h6.bit (t:=10) rfl
  have h27 : Residue 3 154001 27 38442 := h13.bit (t:=57465) rfl
  have h54 : Residue 3 154001 54 147769 := h27.sq (t:=9595) rfl
  have h109 : Residue 3 154001 109 88716 := h54.bit (t:=425367) rfl
  have h218 : Residue 3 154001 218 153550 := h109.sq (t:=51106) rfl
  have h437 : Residue 3 154001 437 148200 := h218.bit (t:=459300) rfl
  have h875 : Residue 3 154001 875 84148 := h437.bit (t:=427852) rfl
  have h1750 : Residue 3 154001 1750 73925 := h875.sq (t:=45979) rfl
  have h3500 : Residue 3 154001 3500 26139 := h1750.sq (t:=35486) rfl
  have h7000 : Residue 3 154001 7000 98885 := h3500.sq (t:=4436) rfl
  have h14000 : Residue 3 154001 14000 103731 := h7000.sq (t:=63494) rfl
  have f11 : Tests 3 154001 154000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=14000) rfl
    (h14000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h154000 (((f2.pair f2).pair (f2.pair f2)).pair ((f5.pair f5).pair (f5.pair (f7.pair f11))))

theorem prime_154001 : Prime 154001 := lucas (a:=3) (k:=154000) (by decide) rfl ord_3_154001_154000

theorem test_4680_154001 : Case 720719999 Allowed 154001 4680 1 := by
  exact composite_q (nonprime (a:=31) (b:=151) (by decide) (by decide) rfl)

theorem node_4680_154000_1 : Node 720719999 26847 Allowed 4680 154000 1 :=
  leaf (major (b:=1) prime_154001 rfl test_4680_154001)
theorem ord_3_2002001_2002000 : Order 3 2002001 2002000 := by
  have h0 := Residue.one 3 2002001
  have h1 : Residue 3 2002001 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 2002001 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 2002001 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 2002001 15 334900 := h7.bit (t:=7) rfl
  have h30 : Residue 3 2002001 30 1909978 := h15.sq (t:=56022) rfl
  have h61 : Residue 3 2002001 61 1306898 := h30.bit (t:=5466554) rfl
  have h122 : Residue 3 2002001 122 1255267 := h61.sq (t:=853137) rfl
  have h244 : Residue 3 2002001 244 334229 := h122.sq (t:=787060) rfl
  have h488 : Residue 3 2002001 488 1372643 := h244.sq (t:=55798) rfl
  have h977 : Residue 3 2002001 977 796949 := h488.bit (t:=2823398) rfl
  have h1955 : Residue 3 2002001 1955 696064 := h977.bit (t:=951739) rfl
  have h3910 : Residue 3 2002001 3910 830086 := h1955.sq (t:=242010) rfl
  have h7820 : Residue 3 2002001 7820 69219 := h3910.sq (t:=344177) rfl
  have h15640 : Residue 3 2002001 15640 481568 := h7820.sq (t:=2393) rfl
  have h31281 : Residue 3 2002001 31281 1842359 := h15640.bit (t:=347513) rfl
  have h62562 : Residue 3 2002001 62562 95434 := h31281.sq (t:=1695447) rfl
  have h125125 : Residue 3 2002001 125125 1637421 := h62562.bit (t:=13647) rfl
  have h250250 : Residue 3 2002001 250250 1726008 := h125125.sq (t:=1339233) rfl
  have h500500 : Residue 3 2002001 500500 2001 := h250250.sq (t:=1488063) rfl
  have h1001000 : Residue 3 2002001 1001000 2002000 := h500500.sq (t:=1) rfl
  have h2002000 : Residue 3 2002001 2002000 1 := h1001000.sq (t:=2001999) rfl
  have f2 : Tests 3 2002001 2002000 2 := Tests.leaf primeTwo.arith (t:=1001000) rfl
    (h1001000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 3 2002001 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 2002001 12 531441 := h6.sq (t:=0) rfl
  have h24 : Residue 3 2002001 24 1249408 := h12.sq (t:=141073) rfl
  have h48 : Residue 3 2002001 48 110734 := h24.sq (t:=779730) rfl
  have h97 : Residue 3 2002001 97 1289894 := h48.bit (t:=18374) rfl
  have h195 : Residue 3 2002001 195 610463 := h97.bit (t:=2493245) rfl
  have h391 : Residue 3 2002001 391 1788669 := h195.bit (t:=558438) rfl
  have h782 : Residue 3 2002001 782 1055492 := h391.sq (t:=1598069) rfl
  have h1564 : Residue 3 2002001 1564 1857590 := h782.sq (t:=556474) rfl
  have h3128 : Residue 3 2002001 3128 1694505 := h1564.sq (t:=1723595) rfl
  have h6256 : Residue 3 2002001 6256 1284787 := h3128.sq (t:=1434238) rfl
  have h12512 : Residue 3 2002001 12512 1784856 := h6256.sq (t:=824513) rfl
  have h25025 : Residue 3 2002001 25025 468418 := h12512.bit (t:=4773790) rfl
  have h50050 : Residue 3 2002001 50050 117126 := h25025.sq (t:=109598) rfl
  have h100100 : Residue 3 2002001 100100 789024 := h50050.sq (t:=6852) rfl
  have h200200 : Residue 3 2002001 200200 625608 := h100100.sq (t:=310968) rfl
  have h400400 : Residue 3 2002001 400400 180167 := h200200.sq (t:=195497) rfl
  have f5 : Tests 3 2002001 2002000 5 := Tests.leaf five_prime.arith (t:=400400) rfl
    (h400400.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 2002001 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 2002001 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 2002001 8 6561 := h4.sq (t:=0) rfl
  have h17 : Residue 3 2002001 17 1012099 := h8.bit (t:=64) rfl
  have h34 : Residue 3 2002001 34 554141 := h17.sq (t:=511660) rfl
  have h69 : Residue 3 2002001 69 1989496 := h34.bit (t:=460147) rfl
  have h139 : Residue 3 2002001 139 656841 := h69.bit (t:=5931207) rfl
  have h279 : Residue 3 2002001 279 625330 := h139.bit (t:=646513) rfl
  have h558 : Residue 3 2002001 558 767577 := h279.sq (t:=195323) rfl
  have h1117 : Residue 3 2002001 1117 713909 := h558.bit (t:=882878) rfl
  have h2234 : Residue 3 2002001 2234 649703 := h1117.sq (t:=254578) rfl
  have h4468 : Residue 3 2002001 4468 85363 := h2234.sq (t:=210846) rfl
  have h8937 : Residue 3 2002001 8937 676388 := h4468.bit (t:=10919) rfl
  have h17875 : Residue 3 2002001 17875 364067 := h8937.bit (t:=685565) rfl
  have h35750 : Residue 3 2002001 35750 302283 := h17875.sq (t:=66206) rfl
  have h71500 : Residue 3 2002001 71500 1684448 := h35750.sq (t:=45641) rfl
  have h143000 : Residue 3 2002001 143000 1119440 := h71500.sq (t:=1417264) rfl
  have h286000 : Residue 3 2002001 286000 1395654 := h143000.sq (t:=625946) rfl
  have f7 : Tests 3 2002001 2002000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=286000) rfl
    (h286000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 2002001 5 243 := h2.bit (t:=0) rfl
  have h11 : Residue 3 2002001 11 177147 := h5.bit (t:=0) rfl
  have h22 : Residue 3 2002001 22 1695935 := h11.sq (t:=15674) rfl
  have h44 : Residue 3 2002001 44 767565 := h22.sq (t:=1436660) rfl
  have h88 : Residue 3 2002001 88 1168942 := h44.sq (t:=294283) rfl
  have h177 : Residue 3 2002001 177 972503 := h88.bit (t:=2047589) rfl
  have h355 : Residue 3 2002001 355 387802 := h177.bit (t:=1417225) rfl
  have h710 : Residue 3 2002001 710 76084 := h355.sq (t:=75120) rfl
  have h1421 : Residue 3 2002001 1421 968494 := h710.bit (t:=8674) rfl
  have h2843 : Residue 3 2002001 2843 1350544 := h1421.bit (t:=1405564) rfl
  have h5687 : Residue 3 2002001 5687 116589 := h2843.bit (t:=2733219) rfl
  have h11375 : Residue 3 2002001 11375 226394 := h5687.bit (t:=20369) rfl
  have h22750 : Residue 3 2002001 22750 1015635 := h11375.sq (t:=25601) rfl
  have h45500 : Residue 3 2002001 45500 1455984 := h22750.sq (t:=515241) rfl
  have h91000 : Residue 3 2002001 91000 579371 := h45500.sq (t:=1058885) rfl
  have h182000 : Residue 3 2002001 182000 1253974 := h91000.sq (t:=167667) rfl
  have f11 : Tests 3 2002001 2002000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=182000) rfl
    (h182000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 3 2002001 9 19683 := h4.bit (t:=0) rfl
  have h18 : Residue 3 2002001 18 1034296 := h9.sq (t:=193) rfl
  have h37 : Residue 3 2002001 37 947800 := h18.bit (t:=1603048) rfl
  have h75 : Residue 3 2002001 75 893860 := h37.bit (t:=1346140) rfl
  have h150 : Residue 3 2002001 150 1114507 := h75.sq (t:=399093) rfl
  have h300 : Residue 3 2002001 300 348607 := h150.sq (t:=620442) rfl
  have h601 : Residue 3 2002001 601 123239 := h300.bit (t:=182108) rfl
  have h1203 : Residue 3 2002001 1203 12604 := h601.bit (t:=22759) rfl
  have h2406 : Residue 3 2002001 2406 702737 := h1203.sq (t:=79) rfl
  have h4812 : Residue 3 2002001 4812 1700497 := h2406.sq (t:=246672) rfl
  have h9625 : Residue 3 2002001 9625 1409828 := h4812.bit (t:=4333199) rfl
  have h19250 : Residue 3 2002001 19250 368770 := h9625.sq (t:=992814) rfl
  have h38500 : Residue 3 2002001 38500 1390973 := h19250.sq (t:=67927) rfl
  have h77000 : Residue 3 2002001 77000 48293 := h38500.sq (t:=966436) rfl
  have h154000 : Residue 3 2002001 154000 1884685 := h77000.sq (t:=1164) rfl
  have f13 : Tests 3 2002001 2002000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=154000) rfl
    (h154000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h2002000 (((f2.pair f2).pair (f2.pair (f2.pair f5))).pair ((f5.pair f5).pair (f7.pair (f11.pair f13))))

theorem prime_2002001 : Prime 2002001 := lucas (a:=3) (k:=2002000) (by decide) rfl ord_3_2002001_2002000

theorem test_360_2002001 : Case 720719999 Allowed 2002001 360 1 := by
  exact composite_q (nonprime (a:=19) (b:=19) (by decide) (by decide) rfl)

theorem node_360_2002000_1 : Node 720719999 26847 Allowed 360 2002000 1 :=
  leaf (major (b:=1) prime_2002001 rfl test_360_2002001)
theorem node_360_154000_13 : Node 720719999 26847 Allowed 360 154000 13 :=
  fork (r:=13) (m:=1) (a:=360) (b:=154000) Spectrum.Records.prime_13 node_4680_154000_1 node_360_2002000_1
theorem node_360_14000_143 : Node 720719999 26847 Allowed 360 14000 143 :=
  fork (r:=11) (m:=13) (a:=360) (b:=14000) Spectrum.Records.prime_11 node_3960_14000_13 node_360_154000_13
theorem node_360_2000_1001 : Node 720719999 26847 Allowed 360 2000 1001 :=
  fork (r:=7) (m:=143) (a:=360) (b:=2000) Spectrum.Records.prime_7 node_2520_2000_143 node_360_14000_143
theorem node_360_400_5005 : Node 720719999 26847 Allowed 360 400 5005 :=
  fork (r:=5) (m:=1001) (a:=360) (b:=400) five_prime node_1800_400_1001 node_360_2000_1001
theorem node_360_80_25025 : Node 720719999 26847 Allowed 360 80 25025 :=
  fork (r:=5) (m:=5005) (a:=360) (b:=80) five_prime node_1800_80_5005 node_360_400_5005
theorem node_360_16_125125 : Node 720719999 26847 Allowed 360 16 125125 :=
  fork (r:=5) (m:=25025) (a:=360) (b:=16) five_prime node_1800_16_25025 node_360_80_25025
theorem node_72072_10000_1 : Node 720719999 26847 Allowed 72072 10000 1 :=
  prune (by decide) (by decide)
theorem node_5544_130000_1 : Node 720719999 26847 Allowed 5544 130000 1 :=
  leaf (split_factor (a:=71) (b:=1831) (tiny (r:=71) (by decide) (by decide)) (tiny (r:=1831) (by decide) (by decide)))
theorem node_5544_10000_13 : Node 720719999 26847 Allowed 5544 10000 13 :=
  fork (r:=13) (m:=1) (a:=5544) (b:=10000) Spectrum.Records.prime_13 node_72072_10000_1 node_5544_130000_1
theorem node_6552_110000_1 : Node 720719999 26847 Allowed 6552 110000 1 :=
  leaf (split_factor (a:=111) (b:=991) (tiny (r:=111) (by decide) (by decide)) (tiny (r:=991) (by decide) (by decide)))
theorem ord_5_97_96 : Order 5 97 96 := by
  have h0 := Residue.one 5 97
  have h1 : Residue 5 97 1 5 := h0.bit (t:=0) rfl
  have h3 : Residue 5 97 3 28 := h1.bit (t:=1) rfl
  have h6 : Residue 5 97 6 8 := h3.sq (t:=8) rfl
  have h12 : Residue 5 97 12 64 := h6.sq (t:=0) rfl
  have h24 : Residue 5 97 24 22 := h12.sq (t:=42) rfl
  have h48 : Residue 5 97 48 96 := h24.sq (t:=4) rfl
  have h96 : Residue 5 97 96 1 := h48.sq (t:=95) rfl
  have f2 : Tests 5 97 96 2 := Tests.leaf primeTwo.arith (t:=48) rfl
    (h48.miss (by decide) (by decide) (by decide))
  have h2 : Residue 5 97 2 25 := h1.sq (t:=0) rfl
  have h4 : Residue 5 97 4 43 := h2.sq (t:=6) rfl
  have h8 : Residue 5 97 8 6 := h4.sq (t:=19) rfl
  have h16 : Residue 5 97 16 36 := h8.sq (t:=0) rfl
  have h32 : Residue 5 97 32 35 := h16.sq (t:=13) rfl
  have f3 : Tests 5 97 96 3 := Tests.leaf primeThree.arith (t:=32) rfl
    (h32.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h96 ((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f3)))

theorem prime_97 : Prime 97 := lucas (a:=5) (k:=96) (by decide) rfl ord_5_97_96

theorem ord_3_52963_52962 : Order 3 52963 52962 := by
  have h0 := Residue.one 3 52963
  have h1 : Residue 3 52963 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 52963 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 52963 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 52963 12 1811 := h6.sq (t:=10) rfl
  have h25 : Residue 3 52963 25 41008 := h12.bit (t:=185) rfl
  have h51 : Residue 3 52963 51 30590 := h25.bit (t:=95254) rfl
  have h103 : Residue 3 52963 103 46411 := h51.bit (t:=53003) rfl
  have h206 : Residue 3 52963 206 28674 := h103.sq (t:=40669) rfl
  have h413 : Residue 3 52963 413 1992 := h206.bit (t:=46572) rfl
  have h827 : Residue 3 52963 827 40480 := h413.bit (t:=224) rfl
  have h1655 : Residue 3 52963 1655 24429 := h827.bit (t:=92817) rfl
  have h3310 : Residue 3 52963 3310 41920 := h1655.sq (t:=11267) rfl
  have h6620 : Residue 3 52963 6620 27023 := h3310.sq (t:=33179) rfl
  have h13240 : Residue 3 52963 13240 41648 := h6620.sq (t:=13787) rfl
  have h26481 : Residue 3 52963 26481 52962 := h13240.bit (t:=98250) rfl
  have h52962 : Residue 3 52963 52962 1 := h26481.sq (t:=52961) rfl
  have f2 : Tests 3 52963 52962 2 := Tests.leaf primeTwo.arith (t:=26481) rfl
    (h26481.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 52963 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 52963 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 52963 8 6561 := h4.sq (t:=0) rfl
  have h17 : Residue 3 52963 17 16369 := h8.bit (t:=2438) rfl
  have h34 : Residue 3 52963 34 4344 := h17.sq (t:=5059) rfl
  have h68 : Residue 3 52963 68 15508 := h34.sq (t:=356) rfl
  have h137 : Residue 3 52963 137 32206 := h68.bit (t:=13622) rfl
  have h275 : Residue 3 52963 275 50095 := h137.bit (t:=58751) rfl
  have h551 : Residue 3 52963 551 48477 := h275.bit (t:=142146) rfl
  have h1103 : Residue 3 52963 1103 47731 := h551.bit (t:=133112) rfl
  have h2206 : Residue 3 52963 2206 44916 := h1103.sq (t:=43015) rfl
  have h4413 : Residue 3 52963 4413 47306 := h2206.bit (t:=114274) rfl
  have h8827 : Residue 3 52963 8827 35991 := h4413.bit (t:=126759) rfl
  have h17654 : Residue 3 52963 17654 35990 := h8827.sq (t:=24457) rfl
  have f3 : Tests 3 52963 52962 3 := Tests.leaf primeThree.arith (t:=17654) rfl
    (h17654.miss (by decide) (by decide) (by decide))
  have h7 : Residue 3 52963 7 2187 := h3.bit (t:=0) rfl
  have h14 : Residue 3 52963 14 16299 := h7.sq (t:=90) rfl
  have h29 : Residue 3 52963 29 37942 := h14.bit (t:=15047) rfl
  have h59 : Residue 3 52963 59 24183 := h29.bit (t:=81543) rfl
  have h118 : Residue 3 52963 118 43 := h59.sq (t:=11042) rfl
  have h236 : Residue 3 52963 236 1849 := h118.sq (t:=0) rfl
  have h472 : Residue 3 52963 472 29169 := h236.sq (t:=64) rfl
  have h945 : Residue 3 52963 945 45824 := h472.bit (t:=48193) rfl
  have h1891 : Residue 3 52963 1891 44745 := h945.bit (t:=118941) rfl
  have h3783 : Residue 3 52963 3783 23097 := h1891.bit (t:=113406) rfl
  have h7566 : Residue 3 52963 7566 28073 := h3783.sq (t:=10072) rfl
  have f7 : Tests 3 52963 52962 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=7566) rfl
    (h7566.miss (by decide) (by decide) (by decide))
  have h15 : Residue 3 52963 15 48897 := h7.bit (t:=270) rfl
  have h31 : Residue 3 52963 31 23700 := h15.bit (t:=135429) rfl
  have h63 : Residue 3 52963 63 52155 := h31.bit (t:=31815) rfl
  have h127 : Residue 3 52963 127 51924 := h63.bit (t:=154077) rfl
  have h254 : Residue 3 52963 254 20261 := h127.sq (t:=50905) rfl
  have h509 : Residue 3 52963 509 28687 := h254.bit (t:=23252) rfl
  have h1018 : Residue 3 52963 1018 4875 := h509.sq (t:=15538) rfl
  have h2037 : Residue 3 52963 2037 8677 := h1018.bit (t:=1346) rfl
  have h4074 : Residue 3 52963 4074 29906 := h2037.sq (t:=1421) rfl
  have f13 : Tests 3 52963 52962 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=4074) rfl
    (h4074.miss (by decide) (by decide) (by decide))
  have h136 : Residue 3 52963 136 46044 := h68.sq (t:=4540) rfl
  have h273 : Residue 3 52963 273 34990 := h136.bit (t:=120086) rfl
  have h546 : Residue 3 52963 546 7392 := h273.sq (t:=23116) rfl
  have f97 : Tests 3 52963 52962 97 := Tests.leaf prime_97.arith (t:=546) rfl
    (h546.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h52962 ((f2.pair f3).pair (f7.pair (f13.pair f97)))

theorem prime_52963 : Prime 52963 := lucas (a:=3) (k:=52962) (by decide) rfl ord_3_52963_52962

theorem test_504_52963 : Case 720719999 Allowed 52963 504 27 := by
  exact lower_tail (by decide)

theorem node_504_1430000_1 : Node 720719999 26847 Allowed 504 1430000 1 :=
  leaf (split_factor (a:=52963) (b:=27) (major (b:=27) prime_52963 rfl test_504_52963) (tiny (r:=27) (by decide) (by decide)))
theorem node_504_110000_13 : Node 720719999 26847 Allowed 504 110000 13 :=
  fork (r:=13) (m:=1) (a:=504) (b:=110000) Spectrum.Records.prime_13 node_6552_110000_1 node_504_1430000_1
theorem node_504_10000_143 : Node 720719999 26847 Allowed 504 10000 143 :=
  fork (r:=11) (m:=13) (a:=504) (b:=10000) Spectrum.Records.prime_11 node_5544_10000_13 node_504_110000_13
theorem ord_3_70001_70000 : Order 3 70001 70000 := by
  have h0 := Residue.one 3 70001
  have h1 : Residue 3 70001 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 70001 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 70001 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 70001 8 6561 := h4.sq (t:=0) rfl
  have h17 : Residue 3 70001 17 58319 := h8.bit (t:=1844) rfl
  have h34 : Residue 3 70001 34 37175 := h17.sq (t:=48586) rfl
  have h68 : Residue 3 70001 68 20883 := h34.sq (t:=19742) rfl
  have h136 : Residue 3 70001 136 63460 := h68.sq (t:=6229) rfl
  have h273 : Residue 3 70001 273 42210 := h136.bit (t:=172590) rfl
  have h546 : Residue 3 70001 546 18648 := h273.sq (t:=25452) rfl
  have h1093 : Residue 3 70001 1093 18809 := h546.bit (t:=14903) rfl
  have h2187 : Residue 3 70001 2187 50282 := h1093.bit (t:=15161) rfl
  have h4375 : Residue 3 70001 4375 20219 := h2187.bit (t:=108353) rfl
  have h8750 : Residue 3 70001 8750 2121 := h4375.sq (t:=5840) rfl
  have h17500 : Residue 3 70001 17500 18577 := h8750.sq (t:=64) rfl
  have h35000 : Residue 3 70001 35000 70000 := h17500.sq (t:=4929) rfl
  have h70000 : Residue 3 70001 70000 1 := h35000.sq (t:=69999) rfl
  have f2 : Tests 3 70001 70000 2 := Tests.leaf primeTwo.arith (t:=35000) rfl
    (h35000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 70001 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 70001 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 70001 13 54301 := h6.bit (t:=22) rfl
  have h27 : Residue 3 70001 27 49437 := h13.bit (t:=126366) rfl
  have h54 : Residue 3 70001 54 2055 := h27.sq (t:=34914) rfl
  have h109 : Residue 3 70001 109 68895 := h54.bit (t:=180) rfl
  have h218 : Residue 3 70001 218 33219 := h109.sq (t:=67806) rfl
  have h437 : Residue 3 70001 437 18591 := h218.bit (t:=47292) rfl
  have h875 : Residue 3 70001 875 21031 := h437.bit (t:=14812) rfl
  have h1750 : Residue 3 70001 1750 36643 := h875.sq (t:=6318) rfl
  have h3500 : Residue 3 70001 3500 20268 := h1750.sq (t:=19181) rfl
  have h7000 : Residue 3 70001 7000 25956 := h3500.sq (t:=5868) rfl
  have h14000 : Residue 3 70001 14000 24312 := h7000.sq (t:=9624) rfl
  have f5 : Tests 3 70001 70000 5 := Tests.leaf five_prime.arith (t:=14000) rfl
    (h14000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 3 70001 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 70001 19 34864 := h9.bit (t:=16603) rfl
  have h39 : Residue 3 70001 39 3396 := h19.bit (t:=52092) rfl
  have h78 : Residue 3 70001 78 52652 := h39.sq (t:=164) rfl
  have h156 : Residue 3 70001 156 53502 := h78.sq (t:=39602) rfl
  have h312 : Residue 3 70001 312 53113 := h156.sq (t:=40891) rfl
  have h625 : Residue 3 70001 625 61410 := h312.bit (t:=120897) rfl
  have h1250 : Residue 3 70001 1250 24227 := h625.sq (t:=53873) rfl
  have h2500 : Residue 3 70001 2500 59145 := h1250.sq (t:=8384) rfl
  have h5000 : Residue 3 70001 5000 41053 := h2500.sq (t:=49972) rfl
  have h10000 : Residue 3 70001 10000 4733 := h5000.sq (t:=24076) rfl
  have f7 : Tests 3 70001 70000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=10000) rfl
    (h10000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h70000 (((f2.pair f2).pair (f2.pair f2)).pair ((f5.pair f5).pair (f5.pair (f5.pair f7))))

theorem prime_70001 : Prime 70001 := lucas (a:=3) (k:=70000) (by decide) rfl ord_3_70001_70000

theorem test_10296_70001 : Case 720719999 Allowed 70001 10296 1 := by
  exact composite_q (nonprime (a:=7) (b:=1471) (by decide) (by decide) rfl)

theorem node_10296_70000_1 : Node 720719999 26847 Allowed 10296 70000 1 :=
  leaf (major (b:=1) prime_70001 rfl test_10296_70001)
theorem node_792_910000_1 : Node 720719999 26847 Allowed 792 910000 1 :=
  leaf (split_factor (a:=79) (b:=11519) (tiny (r:=79) (by decide) (by decide)) (tiny (r:=11519) (by decide) (by decide)))
theorem node_792_70000_13 : Node 720719999 26847 Allowed 792 70000 13 :=
  fork (r:=13) (m:=1) (a:=792) (b:=70000) Spectrum.Records.prime_13 node_10296_70000_1 node_792_910000_1
theorem node_936_770000_1 : Node 720719999 26847 Allowed 936 770000 1 :=
  leaf (split_factor (a:=6063) (b:=127) (tiny (r:=6063) (by decide) (by decide)) (tiny (r:=127) (by decide) (by decide)))
theorem ord_13_49801_49800 : Order 13 49801 49800 := by
  have h0 := Residue.one 13 49801
  have h1 : Residue 13 49801 1 13 := h0.bit (t:=0) rfl
  have h3 : Residue 13 49801 3 2197 := h1.bit (t:=0) rfl
  have h6 : Residue 13 49801 6 45913 := h3.sq (t:=96) rfl
  have h12 : Residue 13 49801 12 26841 := h6.sq (t:=42328) rfl
  have h24 : Residue 13 49801 24 18015 := h12.sq (t:=14466) rfl
  have h48 : Residue 13 49801 48 36909 := h24.sq (t:=6516) rfl
  have h97 : Residue 13 49801 97 31247 := h48.bit (t:=355606) rfl
  have h194 : Residue 13 49801 194 26404 := h97.sq (t:=19605) rfl
  have h389 : Residue 13 49801 389 41420 := h194.bit (t:=181988) rfl
  have h778 : Residue 13 49801 778 21751 := h389.sq (t:=34449) rfl
  have h1556 : Residue 13 49801 1556 46302 := h778.sq (t:=9499) rfl
  have h3112 : Residue 13 49801 3112 41756 := h1556.sq (t:=43048) rfl
  have h6225 : Residue 13 49801 6225 48231 := h3112.bit (t:=455137) rfl
  have h12450 : Residue 13 49801 12450 24651 := h6225.sq (t:=46710) rfl
  have h24900 : Residue 13 49801 24900 49800 := h12450.sq (t:=12201) rfl
  have h49800 : Residue 13 49801 49800 1 := h24900.sq (t:=49799) rfl
  have f2 : Tests 13 49801 49800 2 := Tests.leaf primeTwo.arith (t:=24900) rfl
    (h24900.miss (by decide) (by decide) (by decide))
  have h2 : Residue 13 49801 2 169 := h1.sq (t:=0) rfl
  have h4 : Residue 13 49801 4 28561 := h2.sq (t:=0) rfl
  have h8 : Residue 13 49801 8 40142 := h4.sq (t:=16379) rfl
  have h16 : Residue 13 49801 16 19008 := h8.sq (t:=32356) rfl
  have h32 : Residue 13 49801 32 47610 := h16.sq (t:=7254) rfl
  have h64 : Residue 13 49801 64 19585 := h32.sq (t:=45515) rfl
  have h129 : Residue 13 49801 129 14198 := h64.bit (t:=100127) rfl
  have h259 : Residue 13 49801 259 3231 := h129.bit (t:=52621) rfl
  have h518 : Residue 13 49801 518 30952 := h259.sq (t:=209) rfl
  have h1037 : Residue 13 49801 1037 8270 := h518.bit (t:=250082) rfl
  have h2075 : Residue 13 49801 2075 10447 := h1037.bit (t:=17853) rfl
  have h4150 : Residue 13 49801 4150 25818 := h2075.sq (t:=2191) rfl
  have h8300 : Residue 13 49801 8300 32540 := h4150.sq (t:=13384) rfl
  have h16600 : Residue 13 49801 16600 32539 := h8300.sq (t:=21261) rfl
  have f3 : Tests 13 49801 49800 3 := Tests.leaf primeThree.arith (t:=16600) rfl
    (h16600.miss (by decide) (by decide) (by decide))
  have h9 : Residue 13 49801 9 23836 := h4.bit (t:=212937) rfl
  have h19 : Residue 13 49801 19 27338 := h9.bit (t:=148310) rfl
  have h38 : Residue 13 49801 38 2637 := h19.sq (t:=15007) rfl
  have h77 : Residue 13 49801 77 10182 := h38.bit (t:=1815) rfl
  have h155 : Residue 13 49801 155 35950 := h77.bit (t:=27062) rfl
  have h311 : Residue 13 49801 311 18533 := h155.bit (t:=337367) rfl
  have h622 : Residue 13 49801 622 44393 := h311.sq (t:=6896) rfl
  have h1245 : Residue 13 49801 1245 23198 := h622.bit (t:=514439) rfl
  have h2490 : Residue 13 49801 2490 47399 := h1245.sq (t:=10805) rfl
  have h4980 : Residue 13 49801 4980 42489 := h2490.sq (t:=45112) rfl
  have h9960 : Residue 13 49801 9960 28871 := h4980.sq (t:=36250) rfl
  have f5 : Tests 13 49801 49800 5 := Tests.leaf five_prime.arith (t:=9960) rfl
    (h9960.miss (by decide) (by decide) (by decide))
  have h18 : Residue 13 49801 18 25088 := h9.sq (t:=11408) rfl
  have h37 : Residue 13 49801 37 46173 := h18.bit (t:=164299) rfl
  have h75 : Residue 13 49801 75 44557 := h37.bit (t:=556520) rfl
  have h150 : Residue 13 49801 150 9384 := h75.sq (t:=39865) rfl
  have h300 : Residue 13 49801 300 11288 := h150.sq (t:=1768) rfl
  have h600 : Residue 13 49801 600 27986 := h300.sq (t:=2558) rfl
  have f83 : Tests 13 49801 49800 83 := Tests.leaf prime_83.arith (t:=600) rfl
    (h600.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h49800 ((f2.pair (f2.pair f2)).pair ((f3.pair f5).pair (f5.pair f83)))

theorem prime_49801 : Prime 49801 := lucas (a:=13) (k:=49800) (by decide) rfl ord_13_49801_49800

theorem test_72_49801 : Case 720719999 Allowed 49801 72 201 := by
  exact lower_tail (by decide)

theorem node_72_10010000_1 : Node 720719999 26847 Allowed 72 10010000 1 :=
  leaf (split_factor (a:=49801) (b:=201) (major (b:=201) prime_49801 rfl test_72_49801) (tiny (r:=201) (by decide) (by decide)))
theorem node_72_770000_13 : Node 720719999 26847 Allowed 72 770000 13 :=
  fork (r:=13) (m:=1) (a:=72) (b:=770000) Spectrum.Records.prime_13 node_936_770000_1 node_72_10010000_1
theorem node_72_70000_143 : Node 720719999 26847 Allowed 72 70000 143 :=
  fork (r:=11) (m:=13) (a:=72) (b:=70000) Spectrum.Records.prime_11 node_792_70000_13 node_72_770000_13
theorem node_72_10000_1001 : Node 720719999 26847 Allowed 72 10000 1001 :=
  fork (r:=7) (m:=143) (a:=72) (b:=10000) Spectrum.Records.prime_7 node_504_10000_143 node_72_70000_143
theorem node_72_2000_5005 : Node 720719999 26847 Allowed 72 2000 5005 :=
  fork (r:=5) (m:=1001) (a:=72) (b:=2000) five_prime node_360_2000_1001 node_72_10000_1001
theorem node_72_400_25025 : Node 720719999 26847 Allowed 72 400 25025 :=
  fork (r:=5) (m:=5005) (a:=72) (b:=400) five_prime node_360_400_5005 node_72_2000_5005
theorem node_72_80_125125 : Node 720719999 26847 Allowed 72 80 125125 :=
  fork (r:=5) (m:=25025) (a:=72) (b:=80) five_prime node_360_80_25025 node_72_400_25025
theorem node_72_16_625625 : Node 720719999 26847 Allowed 72 16 625625 :=
  fork (r:=5) (m:=125125) (a:=72) (b:=16) five_prime node_360_16_125125 node_72_80_125125
theorem node_105000_48_143 : Node 720719999 26847 Allowed 105000 48 143 :=
  prune (by decide) (by decide)
theorem node_165000_336_13 : Node 720719999 26847 Allowed 165000 336 13 :=
  prune (by decide) (by decide)
theorem node_195000_3696_1 : Node 720719999 26847 Allowed 195000 3696 1 :=
  prune (by decide) (by decide)
theorem ord_17_48049_48048 : Order 17 48049 48048 := by
  have h0 := Residue.one 17 48049
  have h1 : Residue 17 48049 1 17 := h0.bit (t:=0) rfl
  have h2 : Residue 17 48049 2 289 := h1.sq (t:=0) rfl
  have h5 : Residue 17 48049 5 26436 := h2.bit (t:=29) rfl
  have h11 : Residue 17 48049 11 11843 := h5.bit (t:=247261) rfl
  have h23 : Residue 17 48049 23 27506 := h11.bit (t:=49623) rfl
  have h46 : Residue 17 48049 46 482 := h23.sq (t:=15746) rfl
  have h93 : Residue 17 48049 93 9490 := h46.bit (t:=82) rfl
  have h187 : Residue 17 48049 187 36413 := h93.bit (t:=31863) rfl
  have h375 : Residue 17 48049 375 1136 := h187.bit (t:=469113) rfl
  have h750 : Residue 17 48049 750 41222 := h375.sq (t:=26) rfl
  have h1501 : Residue 17 48049 1501 6783 := h750.bit (t:=601205) rfl
  have h3003 : Residue 17 48049 3003 12891 := h1501.bit (t:=16278) rfl
  have h6006 : Residue 17 48049 6006 24439 := h3003.sq (t:=3458) rfl
  have h12012 : Residue 17 48049 12012 15651 := h6006.sq (t:=12430) rfl
  have h24024 : Residue 17 48049 24024 48048 := h12012.sq (t:=5097) rfl
  have h48048 : Residue 17 48049 48048 1 := h24024.sq (t:=48047) rfl
  have f2 : Tests 17 48049 48048 2 := Tests.leaf primeTwo.arith (t:=24024) rfl
    (h24024.miss (by decide) (by decide) (by decide))
  have h3 : Residue 17 48049 3 4913 := h1.bit (t:=0) rfl
  have h7 : Residue 17 48049 7 213 := h3.bit (t:=8540) rfl
  have h15 : Residue 17 48049 15 2489 := h7.bit (t:=16) rfl
  have h31 : Residue 17 48049 31 41698 := h15.bit (t:=2191) rfl
  have h62 : Residue 17 48049 62 22090 := h31.sq (t:=36186) rfl
  have h125 : Residue 17 48049 125 38095 := h62.bit (t:=172645) rfl
  have h250 : Residue 17 48049 250 5078 := h125.sq (t:=30203) rfl
  have h500 : Residue 17 48049 500 31820 := h250.sq (t:=536) rfl
  have h1001 : Residue 17 48049 1001 21432 := h500.bit (t:=358232) rfl
  have h2002 : Residue 17 48049 2002 30233 := h1001.sq (t:=9559) rfl
  have h4004 : Residue 17 48049 4004 46211 := h2002.sq (t:=19022) rfl
  have h8008 : Residue 17 48049 8008 14814 := h4004.sq (t:=44443) rfl
  have h16016 : Residue 17 48049 16016 14813 := h8008.sq (t:=4567) rfl
  have f3 : Tests 17 48049 48048 3 := Tests.leaf primeThree.arith (t:=16016) rfl
    (h16016.miss (by decide) (by decide) (by decide))
  have h6 : Residue 17 48049 6 16971 := h3.sq (t:=502) rfl
  have h13 : Residue 17 48049 13 11148 := h6.bit (t:=101901) rfl
  have h26 : Residue 17 48049 26 23190 := h13.sq (t:=2586) rfl
  have h53 : Residue 17 48049 53 6568 := h26.bit (t:=190268) rfl
  have h107 : Residue 17 48049 107 32770 := h53.bit (t:=15262) rfl
  have h214 : Residue 17 48049 214 25799 := h107.sq (t:=22349) rfl
  have h429 : Residue 17 48049 429 39905 := h214.bit (t:=235488) rfl
  have h858 : Residue 17 48049 858 17116 := h429.sq (t:=33141) rfl
  have h1716 : Residue 17 48049 1716 2703 := h858.sq (t:=6097) rfl
  have h3432 : Residue 17 48049 3432 2761 := h1716.sq (t:=152) rfl
  have h6864 : Residue 17 48049 6864 31379 := h3432.sq (t:=158) rfl
  have f7 : Tests 17 48049 48048 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=6864) rfl
    (h6864.miss (by decide) (by decide) (by decide))
  have h4 : Residue 17 48049 4 35472 := h2.sq (t:=1) rfl
  have h8 : Residue 17 48049 8 3621 := h4.sq (t:=26187) rfl
  have h17 : Residue 17 48049 17 46635 := h8.bit (t:=4638) rfl
  have h34 : Residue 17 48049 34 29387 := h17.sq (t:=45262) rfl
  have h68 : Residue 17 48049 68 11092 := h34.sq (t:=17973) rfl
  have h136 : Residue 17 48049 136 27024 := h68.sq (t:=2560) rfl
  have h273 : Residue 17 48049 273 45074 := h136.bit (t:=258382) rfl
  have h546 : Residue 17 48049 546 9609 := h273.sq (t:=42283) rfl
  have h1092 : Residue 17 48049 1092 30752 := h546.sq (t:=1921) rfl
  have h2184 : Residue 17 48049 2184 33135 := h1092.sq (t:=19681) rfl
  have h4368 : Residue 17 48049 4368 8575 := h2184.sq (t:=22850) rfl
  have f11 : Tests 17 48049 48048 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=4368) rfl
    (h4368.miss (by decide) (by decide) (by decide))
  have h14 : Residue 17 48049 14 45369 := h7.sq (t:=0) rfl
  have h28 : Residue 17 48049 28 23099 := h14.sq (t:=42838) rfl
  have h57 : Residue 17 48049 57 38544 := h28.bit (t:=188777) rfl
  have h115 : Residue 17 48049 115 27189 := h57.bit (t:=525627) rfl
  have h231 : Residue 17 48049 231 37454 := h115.bit (t:=261547) rfl
  have h462 : Residue 17 48049 462 11561 := h231.sq (t:=29195) rfl
  have h924 : Residue 17 48049 924 32452 := h462.sq (t:=2781) rfl
  have h1848 : Residue 17 48049 1848 42371 := h924.sq (t:=21917) rfl
  have h3696 : Residue 17 48049 3696 46854 := h1848.sq (t:=37363) rfl
  have f13 : Tests 17 48049 48048 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=3696) rfl
    (h3696.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h48048 (((f2.pair f2).pair (f2.pair f2)).pair ((f3.pair f7).pair (f11.pair f13)))

theorem prime_48049 : Prime 48049 := lucas (a:=17) (k:=48048) (by decide) rfl ord_17_48049_48048

theorem test_15000_48049 : Case 720719999 Allowed 48049 15000 1 := by
  exact lower_tail (by decide)

theorem node_15000_48048_1 : Node 720719999 26847 Allowed 15000 48048 1 :=
  leaf (major (b:=1) prime_48049 rfl test_15000_48049)
theorem node_15000_3696_13 : Node 720719999 26847 Allowed 15000 3696 13 :=
  fork (r:=13) (m:=1) (a:=15000) (b:=3696) Spectrum.Records.prime_13 node_195000_3696_1 node_15000_48048_1
theorem node_15000_336_143 : Node 720719999 26847 Allowed 15000 336 143 :=
  fork (r:=11) (m:=13) (a:=15000) (b:=336) Spectrum.Records.prime_11 node_165000_336_13 node_15000_3696_13
theorem node_15000_48_1001 : Node 720719999 26847 Allowed 15000 48 1001 :=
  fork (r:=7) (m:=143) (a:=15000) (b:=48) Spectrum.Records.prime_7 node_105000_48_143 node_15000_336_143
theorem node_231000_240_13 : Node 720719999 26847 Allowed 231000 240 13 :=
  prune (by decide) (by decide)
theorem node_273000_2640_1 : Node 720719999 26847 Allowed 273000 2640 1 :=
  prune (by decide) (by decide)
theorem node_21000_34320_1 : Node 720719999 26847 Allowed 21000 34320 1 :=
  leaf (split_factor (a:=7) (b:=4903) (tiny (r:=7) (by decide) (by decide)) (tiny (r:=4903) (by decide) (by decide)))
theorem node_21000_2640_13 : Node 720719999 26847 Allowed 21000 2640 13 :=
  fork (r:=13) (m:=1) (a:=21000) (b:=2640) Spectrum.Records.prime_13 node_273000_2640_1 node_21000_34320_1
theorem node_21000_240_143 : Node 720719999 26847 Allowed 21000 240 143 :=
  fork (r:=11) (m:=13) (a:=21000) (b:=240) Spectrum.Records.prime_11 node_231000_240_13 node_21000_2640_13
theorem node_33000_1680_13 : Node 720719999 26847 Allowed 33000 1680 13 :=
  prune (by decide) (by decide)
theorem node_39000_18480_1 : Node 720719999 26847 Allowed 39000 18480 1 :=
  prune (by decide) (by decide)
theorem node_3000_240240_1 : Node 720719999 26847 Allowed 3000 240240 1 :=
  leaf (split_factor (a:=1591) (b:=151) (tiny (r:=1591) (by decide) (by decide)) (tiny (r:=151) (by decide) (by decide)))
theorem node_3000_18480_13 : Node 720719999 26847 Allowed 3000 18480 13 :=
  fork (r:=13) (m:=1) (a:=3000) (b:=18480) Spectrum.Records.prime_13 node_39000_18480_1 node_3000_240240_1
theorem node_3000_1680_143 : Node 720719999 26847 Allowed 3000 1680 143 :=
  fork (r:=11) (m:=13) (a:=3000) (b:=1680) Spectrum.Records.prime_11 node_33000_1680_13 node_3000_18480_13
theorem node_3000_240_1001 : Node 720719999 26847 Allowed 3000 240 1001 :=
  fork (r:=7) (m:=143) (a:=3000) (b:=240) Spectrum.Records.prime_7 node_21000_240_143 node_3000_1680_143
theorem node_3000_48_5005 : Node 720719999 26847 Allowed 3000 48 5005 :=
  fork (r:=5) (m:=1001) (a:=3000) (b:=48) five_prime node_15000_48_1001 node_3000_240_1001
theorem node_46200_1200_13 : Node 720719999 26847 Allowed 46200 1200 13 :=
  prune (by decide) (by decide)
theorem node_54600_13200_1 : Node 720719999 26847 Allowed 54600 13200 1 :=
  prune (by decide) (by decide)
theorem node_4200_171600_1 : Node 720719999 26847 Allowed 4200 171600 1 :=
  leaf (split_factor (a:=157) (b:=1093) (tiny (r:=157) (by decide) (by decide)) (tiny (r:=1093) (by decide) (by decide)))
theorem node_4200_13200_13 : Node 720719999 26847 Allowed 4200 13200 13 :=
  fork (r:=13) (m:=1) (a:=4200) (b:=13200) Spectrum.Records.prime_13 node_54600_13200_1 node_4200_171600_1
theorem node_4200_1200_143 : Node 720719999 26847 Allowed 4200 1200 143 :=
  fork (r:=11) (m:=13) (a:=4200) (b:=1200) Spectrum.Records.prime_11 node_46200_1200_13 node_4200_13200_13
theorem node_85800_8400_1 : Node 720719999 26847 Allowed 85800 8400 1 :=
  prune (by decide) (by decide)
theorem ord_17_109201_109200 : Order 17 109201 109200 := by
  have h0 := Residue.one 17 109201
  have h1 : Residue 17 109201 1 17 := h0.bit (t:=0) rfl
  have h3 : Residue 17 109201 3 4913 := h1.bit (t:=0) rfl
  have h6 : Residue 17 109201 6 4148 := h3.sq (t:=221) rfl
  have h13 : Residue 17 109201 13 60090 := h6.bit (t:=2678) rfl
  have h26 : Residue 17 109201 26 77035 := h13.sq (t:=33065) rfl
  have h53 : Residue 17 109201 53 71382 := h26.bit (t:=923843) rfl
  have h106 : Residue 17 109201 106 71264 := h53.sq (t:=46660) rfl
  have h213 : Residue 17 109201 213 78222 := h106.bit (t:=790610) rfl
  have h426 : Residue 17 109201 426 40053 := h213.sq (t:=56031) rfl
  have h853 : Residue 17 109201 853 51611 := h426.bit (t:=249742) rfl
  have h1706 : Residue 17 109201 1706 64529 := h853.sq (t:=24392) rfl
  have h3412 : Residue 17 109201 3412 48510 := h1706.sq (t:=38131) rfl
  have h6825 : Residue 17 109201 6825 47360 := h3412.bit (t:=366340) rfl
  have h13650 : Residue 17 109201 13650 90261 := h6825.sq (t:=20539) rfl
  have h27300 : Residue 17 109201 27300 107516 := h13650.sq (t:=74605) rfl
  have h54600 : Residue 17 109201 54600 109200 := h27300.sq (t:=105856) rfl
  have h109200 : Residue 17 109201 109200 1 := h54600.sq (t:=109199) rfl
  have f2 : Tests 17 109201 109200 2 := Tests.leaf primeTwo.arith (t:=54600) rfl
    (h54600.miss (by decide) (by decide) (by decide))
  have h2 : Residue 17 109201 2 289 := h1.sq (t:=0) rfl
  have h4 : Residue 17 109201 4 83521 := h2.sq (t:=0) rfl
  have h8 : Residue 17 109201 8 106762 := h4.sq (t:=63879) rfl
  have h17 : Residue 17 109201 17 8131 := h8.bit (t:=1774417) rfl
  have h35 : Residue 17 109201 35 27045 := h17.bit (t:=10292) rfl
  have h71 : Residue 17 109201 71 63359 := h35.bit (t:=113866) rfl
  have h142 : Residue 17 109201 142 24920 := h71.sq (t:=36761) rfl
  have h284 : Residue 17 109201 284 89514 := h142.sq (t:=5686) rfl
  have h568 : Residue 17 109201 568 23620 := h284.sq (t:=73376) rfl
  have h1137 : Residue 17 109201 1137 49548 := h568.bit (t:=86852) rfl
  have h2275 : Residue 17 109201 2275 88983 := h1137.bit (t:=382185) rfl
  have h4550 : Residue 17 109201 4550 28181 := h2275.sq (t:=72508) rfl
  have h9100 : Residue 17 109201 9100 59089 := h4550.sq (t:=7272) rfl
  have h18200 : Residue 17 109201 18200 26348 := h9100.sq (t:=31973) rfl
  have h36400 : Residue 17 109201 36400 26347 := h18200.sq (t:=6357) rfl
  have f3 : Tests 17 109201 109200 3 := Tests.leaf primeThree.arith (t:=36400) rfl
    (h36400.miss (by decide) (by decide) (by decide))
  have h5 : Residue 17 109201 5 244 := h2.bit (t:=13) rfl
  have h10 : Residue 17 109201 10 59536 := h5.sq (t:=0) rfl
  have h21 : Residue 17 109201 21 97433 := h10.bit (t:=551799) rfl
  have h42 : Residue 17 109201 42 18956 := h21.sq (t:=86933) rfl
  have h85 : Residue 17 109201 85 14173 := h42.bit (t:=55939) rfl
  have h170 : Residue 17 109201 170 53290 := h85.sq (t:=1839) rfl
  have h341 : Residue 17 109201 341 12007 := h170.bit (t:=442093) rfl
  have h682 : Residue 17 109201 682 22729 := h341.sq (t:=1320) rfl
  have h1365 : Residue 17 109201 1365 54474 := h682.bit (t:=80423) rfl
  have h2730 : Residue 17 109201 2730 97903 := h1365.sq (t:=27173) rfl
  have h5460 : Residue 17 109201 5460 98036 := h2730.sq (t:=87773) rfl
  have h10920 : Residue 17 109201 10920 58884 := h5460.sq (t:=88012) rfl
  have h21840 : Residue 17 109201 21840 84505 := h10920.sq (t:=31751) rfl
  have f5 : Tests 17 109201 109200 5 := Tests.leaf five_prime.arith (t:=21840) rfl
    (h21840.miss (by decide) (by decide) (by decide))
  have h7 : Residue 17 109201 7 70516 := h3.bit (t:=3757) rfl
  have h15 : Residue 17 109201 15 3051 := h7.bit (t:=774101) rfl
  have h30 : Residue 17 109201 30 26516 := h15.sq (t:=85) rfl
  have h60 : Residue 17 109201 60 62218 := h30.sq (t:=6438) rfl
  have h121 : Residue 17 109201 121 7273 := h60.bit (t:=602635) rfl
  have h243 : Residue 17 109201 243 79959 := h121.bit (t:=8234) rfl
  have h487 : Residue 17 109201 487 98071 := h243.bit (t:=995306) rfl
  have h975 : Residue 17 109201 975 75216 := h487.bit (t:=1497281) rfl
  have h1950 : Residue 17 109201 1950 70449 := h975.sq (t:=51807) rfl
  have h3900 : Residue 17 109201 3900 94553 := h1950.sq (t:=45448) rfl
  have h7800 : Residue 17 109201 7800 93140 := h3900.sq (t:=81869) rfl
  have h15600 : Residue 17 109201 15600 22959 := h7800.sq (t:=79441) rfl
  have f7 : Tests 17 109201 109200 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=15600) rfl
    (h15600.miss (by decide) (by decide) (by decide))
  have h16 : Residue 17 109201 16 51867 := h8.sq (t:=104377) rfl
  have h32 : Residue 17 109201 32 19054 := h16.sq (t:=24635) rfl
  have h65 : Residue 17 109201 65 2253 := h32.bit (t:=56519) rfl
  have h131 : Residue 17 109201 131 23363 := h65.bit (t:=790) rfl
  have h262 : Residue 17 109201 262 43171 := h131.sq (t:=4998) rfl
  have h525 : Residue 17 109201 525 30158 := h262.bit (t:=290139) rfl
  have h1050 : Residue 17 109201 1050 79036 := h525.sq (t:=8328) rfl
  have h2100 : Residue 17 109201 2100 64493 := h1050.sq (t:=57203) rfl
  have h4200 : Residue 17 109201 4200 99361 := h2100.sq (t:=38088) rfl
  have h8400 : Residue 17 109201 8400 73514 := h4200.sq (t:=90407) rfl
  have f13 : Tests 17 109201 109200 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=8400) rfl
    (h8400.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h109200 (((f2.pair f2).pair (f2.pair f2)).pair ((f3.pair f5).pair (f5.pair (f7.pair f13))))

theorem prime_109201 : Prime 109201 := lucas (a:=17) (k:=109200) (by decide) rfl ord_17_109201_109200

theorem test_6600_109201 : Case 720719999 Allowed 109201 6600 1 := by
  exact composite_q (nonprime (a:=7) (b:=943) (by decide) (by decide) rfl)

theorem node_6600_109200_1 : Node 720719999 26847 Allowed 6600 109200 1 :=
  leaf (major (b:=1) prime_109201 rfl test_6600_109201)
theorem node_6600_8400_13 : Node 720719999 26847 Allowed 6600 8400 13 :=
  fork (r:=13) (m:=1) (a:=6600) (b:=8400) Spectrum.Records.prime_13 node_85800_8400_1 node_6600_109200_1
theorem ord_34_92401_92400 : Order 34 92401 92400 := by
  have h0 := Residue.one 34 92401
  have h1 : Residue 34 92401 1 34 := h0.bit (t:=0) rfl
  have h2 : Residue 34 92401 2 1156 := h1.sq (t:=0) rfl
  have h5 : Residue 34 92401 5 66533 := h2.bit (t:=491) rfl
  have h11 : Residue 34 92401 11 57394 := h5.bit (t:=1628832) rfl
  have h22 : Residue 34 92401 22 67987 := h11.sq (t:=35649) rfl
  have h45 : Residue 34 92401 45 88144 := h22.bit (t:=1700802) rfl
  have h90 : Residue 34 92401 90 11453 := h45.sq (t:=84083) rfl
  have h180 : Residue 34 92401 180 54190 := h90.sq (t:=1419) rfl
  have h360 : Residue 34 92401 360 52320 := h180.sq (t:=31780) rfl
  have h721 : Residue 34 92401 721 1949 := h360.bit (t:=1007251) rfl
  have h1443 : Residue 34 92401 1443 68237 := h721.bit (t:=1397) rfl
  have h2887 : Residue 34 92401 2887 22812 := h1443.bit (t:=1713334) rfl
  have h5775 : Residue 34 92401 5775 41414 := h2887.bit (t:=191482) rfl
  have h11550 : Residue 34 92401 11550 64435 := h5775.sq (t:=18561) rfl
  have h23100 : Residue 34 92401 23100 15092 := h11550.sq (t:=44933) rfl
  have h46200 : Residue 34 92401 46200 92400 := h23100.sq (t:=2464) rfl
  have h92400 : Residue 34 92401 92400 1 := h46200.sq (t:=92399) rfl
  have f2 : Tests 34 92401 92400 2 := Tests.leaf primeTwo.arith (t:=46200) rfl
    (h46200.miss (by decide) (by decide) (by decide))
  have h3 : Residue 34 92401 3 39304 := h1.bit (t:=0) rfl
  have h7 : Residue 34 92401 7 34516 := h3.bit (t:=568428) rfl
  have h15 : Residue 34 92401 15 33532 := h7.bit (t:=438372) rfl
  have h30 : Residue 34 92401 30 59656 := h15.sq (t:=12168) rfl
  have h60 : Residue 34 92401 60 13821 := h30.sq (t:=38515) rfl
  have h120 : Residue 34 92401 120 27174 := h60.sq (t:=2067) rfl
  have h240 : Residue 34 92401 240 49885 := h120.sq (t:=7991) rfl
  have h481 : Residue 34 92401 481 71574 := h240.bit (t:=915676) rfl
  have h962 : Residue 34 92401 962 33635 := h481.sq (t:=55441) rfl
  have h1925 : Residue 34 92401 1925 53771 := h962.bit (t:=416279) rfl
  have h3850 : Residue 34 92401 3850 750 := h1925.sq (t:=31291) rfl
  have h7700 : Residue 34 92401 7700 8094 := h3850.sq (t:=6) rfl
  have h15400 : Residue 34 92401 15400 527 := h7700.sq (t:=709) rfl
  have h30800 : Residue 34 92401 30800 526 := h15400.sq (t:=3) rfl
  have f3 : Tests 34 92401 92400 3 := Tests.leaf primeThree.arith (t:=30800) rfl
    (h30800.miss (by decide) (by decide) (by decide))
  have h4 : Residue 34 92401 4 42722 := h2.sq (t:=14) rfl
  have h9 : Residue 34 92401 9 75665 := h4.bit (t:=671591) rfl
  have h18 : Residue 34 92401 18 26265 := h9.sq (t:=61960) rfl
  have h36 : Residue 34 92401 36 76760 := h18.sq (t:=7465) rfl
  have h72 : Residue 34 92401 72 55434 := h36.sq (t:=63766) rfl
  have h144 : Residue 34 92401 144 40700 := h72.sq (t:=33256) rfl
  have h288 : Residue 34 92401 288 17273 := h144.sq (t:=17927) rfl
  have h577 : Residue 34 92401 577 63003 := h288.bit (t:=109783) rfl
  have h1155 : Residue 34 92401 1155 76929 := h577.bit (t:=1460577) rfl
  have h2310 : Residue 34 92401 2310 64194 := h1155.sq (t:=64047) rfl
  have h4620 : Residue 34 92401 4620 62239 := h2310.sq (t:=44597) rfl
  have h9240 : Residue 34 92401 9240 58399 := h4620.sq (t:=41922) rfl
  have h18480 : Residue 34 92401 18480 14692 := h9240.sq (t:=36909) rfl
  have f5 : Tests 34 92401 92400 5 := Tests.leaf five_prime.arith (t:=18480) rfl
    (h18480.miss (by decide) (by decide) (by decide))
  have h6 : Residue 34 92401 6 44498 := h3.sq (t:=16718) rfl
  have h12 : Residue 34 92401 12 10975 := h6.sq (t:=21429) rfl
  have h25 : Residue 34 92401 25 16529 := h12.bit (t:=44321) rfl
  have h51 : Residue 34 92401 51 86465 := h25.bit (t:=100529) rfl
  have h103 : Residue 34 92401 103 48299 := h51.bit (t:=2750951) rfl
  have h206 : Residue 34 92401 206 37755 := h103.sq (t:=25246) rfl
  have h412 : Residue 34 92401 412 62199 := h206.sq (t:=15426) rfl
  have h825 : Residue 34 92401 825 88097 := h412.bit (t:=1423537) rfl
  have h1650 : Residue 34 92401 1650 44216 := h825.sq (t:=83993) rfl
  have h3300 : Residue 34 92401 3300 34298 := h1650.sq (t:=21158) rfl
  have h6600 : Residue 34 92401 6600 88074 := h3300.sq (t:=12730) rfl
  have h13200 : Residue 34 92401 13200 57927 := h6600.sq (t:=83949) rfl
  have f7 : Tests 34 92401 92400 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=13200) rfl
    (h13200.miss (by decide) (by decide) (by decide))
  have h8 : Residue 34 92401 8 64732 := h4.sq (t:=19752) rfl
  have h16 : Residue 34 92401 16 31276 := h8.sq (t:=45348) rfl
  have h32 : Residue 34 92401 32 31190 := h16.sq (t:=10586) rfl
  have h65 : Residue 34 92401 65 70242 := h32.bit (t:=357958) rfl
  have h131 : Residue 34 92401 131 80478 := h65.bit (t:=1815498) rfl
  have h262 : Residue 34 92401 262 45191 := h131.sq (t:=70093) rfl
  have h525 : Residue 34 92401 525 44894 := h262.bit (t:=751460) rfl
  have h1050 : Residue 34 92401 1050 20624 := h525.sq (t:=21812) rfl
  have h2100 : Residue 34 92401 2100 27573 := h1050.sq (t:=4603) rfl
  have h4200 : Residue 34 92401 4200 87302 := h2100.sq (t:=8227) rfl
  have h8400 : Residue 34 92401 8400 35120 := h4200.sq (t:=82484) rfl
  have f11 : Tests 34 92401 92400 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=8400) rfl
    (h8400.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h92400 (((f2.pair f2).pair (f2.pair f2)).pair ((f3.pair f5).pair (f5.pair (f7.pair f11))))

theorem prime_92401 : Prime 92401 := lucas (a:=34) (k:=92400) (by decide) rfl ord_34_92401_92400

theorem test_7800_92401 : Case 720719999 Allowed 92401 7800 1 := by
  exact composite_q (nonprime (a:=29) (b:=269) (by decide) (by decide) rfl)

theorem node_7800_92400_1 : Node 720719999 26847 Allowed 7800 92400 1 :=
  leaf (major (b:=1) prime_92401 rfl test_7800_92401)
theorem ord_31_1201201_1201200 : Order 31 1201201 1201200 := by
  have h0 := Residue.one 31 1201201
  have h1 : Residue 31 1201201 1 31 := h0.bit (t:=0) rfl
  have h2 : Residue 31 1201201 2 961 := h1.sq (t:=0) rfl
  have h4 : Residue 31 1201201 4 923521 := h2.sq (t:=0) rfl
  have h9 : Residue 31 1201201 9 162882 := h4.bit (t:=22010989) rfl
  have h18 : Residue 31 1201201 18 820638 := h9.sq (t:=22086) rfl
  have h36 : Residue 31 1201201 36 593600 := h18.sq (t:=560644) rfl
  have h73 : Residue 31 1201201 73 1199244 := h36.bit (t:=9093556) rfl
  have h146 : Residue 31 1201201 146 226246 := h73.sq (t:=1197290) rfl
  have h293 : Residue 31 1201201 293 288981 := h146.bit (t:=1321015) rfl
  have h586 : Residue 31 1201201 586 122439 := h293.sq (t:=69522) rfl
  have h1173 : Residue 31 1201201 1173 317863 := h586.bit (t:=386888) rfl
  have h2346 : Residue 31 1201201 2346 267056 := h1173.sq (t:=84113) rfl
  have h4692 : Residue 31 1201201 4692 163 := h2346.sq (t:=59373) rfl
  have h9384 : Residue 31 1201201 9384 26569 := h4692.sq (t:=0) rfl
  have h18768 : Residue 31 1201201 18768 806774 := h9384.sq (t:=587) rfl
  have h37537 : Residue 31 1201201 37537 62857 := h18768.bit (t:=16797699) rfl
  have h75075 : Residue 31 1201201 75075 615954 := h37537.bit (t:=101965) rfl
  have h150150 : Residue 31 1201201 150150 1195467 := h75075.sq (t:=315849) rfl
  have h300300 : Residue 31 1201201 300300 446329 := h150150.sq (t:=1189760) rfl
  have h600600 : Residue 31 1201201 600600 1201200 := h300300.sq (t:=165841) rfl
  have h1201200 : Residue 31 1201201 1201200 1 := h600600.sq (t:=1201199) rfl
  have f2 : Tests 31 1201201 1201200 2 := Tests.leaf primeTwo.arith (t:=600600) rfl
    (h600600.miss (by decide) (by decide) (by decide))
  have h3 : Residue 31 1201201 3 29791 := h1.bit (t:=0) rfl
  have h6 : Residue 31 1201201 6 1017343 := h3.sq (t:=738) rfl
  have h12 : Residue 31 1201201 12 766823 := h6.sq (t:=861626) rfl
  have h24 : Residue 31 1201201 24 795005 := h12.sq (t:=489524) rfl
  have h48 : Residue 31 1201201 48 623458 := h24.sq (t:=526167) rfl
  have h97 : Residue 31 1201201 97 931711 := h48.bit (t:=10031373) rfl
  have h195 : Residue 31 1201201 195 469634 := h97.bit (t:=22403117) rfl
  have h391 : Residue 31 1201201 391 418234 := h195.bit (t:=5692002) rfl
  have h782 : Residue 31 1201201 782 789136 := h391.sq (t:=145620) rfl
  have h1564 : Residue 31 1201201 1564 595669 := h782.sq (t:=518427) rfl
  have h3128 : Residue 31 1201201 3128 1196573 := h1564.sq (t:=295388) rfl
  have h6256 : Residue 31 1201201 6256 997967 := h3128.sq (t:=1191962) rfl
  have h12512 : Residue 31 1201201 12512 762371 := h6256.sq (t:=829118) rfl
  have h25025 : Residue 31 1201201 25025 910904 := h12512.bit (t:=14999567) rfl
  have h50050 : Residue 31 1201201 50050 890853 := h25025.sq (t:=690763) rfl
  have h100100 : Residue 31 1201201 100100 1182522 := h50050.sq (t:=660687) rfl
  have h200200 : Residue 31 1201201 200200 556751 := h100100.sq (t:=1164133) rfl
  have h400400 : Residue 31 1201201 400400 556750 := h200200.sq (t:=258051) rfl
  have f3 : Tests 31 1201201 1201200 3 := Tests.leaf primeThree.arith (t:=400400) rfl
    (h400400.miss (by decide) (by decide) (by decide))
  have h7 : Residue 31 1201201 7 306407 := h3.bit (t:=22904) rfl
  have h14 : Residue 31 1201201 14 580690 := h7.sq (t:=78159) rfl
  have h29 : Residue 31 1201201 29 81187 := h14.bit (t:=8702313) rfl
  have h58 : Residue 31 1201201 58 339082 := h29.sq (t:=5487) rfl
  have h117 : Residue 31 1201201 117 206385 := h58.bit (t:=2967259) rfl
  have h234 : Residue 31 1201201 234 180765 := h117.sq (t:=35460) rfl
  have h469 : Residue 31 1201201 469 756690 := h234.bit (t:=843285) rfl
  have h938 : Residue 31 1201201 938 873028 := h469.sq (t:=476672) rfl
  have h1876 : Residue 31 1201201 1876 238671 := h938.sq (t:=634513) rfl
  have h3753 : Residue 31 1201201 3753 850577 := h1876.bit (t:=1470094) rfl
  have h7507 : Residue 31 1201201 7507 55554 := h3753.bit (t:=18671245) rfl
  have h15015 : Residue 31 1201201 15015 397148 := h7507.bit (t:=79648) rfl
  have h30030 : Residue 31 1201201 30030 434197 := h15015.sq (t:=131307) rfl
  have h60060 : Residue 31 1201201 60060 940261 := h30030.sq (t:=156948) rfl
  have h120120 : Residue 31 1201201 120120 806116 := h60060.sq (t:=736005) rfl
  have h240240 : Residue 31 1201201 240240 892079 := h120120.sq (t:=540977) rfl
  have f5 : Tests 31 1201201 1201200 5 := Tests.leaf five_prime.arith (t:=240240) rfl
    (h240240.miss (by decide) (by decide) (by decide))
  have h5 : Residue 31 1201201 5 1001528 := h2.bit (t:=23) rfl
  have h10 : Residue 31 1201201 10 244538 := h5.sq (t:=835046) rfl
  have h20 : Residue 31 1201201 20 645262 := h10.sq (t:=49782) rfl
  have h41 : Residue 31 1201201 41 213473 := h20.bit (t:=10745291) rfl
  have h83 : Residue 31 1201201 83 718333 := h41.bit (t:=1176066) rfl
  have h167 : Residue 31 1201201 167 671628 := h83.bit (t:=13316731) rfl
  have h335 : Residue 31 1201201 335 813348 := h167.bit (t:=11641356) rfl
  have h670 : Residue 31 1201201 670 1145977 := h335.sq (t:=550727) rfl
  have h1340 : Residue 31 1201201 1340 1042038 := h670.sq (t:=1093291) rfl
  have h2681 : Residue 31 1201201 2681 1091462 := h1340.bit (t:=28022902) rfl
  have h5362 : Residue 31 1201201 5362 608096 := h2681.sq (t:=991748) rfl
  have h10725 : Residue 31 1201201 10725 216978 := h5362.bit (t:=9543118) rfl
  have h21450 : Residue 31 1201201 21450 781691 := h10725.sq (t:=39193) rfl
  have h42900 : Residue 31 1201201 42900 681590 := h21450.sq (t:=508691) rfl
  have h85800 : Residue 31 1201201 85800 441350 := h42900.sq (t:=386750) rfl
  have h171600 : Residue 31 1201201 171600 665938 := h85800.sq (t:=162162) rfl
  have f7 : Tests 31 1201201 1201200 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=171600) rfl
    (h171600.miss (by decide) (by decide) (by decide))
  have h13 : Residue 31 1201201 13 948694 := h6.bit (t:=26710425) rfl
  have h26 : Residue 31 1201201 26 35969 := h13.sq (t:=749267) rfl
  have h53 : Residue 31 1201201 53 1138803 := h26.bit (t:=33388) rfl
  have h106 : Residue 31 1201201 106 417963 := h53.sq (t:=1079646) rfl
  have h213 : Residue 31 1201201 213 171647 := h106.bit (t:=4508392) rfl
  have h426 : Residue 31 1201201 426 835682 := h213.sq (t:=24527) rfl
  have h853 : Residue 31 1201201 853 485402 := h426.bit (t:=18023042) rfl
  have h1706 : Residue 31 1201201 1706 726655 := h853.sq (t:=196149) rfl
  have h3412 : Residue 31 1201201 3412 1151043 := h1706.sq (t:=439582) rfl
  have h6825 : Residue 31 1201201 6825 196557 := h3412.bit (t:=34192362) rfl
  have h13650 : Residue 31 1201201 13650 426486 := h6825.sq (t:=32163) rfl
  have h27300 : Residue 31 1201201 27300 849173 := h13650.sq (t:=151423) rfl
  have h54600 : Residue 31 1201201 54600 610418 := h27300.sq (t:=600311) rfl
  have h109200 : Residue 31 1201201 109200 1188127 := h54600.sq (t:=310197) rfl
  have f11 : Tests 31 1201201 1201200 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=109200) rfl
    (h109200.miss (by decide) (by decide) (by decide))
  have h11 : Residue 31 1201201 11 373472 := h5.bit (t:=25886432) rfl
  have h22 : Residue 31 1201201 22 277066 := h11.sq (t:=116118) rfl
  have h45 : Residue 31 1201201 45 885509 := h22.bit (t:=1981127) rfl
  have h90 : Residue 31 1201201 90 194296 := h45.sq (t:=652785) rfl
  have h180 : Residue 31 1201201 180 791789 := h90.sq (t:=31427) rfl
  have h360 : Residue 31 1201201 360 195802 := h180.sq (t:=521919) rfl
  have h721 : Residue 31 1201201 721 27105 := h360.bit (t:=989419) rfl
  have h1443 : Residue 31 1201201 1443 340815 := h721.bit (t:=18960) rfl
  have h2887 : Residue 31 1201201 2887 192908 := h1443.bit (t:=2997667) rfl
  have h5775 : Residue 31 1201201 5775 565597 := h2887.bit (t:=960387) rfl
  have h11550 : Residue 31 1201201 11550 920893 := h5775.sq (t:=266316) rfl
  have h23100 : Residue 31 1201201 23100 816253 := h11550.sq (t:=705996) rfl
  have h46200 : Residue 31 1201201 46200 2540 := h23100.sq (t:=554669) rfl
  have h92400 : Residue 31 1201201 92400 445595 := h46200.sq (t:=5) rfl
  have f13 : Tests 31 1201201 1201200 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=92400) rfl
    (h92400.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1201200 (((f2.pair f2).pair (f2.pair (f2.pair f3))).pair ((f5.pair f5).pair (f7.pair (f11.pair f13))))

theorem prime_1201201 : Prime 1201201 := lucas (a:=31) (k:=1201200) (by decide) rfl ord_31_1201201_1201200

theorem test_600_1201201 : Case 720719999 Allowed 1201201 600 1 := by
  have h0 := Residue.one 1201201 601
  have h1 : Residue 1201201 601 1 403 := h0.bit (t:=1998) rfl
  have h3 : Residue 1201201 601 3 124 := h1.bit (t:=324602085) rfl
  have h6 : Residue 1201201 601 6 351 := h3.sq (t:=25) rfl
  have h12 : Residue 1201201 601 12 597 := h6.sq (t:=204) rfl
  have h25 : Residue 1201201 601 25 438 := h12.bit (t:=712344171) rfl
  have h50 : Residue 1201201 601 50 125 := h25.sq (t:=319) rfl
  have h100 : Residue 1201201 601 100 600 := h50.sq (t:=25) rfl
  have h200 : Residue 1201201 601 200 1 := h100.sq (t:=599) rfl
  exact early (i:=200) (by decide) (by decide) h200

theorem node_600_1201200_1 : Node 720719999 26847 Allowed 600 1201200 1 :=
  leaf (major (b:=1) prime_1201201 rfl test_600_1201201)
theorem node_600_92400_13 : Node 720719999 26847 Allowed 600 92400 13 :=
  fork (r:=13) (m:=1) (a:=600) (b:=92400) Spectrum.Records.prime_13 node_7800_92400_1 node_600_1201200_1
theorem node_600_8400_143 : Node 720719999 26847 Allowed 600 8400 143 :=
  fork (r:=11) (m:=13) (a:=600) (b:=8400) Spectrum.Records.prime_11 node_6600_8400_13 node_600_92400_13
theorem node_600_1200_1001 : Node 720719999 26847 Allowed 600 1200 1001 :=
  fork (r:=7) (m:=143) (a:=600) (b:=1200) Spectrum.Records.prime_7 node_4200_1200_143 node_600_8400_143
theorem node_600_240_5005 : Node 720719999 26847 Allowed 600 240 5005 :=
  fork (r:=5) (m:=1001) (a:=600) (b:=240) five_prime node_3000_240_1001 node_600_1200_1001
theorem node_600_48_25025 : Node 720719999 26847 Allowed 600 48 25025 :=
  fork (r:=5) (m:=5005) (a:=600) (b:=48) five_prime node_3000_48_5005 node_600_240_5005
theorem node_120120_6000_1 : Node 720719999 26847 Allowed 120120 6000 1 :=
  prune (by decide) (by decide)
theorem node_9240_78000_1 : Node 720719999 26847 Allowed 9240 78000 1 :=
  leaf (split_factor (a:=77) (b:=1013) (tiny (r:=77) (by decide) (by decide)) (tiny (r:=1013) (by decide) (by decide)))
theorem node_9240_6000_13 : Node 720719999 26847 Allowed 9240 6000 13 :=
  fork (r:=13) (m:=1) (a:=9240) (b:=6000) Spectrum.Records.prime_13 node_120120_6000_1 node_9240_78000_1
theorem node_10920_66000_1 : Node 720719999 26847 Allowed 10920 66000 1 :=
  leaf (split_factor (a:=13) (b:=5077) (tiny (r:=13) (by decide) (by decide)) (tiny (r:=5077) (by decide) (by decide)))
theorem ord_17_858001_858000 : Order 17 858001 858000 := by
  have h0 := Residue.one 17 858001
  have h1 : Residue 17 858001 1 17 := h0.bit (t:=0) rfl
  have h3 : Residue 17 858001 3 4913 := h1.bit (t:=0) rfl
  have h6 : Residue 17 858001 6 113541 := h3.sq (t:=28) rfl
  have h13 : Residue 17 858001 13 734151 := h6.bit (t:=255426) rfl
  have h26 : Residue 17 858001 26 338623 := h13.sq (t:=628178) rfl
  have h52 : Residue 17 858001 52 566487 := h26.sq (t:=133642) rfl
  have h104 : Residue 17 858001 104 561152 := h52.sq (t:=374017) rfl
  have h209 : Residue 17 858001 209 27665 := h104.bit (t:=6239103) rfl
  have h418 : Residue 17 858001 418 15333 := h209.sq (t:=892) rfl
  have h837 : Residue 17 858001 837 146455 := h418.bit (t:=4658) rfl
  have h1675 : Residue 17 858001 1675 16444 := h837.bit (t:=424981) rfl
  have h3351 : Residue 17 858001 3351 575955 := h1675.bit (t:=5357) rfl
  have h6703 : Residue 17 858001 6703 511810 := h3351.bit (t:=6572615) rfl
  have h13406 : Residue 17 858001 13406 54798 := h6703.sq (t:=305302) rfl
  have h26812 : Residue 17 858001 26812 675305 := h13406.sq (t:=3499) rfl
  have h53625 : Residue 17 858001 53625 423741 := h26812.bit (t:=9035684) rfl
  have h107250 : Residue 17 858001 107250 849809 := h53625.sq (t:=209272) rfl
  have h214500 : Residue 17 858001 214500 184786 := h107250.sq (t:=841695) rfl
  have h429000 : Residue 17 858001 429000 858000 := h214500.sq (t:=39796) rfl
  have h858000 : Residue 17 858001 858000 1 := h429000.sq (t:=857999) rfl
  have f2 : Tests 17 858001 858000 2 := Tests.leaf primeTwo.arith (t:=429000) rfl
    (h429000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 17 858001 2 289 := h1.sq (t:=0) rfl
  have h4 : Residue 17 858001 4 83521 := h2.sq (t:=0) rfl
  have h8 : Residue 17 858001 8 209311 := h4.sq (t:=8130) rfl
  have h17 : Residue 17 858001 17 842207 := h8.bit (t:=868050) rfl
  have h34 : Residue 17 858001 34 630146 := h17.sq (t:=826703) rfl
  have h69 : Residue 17 858001 69 138750 := h34.bit (t:=7867622) rfl
  have h139 : Residue 17 858001 139 661060 := h69.bit (t:=381440) rfl
  have h279 : Residue 17 858001 279 410696 := h139.bit (t:=8658504) rfl
  have h558 : Residue 17 858001 558 219830 := h279.sq (t:=196586) rfl
  have h1117 : Residue 17 858001 1117 655809 := h558.bit (t:=957491) rfl
  have h2234 : Residue 17 858001 2234 431217 := h1117.sq (t:=501264) rfl
  have h4468 : Residue 17 858001 4468 408367 := h2234.sq (t:=216722) rfl
  have h8937 : Residue 17 858001 8937 149543 := h4468.bit (t:=3304170) rfl
  have h17875 : Residue 17 858001 17875 329342 := h8937.bit (t:=443091) rfl
  have h35750 : Residue 17 858001 35750 240547 := h17875.sq (t:=126417) rfl
  have h71500 : Residue 17 858001 71500 129770 := h35750.sq (t:=67439) rfl
  have h143000 : Residue 17 858001 143000 267273 := h71500.sq (t:=19627) rfl
  have h286000 : Residue 17 858001 286000 267272 := h143000.sq (t:=83257) rfl
  have f3 : Tests 17 858001 858000 3 := Tests.leaf primeThree.arith (t:=286000) rfl
    (h286000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 17 858001 5 561856 := h2.bit (t:=1) rfl
  have h10 : Residue 17 858001 10 430809 := h5.sq (t:=367927) rfl
  have h20 : Residue 17 858001 20 482169 := h10.sq (t:=216312) rfl
  have h41 : Residue 17 858001 41 269158 := h20.bit (t:=4606379) rfl
  have h83 : Residue 17 858001 83 134979 := h41.bit (t:=1435409) rfl
  have h167 : Residue 17 858001 167 552509 := h83.bit (t:=360988) rfl
  have h335 : Residue 17 858001 335 647987 := h167.bit (t:=6048390) rfl
  have h670 : Residue 17 858001 670 338791 := h335.sq (t:=489378) rfl
  have h1340 : Residue 17 858001 1340 257906 := h670.sq (t:=133775) rfl
  have h2681 : Residue 17 858001 2681 632308 := h1340.bit (t:=1317904) rfl
  have h5362 : Residue 17 858001 5362 384882 := h2681.sq (t:=465982) rfl
  have h10725 : Residue 17 858001 10725 491653 := h5362.bit (t:=2935055) rfl
  have h21450 : Residue 17 858001 21450 624682 := h10725.sq (t:=281727) rfl
  have h42900 : Residue 17 858001 42900 166314 := h21450.sq (t:=454810) rfl
  have h85800 : Residue 17 858001 85800 110358 := h42900.sq (t:=32238) rfl
  have h171600 : Residue 17 858001 171600 421970 := h85800.sq (t:=14194) rfl
  have f5 : Tests 17 858001 858000 5 := Tests.leaf five_prime.arith (t:=171600) rfl
    (h171600.miss (by decide) (by decide) (by decide))
  have h9 : Residue 17 858001 9 126283 := h4.bit (t:=138214) rfl
  have h19 : Residue 17 858001 19 583540 := h9.bit (t:=315973) rfl
  have h38 : Residue 17 858001 38 642726 := h19.sq (t:=396874) rfl
  have h76 : Residue 17 858001 76 117612 := h38.sq (t:=481464) rfl
  have h152 : Residue 17 858001 152 748423 := h76.sq (t:=16121) rfl
  have h304 : Residue 17 858001 304 472090 := h152.sq (t:=652839) rfl
  have h609 : Residue 17 858001 609 487887 := h304.bit (t:=4415813) rfl
  have h1218 : Residue 17 858001 1218 223341 := h609.sq (t:=277428) rfl
  have h2437 : Residue 17 858001 2437 32456 := h1218.bit (t:=988321) rfl
  have h4875 : Residue 17 858001 4875 324041 := h2437.bit (t:=20871) rfl
  have h9750 : Residue 17 858001 9750 407301 := h4875.sq (t:=122380) rfl
  have h19500 : Residue 17 858001 19500 469252 := h9750.sq (t:=193349) rfl
  have h39000 : Residue 17 858001 39000 62864 := h19500.sq (t:=256640) rfl
  have h78000 : Residue 17 858001 78000 787891 := h39000.sq (t:=4605) rfl
  have f11 : Tests 17 858001 858000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=78000) rfl
    (h78000.miss (by decide) (by decide) (by decide))
  have h16 : Residue 17 858001 16 705660 := h8.sq (t:=51061) rfl
  have h32 : Residue 17 858001 32 569233 := h16.sq (t:=580367) rfl
  have h64 : Residue 17 858001 64 414637 := h32.sq (t:=377652) rfl
  have h128 : Residue 17 858001 128 175392 := h64.sq (t:=200377) rfl
  have h257 : Residue 17 858001 257 680779 := h128.bit (t:=609509) rfl
  have h515 : Residue 17 858001 515 101533 := h257.bit (t:=9182764) rfl
  have h1031 : Residue 17 858001 1031 299257 := h515.bit (t:=204256) rfl
  have h2062 : Residue 17 858001 2062 39673 := h1031.sq (t:=104376) rfl
  have h4125 : Residue 17 858001 4125 336608 := h2062.bit (t:=31185) rfl
  have h8250 : Residue 17 858001 8250 765608 := h4125.sq (t:=132056) rfl
  have h16500 : Residue 17 858001 16500 214500 := h8250.sq (t:=683164) rfl
  have h33000 : Residue 17 858001 33000 804376 := h16500.sq (t:=53624) rfl
  have h66000 : Residue 17 858001 66000 479274 := h33000.sq (t:=754102) rfl
  have f13 : Tests 17 858001 858000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=66000) rfl
    (h66000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h858000 (((f2.pair f2).pair (f2.pair (f2.pair f3))).pair ((f5.pair f5).pair (f5.pair (f11.pair f13))))

theorem prime_858001 : Prime 858001 := lucas (a:=17) (k:=858000) (by decide) rfl ord_17_858001_858000

theorem test_840_858001 : Case 720719999 Allowed 858001 840 1 := by
  exact composite_q (nonprime (a:=29) (b:=29) (by decide) (by decide) rfl)

theorem node_840_858000_1 : Node 720719999 26847 Allowed 840 858000 1 :=
  leaf (major (b:=1) prime_858001 rfl test_840_858001)
theorem node_840_66000_13 : Node 720719999 26847 Allowed 840 66000 13 :=
  fork (r:=13) (m:=1) (a:=840) (b:=66000) Spectrum.Records.prime_13 node_10920_66000_1 node_840_858000_1
theorem node_840_6000_143 : Node 720719999 26847 Allowed 840 6000 143 :=
  fork (r:=11) (m:=13) (a:=840) (b:=6000) Spectrum.Records.prime_11 node_9240_6000_13 node_840_66000_13
theorem node_17160_42000_1 : Node 720719999 26847 Allowed 17160 42000 1 :=
  leaf (split_factor (a:=97) (b:=433) (tiny (r:=97) (by decide) (by decide)) (tiny (r:=433) (by decide) (by decide)))
theorem ord_31_546001_546000 : Order 31 546001 546000 := by
  have h0 := Residue.one 31 546001
  have h1 : Residue 31 546001 1 31 := h0.bit (t:=0) rfl
  have h2 : Residue 31 546001 2 961 := h1.sq (t:=0) rfl
  have h4 : Residue 31 546001 4 377520 := h2.sq (t:=1) rfl
  have h8 : Residue 31 546001 8 347373 := h4.sq (t:=261027) rfl
  have h16 : Residue 31 546001 16 142126 := h8.sq (t:=221003) rfl
  have h33 : Residue 31 546001 33 537284 := h16.bit (t:=1146872) rfl
  have h66 : Residue 31 546001 66 91950 := h33.sq (t:=528706) rfl
  have h133 : Residue 31 546001 133 379467 := h66.bit (t:=480033) rfl
  have h266 : Residue 31 546001 266 544363 := h133.sq (t:=263726) rfl
  have h533 : Residue 31 546001 533 182212 := h266.bit (t:=16824627) rfl
  have h1066 : Residue 31 546001 1066 530137 := h533.sq (t:=60807) rfl
  have h2132 : Residue 31 546001 2132 506036 := h1066.sq (t:=514733) rfl
  have h4265 : Residue 31 546001 4265 229292 := h2132.bit (t:=14538884) rfl
  have h8531 : Residue 31 546001 8531 468173 := h4265.bit (t:=2985011) rfl
  have h17062 : Residue 31 546001 17062 408491 := h8531.sq (t:=401438) rfl
  have h34125 : Residue 31 546001 34125 519515 := h17062.bit (t:=9473996) rfl
  have h68250 : Residue 31 546001 68250 442912 := h34125.sq (t:=494313) rfl
  have h136500 : Residue 31 546001 136500 524458 := h68250.sq (t:=359286) rfl
  have h273000 : Residue 31 546001 273000 546000 := h136500.sq (t:=503764) rfl
  have h546000 : Residue 31 546001 546000 1 := h273000.sq (t:=545999) rfl
  have f2 : Tests 31 546001 546000 2 := Tests.leaf primeTwo.arith (t:=273000) rfl
    (h273000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 31 546001 5 237099 := h2.bit (t:=52) rfl
  have h11 : Residue 31 546001 11 232090 := h5.bit (t:=3191741) rfl
  have h22 : Residue 31 546001 22 39445 := h11.sq (t:=98655) rfl
  have h44 : Residue 31 546001 44 351176 := h22.sq (t:=2849) rfl
  have h88 : Residue 31 546001 88 429108 := h44.sq (t:=225868) rfl
  have h177 : Residue 31 546001 177 515128 := h88.bit (t:=10454456) rfl
  have h355 : Residue 31 546001 355 15883 := h177.bit (t:=15066021) rfl
  have h710 : Residue 31 546001 710 17227 := h355.sq (t:=462) rfl
  have h1421 : Residue 31 546001 1421 284550 := h710.bit (t:=16849) rfl
  have h2843 : Residue 31 546001 2843 390385 := h1421.bit (t:=4597115) rfl
  have h5687 : Residue 31 546001 5687 466219 := h2843.bit (t:=8652756) rfl
  have h11375 : Residue 31 546001 11375 345853 := h5687.bit (t:=12340938) rfl
  have h22750 : Residue 31 546001 22750 220536 := h11375.sq (t:=219073) rfl
  have h45500 : Residue 31 546001 45500 542220 := h22750.sq (t:=89076) rfl
  have h91000 : Residue 31 546001 91000 99935 := h45500.sq (t:=538465) rfl
  have h182000 : Residue 31 546001 182000 99934 := h91000.sq (t:=18291) rfl
  have f3 : Tests 31 546001 546000 3 := Tests.leaf primeThree.arith (t:=182000) rfl
    (h182000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 31 546001 3 29791 := h1.bit (t:=0) rfl
  have h6 : Residue 31 546001 6 252056 := h3.sq (t:=1625) rfl
  have h13 : Residue 31 546001 13 270082 := h6.bit (t:=3607134) rfl
  have h26 : Residue 31 546001 26 191127 := h13.sq (t:=133597) rfl
  have h53 : Residue 31 546001 53 77982 := h26.bit (t:=2074017) rfl
  have h106 : Residue 31 546001 106 379187 := h53.sq (t:=11137) rfl
  have h213 : Residue 31 546001 213 150563 := h106.bit (t:=8163476) rfl
  have h426 : Residue 31 546001 426 347451 := h213.sq (t:=41518) rfl
  have h853 : Residue 31 546001 853 77253 := h426.bit (t:=6854178) rfl
  have h1706 : Residue 31 546001 1706 235079 := h853.sq (t:=10930) rfl
  have h3412 : Residue 31 546001 3412 283029 := h1706.sq (t:=101212) rfl
  have h6825 : Residue 31 546001 6825 165970 := h3412.bit (t:=4548101) rfl
  have h13650 : Residue 31 546001 13650 290450 := h6825.sq (t:=50450) rfl
  have h27300 : Residue 31 546001 27300 225993 := h13650.sq (t:=154507) rfl
  have h54600 : Residue 31 546001 54600 448510 := h27300.sq (t:=93539) rfl
  have h109200 : Residue 31 546001 109200 255674 := h54600.sq (t:=368426) rfl
  have f5 : Tests 31 546001 546000 5 := Tests.leaf five_prime.arith (t:=109200) rfl
    (h109200.miss (by decide) (by decide) (by decide))
  have h9 : Residue 31 546001 9 394544 := h4.bit (t:=8091856) rfl
  have h19 : Residue 31 546001 19 383912 := h9.bit (t:=8838104) rfl
  have h38 : Residue 31 546001 38 367803 := h19.sq (t:=269941) rfl
  have h76 : Residue 31 546001 76 201046 := h38.sq (t:=247763) rfl
  have h152 : Residue 31 546001 152 132088 := h76.sq (t:=74028) rfl
  have h304 : Residue 31 546001 304 323790 := h152.sq (t:=31954) rfl
  have h609 : Residue 31 546001 609 148659 := h304.bit (t:=5952441) rfl
  have h1218 : Residue 31 546001 1218 107806 := h609.sq (t:=40475) rfl
  have h2437 : Residue 31 546001 2437 284853 := h1218.bit (t:=659863) rfl
  have h4875 : Residue 31 546001 4875 166968 := h2437.bit (t:=4606911) rfl
  have h9750 : Residue 31 546001 9750 47965 := h4875.sq (t:=51059) rfl
  have h19500 : Residue 31 546001 19500 339012 := h9750.sq (t:=4213) rfl
  have h39000 : Residue 31 546001 39000 293652 := h19500.sq (t:=210492) rfl
  have h78000 : Residue 31 546001 78000 467172 := h39000.sq (t:=157932) rfl
  have f7 : Tests 31 546001 546000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=78000) rfl
    (h78000.miss (by decide) (by decide) (by decide))
  have h10 : Residue 31 546001 10 218842 := h5.sq (t:=102959) rfl
  have h20 : Residue 31 546001 20 435251 := h10.sq (t:=87713) rfl
  have h41 : Residue 31 546001 41 71105 := h20.bit (t:=10755926) rfl
  have h82 : Residue 31 546001 82 497766 := h41.sq (t:=9259) rfl
  have h164 : Residue 31 546001 164 104964 := h82.sq (t:=453792) rfl
  have h328 : Residue 31 546001 328 233118 := h164.sq (t:=20178) rfl
  have h656 : Residue 31 546001 656 522394 := h328.sq (t:=99530) rfl
  have h1312 : Residue 31 546001 1312 369429 := h656.sq (t:=499807) rfl
  have h2625 : Residue 31 546001 2625 314547 := h1312.bit (t:=7748724) rfl
  have h5250 : Residue 31 546001 5250 66001 := h2625.sq (t:=181208) rfl
  have h10500 : Residue 31 546001 10500 136023 := h5250.sq (t:=7978) rfl
  have h21000 : Residue 31 546001 21000 466643 := h10500.sq (t:=33886) rfl
  have h42000 : Residue 31 546001 42000 116630 := h21000.sq (t:=398819) rfl
  have f13 : Tests 31 546001 546000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=42000) rfl
    (h42000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h546000 (((f2.pair f2).pair (f2.pair (f2.pair f3))).pair ((f5.pair f5).pair (f5.pair (f7.pair f13))))

theorem prime_546001 : Prime 546001 := lucas (a:=31) (k:=546000) (by decide) rfl ord_31_546001_546000

theorem test_1320_546001 : Case 720719999 Allowed 546001 1320 1 := by
  have h0 := Residue.one 546001 1321
  have h1 : Residue 546001 1321 1 428 := h0.bit (t:=413) rfl
  have h2 : Residue 546001 1321 2 886 := h1.sq (t:=138) rfl
  have h5 : Residue 546001 1321 5 432 := h2.bit (t:=324457684) rfl
  have h10 : Residue 546001 1321 10 363 := h5.sq (t:=141) rfl
  have h20 : Residue 546001 1321 20 990 := h10.sq (t:=99) rfl
  have h41 : Residue 546001 1321 41 571 := h20.bit (t:=405098849) rfl
  have h82 : Residue 546001 1321 82 1075 := h41.sq (t:=246) rfl
  have h165 : Residue 546001 1321 165 1 := h82.bit (t:=477647544) rfl
  have h330 : Residue 546001 1321 330 1 := h165.sq (t:=0) rfl
  have h660 : Residue 546001 1321 660 1 := h330.sq (t:=0) rfl
  exact early (i:=660) (by decide) (by decide) h660

theorem node_1320_546000_1 : Node 720719999 26847 Allowed 1320 546000 1 :=
  leaf (major (b:=1) prime_546001 rfl test_1320_546001)
theorem node_1320_42000_13 : Node 720719999 26847 Allowed 1320 42000 13 :=
  fork (r:=13) (m:=1) (a:=1320) (b:=42000) Spectrum.Records.prime_13 node_17160_42000_1 node_1320_546000_1
theorem node_1560_462000_1 : Node 720719999 26847 Allowed 1560 462000 1 :=
  leaf (split_factor (a:=1219) (b:=379) (tiny (r:=1219) (by decide) (by decide)) (tiny (r:=379) (by decide) (by decide)))
theorem node_120_6006000_1 : Node 720719999 26847 Allowed 120 6006000 1 :=
  leaf (split_factor (a:=2027) (b:=2963) (tiny (r:=2027) (by decide) (by decide)) (tiny (r:=2963) (by decide) (by decide)))
theorem node_120_462000_13 : Node 720719999 26847 Allowed 120 462000 13 :=
  fork (r:=13) (m:=1) (a:=120) (b:=462000) Spectrum.Records.prime_13 node_1560_462000_1 node_120_6006000_1
theorem node_120_42000_143 : Node 720719999 26847 Allowed 120 42000 143 :=
  fork (r:=11) (m:=13) (a:=120) (b:=42000) Spectrum.Records.prime_11 node_1320_42000_13 node_120_462000_13
theorem node_120_6000_1001 : Node 720719999 26847 Allowed 120 6000 1001 :=
  fork (r:=7) (m:=143) (a:=120) (b:=6000) Spectrum.Records.prime_7 node_840_6000_143 node_120_42000_143
theorem node_120_1200_5005 : Node 720719999 26847 Allowed 120 1200 5005 :=
  fork (r:=5) (m:=1001) (a:=120) (b:=1200) five_prime node_600_1200_1001 node_120_6000_1001
theorem node_120_240_25025 : Node 720719999 26847 Allowed 120 240 25025 :=
  fork (r:=5) (m:=5005) (a:=120) (b:=240) five_prime node_600_240_5005 node_120_1200_5005
theorem node_120_48_125125 : Node 720719999 26847 Allowed 120 48 125125 :=
  fork (r:=5) (m:=25025) (a:=120) (b:=48) five_prime node_600_48_25025 node_120_240_25025
theorem node_24024_30000_1 : Node 720719999 26847 Allowed 24024 30000 1 :=
  leaf (split_factor (a:=19) (b:=1579) (tiny (r:=19) (by decide) (by decide)) (tiny (r:=1579) (by decide) (by decide)))
theorem ord_7_390001_390000 : Order 7 390001 390000 := by
  have h0 := Residue.one 7 390001
  have h1 : Residue 7 390001 1 7 := h0.bit (t:=0) rfl
  have h2 : Residue 7 390001 2 49 := h1.sq (t:=0) rfl
  have h5 : Residue 7 390001 5 16807 := h2.bit (t:=0) rfl
  have h11 : Residue 7 390001 11 21673 := h5.bit (t:=5070) rfl
  have h23 : Residue 7 390001 23 324073 := h11.bit (t:=8430) rfl
  have h47 : Residue 7 390001 47 360275 := h23.bit (t:=1885028) rfl
  have h95 : Residue 7 390001 95 29672 := h47.bit (t:=2329703) rfl
  have h190 : Residue 7 390001 190 195327 := h95.sq (t:=2257) rfl
  have h380 : Residue 7 390001 380 9102 := h190.sq (t:=97827) rfl
  have h761 : Residue 7 390001 761 383342 := h380.bit (t:=1486) rfl
  have h1523 : Residue 7 390001 1523 345172 := h761.bit (t:=2637576) rfl
  have h3046 : Residue 7 390001 3046 354089 := h1523.sq (t:=305495) rfl
  have h6093 : Residue 7 390001 6093 349061 := h3046.bit (t:=2250386) rfl
  have h12187 : Residue 7 390001 12187 185117 := h6093.bit (t:=2186930) rfl
  have h24375 : Residue 7 390001 24375 210753 := h12187.bit (t:=615070) rfl
  have h48750 : Residue 7 390001 48750 3120 := h24375.sq (t:=113889) rfl
  have h97500 : Residue 7 390001 97500 374376 := h48750.sq (t:=24) rfl
  have h195000 : Residue 7 390001 195000 390000 := h97500.sq (t:=359376) rfl
  have h390000 : Residue 7 390001 390000 1 := h195000.sq (t:=389999) rfl
  have f2 : Tests 7 390001 390000 2 := Tests.leaf primeTwo.arith (t:=195000) rfl
    (h195000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 7 390001 3 343 := h1.bit (t:=0) rfl
  have h7 : Residue 7 390001 7 43541 := h3.bit (t:=2) rfl
  have h15 : Residue 7 390001 15 166740 := h7.bit (t:=34027) rfl
  have h31 : Residue 7 390001 31 24187 := h15.bit (t:=499013) rfl
  have h63 : Residue 7 390001 63 66283 := h31.bit (t:=10500) rfl
  have h126 : Residue 7 390001 126 74824 := h63.sq (t:=11265) rfl
  have h253 : Residue 7 390001 253 386345 := h126.bit (t:=100487) rfl
  have h507 : Residue 7 390001 507 354113 := h253.bit (t:=2679062) rfl
  have h1015 : Residue 7 390001 1015 376692 := h507.bit (t:=2250691) rfl
  have h2031 : Residue 7 390001 2031 93188 := h1015.bit (t:=2546860) rfl
  have h4062 : Residue 7 390001 4062 241078 := h2031.sq (t:=22266) rfl
  have h8125 : Residue 7 390001 8125 281437 := h4062.bit (t:=1043151) rfl
  have h16250 : Residue 7 390001 16250 311876 := h8125.sq (t:=203093) rfl
  have h32500 : Residue 7 390001 32500 389976 := h16250.sq (t:=249400) rfl
  have h65000 : Residue 7 390001 65000 625 := h32500.sq (t:=389951) rfl
  have h130000 : Residue 7 390001 130000 624 := h65000.sq (t:=1) rfl
  have f3 : Tests 7 390001 390000 3 := Tests.leaf primeThree.arith (t:=130000) rfl
    (h130000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 7 390001 4 2401 := h2.sq (t:=0) rfl
  have h9 : Residue 7 390001 9 183504 := h4.bit (t:=103) rfl
  have h19 : Residue 7 390001 19 201714 := h9.bit (t:=604398) rfl
  have h38 : Residue 7 390001 38 123467 := h19.sq (t:=104329) rfl
  have h76 : Residue 7 390001 76 131002 := h38.sq (t:=39087) rfl
  have h152 : Residue 7 390001 152 310001 := h76.sq (t:=44003) rfl
  have h304 : Residue 7 390001 304 83590 := h152.sq (t:=246411) rfl
  have h609 : Residue 7 390001 609 211288 := h304.bit (t:=125412) rfl
  have h1218 : Residue 7 390001 1218 374477 := h609.sq (t:=114467) rfl
  have h2437 : Residue 7 390001 2437 207707 := h1218.bit (t:=2516996) rfl
  have h4875 : Residue 7 390001 4875 60598 := h2437.bit (t:=774345) rfl
  have h9750 : Residue 7 390001 9750 258189 := h4875.sq (t:=9415) rfl
  have h19500 : Residue 7 390001 19500 248795 := h9750.sq (t:=170926) rfl
  have h39000 : Residue 7 390001 39000 333311 := h19500.sq (t:=158714) rfl
  have h78000 : Residue 7 390001 78000 147860 := h39000.sq (t:=284861) rfl
  have f5 : Tests 7 390001 390000 5 := Tests.leaf five_prime.arith (t:=78000) rfl
    (h78000.miss (by decide) (by decide) (by decide))
  have h14 : Residue 7 390001 14 23820 := h7.sq (t:=4861) rfl
  have h29 : Residue 7 390001 29 366617 := h14.bit (t:=10183) rfl
  have h58 : Residue 7 390001 58 30054 := h29.sq (t:=344635) rfl
  have h117 : Residue 7 390001 117 4200 := h58.bit (t:=16212) rfl
  have h234 : Residue 7 390001 234 89955 := h117.sq (t:=45) rfl
  have h468 : Residue 7 390001 468 161277 := h234.sq (t:=20748) rfl
  have h937 : Residue 7 390001 937 318254 := h468.bit (t:=466849) rfl
  have h1875 : Residue 7 390001 1875 61670 := h937.bit (t:=1817942) rfl
  have h3750 : Residue 7 390001 3750 289149 := h1875.sq (t:=9751) rfl
  have h7500 : Residue 7 390001 7500 289825 := h3750.sq (t:=214376) rfl
  have h15000 : Residue 7 390001 15000 115245 := h7500.sq (t:=215380) rfl
  have h30000 : Residue 7 390001 30000 315971 := h15000.sq (t:=34054) rfl
  have f13 : Tests 7 390001 390000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=30000) rfl
    (h30000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h390000 (((f2.pair f2).pair (f2.pair (f2.pair f3))).pair ((f5.pair f5).pair (f5.pair (f5.pair f13))))

theorem prime_390001 : Prime 390001 := lucas (a:=7) (k:=390000) (by decide) rfl ord_7_390001_390000

theorem test_1848_390001 : Case 720719999 Allowed 390001 1848 1 := by
  exact composite_q (nonprime (a:=43) (b:=43) (by decide) (by decide) rfl)

theorem node_1848_390000_1 : Node 720719999 26847 Allowed 1848 390000 1 :=
  leaf (major (b:=1) prime_390001 rfl test_1848_390001)
theorem node_1848_30000_13 : Node 720719999 26847 Allowed 1848 30000 13 :=
  fork (r:=13) (m:=1) (a:=1848) (b:=30000) Spectrum.Records.prime_13 node_24024_30000_1 node_1848_390000_1
theorem ord_6_47143_47142 : Order 6 47143 47142 := by
  have h0 := Residue.one 6 47143
  have h1 : Residue 6 47143 1 6 := h0.bit (t:=0) rfl
  have h2 : Residue 6 47143 2 36 := h1.sq (t:=0) rfl
  have h5 : Residue 6 47143 5 7776 := h2.bit (t:=0) rfl
  have h11 : Residue 6 47143 11 31671 := h5.bit (t:=7695) rfl
  have h23 : Residue 6 47143 23 38066 := h11.bit (t:=127660) rfl
  have h46 : Residue 6 47143 46 33108 := h23.sq (t:=30736) rfl
  have h92 : Residue 6 47143 92 17771 := h46.sq (t:=23251) rfl
  have h184 : Residue 6 47143 184 44627 := h92.sq (t:=6698) rfl
  have h368 : Residue 6 47143 368 13094 := h184.sq (t:=42245) rfl
  have h736 : Residue 6 47143 736 40888 := h368.sq (t:=3636) rfl
  have h1473 : Residue 6 47143 1473 25153 := h736.bit (t:=212777) rfl
  have h2946 : Residue 6 47143 2946 14349 := h1473.sq (t:=13420) rfl
  have h5892 : Residue 6 47143 5892 20320 := h2946.sq (t:=4367) rfl
  have h11785 : Residue 6 47143 11785 2607 := h5892.bit (t:=52551) rfl
  have h23571 : Residue 6 47143 23571 47142 := h11785.bit (t:=864) rfl
  have h47142 : Residue 6 47143 47142 1 := h23571.sq (t:=47141) rfl
  have f2 : Tests 6 47143 47142 2 := Tests.leaf primeTwo.arith (t:=23571) rfl
    (h23571.miss (by decide) (by decide) (by decide))
  have h3 : Residue 6 47143 3 216 := h1.bit (t:=0) rfl
  have h7 : Residue 6 47143 7 44221 := h3.bit (t:=5) rfl
  have h15 : Residue 6 47143 15 31206 := h7.bit (t:=248880) rfl
  have h30 : Residue 6 47143 30 28628 := h15.sq (t:=20656) rfl
  have h61 : Residue 6 47143 61 29403 := h30.bit (t:=104307) rfl
  have h122 : Residue 6 47143 122 28075 := h61.sq (t:=18338) rfl
  have h245 : Residue 6 47143 245 36562 := h122.bit (t:=100316) rfl
  have h491 : Residue 6 47143 491 4759 := h245.bit (t:=170135) rfl
  have h982 : Residue 6 47143 982 19441 := h491.sq (t:=480) rfl
  have h1964 : Residue 6 47143 1964 7050 := h982.sq (t:=8017) rfl
  have h3928 : Residue 6 47143 3928 13778 := h1964.sq (t:=1054) rfl
  have h7857 : Residue 6 47143 7857 24824 := h3928.bit (t:=24160) rfl
  have h15714 : Residue 6 47143 15714 24823 := h7857.sq (t:=13071) rfl
  have f3 : Tests 6 47143 47142 3 := Tests.leaf primeThree.arith (t:=15714) rfl
    (h15714.miss (by decide) (by decide) (by decide))
  have h60 : Residue 6 47143 60 28472 := h30.sq (t:=17384) rfl
  have h121 : Residue 6 47143 121 43965 := h60.bit (t:=103173) rfl
  have h243 : Residue 6 47143 243 19349 := h121.bit (t:=246007) rfl
  have h486 : Residue 6 47143 486 21238 := h243.sq (t:=7941) rfl
  have f97 : Tests 6 47143 47142 97 := Tests.leaf prime_97.arith (t:=486) rfl
    (h486.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h47142 ((f2.pair (f3.pair f3)).pair ((f3.pair f3).pair (f3.pair f97)))

theorem prime_47143 : Prime 47143 := lucas (a:=6) (k:=47142) (by decide) rfl ord_6_47143_47142

theorem test_2184_47143 : Case 720719999 Allowed 47143 2184 7 := by
  exact lower_tail (by decide)

theorem node_2184_330000_1 : Node 720719999 26847 Allowed 2184 330000 1 :=
  leaf (split_factor (a:=47143) (b:=7) (major (b:=7) prime_47143 rfl test_2184_47143) (tiny (r:=7) (by decide) (by decide)))
theorem node_168_4290000_1 : Node 720719999 26847 Allowed 168 4290000 1 :=
  leaf (split_factor (a:=6953) (b:=617) (tiny (r:=6953) (by decide) (by decide)) (tiny (r:=617) (by decide) (by decide)))
theorem node_168_330000_13 : Node 720719999 26847 Allowed 168 330000 13 :=
  fork (r:=13) (m:=1) (a:=168) (b:=330000) Spectrum.Records.prime_13 node_2184_330000_1 node_168_4290000_1
theorem node_168_30000_143 : Node 720719999 26847 Allowed 168 30000 143 :=
  fork (r:=11) (m:=13) (a:=168) (b:=30000) Spectrum.Records.prime_11 node_1848_30000_13 node_168_330000_13
theorem node_3432_210000_1 : Node 720719999 26847 Allowed 3432 210000 1 :=
  leaf (split_factor (a:=187) (b:=1123) (tiny (r:=187) (by decide) (by decide)) (tiny (r:=1123) (by decide) (by decide)))
theorem ord_11_2730001_2730000 : Order 11 2730001 2730000 := by
  have h0 := Residue.one 11 2730001
  have h1 : Residue 11 2730001 1 11 := h0.bit (t:=0) rfl
  have h2 : Residue 11 2730001 2 121 := h1.sq (t:=0) rfl
  have h5 : Residue 11 2730001 5 161051 := h2.bit (t:=0) rfl
  have h10 : Residue 11 2730001 10 2415101 := h5.sq (t:=9500) rfl
  have h20 : Residue 11 2730001 20 183677 := h10.sq (t:=2136524) rfl
  have h41 : Residue 11 2730001 41 1497682 := h20.bit (t:=135937) rfl
  have h83 : Residue 11 2730001 83 1706432 := h41.bit (t:=9037932) rfl
  have h166 : Residue 11 2730001 166 1013991 := h83.sq (t:=1066633) rfl
  have h333 : Residue 11 2730001 333 616052 := h166.bit (t:=4142839) rfl
  have h666 : Residue 11 2730001 666 787686 := h333.sq (t:=139018) rfl
  have h1333 : Residue 11 2730001 1333 1870579 := h666.bit (t:=2499977) rfl
  have h2666 : Residue 11 2730001 2666 1673533 := h1333.sq (t:=1281708) rfl
  have h5332 : Residue 11 2730001 5332 1946188 := h2666.sq (t:=1025901) rfl
  have h10664 : Residue 11 2730001 10664 663928 := h5332.sq (t:=1387416) rfl
  have h21328 : Residue 11 2730001 21328 777719 := h10664.sq (t:=161465) rfl
  have h42656 : Residue 11 2730001 42656 1471406 := h21328.sq (t:=221555) rfl
  have h85312 : Residue 11 2730001 85312 133783 := h42656.sq (t:=793053) rfl
  have h170625 : Residue 11 2730001 170625 49863 := h85312.bit (t:=72116) rfl
  have h341250 : Residue 11 2730001 341250 2017859 := h170625.sq (t:=910) rfl
  have h682500 : Residue 11 2730001 682500 2132397 := h341250.sq (t:=1491484) rfl
  have h1365000 : Residue 11 2730001 1365000 2730000 := h682500.sq (t:=1665609) rfl
  have h2730000 : Residue 11 2730001 2730000 1 := h1365000.sq (t:=2729999) rfl
  have f2 : Tests 11 2730001 2730000 2 := Tests.leaf primeTwo.arith (t:=1365000) rfl
    (h1365000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 11 2730001 3 1331 := h1.bit (t:=0) rfl
  have h6 : Residue 11 2730001 6 1771561 := h3.sq (t:=0) rfl
  have h13 : Residue 11 2730001 13 1288254 := h6.bit (t:=12645677) rfl
  have h27 : Residue 11 2730001 27 2576653 := h13.bit (t:=6687023) rfl
  have h55 : Residue 11 2730001 55 1375393 := h27.bit (t:=26751106) rfl
  have h111 : Residue 11 2730001 111 1176684 := h55.bit (t:=7622255) rfl
  have h222 : Residue 11 2730001 222 2438683 := h111.sq (t:=507173) rfl
  have h444 : Residue 11 2730001 444 1366038 := h222.sq (t:=2178451) rfl
  have h888 : Residue 11 2730001 888 393906 := h444.sq (t:=683538) rfl
  have h1777 : Residue 11 2730001 1777 1060002 := h888.bit (t:=625194) rfl
  have h3554 : Residue 11 2730001 3554 1348428 := h1777.sq (t:=411576) rfl
  have h7109 : Residue 11 2730001 7109 2426713 := h3554.bit (t:=7326311) rfl
  have h14218 : Residue 11 2730001 14218 1687251 := h7109.sq (t:=2157118) rfl
  have h28437 : Residue 11 2730001 28437 1976329 := h14218.bit (t:=11470682) rfl
  have h56875 : Residue 11 2730001 56875 1130694 := h28437.bit (t:=15737957) rfl
  have h113750 : Residue 11 2730001 113750 1263333 := h56875.sq (t:=468303) rfl
  have h227500 : Residue 11 2730001 227500 2544271 := h113750.sq (t:=584618) rfl
  have h455000 : Residue 11 2730001 455000 2070265 := h227500.sq (t:=2371176) rfl
  have h910000 : Residue 11 2730001 910000 2070264 := h455000.sq (t:=1569961) rfl
  have f3 : Tests 11 2730001 2730000 3 := Tests.leaf primeThree.arith (t:=910000) rfl
    (h910000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 11 2730001 4 14641 := h2.sq (t:=0) rfl
  have h8 : Residue 11 2730001 8 1418803 := h4.sq (t:=78) rfl
  have h16 : Residue 11 2730001 16 225446 := h8.sq (t:=737363) rfl
  have h33 : Residue 11 2730001 33 2523284 := h16.bit (t:=204792) rfl
  have h66 : Residue 11 2730001 66 1942437 := h33.sq (t:=2332219) rfl
  have h133 : Residue 11 2730001 133 905853 := h66.bit (t:=15202806) rfl
  have h266 : Residue 11 2730001 266 2337035 := h133.sq (t:=300574) rfl
  have h533 : Residue 11 2730001 533 206502 := h266.bit (t:=22006973) rfl
  have h1066 : Residue 11 2730001 1066 460384 := h533.sq (t:=15620) rfl
  have h2132 : Residue 11 2730001 2132 1609818 := h1066.sq (t:=77638) rfl
  have h4265 : Residue 11 2730001 4265 2592371 := h2132.bit (t:=10441993) rfl
  have h8531 : Residue 11 2730001 8531 319577 := h4265.bit (t:=27078474) rfl
  have h17062 : Residue 11 2730001 17062 121519 := h8531.sq (t:=37410) rfl
  have h34125 : Residue 11 2730001 34125 481471 := h17062.bit (t:=59500) rfl
  have h68250 : Residue 11 2730001 68250 1748928 := h34125.sq (t:=84913) rfl
  have h136500 : Residue 11 2730001 136500 1428764 := h68250.sq (t:=1120420) rfl
  have h273000 : Residue 11 2730001 273000 129943 := h136500.sq (t:=747753) rfl
  have h546000 : Residue 11 2730001 546000 127064 := h273000.sq (t:=6185) rfl
  have f5 : Tests 11 2730001 2730000 5 := Tests.leaf five_prime.arith (t:=546000) rfl
    (h546000.miss (by decide) (by decide) (by decide))
  have h11 : Residue 11 2730001 11 1996102 := h5.bit (t:=104509) rfl
  have h23 : Residue 11 2730001 23 1503998 := h11.bit (t:=16054446) rfl
  have h47 : Residue 11 2730001 47 1649722 := h23.bit (t:=9114322) rfl
  have h95 : Residue 11 2730001 95 84044 := h47.bit (t:=10966080) rfl
  have h190 : Residue 11 2730001 190 881349 := h95.sq (t:=2587) rfl
  have h380 : Residue 11 2730001 380 685268 := h190.sq (t:=284533) rfl
  have h761 : Residue 11 2730001 761 487935 := h380.bit (t:=1892129) rfl
  have h1523 : Residue 11 2730001 1523 1707177 := h761.bit (t:=959298) rfl
  have h3046 : Residue 11 2730001 3046 2521765 := h1523.sq (t:=1067564) rfl
  have h6093 : Residue 11 2730001 6093 1503937 := h3046.bit (t:=25623538) rfl
  have h12187 : Residue 11 2730001 12187 796076 := h6093.bit (t:=9113583) rfl
  have h24375 : Residue 11 2730001 24375 282018 := h12187.bit (t:=2553518) rfl
  have h48750 : Residue 11 2730001 48750 1033191 := h24375.sq (t:=29133) rfl
  have h97500 : Residue 11 2730001 97500 1381462 := h48750.sq (t:=391019) rfl
  have h195000 : Residue 11 2730001 195000 28383 := h97500.sq (t:=699061) rfl
  have h390000 : Residue 11 2730001 390000 244394 := h195000.sq (t:=295) rfl
  have f7 : Tests 11 2730001 2730000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=390000) rfl
    (h390000.miss (by decide) (by decide) (by decide))
  have h12 : Residue 11 2730001 12 117114 := h6.sq (t:=1149607) rfl
  have h25 : Residue 11 2730001 25 1803692 := h12.bit (t:=55264) rfl
  have h51 : Residue 11 2730001 51 1260955 := h25.bit (t:=13108549) rfl
  have h102 : Residue 11 2730001 102 329605 := h51.sq (t:=582420) rfl
  have h205 : Residue 11 2730001 205 648534 := h102.bit (t:=437741) rfl
  have h410 : Residue 11 2730001 410 1475092 := h205.sq (t:=154064) rfl
  have h820 : Residue 11 2730001 820 981433 := h410.sq (t:=797031) rfl
  have h1640 : Residue 11 2730001 1640 860665 := h820.sq (t:=352824) rfl
  have h3281 : Residue 11 2730001 3281 1819793 := h1640.bit (t:=2984682) rfl
  have h6562 : Residue 11 2730001 6562 2469793 := h3281.sq (t:=1213056) rfl
  have h13125 : Residue 11 2730001 13125 2283088 := h6562.bit (t:=24578251) rfl
  have h26250 : Residue 11 2730001 26250 1626408 := h13125.sq (t:=1909336) rfl
  have h52500 : Residue 11 2730001 52500 1273526 := h26250.sq (t:=968938) rfl
  have h105000 : Residue 11 2730001 105000 2178586 := h52500.sq (t:=594090) rfl
  have h210000 : Residue 11 2730001 210000 1910849 := h105000.sq (t:=1738547) rfl
  have f13 : Tests 11 2730001 2730000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=210000) rfl
    (h210000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h2730000 (((f2.pair f2).pair (f2.pair (f2.pair f3))).pair ((f5.pair (f5.pair f5)).pair (f5.pair (f7.pair f13))))

theorem prime_2730001 : Prime 2730001 := lucas (a:=11) (k:=2730000) (by decide) rfl ord_11_2730001_2730000

theorem test_264_2730001 : Case 720719999 Allowed 2730001 264 1 := by
  exact composite_q (nonprime (a:=5) (b:=53) (by decide) (by decide) rfl)

theorem node_264_2730000_1 : Node 720719999 26847 Allowed 264 2730000 1 :=
  leaf (major (b:=1) prime_2730001 rfl test_264_2730001)
theorem node_264_210000_13 : Node 720719999 26847 Allowed 264 210000 13 :=
  fork (r:=13) (m:=1) (a:=264) (b:=210000) Spectrum.Records.prime_13 node_3432_210000_1 node_264_2730000_1
theorem ord_3_881_880 : Order 3 881 880 := by
  have h0 := Residue.one 3 881
  have h1 : Residue 3 881 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 881 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 881 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 881 13 594 := h6.bit (t:=1809) rfl
  have h27 : Residue 3 881 27 427 := h13.bit (t:=1201) rfl
  have h55 : Residue 3 881 55 767 := h27.bit (t:=620) rfl
  have h110 : Residue 3 881 110 662 := h55.sq (t:=667) rfl
  have h220 : Residue 3 881 220 387 := h110.sq (t:=497) rfl
  have h440 : Residue 3 881 440 880 := h220.sq (t:=169) rfl
  have h880 : Residue 3 881 880 1 := h440.sq (t:=879) rfl
  have f2 : Tests 3 881 880 2 := Tests.leaf primeTwo.arith (t:=440) rfl
    (h440.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 881 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 881 5 243 := h2.bit (t:=0) rfl
  have h11 : Residue 3 881 11 66 := h5.bit (t:=201) rfl
  have h22 : Residue 3 881 22 832 := h11.sq (t:=4) rfl
  have h44 : Residue 3 881 44 639 := h22.sq (t:=785) rfl
  have h88 : Residue 3 881 88 418 := h44.sq (t:=463) rfl
  have h176 : Residue 3 881 176 286 := h88.sq (t:=198) rfl
  have f5 : Tests 3 881 880 5 := Tests.leaf five_prime.arith (t:=176) rfl
    (h176.miss (by decide) (by decide) (by decide))
  have h10 : Residue 3 881 10 22 := h5.sq (t:=67) rfl
  have h20 : Residue 3 881 20 484 := h10.sq (t:=0) rfl
  have h40 : Residue 3 881 40 791 := h20.sq (t:=265) rfl
  have h80 : Residue 3 881 80 171 := h40.sq (t:=710) rfl
  have f11 : Tests 3 881 880 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=80) rfl
    (h80.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h880 ((f2.pair (f2.pair f2)).pair (f2.pair (f5.pair f11)))

theorem prime_881 : Prime 881 := lucas (a:=3) (k:=880) (by decide) rfl ord_3_881_880

theorem ord_10_121579_121578 : Order 10 121579 121578 := by
  have h0 := Residue.one 10 121579
  have h1 : Residue 10 121579 1 10 := h0.bit (t:=0) rfl
  have h3 : Residue 10 121579 3 1000 := h1.bit (t:=0) rfl
  have h7 : Residue 10 121579 7 30522 := h3.bit (t:=82) rfl
  have h14 : Residue 10 121579 14 54186 := h7.sq (t:=7662) rfl
  have h29 : Residue 10 121579 29 19039 := h14.bit (t:=241499) rfl
  have h59 : Residue 10 121579 59 78904 := h29.bit (t:=29814) rfl
  have h118 : Residue 10 121579 118 23784 := h59.sq (t:=51208) rfl
  have h237 : Residue 10 121579 237 80427 := h118.bit (t:=46527) rfl
  have h474 : Residue 10 121579 474 13213 := h237.sq (t:=53204) rfl
  have h949 : Residue 10 121579 949 80829 := h474.bit (t:=14359) rfl
  have h1899 : Residue 10 121579 1899 443 := h949.bit (t:=537373) rfl
  have h3799 : Residue 10 121579 3799 17226 := h1899.bit (t:=16) rfl
  have h7598 : Residue 10 121579 7598 82316 := h3799.sq (t:=2440) rfl
  have h15197 : Residue 10 121579 15197 100806 := h7598.bit (t:=557326) rfl
  have h30394 : Residue 10 121579 30394 33658 := h15197.sq (t:=83582) rfl
  have h60789 : Residue 10 121579 60789 121578 := h30394.bit (t:=93178) rfl
  have h121578 : Residue 10 121579 121578 1 := h60789.sq (t:=121577) rfl
  have f2 : Tests 10 121579 121578 2 := Tests.leaf primeTwo.arith (t:=60789) rfl
    (h60789.miss (by decide) (by decide) (by decide))
  have h2 : Residue 10 121579 2 100 := h1.sq (t:=0) rfl
  have h4 : Residue 10 121579 4 10000 := h2.sq (t:=0) rfl
  have h9 : Residue 10 121579 9 12725 := h4.bit (t:=8225) rfl
  have h19 : Residue 10 121579 19 67128 := h9.bit (t:=13318) rfl
  have h39 : Residue 10 121579 39 8017 := h19.bit (t:=370637) rfl
  have h79 : Residue 10 121579 79 56296 := h39.bit (t:=5286) rfl
  have h158 : Residue 10 121579 158 39823 := h79.sq (t:=26067) rfl
  have h316 : Residue 10 121579 316 116432 := h158.sq (t:=13043) rfl
  have h633 : Residue 10 121579 633 117028 := h316.bit (t:=1115028) rfl
  have h1266 : Residue 10 121579 1266 43171 := h633.sq (t:=112647) rfl
  have h2532 : Residue 10 121579 2532 50750 := h1266.sq (t:=15329) rfl
  have h5065 : Residue 10 121579 5065 86482 := h2532.bit (t:=211842) rfl
  have h10131 : Residue 10 121579 10131 96126 := h5065.bit (t:=615166) rfl
  have h20263 : Residue 10 121579 20263 93496 := h10131.bit (t:=760016) rfl
  have h40526 : Residue 10 121579 40526 93495 := h20263.sq (t:=71899) rfl
  have f3 : Tests 10 121579 121578 3 := Tests.leaf primeThree.arith (t:=40526) rfl
    (h40526.miss (by decide) (by decide) (by decide))
  have h5 : Residue 10 121579 5 100000 := h2.bit (t:=0) rfl
  have h10 : Residue 10 121579 10 5671 := h5.sq (t:=82251) rfl
  have h20 : Residue 10 121579 20 63385 := h10.sq (t:=264) rfl
  have h41 : Residue 10 121579 41 72226 := h20.bit (t:=330456) rfl
  have h82 : Residue 10 121579 82 4923 := h41.sq (t:=42907) rfl
  have h165 : Residue 10 121579 165 52343 := h82.bit (t:=1993) rfl
  have h330 : Residue 10 121579 330 6884 := h165.sq (t:=22535) rfl
  have h660 : Residue 10 121579 660 95225 := h330.sq (t:=389) rfl
  have h1321 : Residue 10 121579 1321 11206 := h660.bit (t:=745836) rfl
  have h2643 : Residue 10 121579 2643 76448 := h1321.bit (t:=10328) rfl
  have h5286 : Residue 10 121579 5286 115753 := h2643.sq (t:=48069) rfl
  have f23 : Tests 10 121579 121578 23 := Tests.leaf Spectrum.Records.prime_23.arith (t:=5286) rfl
    (h5286.miss (by decide) (by decide) (by decide))
  have h8 : Residue 10 121579 8 62062 := h4.sq (t:=822) rfl
  have h17 : Residue 10 121579 17 83345 := h8.bit (t:=316805) rfl
  have h34 : Residue 10 121579 34 94439 := h17.sq (t:=57134) rfl
  have h69 : Residue 10 121579 69 53864 := h34.bit (t:=733574) rfl
  have h138 : Residue 10 121579 138 90819 := h69.sq (t:=23863) rfl
  have f881 : Tests 10 121579 121578 881 := Tests.leaf prime_881.arith (t:=138) rfl
    (h138.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h121578 ((f2.pair f3).pair (f23.pair f881))

theorem prime_121579 : Prime 121579 := lucas (a:=10) (k:=121578) (by decide) rfl ord_10_121579_121578

theorem test_312_121579 : Case 720719999 Allowed 121579 312 19 := by
  exact composite_q (nonprime (a:=7) (b:=847) (by decide) (by decide) rfl)

theorem node_312_2310000_1 : Node 720719999 26847 Allowed 312 2310000 1 :=
  leaf (split_factor (a:=121579) (b:=19) (major (b:=19) prime_121579 rfl test_312_121579) (tiny (r:=19) (by decide) (by decide)))
theorem ord_3_3257_3256 : Order 3 3257 3256 := by
  have h0 := Residue.one 3 3257
  have h1 : Residue 3 3257 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 3257 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 3257 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 3257 12 550 := h6.sq (t:=163) rfl
  have h25 : Residue 3 3257 25 2054 := h12.bit (t:=278) rfl
  have h50 : Residue 3 3257 50 1101 := h25.sq (t:=1295) rfl
  have h101 : Residue 3 3257 101 1791 := h50.bit (t:=1116) rfl
  have h203 : Residue 3 3257 203 1865 := h101.bit (t:=2954) rfl
  have h407 : Residue 3 3257 407 2504 := h203.bit (t:=3203) rfl
  have h814 : Residue 3 3257 814 291 := h407.sq (t:=1925) rfl
  have h1628 : Residue 3 3257 1628 3256 := h814.sq (t:=25) rfl
  have h3256 : Residue 3 3257 3256 1 := h1628.sq (t:=3255) rfl
  have f2 : Tests 3 3257 3256 2 := Tests.leaf primeTwo.arith (t:=1628) rfl
    (h1628.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 3257 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 3257 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 3257 9 141 := h4.bit (t:=6) rfl
  have h18 : Residue 3 3257 18 339 := h9.sq (t:=6) rfl
  have h37 : Residue 3 3257 37 2778 := h18.bit (t:=105) rfl
  have h74 : Residue 3 3257 74 1451 := h37.sq (t:=2369) rfl
  have h148 : Residue 3 3257 148 1379 := h74.sq (t:=646) rfl
  have h296 : Residue 3 3257 296 2810 := h148.sq (t:=583) rfl
  have f11 : Tests 3 3257 3256 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=296) rfl
    (h296.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 3257 5 243 := h2.bit (t:=0) rfl
  have h11 : Residue 3 3257 11 1269 := h5.bit (t:=54) rfl
  have h22 : Residue 3 3257 22 1403 := h11.sq (t:=494) rfl
  have h44 : Residue 3 3257 44 1181 := h22.sq (t:=604) rfl
  have h88 : Residue 3 3257 88 765 := h44.sq (t:=428) rfl
  have f37 : Tests 3 3257 3256 37 := Tests.leaf Spectrum.Records.prime_37.arith (t:=88) rfl
    (h88.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h3256 ((f2.pair f2).pair (f2.pair (f11.pair f37)))

theorem prime_3257 : Prime 3257 := lucas (a:=3) (k:=3256) (by decide) rfl ord_3_3257_3256

theorem ord_2_65141_65140 : Order 2 65141 65140 := by
  have h0 := Residue.one 2 65141
  have h1 : Residue 2 65141 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 65141 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 65141 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 65141 15 32768 := h7.bit (t:=0) rfl
  have h31 : Residue 2 65141 31 45442 := h15.bit (t:=32966) rfl
  have h63 : Residue 2 65141 63 11328 := h31.bit (t:=63400) rfl
  have h127 : Residue 2 65141 127 56769 := h63.bit (t:=3939) rfl
  have h254 : Residue 2 65141 254 63809 := h127.sq (t:=49472) rfl
  have h508 : Residue 2 65141 508 15417 := h254.sq (t:=62504) rfl
  have h1017 : Residue 2 65141 1017 33901 := h508.bit (t:=7297) rfl
  have h2035 : Residue 2 65141 2035 55417 := h1017.bit (t:=35285) rfl
  have h4071 : Residue 2 65141 4071 8029 := h2035.bit (t:=94289) rfl
  have h8142 : Residue 2 65141 8142 40392 := h4071.sq (t:=989) rfl
  have h16285 : Residue 2 65141 16285 49497 := h8142.bit (t:=50091) rfl
  have h32570 : Residue 2 65141 32570 65140 := h16285.sq (t:=37609) rfl
  have h65140 : Residue 2 65141 65140 1 := h32570.sq (t:=65139) rfl
  have f2 : Tests 2 65141 65140 2 := Tests.leaf primeTwo.arith (t:=32570) rfl
    (h32570.miss (by decide) (by decide) (by decide))
  have h6 : Residue 2 65141 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 65141 12 4096 := h6.sq (t:=0) rfl
  have h25 : Residue 2 65141 25 6817 := h12.bit (t:=515) rfl
  have h50 : Residue 2 65141 50 25956 := h25.sq (t:=713) rfl
  have h101 : Residue 2 65141 101 51428 := h50.bit (t:=20684) rfl
  have h203 : Residue 2 65141 203 33745 := h101.bit (t:=81203) rfl
  have h407 : Residue 2 65141 407 55549 := h203.bit (t:=34961) rfl
  have h814 : Residue 2 65141 814 27372 := h407.sq (t:=47369) rfl
  have h1628 : Residue 2 65141 1628 39743 := h814.sq (t:=11501) rfl
  have h3257 : Residue 2 65141 3257 64444 := h1628.bit (t:=48494) rfl
  have h6514 : Residue 2 65141 6514 29822 := h3257.sq (t:=63754) rfl
  have h13028 : Residue 2 65141 13028 46752 := h6514.sq (t:=13652) rfl
  have f5 : Tests 2 65141 65140 5 := Tests.leaf five_prime.arith (t:=13028) rfl
    (h13028.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 65141 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 65141 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 65141 10 1024 := h5.sq (t:=0) rfl
  have h20 : Residue 2 65141 20 6320 := h10.sq (t:=16) rfl
  have f3257 : Tests 2 65141 65140 3257 := Tests.leaf prime_3257.arith (t:=20) rfl
    (h20.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h65140 ((f2.pair f2).pair (f5.pair f3257))

theorem prime_65141 : Prime 65141 := lucas (a:=2) (k:=65140) (by decide) rfl ord_2_65141_65140

theorem test_24_65141 : Case 720719999 Allowed 65141 24 461 := by
  exact composite_q (nonprime (a:=5) (b:=2213) (by decide) (by decide) rfl)

theorem node_24_30030000_1 : Node 720719999 26847 Allowed 24 30030000 1 :=
  leaf (split_factor (a:=65141) (b:=461) (major (b:=461) prime_65141 rfl test_24_65141) (tiny (r:=461) (by decide) (by decide)))
theorem node_24_2310000_13 : Node 720719999 26847 Allowed 24 2310000 13 :=
  fork (r:=13) (m:=1) (a:=24) (b:=2310000) Spectrum.Records.prime_13 node_312_2310000_1 node_24_30030000_1
theorem node_24_210000_143 : Node 720719999 26847 Allowed 24 210000 143 :=
  fork (r:=11) (m:=13) (a:=24) (b:=210000) Spectrum.Records.prime_11 node_264_210000_13 node_24_2310000_13
theorem node_24_30000_1001 : Node 720719999 26847 Allowed 24 30000 1001 :=
  fork (r:=7) (m:=143) (a:=24) (b:=30000) Spectrum.Records.prime_7 node_168_30000_143 node_24_210000_143
theorem node_24_6000_5005 : Node 720719999 26847 Allowed 24 6000 5005 :=
  fork (r:=5) (m:=1001) (a:=24) (b:=6000) five_prime node_120_6000_1001 node_24_30000_1001
theorem node_24_1200_25025 : Node 720719999 26847 Allowed 24 1200 25025 :=
  fork (r:=5) (m:=5005) (a:=24) (b:=1200) five_prime node_120_1200_5005 node_24_6000_5005
theorem node_24_240_125125 : Node 720719999 26847 Allowed 24 240 125125 :=
  fork (r:=5) (m:=25025) (a:=24) (b:=240) five_prime node_120_240_25025 node_24_1200_25025
theorem node_24_48_625625 : Node 720719999 26847 Allowed 24 48 625625 :=
  fork (r:=5) (m:=125125) (a:=24) (b:=48) five_prime node_120_48_125125 node_24_240_125125
theorem node_24_16_1876875 : Node 720719999 26847 Allowed 24 16 1876875 :=
  fork (r:=3) (m:=625625) (a:=24) (b:=16) primeThree node_72_16_625625 node_24_48_625625
theorem node_35000_144_143 : Node 720719999 26847 Allowed 35000 144 143 :=
  prune (by decide) (by decide)
theorem node_55000_1008_13 : Node 720719999 26847 Allowed 55000 1008 13 :=
  prune (by decide) (by decide)
theorem node_65000_11088_1 : Node 720719999 26847 Allowed 65000 11088 1 :=
  prune (by decide) (by decide)
theorem node_5000_144144_1 : Node 720719999 26847 Allowed 5000 144144 1 :=
  leaf (split_factor (a:=635) (b:=227) (tiny (r:=635) (by decide) (by decide)) (tiny (r:=227) (by decide) (by decide)))
theorem node_5000_11088_13 : Node 720719999 26847 Allowed 5000 11088 13 :=
  fork (r:=13) (m:=1) (a:=5000) (b:=11088) Spectrum.Records.prime_13 node_65000_11088_1 node_5000_144144_1
theorem node_5000_1008_143 : Node 720719999 26847 Allowed 5000 1008 143 :=
  fork (r:=11) (m:=13) (a:=5000) (b:=1008) Spectrum.Records.prime_11 node_55000_1008_13 node_5000_11088_13
theorem node_5000_144_1001 : Node 720719999 26847 Allowed 5000 144 1001 :=
  fork (r:=7) (m:=143) (a:=5000) (b:=144) Spectrum.Records.prime_7 node_35000_144_143 node_5000_1008_143
theorem node_77000_720_13 : Node 720719999 26847 Allowed 77000 720 13 :=
  prune (by decide) (by decide)
theorem node_91000_7920_1 : Node 720719999 26847 Allowed 91000 7920 1 :=
  prune (by decide) (by decide)
theorem node_7000_102960_1 : Node 720719999 26847 Allowed 7000 102960 1 :=
  leaf (split_factor (a:=19) (b:=5419) (tiny (r:=19) (by decide) (by decide)) (tiny (r:=5419) (by decide) (by decide)))
theorem node_7000_7920_13 : Node 720719999 26847 Allowed 7000 7920 13 :=
  fork (r:=13) (m:=1) (a:=7000) (b:=7920) Spectrum.Records.prime_13 node_91000_7920_1 node_7000_102960_1
theorem node_7000_720_143 : Node 720719999 26847 Allowed 7000 720 143 :=
  fork (r:=11) (m:=13) (a:=7000) (b:=720) Spectrum.Records.prime_11 node_77000_720_13 node_7000_7920_13
theorem node_143000_5040_1 : Node 720719999 26847 Allowed 143000 5040 1 :=
  prune (by decide) (by decide)
theorem ord_17_65521_65520 : Order 17 65521 65520 := by
  have h0 := Residue.one 17 65521
  have h1 : Residue 17 65521 1 17 := h0.bit (t:=0) rfl
  have h3 : Residue 17 65521 3 4913 := h1.bit (t:=0) rfl
  have h7 : Residue 17 65521 7 46171 := h3.bit (t:=6262) rfl
  have h15 : Residue 17 65521 15 13913 := h7.bit (t:=553104) rfl
  have h31 : Residue 17 65521 31 55490 := h15.bit (t:=50223) rfl
  have h63 : Residue 17 65521 63 65111 := h31.bit (t:=798909) rfl
  have h127 : Residue 17 65521 127 40297 := h63.bit (t:=1099960) rfl
  have h255 : Residue 17 65521 255 46312 := h127.bit (t:=421321) rfl
  have h511 : Residue 17 65521 511 38121 := h255.bit (t:=556487) rfl
  have h1023 : Residue 17 65521 1023 18889 := h511.bit (t:=377048) rfl
  have h2047 : Residue 17 65521 2047 27924 := h1023.bit (t:=92573) rfl
  have h4095 : Residue 17 65521 4095 61640 := h2047.bit (t:=202312) rfl
  have h8190 : Residue 17 65521 8190 57852 := h4095.sq (t:=57988) rfl
  have h16380 : Residue 17 65521 16380 41224 := h8190.sq (t:=51080) rfl
  have h32760 : Residue 17 65521 32760 65520 := h16380.sq (t:=25936) rfl
  have h65520 : Residue 17 65521 65520 1 := h32760.sq (t:=65519) rfl
  have f2 : Tests 17 65521 65520 2 := Tests.leaf primeTwo.arith (t:=32760) rfl
    (h32760.miss (by decide) (by decide) (by decide))
  have h2 : Residue 17 65521 2 289 := h1.sq (t:=0) rfl
  have h5 : Residue 17 65521 5 43916 := h2.bit (t:=21) rfl
  have h10 : Residue 17 65521 10 4421 := h5.sq (t:=29435) rfl
  have h21 : Residue 17 65521 21 12106 := h10.bit (t:=5071) rfl
  have h42 : Residue 17 65521 42 50280 := h21.sq (t:=2236) rfl
  have h85 : Residue 17 65521 85 12228 := h42.bit (t:=655932) rfl
  have h170 : Residue 17 65521 170 5062 := h85.sq (t:=2282) rfl
  have h341 : Residue 17 65521 341 21740 := h170.bit (t:=6648) rfl
  have h682 : Residue 17 65521 682 24627 := h341.sq (t:=7213) rfl
  have h1365 : Residue 17 65521 1365 61675 := h682.bit (t:=157358) rfl
  have h2730 : Residue 17 65521 2730 49491 := h1365.sq (t:=58054) rfl
  have h5460 : Residue 17 65521 5460 53059 := h2730.sq (t:=37382) rfl
  have h10920 : Residue 17 65521 10920 16674 := h5460.sq (t:=42967) rfl
  have h21840 : Residue 17 65521 21840 16673 := h10920.sq (t:=4243) rfl
  have f3 : Tests 17 65521 65520 3 := Tests.leaf primeThree.arith (t:=21840) rfl
    (h21840.miss (by decide) (by decide) (by decide))
  have h6 : Residue 17 65521 6 25841 := h3.sq (t:=368) rfl
  have h12 : Residue 17 65521 12 32770 := h6.sq (t:=10191) rfl
  have h25 : Residue 17 65521 25 50675 := h12.bit (t:=278625) rfl
  have h51 : Residue 17 65521 51 44787 := h25.bit (t:=666278) rfl
  have h102 : Residue 17 65521 102 15475 := h51.sq (t:=30614) rfl
  have h204 : Residue 17 65521 204 61891 := h102.sq (t:=3654) rfl
  have h409 : Residue 17 65521 409 56522 := h204.bit (t:=993855) rfl
  have h819 : Residue 17 65521 819 32286 := h409.bit (t:=828902) rfl
  have h1638 : Residue 17 65521 1638 12207 := h819.sq (t:=15909) rfl
  have h3276 : Residue 17 65521 3276 16095 := h1638.sq (t:=2274) rfl
  have h6552 : Residue 17 65521 6552 44512 := h3276.sq (t:=3953) rfl
  have h13104 : Residue 17 65521 13104 28625 := h6552.sq (t:=30239) rfl
  have f5 : Tests 17 65521 65520 5 := Tests.leaf five_prime.arith (t:=13104) rfl
    (h13104.miss (by decide) (by decide) (by decide))
  have h4 : Residue 17 65521 4 18000 := h2.sq (t:=1) rfl
  have h9 : Residue 17 65521 9 42656 := h4.bit (t:=84064) rfl
  have h18 : Residue 17 65521 18 16166 := h9.sq (t:=27770) rfl
  have h36 : Residue 17 65521 36 41808 := h18.sq (t:=3988) rfl
  have h73 : Residue 17 65521 73 21978 := h36.bit (t:=453510) rfl
  have h146 : Residue 17 65521 146 11672 := h73.sq (t:=7372) rfl
  have h292 : Residue 17 65521 292 17425 := h146.sq (t:=2079) rfl
  have h585 : Residue 17 65521 585 41766 := h292.bit (t:=78779) rfl
  have h1170 : Residue 17 65521 1170 33173 := h585.sq (t:=26623) rfl
  have h2340 : Residue 17 65521 2340 22734 := h1170.sq (t:=16795) rfl
  have h4680 : Residue 17 65521 4680 5108 := h2340.sq (t:=7888) rfl
  have h9360 : Residue 17 65521 9360 14306 := h4680.sq (t:=398) rfl
  have f7 : Tests 17 65521 65520 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=9360) rfl
    (h9360.miss (by decide) (by decide) (by decide))
  have h19 : Residue 17 65521 19 12738 := h9.bit (t:=472094) rfl
  have h39 : Residue 17 65521 39 59890 := h19.bit (t:=42098) rfl
  have h78 : Residue 17 65521 78 61518 := h39.sq (t:=54742) rfl
  have h157 : Residue 17 65521 157 37356 := h78.bit (t:=981912) rfl
  have h315 : Residue 17 65521 315 10605 := h157.bit (t:=362067) rfl
  have h630 : Residue 17 65521 630 31989 := h315.sq (t:=1716) rfl
  have h1260 : Residue 17 65521 1260 54664 := h630.sq (t:=15617) rfl
  have h2520 : Residue 17 65521 2520 2170 := h1260.sq (t:=45606) rfl
  have h5040 : Residue 17 65521 5040 56909 := h2520.sq (t:=71) rfl
  have f13 : Tests 17 65521 65520 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=5040) rfl
    (h5040.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h65520 (((f2.pair f2).pair (f2.pair f2)).pair ((f3.pair f3).pair (f5.pair (f7.pair f13))))

theorem prime_65521 : Prime 65521 := lucas (a:=17) (k:=65520) (by decide) rfl ord_17_65521_65520

theorem test_11000_65521 : Case 720719999 Allowed 65521 11000 1 := by
  exact composite_q (nonprime (a:=3) (b:=3667) (by decide) (by decide) rfl)

theorem node_11000_65520_1 : Node 720719999 26847 Allowed 11000 65520 1 :=
  leaf (major (b:=1) prime_65521 rfl test_11000_65521)
theorem node_11000_5040_13 : Node 720719999 26847 Allowed 11000 5040 13 :=
  fork (r:=13) (m:=1) (a:=11000) (b:=5040) Spectrum.Records.prime_13 node_143000_5040_1 node_11000_65520_1
theorem ord_38_55441_55440 : Order 38 55441 55440 := by
  have h0 := Residue.one 38 55441
  have h1 : Residue 38 55441 1 38 := h0.bit (t:=0) rfl
  have h3 : Residue 38 55441 3 54872 := h1.bit (t:=0) rfl
  have h6 : Residue 38 55441 6 46556 := h3.sq (t:=54308) rfl
  have h13 : Residue 38 55441 13 40922 := h6.bit (t:=1485606) rfl
  have h27 : Residue 38 55441 27 3392 := h13.bit (t:=1147800) rfl
  have h54 : Residue 38 55441 54 29377 := h27.sq (t:=207) rfl
  have h108 : Residue 38 55441 108 13523 := h54.sq (t:=15566) rfl
  have h216 : Residue 38 55441 216 27111 := h108.sq (t:=3298) rfl
  have h433 : Residue 38 55441 433 6895 := h216.bit (t:=503783) rfl
  have h866 : Residue 38 55441 866 28088 := h433.sq (t:=857) rfl
  have h1732 : Residue 38 55441 1732 10314 := h866.sq (t:=14230) rfl
  have h3465 : Residue 38 55441 3465 17015 := h1732.bit (t:=72913) rfl
  have h6930 : Residue 38 55441 6930 52764 := h3465.sq (t:=5221) rfl
  have h13860 : Residue 38 55441 13860 14440 := h6930.sq (t:=50216) rfl
  have h27720 : Residue 38 55441 27720 55440 := h13860.sq (t:=3760) rfl
  have h55440 : Residue 38 55441 55440 1 := h27720.sq (t:=55439) rfl
  have f2 : Tests 38 55441 55440 2 := Tests.leaf primeTwo.arith (t:=27720) rfl
    (h27720.miss (by decide) (by decide) (by decide))
  have h2 : Residue 38 55441 2 1444 := h1.sq (t:=0) rfl
  have h4 : Residue 38 55441 4 33819 := h2.sq (t:=37) rfl
  have h9 : Residue 38 55441 9 10434 := h4.bit (t:=783924) rfl
  have h18 : Residue 38 55441 18 37673 := h9.sq (t:=1963) rfl
  have h36 : Residue 38 55441 36 20770 := h18.sq (t:=25599) rfl
  have h72 : Residue 38 55441 72 6479 := h36.sq (t:=7781) rfl
  have h144 : Residue 38 55441 144 8604 := h72.sq (t:=757) rfl
  have h288 : Residue 38 55441 288 15081 := h144.sq (t:=1335) rfl
  have h577 : Residue 38 55441 577 2710 := h288.bit (t:=155888) rfl
  have h1155 : Residue 38 55441 1155 41247 := h577.bit (t:=5033) rfl
  have h2310 : Residue 38 55441 2310 52483 := h1155.sq (t:=30686) rfl
  have h4620 : Residue 38 55441 4620 45527 := h2310.sq (t:=49682) rfl
  have h9240 : Residue 38 55441 9240 45944 := h4620.sq (t:=37385) rfl
  have h18480 : Residue 38 55441 18480 45943 := h9240.sq (t:=38073) rfl
  have f3 : Tests 38 55441 55440 3 := Tests.leaf primeThree.arith (t:=18480) rfl
    (h18480.miss (by decide) (by decide) (by decide))
  have h5 : Residue 38 55441 5 9979 := h2.bit (t:=1429) rfl
  have h10 : Residue 38 55441 10 8405 := h5.sq (t:=1796) rfl
  have h21 : Residue 38 55441 21 19730 := h10.bit (t:=48420) rfl
  have h43 : Residue 38 55441 43 46108 := h21.bit (t:=266812) rfl
  have h86 : Residue 38 55441 86 7078 := h43.sq (t:=38346) rfl
  have h173 : Residue 38 55441 173 49575 := h86.bit (t:=34337) rfl
  have h346 : Residue 38 55441 346 36536 := h173.sq (t:=44329) rfl
  have h693 : Residue 38 55441 693 2944 := h346.bit (t:=914944) rfl
  have h1386 : Residue 38 55441 1386 18340 := h693.sq (t:=156) rfl
  have h2772 : Residue 38 55441 2772 50494 := h1386.sq (t:=6066) rfl
  have h5544 : Residue 38 55441 5544 23328 := h2772.sq (t:=45988) rfl
  have h11088 : Residue 38 55441 11088 42169 := h5544.sq (t:=9815) rfl
  have f5 : Tests 38 55441 55440 5 := Tests.leaf five_prime.arith (t:=11088) rfl
    (h11088.miss (by decide) (by decide) (by decide))
  have h7 : Residue 38 55441 7 50457 := h3.bit (t:=2063735) rfl
  have h15 : Residue 38 55441 15 46703 := h7.bit (t:=1744999) rfl
  have h30 : Residue 38 55441 30 10387 := h15.sq (t:=39342) rfl
  have h61 : Residue 38 55441 61 4713 := h30.bit (t:=73949) rfl
  have h123 : Residue 38 55441 123 36238 := h61.bit (t:=15224) rfl
  have h247 : Residue 38 55441 247 40633 := h123.bit (t:=900079) rfl
  have h495 : Residue 38 55441 495 15737 := h247.bit (t:=1131645) rfl
  have h990 : Residue 38 55441 990 53663 := h495.sq (t:=4466) rfl
  have h1980 : Residue 38 55441 1980 1147 := h990.sq (t:=51942) rfl
  have h3960 : Residue 38 55441 3960 40466 := h1980.sq (t:=23) rfl
  have h7920 : Residue 38 55441 7920 47221 := h3960.sq (t:=29535) rfl
  have f7 : Tests 38 55441 55440 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=7920) rfl
    (h7920.miss (by decide) (by decide) (by decide))
  have h19 : Residue 38 55441 19 45549 := h9.bit (t:=74619) rfl
  have h39 : Residue 38 55441 39 46244 := h19.bit (t:=1422034) rfl
  have h78 : Residue 38 55441 78 37284 := h39.sq (t:=38572) rfl
  have h157 : Residue 38 55441 157 42538 := h78.bit (t:=952790) rfl
  have h315 : Residue 38 55441 315 38150 := h157.bit (t:=1240242) rfl
  have h630 : Residue 38 55441 630 40809 := h315.sq (t:=26251) rfl
  have h1260 : Residue 38 55441 1260 37723 := h630.sq (t:=30038) rfl
  have h2520 : Residue 38 55441 2520 20582 := h1260.sq (t:=25667) rfl
  have h5040 : Residue 38 55441 5040 49484 := h2520.sq (t:=7640) rfl
  have f11 : Tests 38 55441 55440 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=5040) rfl
    (h5040.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h55440 (((f2.pair f2).pair (f2.pair f2)).pair ((f3.pair f3).pair (f5.pair (f7.pair f11))))

theorem prime_55441 : Prime 55441 := lucas (a:=38) (k:=55440) (by decide) rfl ord_38_55441_55440

theorem test_13000_55441 : Case 720719999 Allowed 55441 13000 1 := by
  have h0 := Residue.one 55441 13001
  have h1 : Residue 55441 13001 1 3437 := h0.bit (t:=4) rfl
  have h2 : Residue 55441 13001 2 8061 := h1.sq (t:=908) rfl
  have h5 : Residue 55441 13001 5 1760 := h2.bit (t:=277097201) rfl
  have h10 : Residue 55441 13001 10 3362 := h5.sq (t:=238) rfl
  have h20 : Residue 55441 13001 20 5175 := h10.sq (t:=869) rfl
  have h40 : Residue 55441 13001 40 11566 := h20.sq (t:=2059) rfl
  have h81 : Residue 55441 13001 81 6940 := h40.bit (t:=570454056) rfl
  have h162 : Residue 55441 13001 162 7896 := h81.sq (t:=3704) rfl
  have h325 : Residue 55441 13001 325 1321 := h162.bit (t:=265869535) rfl
  have h650 : Residue 55441 13001 650 2907 := h325.sq (t:=134) rfl
  have h1300 : Residue 55441 13001 1300 13000 := h650.sq (t:=649) rfl
  have h2600 : Residue 55441 13001 2600 1 := h1300.sq (t:=12999) rfl
  exact early (i:=2600) (by decide) (by decide) h2600

theorem node_13000_55440_1 : Node 720719999 26847 Allowed 13000 55440 1 :=
  leaf (major (b:=1) prime_55441 rfl test_13000_55441)
theorem node_1000_720720_1 : Node 720719999 26847 Allowed 1000 720720 1 :=
  leaf (split_factor (a:=71) (b:=10151) (tiny (r:=71) (by decide) (by decide)) (tiny (r:=10151) (by decide) (by decide)))
theorem node_1000_55440_13 : Node 720719999 26847 Allowed 1000 55440 13 :=
  fork (r:=13) (m:=1) (a:=1000) (b:=55440) Spectrum.Records.prime_13 node_13000_55440_1 node_1000_720720_1
theorem node_1000_5040_143 : Node 720719999 26847 Allowed 1000 5040 143 :=
  fork (r:=11) (m:=13) (a:=1000) (b:=5040) Spectrum.Records.prime_11 node_11000_5040_13 node_1000_55440_13
theorem node_1000_720_1001 : Node 720719999 26847 Allowed 1000 720 1001 :=
  fork (r:=7) (m:=143) (a:=1000) (b:=720) Spectrum.Records.prime_7 node_7000_720_143 node_1000_5040_143
theorem node_1000_144_5005 : Node 720719999 26847 Allowed 1000 144 5005 :=
  fork (r:=5) (m:=1001) (a:=1000) (b:=144) five_prime node_5000_144_1001 node_1000_720_1001
theorem node_200200_3600_1 : Node 720719999 26847 Allowed 200200 3600 1 :=
  prune (by decide) (by decide)
theorem node_15400_46800_1 : Node 720719999 26847 Allowed 15400 46800 1 :=
  leaf (split_factor (a:=17) (b:=2753) (tiny (r:=17) (by decide) (by decide)) (tiny (r:=2753) (by decide) (by decide)))
theorem node_15400_3600_13 : Node 720719999 26847 Allowed 15400 3600 13 :=
  fork (r:=13) (m:=1) (a:=15400) (b:=3600) Spectrum.Records.prime_13 node_200200_3600_1 node_15400_46800_1
theorem node_18200_39600_1 : Node 720719999 26847 Allowed 18200 39600 1 :=
  leaf (split_factor (a:=199) (b:=199) (tiny (r:=199) (by decide) (by decide)) (tiny (r:=199) (by decide) (by decide)))
theorem node_1400_514800_1 : Node 720719999 26847 Allowed 1400 514800 1 :=
  leaf (split_factor (a:=1757) (b:=293) (tiny (r:=1757) (by decide) (by decide)) (tiny (r:=293) (by decide) (by decide)))
theorem node_1400_39600_13 : Node 720719999 26847 Allowed 1400 39600 13 :=
  fork (r:=13) (m:=1) (a:=1400) (b:=39600) Spectrum.Records.prime_13 node_18200_39600_1 node_1400_514800_1
theorem node_1400_3600_143 : Node 720719999 26847 Allowed 1400 3600 143 :=
  fork (r:=11) (m:=13) (a:=1400) (b:=3600) Spectrum.Records.prime_11 node_15400_3600_13 node_1400_39600_13
theorem node_28600_25200_1 : Node 720719999 26847 Allowed 28600 25200 1 :=
  prune (by decide) (by decide)
theorem node_2200_327600_1 : Node 720719999 26847 Allowed 2200 327600 1 :=
  leaf (split_factor (a:=83) (b:=3947) (tiny (r:=83) (by decide) (by decide)) (tiny (r:=3947) (by decide) (by decide)))
theorem node_2200_25200_13 : Node 720719999 26847 Allowed 2200 25200 13 :=
  fork (r:=13) (m:=1) (a:=2200) (b:=25200) Spectrum.Records.prime_13 node_28600_25200_1 node_2200_327600_1
theorem node_2600_277200_1 : Node 720719999 26847 Allowed 2600 277200 1 :=
  leaf (split_factor (a:=41) (b:=6761) (tiny (r:=41) (by decide) (by decide)) (tiny (r:=6761) (by decide) (by decide)))
theorem node_200_3603600_1 : Node 720719999 26847 Allowed 200 3603600 1 :=
  leaf (split_factor (a:=541) (b:=6661) (tiny (r:=541) (by decide) (by decide)) (tiny (r:=6661) (by decide) (by decide)))
theorem node_200_277200_13 : Node 720719999 26847 Allowed 200 277200 13 :=
  fork (r:=13) (m:=1) (a:=200) (b:=277200) Spectrum.Records.prime_13 node_2600_277200_1 node_200_3603600_1
theorem node_200_25200_143 : Node 720719999 26847 Allowed 200 25200 143 :=
  fork (r:=11) (m:=13) (a:=200) (b:=25200) Spectrum.Records.prime_11 node_2200_25200_13 node_200_277200_13
theorem node_200_3600_1001 : Node 720719999 26847 Allowed 200 3600 1001 :=
  fork (r:=7) (m:=143) (a:=200) (b:=3600) Spectrum.Records.prime_7 node_1400_3600_143 node_200_25200_143
theorem node_200_720_5005 : Node 720719999 26847 Allowed 200 720 5005 :=
  fork (r:=5) (m:=1001) (a:=200) (b:=720) five_prime node_1000_720_1001 node_200_3600_1001
theorem node_200_144_25025 : Node 720719999 26847 Allowed 200 144 25025 :=
  fork (r:=5) (m:=5005) (a:=200) (b:=144) five_prime node_1000_144_5005 node_200_720_5005
theorem node_40040_18000_1 : Node 720719999 26847 Allowed 40040 18000 1 :=
  prune (by decide) (by decide)
theorem node_3080_234000_1 : Node 720719999 26847 Allowed 3080 234000 1 :=
  leaf (split_factor (a:=29) (b:=8069) (tiny (r:=29) (by decide) (by decide)) (tiny (r:=8069) (by decide) (by decide)))
theorem node_3080_18000_13 : Node 720719999 26847 Allowed 3080 18000 13 :=
  fork (r:=13) (m:=1) (a:=3080) (b:=18000) Spectrum.Records.prime_13 node_40040_18000_1 node_3080_234000_1
theorem node_3640_198000_1 : Node 720719999 26847 Allowed 3640 198000 1 :=
  leaf (split_factor (a:=389) (b:=509) (tiny (r:=389) (by decide) (by decide)) (tiny (r:=509) (by decide) (by decide)))
theorem node_280_2574000_1 : Node 720719999 26847 Allowed 280 2574000 1 :=
  leaf (split_factor (a:=181) (b:=14221) (tiny (r:=181) (by decide) (by decide)) (tiny (r:=14221) (by decide) (by decide)))
theorem node_280_198000_13 : Node 720719999 26847 Allowed 280 198000 13 :=
  fork (r:=13) (m:=1) (a:=280) (b:=198000) Spectrum.Records.prime_13 node_3640_198000_1 node_280_2574000_1
theorem node_280_18000_143 : Node 720719999 26847 Allowed 280 18000 143 :=
  fork (r:=11) (m:=13) (a:=280) (b:=18000) Spectrum.Records.prime_11 node_3080_18000_13 node_280_198000_13
theorem ord_22_126001_126000 : Order 22 126001 126000 := by
  have h0 := Residue.one 22 126001
  have h1 : Residue 22 126001 1 22 := h0.bit (t:=0) rfl
  have h3 : Residue 22 126001 3 10648 := h1.bit (t:=0) rfl
  have h7 : Residue 22 126001 7 42092 := h3.bit (t:=19796) rfl
  have h15 : Residue 22 126001 15 44860 := h7.bit (t:=309348) rfl
  have h30 : Residue 22 126001 30 57629 := h15.sq (t:=15971) rfl
  have h61 : Residue 22 126001 61 36232 := h30.bit (t:=579870) rfl
  have h123 : Residue 22 126001 123 108919 := h61.bit (t:=229209) rfl
  have h246 : Residue 22 126001 246 102409 := h123.sq (t:=94152) rfl
  have h492 : Residue 22 126001 492 36047 := h246.sq (t:=83234) rfl
  have h984 : Residue 22 126001 984 63897 := h492.sq (t:=10312) rfl
  have h1968 : Residue 22 126001 1968 16206 := h984.sq (t:=32403) rfl
  have h3937 : Residue 22 126001 3937 55736 := h1968.bit (t:=45856) rfl
  have h7875 : Residue 22 126001 7875 94912 := h3937.bit (t:=542400) rfl
  have h15750 : Residue 22 126001 15750 98251 := h7875.sq (t:=71493) rfl
  have h31500 : Residue 22 126001 31500 70389 := h15750.sq (t:=76612) rfl
  have h63000 : Residue 22 126001 63000 126000 := h31500.sq (t:=39321) rfl
  have h126000 : Residue 22 126001 126000 1 := h63000.sq (t:=125999) rfl
  have f2 : Tests 22 126001 126000 2 := Tests.leaf primeTwo.arith (t:=63000) rfl
    (h63000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 22 126001 2 484 := h1.sq (t:=0) rfl
  have h5 : Residue 22 126001 5 113592 := h2.bit (t:=40) rfl
  have h10 : Residue 22 126001 10 10059 := h5.sq (t:=102405) rfl
  have h20 : Residue 22 126001 20 4678 := h10.sq (t:=803) rfl
  have h41 : Residue 22 126001 41 117228 := h20.bit (t:=3820) rfl
  have h82 : Residue 22 126001 82 104919 := h41.sq (t:=109065) rfl
  have h164 : Residue 22 126001 164 45197 := h82.sq (t:=87364) rfl
  have h328 : Residue 22 126001 328 40597 := h164.sq (t:=16212) rfl
  have h656 : Residue 22 126001 656 23329 := h328.sq (t:=13080) rfl
  have h1312 : Residue 22 126001 1312 43922 := h656.sq (t:=4319) rfl
  have h2625 : Residue 22 126001 2625 83017 := h1312.bit (t:=336831) rfl
  have h5250 : Residue 22 126001 5250 71593 := h2625.sq (t:=54696) rfl
  have h10500 : Residue 22 126001 10500 88971 := h5250.sq (t:=40678) rfl
  have h21000 : Residue 22 126001 21000 78018 := h10500.sq (t:=62823) rfl
  have h42000 : Residue 22 126001 42000 78017 := h21000.sq (t:=48307) rfl
  have f3 : Tests 22 126001 126000 3 := Tests.leaf primeThree.arith (t:=42000) rfl
    (h42000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 22 126001 6 105005 := h3.sq (t:=899) rfl
  have h12 : Residue 22 126001 12 80518 := h6.sq (t:=87507) rfl
  have h24 : Residue 22 126001 24 18871 := h12.sq (t:=51453) rfl
  have h49 : Residue 22 126001 49 31924 := h24.bit (t:=62178) rfl
  have h98 : Residue 22 126001 98 45688 := h49.sq (t:=8088) rfl
  have h196 : Residue 22 126001 196 60778 := h98.sq (t:=16566) rfl
  have h393 : Residue 22 126001 393 119276 := h196.bit (t:=644972) rfl
  have h787 : Residue 22 126001 787 59854 := h393.bit (t:=2484018) rfl
  have h1575 : Residue 22 126001 1575 17441 := h787.bit (t:=625511) rfl
  have h3150 : Residue 22 126001 3150 22067 := h1575.sq (t:=2414) rfl
  have h6300 : Residue 22 126001 6300 84625 := h3150.sq (t:=3864) rfl
  have h12600 : Residue 22 126001 12600 123790 := h6300.sq (t:=56835) rfl
  have h25200 : Residue 22 126001 25200 100483 := h12600.sq (t:=121617) rfl
  have f5 : Tests 22 126001 126000 5 := Tests.leaf five_prime.arith (t:=25200) rfl
    (h25200.miss (by decide) (by decide) (by decide))
  have h4 : Residue 22 126001 4 108255 := h2.sq (t:=1) rfl
  have h8 : Residue 22 126001 8 44017 := h4.sq (t:=93008) rfl
  have h17 : Residue 22 126001 17 40068 := h8.bit (t:=338290) rfl
  have h35 : Residue 22 126001 35 63415 := h17.bit (t:=280313) rfl
  have h70 : Residue 22 126001 70 14309 := h35.sq (t:=31916) rfl
  have h140 : Residue 22 126001 140 121857 := h70.sq (t:=1624) rfl
  have h281 : Residue 22 126001 281 49194 := h140.bit (t:=2592684) rfl
  have h562 : Residue 22 126001 562 74430 := h281.sq (t:=19206) rfl
  have h1125 : Residue 22 126001 1125 42537 := h562.bit (t:=967263) rfl
  have h2250 : Residue 22 126001 2250 22009 := h1125.sq (t:=14360) rfl
  have h4500 : Residue 22 126001 4500 48237 := h2250.sq (t:=3844) rfl
  have h9000 : Residue 22 126001 9000 73703 := h4500.sq (t:=18466) rfl
  have h18000 : Residue 22 126001 18000 103098 := h9000.sq (t:=43111) rfl
  have f7 : Tests 22 126001 126000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=18000) rfl
    (h18000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h126000 (((f2.pair f2).pair (f2.pair (f2.pair f3))).pair ((f3.pair f5).pair (f5.pair (f5.pair f7))))

theorem prime_126001 : Prime 126001 := lucas (a:=22) (k:=126000) (by decide) rfl ord_22_126001_126000

theorem test_5720_126001 : Case 720719999 Allowed 126001 5720 1 := by
  exact composite_q (nonprime (a:=3) (b:=1907) (by decide) (by decide) rfl)

theorem node_5720_126000_1 : Node 720719999 26847 Allowed 5720 126000 1 :=
  leaf (major (b:=1) prime_126001 rfl test_5720_126001)
theorem ord_2_3011_3010 : Order 2 3011 3010 := by
  have h0 := Residue.one 2 3011
  have h1 : Residue 2 3011 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 3011 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 3011 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 3011 11 2048 := h5.bit (t:=0) rfl
  have h23 : Residue 2 3011 23 2973 := h11.bit (t:=2785) rfl
  have h47 : Residue 2 3011 47 2888 := h23.bit (t:=5870) rfl
  have h94 : Residue 2 3011 94 74 := h47.sq (t:=2770) rfl
  have h188 : Residue 2 3011 188 2465 := h94.sq (t:=1) rfl
  have h376 : Residue 2 3011 376 27 := h188.sq (t:=2018) rfl
  have h752 : Residue 2 3011 752 729 := h376.sq (t:=0) rfl
  have h1505 : Residue 2 3011 1505 3010 := h752.bit (t:=352) rfl
  have h3010 : Residue 2 3011 3010 1 := h1505.sq (t:=3009) rfl
  have f2 : Tests 2 3011 3010 2 := Tests.leaf primeTwo.arith (t:=1505) rfl
    (h1505.miss (by decide) (by decide) (by decide))
  have h4 : Residue 2 3011 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 3011 9 512 := h4.bit (t:=0) rfl
  have h18 : Residue 2 3011 18 187 := h9.sq (t:=87) rfl
  have h37 : Residue 2 3011 37 685 := h18.bit (t:=23) rfl
  have h75 : Residue 2 3011 75 2029 := h37.bit (t:=311) rfl
  have h150 : Residue 2 3011 150 804 := h75.sq (t:=1367) rfl
  have h301 : Residue 2 3011 301 1113 := h150.bit (t:=429) rfl
  have h602 : Residue 2 3011 602 1248 := h301.sq (t:=411) rfl
  have f5 : Tests 2 3011 3010 5 := Tests.leaf five_prime.arith (t:=602) rfl
    (h602.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 3011 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 3011 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 3011 13 2170 := h6.bit (t:=2) rfl
  have h26 : Residue 2 3011 26 2707 := h13.sq (t:=1563) rfl
  have h53 : Residue 2 3011 53 1161 := h26.bit (t:=4867) rfl
  have h107 : Residue 2 3011 107 997 := h53.bit (t:=895) rfl
  have h215 : Residue 2 3011 215 758 := h107.bit (t:=660) rfl
  have h430 : Residue 2 3011 430 2474 := h215.sq (t:=190) rfl
  have f7 : Tests 2 3011 3010 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=430) rfl
    (h430.miss (by decide) (by decide) (by decide))
  have h8 : Residue 2 3011 8 256 := h4.sq (t:=0) rfl
  have h17 : Residue 2 3011 17 1599 := h8.bit (t:=43) rfl
  have h35 : Residue 2 3011 35 924 := h17.bit (t:=1698) rfl
  have h70 : Residue 2 3011 70 1663 := h35.sq (t:=283) rfl
  have f43 : Tests 2 3011 3010 43 := Tests.leaf prime_43.arith (t:=70) rfl
    (h70.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h3010 ((f2.pair f5).pair (f7.pair f43))

theorem prime_3011 : Prime 3011 := lucas (a:=2) (k:=3010) (by decide) rfl ord_2_3011_3010

theorem ord_3_96353_96352 : Order 3 96353 96352 := by
  have h0 := Residue.one 3 96353
  have h1 : Residue 3 96353 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 96353 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 96353 5 243 := h2.bit (t:=0) rfl
  have h11 : Residue 3 96353 11 80794 := h5.bit (t:=1) rfl
  have h23 : Residue 3 96353 23 34882 := h11.bit (t:=203242) rfl
  have h47 : Residue 3 96353 47 24720 := h23.bit (t:=37884) rfl
  have h94 : Residue 3 96353 94 7674 := h47.sq (t:=6342) rfl
  have h188 : Residue 3 96353 188 18593 := h94.sq (t:=611) rfl
  have h376 : Residue 3 96353 376 81438 := h188.sq (t:=3587) rfl
  have h752 : Residue 3 96353 752 74501 := h376.sq (t:=68831) rfl
  have h1505 : Residue 3 96353 1505 49661 := h752.bit (t:=172814) rfl
  have h3011 : Residue 3 96353 3011 83305 := h1505.bit (t:=76786) rfl
  have h6022 : Residue 3 96353 6022 90906 := h3011.sq (t:=72023) rfl
  have h12044 : Residue 3 96353 12044 89438 := h6022.sq (t:=85766) rfl
  have h24088 : Residue 3 96353 24088 26137 := h12044.sq (t:=83019) rfl
  have h48176 : Residue 3 96353 48176 96352 := h24088.sq (t:=7089) rfl
  have h96352 : Residue 3 96353 96352 1 := h48176.sq (t:=96351) rfl
  have f2 : Tests 3 96353 96352 2 := Tests.leaf primeTwo.arith (t:=48176) rfl
    (h48176.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 96353 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 96353 8 6561 := h4.sq (t:=0) rfl
  have h16 : Residue 3 96353 16 73283 := h8.sq (t:=446) rfl
  have h32 : Residue 3 96353 32 67281 := h16.sq (t:=55736) rfl
  have f3011 : Tests 3 96353 96352 3011 := Tests.leaf prime_3011.arith (t:=32) rfl
    (h32.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h96352 ((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f3011)))

theorem prime_96353 : Prime 96353 := lucas (a:=3) (k:=96352) (by decide) rfl ord_3_96353_96352

theorem test_440_96353 : Case 720719999 Allowed 96353 440 17 := by
  have h0 := Residue.one 96353 7481
  have h1 : Residue 96353 7481 1 6581 := h0.bit (t:=12) rfl
  have h3 : Residue 96353 7481 3 1007 := h1.bit (t:=557813946) rfl
  have h6 : Residue 96353 7481 6 4114 := h3.sq (t:=135) rfl
  have h13 : Residue 96353 7481 13 1598 := h6.bit (t:=217988790) rfl
  have h27 : Residue 96353 7481 27 1891 := h13.bit (t:=32889641) rfl
  have h55 : Residue 96353 7481 55 3376 := h27.bit (t:=46056257) rfl
  have h110 : Residue 96353 7481 110 3813 := h55.sq (t:=1523) rfl
  have h220 : Residue 96353 7481 220 3386 := h110.sq (t:=1943) rfl
  have h440 : Residue 96353 7481 440 4104 := h220.sq (t:=1532) rfl
  exact no_return (h440.miss (by decide) (by decide) (by decide))

theorem node_440_1638000_1 : Node 720719999 26847 Allowed 440 1638000 1 :=
  leaf (split_factor (a:=96353) (b:=17) (major (b:=17) prime_96353 rfl test_440_96353) (tiny (r:=17) (by decide) (by decide)))
theorem node_440_126000_13 : Node 720719999 26847 Allowed 440 126000 13 :=
  fork (r:=13) (m:=1) (a:=440) (b:=126000) Spectrum.Records.prime_13 node_5720_126000_1 node_440_1638000_1
theorem node_520_1386000_1 : Node 720719999 26847 Allowed 520 1386000 1 :=
  leaf (split_factor (a:=257) (b:=5393) (tiny (r:=257) (by decide) (by decide)) (tiny (r:=5393) (by decide) (by decide)))
theorem node_40_18018000_1 : Node 720719999 26847 Allowed 40 18018000 1 :=
  leaf (split_factor (a:=10397) (b:=1733) (tiny (r:=10397) (by decide) (by decide)) (tiny (r:=1733) (by decide) (by decide)))
theorem node_40_1386000_13 : Node 720719999 26847 Allowed 40 1386000 13 :=
  fork (r:=13) (m:=1) (a:=40) (b:=1386000) Spectrum.Records.prime_13 node_520_1386000_1 node_40_18018000_1
theorem node_40_126000_143 : Node 720719999 26847 Allowed 40 126000 143 :=
  fork (r:=11) (m:=13) (a:=40) (b:=126000) Spectrum.Records.prime_11 node_440_126000_13 node_40_1386000_13
theorem node_40_18000_1001 : Node 720719999 26847 Allowed 40 18000 1001 :=
  fork (r:=7) (m:=143) (a:=40) (b:=18000) Spectrum.Records.prime_7 node_280_18000_143 node_40_126000_143
theorem node_40_3600_5005 : Node 720719999 26847 Allowed 40 3600 5005 :=
  fork (r:=5) (m:=1001) (a:=40) (b:=3600) five_prime node_200_3600_1001 node_40_18000_1001
theorem node_40_720_25025 : Node 720719999 26847 Allowed 40 720 25025 :=
  fork (r:=5) (m:=5005) (a:=40) (b:=720) five_prime node_200_720_5005 node_40_3600_5005
theorem node_40_144_125125 : Node 720719999 26847 Allowed 40 144 125125 :=
  fork (r:=5) (m:=25025) (a:=40) (b:=144) five_prime node_200_144_25025 node_40_720_25025
theorem ord_13_90001_90000 : Order 13 90001 90000 := by
  have h0 := Residue.one 13 90001
  have h1 : Residue 13 90001 1 13 := h0.bit (t:=0) rfl
  have h2 : Residue 13 90001 2 169 := h1.sq (t:=0) rfl
  have h5 : Residue 13 90001 5 11289 := h2.bit (t:=4) rfl
  have h10 : Residue 13 90001 10 105 := h5.sq (t:=1416) rfl
  have h21 : Residue 13 90001 21 53324 := h10.bit (t:=1) rfl
  have h43 : Residue 13 90001 43 75973 := h21.bit (t:=410715) rfl
  have h87 : Residue 13 90001 87 13768 := h43.bit (t:=833709) rfl
  have h175 : Residue 13 90001 175 24332 := h87.bit (t:=27380) rfl
  have h351 : Residue 13 90001 351 75396 := h175.bit (t:=85516) rfl
  have h703 : Residue 13 90001 703 47515 := h351.bit (t:=821093) rfl
  have h1406 : Residue 13 90001 1406 140 := h703.sq (t:=25085) rfl
  have h2812 : Residue 13 90001 2812 19600 := h1406.sq (t:=0) rfl
  have h5625 : Residue 13 90001 5625 14511 := h2812.bit (t:=55489) rfl
  have h11250 : Residue 13 90001 11250 56782 := h5625.sq (t:=2339) rfl
  have h22500 : Residue 13 90001 22500 89701 := h11250.sq (t:=35823) rfl
  have h45000 : Residue 13 90001 45000 90000 := h22500.sq (t:=89401) rfl
  have h90000 : Residue 13 90001 90000 1 := h45000.sq (t:=89999) rfl
  have f2 : Tests 13 90001 90000 2 := Tests.leaf primeTwo.arith (t:=45000) rfl
    (h45000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 13 90001 3 2197 := h1.bit (t:=0) rfl
  have h7 : Residue 13 90001 7 17820 := h3.bit (t:=697) rfl
  have h14 : Residue 13 90001 14 28872 := h7.sq (t:=3528) rfl
  have h29 : Residue 13 90001 29 40586 := h14.bit (t:=120406) rfl
  have h58 : Residue 13 90001 58 25094 := h29.sq (t:=18302) rfl
  have h117 : Residue 13 90001 117 83912 := h58.bit (t:=90956) rfl
  have h234 : Residue 13 90001 234 85510 := h117.sq (t:=78234) rfl
  have h468 : Residue 13 90001 468 8857 := h234.sq (t:=81243) rfl
  have h937 : Residue 13 90001 937 2506 := h468.bit (t:=11331) rfl
  have h1875 : Residue 13 90001 1875 9561 := h937.bit (t:=907) rfl
  have h3750 : Residue 13 90001 3750 61706 := h1875.sq (t:=1015) rfl
  have h7500 : Residue 13 90001 7500 48130 := h3750.sq (t:=42306) rfl
  have h15000 : Residue 13 90001 15000 51162 := h7500.sq (t:=25738) rfl
  have h30000 : Residue 13 90001 30000 51161 := h15000.sq (t:=29083) rfl
  have f3 : Tests 13 90001 90000 3 := Tests.leaf primeThree.arith (t:=30000) rfl
    (h30000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 13 90001 4 28561 := h2.sq (t:=0) rfl
  have h8 : Residue 13 90001 8 51658 := h4.sq (t:=9063) rfl
  have h17 : Residue 13 90001 17 71080 := h8.bit (t:=385452) rfl
  have h35 : Residue 13 90001 35 13422 := h17.bit (t:=729778) rfl
  have h70 : Residue 13 90001 70 58083 := h35.sq (t:=2001) rfl
  have h140 : Residue 13 90001 140 37405 := h70.sq (t:=37484) rfl
  have h281 : Residue 13 90001 281 80231 := h140.bit (t:=202094) rfl
  have h562 : Residue 13 90001 562 51840 := h281.sq (t:=71521) rfl
  have h1125 : Residue 13 90001 1125 54627 := h562.bit (t:=388173) rfl
  have h2250 : Residue 13 90001 2250 35973 := h1125.sq (t:=33156) rfl
  have h4500 : Residue 13 90001 4500 22351 := h2250.sq (t:=14378) rfl
  have h9000 : Residue 13 90001 9000 61651 := h4500.sq (t:=5550) rfl
  have h18000 : Residue 13 90001 18000 13570 := h9000.sq (t:=42231) rfl
  have f5 : Tests 13 90001 90000 5 := Tests.leaf five_prime.arith (t:=18000) rfl
    (h18000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h90000 (((f2.pair f2).pair (f2.pair (f2.pair f3))).pair ((f3.pair f5).pair (f5.pair (f5.pair f5))))

theorem prime_90001 : Prime 90001 := lucas (a:=13) (k:=90000) (by decide) rfl ord_13_90001_90000

theorem test_8008_90001 : Case 720719999 Allowed 90001 8008 1 := by
  have h0 := Residue.one 90001 8009
  have h1 : Residue 90001 8009 1 1902 := h0.bit (t:=11) rfl
  have h3 : Residue 90001 8009 3 6746 := h1.bit (t:=40652762) rfl
  have h7 : Residue 90001 8009 7 2013 := h3.bit (t:=511401167) rfl
  have h15 : Residue 90001 8009 15 4558 := h7.bit (t:=45536179) rfl
  have h31 : Residue 90001 8009 31 2200 := h15.bit (t:=233462796) rfl
  have h62 : Residue 90001 8009 62 2564 := h31.sq (t:=604) rfl
  have h125 : Residue 90001 8009 125 7486 := h62.bit (t:=73876290) rfl
  have h250 : Residue 90001 8009 250 1223 := h125.sq (t:=6997) rfl
  have h500 : Residue 90001 8009 500 6055 := h250.sq (t:=186) rfl
  have h1001 : Residue 90001 8009 1001 8008 := h500.bit (t:=412000113) rfl
  have h2002 : Residue 90001 8009 2002 1 := h1001.sq (t:=8007) rfl
  have h4004 : Residue 90001 8009 4004 1 := h2002.sq (t:=0) rfl
  exact early (i:=4004) (by decide) (by decide) h4004

theorem node_8008_90000_1 : Node 720719999 26847 Allowed 8008 90000 1 :=
  leaf (major (b:=1) prime_90001 rfl test_8008_90001)
theorem node_616_1170000_1 : Node 720719999 26847 Allowed 616 1170000 1 :=
  leaf (split_factor (a:=2527) (b:=463) (tiny (r:=2527) (by decide) (by decide)) (tiny (r:=463) (by decide) (by decide)))
theorem node_616_90000_13 : Node 720719999 26847 Allowed 616 90000 13 :=
  fork (r:=13) (m:=1) (a:=616) (b:=90000) Spectrum.Records.prime_13 node_8008_90000_1 node_616_1170000_1
theorem ord_7_990001_990000 : Order 7 990001 990000 := by
  have h0 := Residue.one 7 990001
  have h1 : Residue 7 990001 1 7 := h0.bit (t:=0) rfl
  have h3 : Residue 7 990001 3 343 := h1.bit (t:=0) rfl
  have h7 : Residue 7 990001 7 823543 := h3.bit (t:=0) rfl
  have h15 : Residue 7 990001 15 824432 := h7.bit (t:=4795511) rfl
  have h30 : Residue 7 990001 30 956072 := h15.sq (t:=686552) rfl
  have h60 : Residue 7 990001 60 795879 := h30.sq (t:=923305) rfl
  have h120 : Residue 7 990001 120 942821 := h60.sq (t:=639820) rfl
  have h241 : Residue 7 990001 241 41061 := h120.bit (t:=6285226) rfl
  have h483 : Residue 7 990001 483 238126 := h241.bit (t:=11921) rfl
  have h966 : Residue 7 990001 966 694600 := h483.sq (t:=57276) rfl
  have h1933 : Residue 7 990001 1933 648606 := h966.bit (t:=3411394) rfl
  have h3867 : Residue 7 990001 3867 928082 := h1933.bit (t:=2974570) rfl
  have h7734 : Residue 7 990001 7734 678689 := h3867.sq (t:=870035) rfl
  have h15468 : Residue 7 990001 15468 3450 := h7734.sq (t:=465271) rfl
  have h30937 : Residue 7 990001 30937 157416 := h15468.bit (t:=84) rfl
  have h61875 : Residue 7 990001 61875 504182 := h30937.bit (t:=175210) rfl
  have h123750 : Residue 7 990001 123750 892358 := h61875.sq (t:=256766) rfl
  have h247500 : Residue 7 990001 247500 445819 := h123750.sq (t:=804345) rfl
  have h495000 : Residue 7 990001 495000 990000 := h247500.sq (t:=200761) rfl
  have h990000 : Residue 7 990001 990000 1 := h495000.sq (t:=989999) rfl
  have f2 : Tests 7 990001 990000 2 := Tests.leaf primeTwo.arith (t:=495000) rfl
    (h495000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 7 990001 2 49 := h1.sq (t:=0) rfl
  have h5 : Residue 7 990001 5 16807 := h2.bit (t:=0) rfl
  have h10 : Residue 7 990001 10 324964 := h5.sq (t:=285) rfl
  have h20 : Residue 7 990001 20 174628 := h10.sq (t:=106668) rfl
  have h40 : Residue 7 990001 40 927582 := h20.sq (t:=30802) rfl
  have h80 : Residue 7 990001 80 477626 := h40.sq (t:=869098) rfl
  have h161 : Residue 7 990001 161 698118 := h80.bit (t:=1613014) rfl
  have h322 : Residue 7 990001 322 159633 := h161.sq (t:=492291) rfl
  have h644 : Residue 7 990001 644 68949 := h322.sq (t:=25740) rfl
  have h1289 : Residue 7 990001 1289 848594 := h644.bit (t:=33613) rfl
  have h2578 : Residue 7 990001 2578 889452 := h1289.sq (t:=727384) rfl
  have h5156 : Residue 7 990001 5156 211189 := h2578.sq (t:=799115) rfl
  have h10312 : Residue 7 990001 10312 258670 := h5156.sq (t:=45051) rfl
  have h20625 : Residue 7 990001 20625 719199 := h10312.bit (t:=473101) rfl
  have h41250 : Residue 7 990001 41250 389130 := h20625.sq (t:=522471) rfl
  have h82500 : Residue 7 990001 82500 513949 := h41250.sq (t:=152951) rfl
  have h165000 : Residue 7 990001 165000 417790 := h82500.sq (t:=266811) rfl
  have h330000 : Residue 7 990001 330000 417789 := h165000.sq (t:=176311) rfl
  have f3 : Tests 7 990001 990000 3 := Tests.leaf primeThree.arith (t:=330000) rfl
    (h330000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 7 990001 6 117649 := h3.sq (t:=0) rfl
  have h12 : Residue 7 990001 12 83220 := h6.sq (t:=13981) rfl
  have h24 : Residue 7 990001 24 511405 := h12.sq (t:=6995) rfl
  have h48 : Residue 7 990001 48 569849 := h24.sq (t:=264176) rfl
  have h96 : Residue 7 990001 96 624794 := h48.sq (t:=328007) rfl
  have h193 : Residue 7 990001 193 746881 := h96.bit (t:=2760171) rfl
  have h386 : Residue 7 990001 386 314696 := h193.sq (t:=563465) rfl
  have h773 : Residue 7 990001 773 666676 := h386.bit (t:=700236) rfl
  have h1546 : Residue 7 990001 1546 890031 := h773.sq (t:=448945) rfl
  have h3093 : Residue 7 990001 3093 575636 := h1546.bit (t:=5601091) rfl
  have h6187 : Residue 7 990001 6187 528548 := h3093.bit (t:=2342924) rfl
  have h12375 : Residue 7 990001 12375 852837 := h6187.bit (t:=1975291) rfl
  have h24750 : Residue 7 990001 24750 973893 := h12375.sq (t:=734676) rfl
  have h49500 : Residue 7 990001 49500 87402 := h24750.sq (t:=958047) rfl
  have h99000 : Residue 7 990001 99000 261888 := h49500.sq (t:=7716) rfl
  have h198000 : Residue 7 990001 198000 35266 := h99000.sq (t:=69278) rfl
  have f5 : Tests 7 990001 990000 5 := Tests.leaf five_prime.arith (t:=198000) rfl
    (h198000.miss (by decide) (by decide) (by decide))
  have h21 : Residue 7 990001 21 232395 := h10.bit (t:=746677) rfl
  have h43 : Residue 7 990001 43 370305 := h21.bit (t:=381870) rfl
  have h87 : Residue 7 990001 87 331600 := h43.bit (t:=969575) rfl
  have h175 : Residue 7 990001 175 972517 := h87.bit (t:=777483) rfl
  have h351 : Residue 7 990001 351 439631 := h175.bit (t:=6687392) rfl
  have h703 : Residue 7 990001 703 466535 := h351.bit (t:=1366592) rfl
  have h1406 : Residue 7 990001 1406 216372 := h703.sq (t:=219853) rfl
  have h2812 : Residue 7 990001 2812 685095 := h1406.sq (t:=47289) rfl
  have h5625 : Residue 7 990001 5625 484506 := h2812.bit (t:=3318669) rfl
  have h11250 : Residue 7 990001 11250 986920 := h5625.sq (t:=237116) rfl
  have h22500 : Residue 7 990001 22500 582552 := h11250.sq (t:=983848) rfl
  have h45000 : Residue 7 990001 45000 429910 := h22500.sq (t:=342794) rfl
  have h90000 : Residue 7 990001 90000 311411 := h45000.sq (t:=186689) rfl
  have f11 : Tests 7 990001 990000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=90000) rfl
    (h90000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h990000 (((f2.pair f2).pair (f2.pair (f2.pair f3))).pair ((f3.pair (f5.pair f5)).pair (f5.pair (f5.pair f11))))

theorem prime_990001 : Prime 990001 := lucas (a:=7) (k:=990000) (by decide) rfl ord_7_990001_990000

theorem test_728_990001 : Case 720719999 Allowed 990001 728 1 := by
  exact composite_q (nonprime (a:=3) (b:=243) (by decide) (by decide) rfl)

theorem node_728_990000_1 : Node 720719999 26847 Allowed 728 990000 1 :=
  leaf (major (b:=1) prime_990001 rfl test_728_990001)
theorem ord_37_12870001_12870000 : Order 37 12870001 12870000 := by
  have h0 := Residue.one 37 12870001
  have h1 : Residue 37 12870001 1 37 := h0.bit (t:=0) rfl
  have h3 : Residue 37 12870001 3 50653 := h1.bit (t:=0) rfl
  have h6 : Residue 37 12870001 6 4596210 := h3.sq (t:=199) rfl
  have h12 : Residue 37 12870001 12 4972675 := h6.sq (t:=1641425) rfl
  have h24 : Residue 37 12870001 24 3374297 := h12.sq (t:=1921328) rfl
  have h49 : Residue 37 12870001 49 3912436 := h24.bit (t:=32733297) rfl
  have h98 : Residue 37 12870001 98 974729 := h49.sq (t:=1189367) rfl
  have h196 : Residue 37 12870001 196 7409619 := h98.sq (t:=73822) rfl
  have h392 : Residue 37 12870001 392 7579237 := h196.sq (t:=4265924) rfl
  have h785 : Residue 37 12870001 785 1951949 := h392.bit (t:=165148304) rfl
  have h1571 : Residue 37 12870001 1571 8694557 := h785.bit (t:=10953680) rfl
  have h3142 : Residue 37 12870001 3142 11482488 := h1571.sq (t:=5873761) rfl
  have h6284 : Residue 37 12870001 6284 7485582 := h3142.sq (t:=10244562) rfl
  have h12568 : Residue 37 12870001 12568 12724884 := h6284.sq (t:=4353840) rfl
  have h25136 : Residue 37 12870001 25136 3622053 := h12568.sq (t:=12581403) rfl
  have h50273 : Residue 37 12870001 50273 2211315 := h25136.bit (t:=37716618) rfl
  have h100546 : Residue 37 12870001 100546 8629279 := h50273.sq (t:=379946) rfl
  have h201093 : Residue 37 12870001 201093 2196055 := h100546.bit (t:=214078062) rfl
  have h402187 : Residue 37 12870001 402187 197254 := h201093.bit (t:=13864671) rfl
  have h804375 : Residue 37 12870001 804375 12757233 := h402187.bit (t:=111859) rfl
  have h1608750 : Residue 37 12870001 1608750 1060836 := h804375.sq (t:=12645453) rfl
  have h3217500 : Residue 37 12870001 3217500 7261455 := h1608750.sq (t:=87441) rfl
  have h6435000 : Residue 37 12870001 6435000 12870000 := h3217500.sq (t:=4097025) rfl
  have h12870000 : Residue 37 12870001 12870000 1 := h6435000.sq (t:=12869999) rfl
  have f2 : Tests 37 12870001 12870000 2 := Tests.leaf primeTwo.arith (t:=6435000) rfl
    (h6435000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 37 12870001 2 1369 := h1.sq (t:=0) rfl
  have h4 : Residue 37 12870001 4 1874161 := h2.sq (t:=0) rfl
  have h8 : Residue 37 12870001 8 11651002 := h4.sq (t:=272919) rfl
  have h16 : Residue 37 12870001 16 1116542 := h8.sq (t:=10547462) rfl
  have h32 : Residue 37 12870001 32 520898 := h16.sq (t:=96866) rfl
  have h65 : Residue 37 12870001 65 11896888 := h32.bit (t:=780060) rfl
  have h130 : Residue 37 12870001 130 12847192 := h65.sq (t:=10997352) rfl
  have h261 : Residue 37 12870001 261 8616302 := h130.bit (t:=474503666) rfl
  have h523 : Residue 37 12870001 523 9407878 := h261.bit (t:=213434670) rfl
  have h1047 : Residue 37 12870001 1047 2514340 := h523.bit (t:=254452368) rfl
  have h2094 : Residue 37 12870001 2094 6704388 := h1047.sq (t:=491212) rfl
  have h4189 : Residue 37 12870001 4189 4604651 := h2094.bit (t:=129223477) rfl
  have h8378 : Residue 37 12870001 8378 11854342 := h4189.sq (t:=1647459) rfl
  have h16757 : Residue 37 12870001 16757 10182754 := h8378.bit (t:=403996914) rfl
  have h33515 : Residue 37 12870001 33515 3602809 := h16757.bit (t:=298094283) rfl
  have h67031 : Residue 37 12870001 67031 4880892 := h33515.bit (t:=37316905) rfl
  have h134062 : Residue 37 12870001 134062 1274607 := h67031.sq (t:=1851057) rfl
  have h268125 : Residue 37 12870001 268125 12653981 := h134062.bit (t:=4670632) rfl
  have h536250 : Residue 37 12870001 536250 10886775 := h268125.sq (t:=12441586) rfl
  have h1072500 : Residue 37 12870001 1072500 10101468 := h536250.sq (t:=9209157) rfl
  have h2145000 : Residue 37 12870001 2145000 7266536 := h1072500.sq (t:=7928488) rfl
  have h4290000 : Residue 37 12870001 4290000 7266535 := h2145000.sq (t:=4102761) rfl
  have f3 : Tests 37 12870001 12870000 3 := Tests.leaf primeThree.arith (t:=4290000) rfl
    (h4290000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 37 12870001 9 6377041 := h4.bit (t:=10098036) rfl
  have h19 : Residue 37 12870001 19 5417532 := h9.bit (t:=116912665) rfl
  have h39 : Residue 37 12870001 39 1900493 := h19.bit (t:=84377395) rfl
  have h78 : Residue 37 12870001 78 10822407 := h39.sq (t:=280642) rfl
  have h157 : Residue 37 12870001 157 3483497 := h78.bit (t:=336721516) rfl
  have h314 : Residue 37 12870001 314 636138 := h157.sq (t:=942871) rfl
  have h628 : Residue 37 12870001 628 113601 := h314.sq (t:=31443) rfl
  have h1256 : Residue 37 12870001 1256 9446199 := h628.sq (t:=1002) rfl
  have h2513 : Residue 37 12870001 2513 9381732 := h1256.bit (t:=256529505) rfl
  have h5027 : Residue 37 12870001 5027 9443483 := h2513.bit (t:=253040005) rfl
  have h10054 : Residue 37 12870001 10054 6832046 := h5027.sq (t:=6929243) rfl
  have h20109 : Residue 37 12870001 20109 1924885 := h10054.bit (t:=134191407) rfl
  have h40218 : Residue 37 12870001 40218 11935333 := h20109.sq (t:=287892) rfl
  have h80437 : Residue 37 12870001 80437 2996761 := h40218.bit (t:=409536132) rfl
  have h160875 : Residue 37 12870001 160875 2143194 := h80437.bit (t:=25818283) rfl
  have h321750 : Residue 37 12870001 321750 2904738 := h160875.sq (t:=356898) rfl
  have h643500 : Residue 37 12870001 643500 7413050 := h321750.sq (t:=655594) rfl
  have h1287000 : Residue 37 12870001 1287000 1912624 := h643500.sq (t:=4269876) rfl
  have h2574000 : Residue 37 12870001 2574000 91139 := h1287000.sq (t:=284237) rfl
  have f5 : Tests 37 12870001 12870000 5 := Tests.leaf five_prime.arith (t:=2574000) rfl
    (h2574000.miss (by decide) (by decide) (by decide))
  have h17 : Residue 37 12870001 17 2702051 := h8.bit (t:=390256097) rfl
  have h35 : Residue 37 12870001 35 1544344 := h17.bit (t:=20989893) rfl
  have h71 : Residue 37 12870001 71 2525794 := h35.bit (t:=6856638) rfl
  have h142 : Residue 37 12870001 142 1574738 := h71.sq (t:=495698) rfl
  have h285 : Residue 37 12870001 285 11970646 := h142.bit (t:=7129182) rfl
  have h571 : Residue 37 12870001 571 7487591 := h285.bit (t:=411963101) rfl
  have h1142 : Residue 37 12870001 1142 3767103 := h571.sq (t:=4356178) rfl
  have h2285 : Residue 37 12870001 2285 5568603 := h1142.bit (t:=40797930) rfl
  have h4570 : Residue 37 12870001 4570 11472182 := h2285.sq (t:=2409427) rfl
  have h9140 : Residue 37 12870001 9140 144943 := h4570.sq (t:=10226181) rfl
  have h18281 : Residue 37 12870001 18281 4059816 := h9140.bit (t:=60397) rfl
  have h36562 : Residue 37 12870001 36562 10473196 := h18281.sq (t:=1280660) rfl
  have h73125 : Residue 37 12870001 73125 1451546 := h36562.bit (t:=315341846) rfl
  have h146250 : Residue 37 12870001 146250 12186404 := h73125.sq (t:=163712) rfl
  have h292500 : Residue 37 12870001 292500 7992100 := h146250.sq (t:=11539116) rfl
  have h585000 : Residue 37 12870001 585000 1887012 := h292500.sq (t:=4962988) rfl
  have h1170000 : Residue 37 12870001 1170000 6761469 := h585000.sq (t:=276675) rfl
  have f11 : Tests 37 12870001 12870000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=1170000) rfl
    (h1170000.miss (by decide) (by decide) (by decide))
  have h7 : Residue 37 12870001 7 2749757 := h3.bit (t:=7376) rfl
  have h15 : Residue 37 12870001 15 2117204 := h7.bit (t:=21737609) rfl
  have h30 : Residue 37 12870001 30 8649322 := h15.sq (t:=348294) rfl
  have h60 : Residue 37 12870001 60 3506882 := h30.sq (t:=5812802) rfl
  have h120 : Residue 37 12870001 120 8766352 := h60.sq (t:=955572) rfl
  have h241 : Residue 37 12870001 241 1469263 := h120.bit (t:=220933185) rfl
  have h483 : Residue 37 12870001 483 5401104 := h241.bit (t:=6206149) rfl
  have h966 : Residue 37 12870001 966 7952156 := h483.sq (t:=2266660) rfl
  have h1933 : Residue 37 12870001 1933 118831 := h966.bit (t:=181799601) rfl
  have h3867 : Residue 37 12870001 3867 12152162 := h1933.bit (t:=40595) rfl
  have h7734 : Residue 37 12870001 7734 3729883 := h3867.sq (t:=11474361) rfl
  have h15468 : Residue 37 12870001 15468 6562724 := h7734.sq (t:=1080965) rfl
  have h30937 : Residue 37 12870001 30937 11296335 := h15468.bit (t:=123820177) rfl
  have h61875 : Residue 37 12870001 61875 11294093 := h30937.bit (t:=366858232) rfl
  have h123750 : Residue 37 12870001 123750 541497 := h61875.sq (t:=9911152) rfl
  have h247500 : Residue 37 12870001 247500 1768226 := h123750.sq (t:=22783) rfl
  have h495000 : Residue 37 12870001 495000 10884138 := h247500.sq (t:=242938) rfl
  have h990000 : Residue 37 12870001 990000 408347 := h495000.sq (t:=9204697) rfl
  have f13 : Tests 37 12870001 12870000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=990000) rfl
    (h990000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h12870000 (((f2.pair (f2.pair f2)).pair (f2.pair (f3.pair f3))).pair ((f5.pair (f5.pair f5)).pair (f5.pair (f11.pair f13))))

theorem prime_12870001 : Prime 12870001 := lucas (a:=37) (k:=12870000) (by decide) rfl ord_37_12870001_12870000

theorem test_56_12870001 : Case 720719999 Allowed 12870001 56 1 := by
  exact composite_q (nonprime (a:=3) (b:=19) (by decide) (by decide) rfl)

theorem node_56_12870000_1 : Node 720719999 26847 Allowed 56 12870000 1 :=
  leaf (major (b:=1) prime_12870001 rfl test_56_12870001)
theorem node_56_990000_13 : Node 720719999 26847 Allowed 56 990000 13 :=
  fork (r:=13) (m:=1) (a:=56) (b:=990000) Spectrum.Records.prime_13 node_728_990000_1 node_56_12870000_1
theorem node_56_90000_143 : Node 720719999 26847 Allowed 56 90000 143 :=
  fork (r:=11) (m:=13) (a:=56) (b:=90000) Spectrum.Records.prime_11 node_616_90000_13 node_56_990000_13
theorem node_1144_630000_1 : Node 720719999 26847 Allowed 1144 630000 1 :=
  leaf (split_factor (a:=67) (b:=9403) (tiny (r:=67) (by decide) (by decide)) (tiny (r:=9403) (by decide) (by decide)))
theorem node_88_8190000_1 : Node 720719999 26847 Allowed 88 8190000 1 :=
  leaf (split_factor (a:=2231) (b:=3671) (tiny (r:=2231) (by decide) (by decide)) (tiny (r:=3671) (by decide) (by decide)))
theorem node_88_630000_13 : Node 720719999 26847 Allowed 88 630000 13 :=
  fork (r:=13) (m:=1) (a:=88) (b:=630000) Spectrum.Records.prime_13 node_1144_630000_1 node_88_8190000_1
theorem ord_3_1433_1432 : Order 3 1433 1432 := by
  have h0 := Residue.one 3 1433
  have h1 : Residue 3 1433 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 1433 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 1433 5 243 := h2.bit (t:=0) rfl
  have h11 : Residue 3 1433 11 888 := h5.bit (t:=123) rfl
  have h22 : Residue 3 1433 22 394 := h11.sq (t:=550) rfl
  have h44 : Residue 3 1433 44 472 := h22.sq (t:=108) rfl
  have h89 : Residue 3 1433 89 574 := h44.bit (t:=466) rfl
  have h179 : Residue 3 1433 179 1091 := h89.bit (t:=689) rfl
  have h358 : Residue 3 1433 358 891 := h179.sq (t:=830) rfl
  have h716 : Residue 3 1433 716 1432 := h358.sq (t:=553) rfl
  have h1432 : Residue 3 1433 1432 1 := h716.sq (t:=1431) rfl
  have f2 : Tests 3 1433 1432 2 := Tests.leaf primeTwo.arith (t:=716) rfl
    (h716.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 1433 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 1433 8 829 := h4.sq (t:=4) rfl
  have f179 : Tests 3 1433 1432 179 := Tests.leaf prime_179.arith (t:=8) rfl
    (h8.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1432 ((f2.pair f2).pair (f2.pair f179))

theorem prime_1433 : Prime 1433 := lucas (a:=3) (k:=1432) (by decide) rfl ord_3_1433_1432

theorem ord_2_533077_533076 : Order 2 533077 533076 := by
  have h0 := Residue.one 2 533077
  have h1 : Residue 2 533077 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 533077 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 533077 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 533077 8 256 := h4.sq (t:=0) rfl
  have h16 : Residue 2 533077 16 65536 := h8.sq (t:=0) rfl
  have h32 : Residue 2 533077 32 498984 := h16.sq (t:=8056) rfl
  have h65 : Residue 2 533077 65 449578 := h32.bit (t:=934142) rfl
  have h130 : Residue 2 533077 130 501995 := h65.sq (t:=379157) rfl
  have h260 : Residue 2 533077 260 155200 := h130.sq (t:=472725) rfl
  have h520 : Residue 2 533077 520 488832 := h260.sq (t:=45184) rfl
  have h1041 : Residue 2 533077 1041 322562 := h520.bit (t:=896518) rfl
  have h2082 : Residue 2 533077 2082 274984 := h1041.sq (t:=195180) rfl
  have h4164 : Residue 2 533077 4164 293960 := h2082.sq (t:=141848) rfl
  have h8329 : Residue 2 533077 8329 333646 := h4164.bit (t:=324202) rfl
  have h16658 : Residue 2 533077 16658 381868 := h8329.sq (t:=208824) rfl
  have h33317 : Residue 2 533077 33317 445225 := h16658.bit (t:=547099) rfl
  have h66634 : Residue 2 533077 66634 85098 := h33317.sq (t:=371851) rfl
  have h133269 : Residue 2 533077 133269 170195 := h66634.bit (t:=27169) rfl
  have h266538 : Residue 2 533077 266538 533076 := h133269.sq (t:=54337) rfl
  have h533076 : Residue 2 533077 533076 1 := h266538.sq (t:=533075) rfl
  have f2 : Tests 2 533077 533076 2 := Tests.leaf primeTwo.arith (t:=266538) rfl
    (h266538.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 533077 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 533077 10 1024 := h5.sq (t:=0) rfl
  have h21 : Residue 2 533077 21 497921 := h10.bit (t:=3) rfl
  have h43 : Residue 2 533077 43 10623 := h21.bit (t:=930167) rfl
  have h86 : Residue 2 533077 86 368882 := h43.sq (t:=211) rfl
  have h173 : Residue 2 533077 173 323654 := h86.bit (t:=510522) rfl
  have h347 : Residue 2 533077 347 297816 := h173.bit (t:=393008) rfl
  have h694 : Residue 2 533077 694 485519 := h347.sq (t:=166381) rfl
  have h1388 : Residue 2 533077 1388 450730 := h694.sq (t:=442203) rfl
  have h2776 : Residue 2 533077 2776 288969 := h1388.sq (t:=381103) rfl
  have h5552 : Residue 2 533077 5552 302450 := h2776.sq (t:=156643) rfl
  have h11105 : Residue 2 533077 11105 511677 := h5552.bit (t:=343199) rfl
  have h22211 : Residue 2 533077 22211 93714 := h11105.bit (t:=982272) rfl
  have h44423 : Residue 2 533077 44423 273519 := h22211.bit (t:=32949) rfl
  have h88846 : Residue 2 533077 88846 84104 := h44423.sq (t:=140341) rfl
  have h177692 : Residue 2 533077 177692 84103 := h88846.sq (t:=13269) rfl
  have f3 : Tests 2 533077 533076 3 := Tests.leaf primeThree.arith (t:=177692) rfl
    (h177692.miss (by decide) (by decide) (by decide))
  have h33 : Residue 2 533077 33 464891 := h16.bit (t:=16113) rfl
  have h67 : Residue 2 533077 67 199081 := h33.bit (t:=810853) rfl
  have h134 : Residue 2 533077 134 35765 := h67.sq (t:=74348) rfl
  have h268 : Residue 2 533077 268 283502 := h134.sq (t:=2399) rfl
  have h537 : Residue 2 533077 537 64043 := h268.bit (t:=301545) rfl
  have h1074 : Residue 2 533077 1074 11411 := h537.sq (t:=7694) rfl
  have h2149 : Residue 2 533077 2149 280266 := h1074.bit (t:=488) rfl
  have h4299 : Residue 2 533077 4299 269612 := h2149.bit (t:=294700) rfl
  have h8598 : Residue 2 533077 8598 250824 := h4299.sq (t:=136360) rfl
  have h17196 : Residue 2 533077 17196 530667 := h8598.sq (t:=118017) rfl
  have f31 : Tests 2 533077 533076 31 := Tests.leaf prime_31.arith (t:=17196) rfl
    (h17196.miss (by decide) (by decide) (by decide))
  have h11 : Residue 2 533077 11 2048 := h5.bit (t:=0) rfl
  have h23 : Residue 2 533077 23 392453 := h11.bit (t:=15) rfl
  have h46 : Residue 2 533077 46 84984 := h23.sq (t:=288925) rfl
  have h93 : Residue 2 533077 93 306120 := h46.bit (t:=27096) rfl
  have h186 : Residue 2 533077 186 381647 := h93.sq (t:=175789) rfl
  have h372 : Residue 2 533077 372 204668 := h186.sq (t:=273233) rfl
  have f1433 : Tests 2 533077 533076 1433 := Tests.leaf prime_1433.arith (t:=372) rfl
    (h372.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h533076 ((f2.pair f2).pair (f3.pair (f31.pair f1433)))

theorem prime_533077 : Prime 533077 := lucas (a:=2) (k:=533076) (by decide) rfl ord_2_533077_533076

theorem test_104_533077 : Case 720719999 Allowed 533077 104 13 := by
  exact composite_q (nonprime (a:=3) (b:=451) (by decide) (by decide) rfl)

theorem node_104_6930000_1 : Node 720719999 26847 Allowed 104 6930000 1 :=
  leaf (split_factor (a:=533077) (b:=13) (major (b:=13) prime_533077 rfl test_104_533077) (tiny (r:=13) (by decide) (by decide)))
theorem ord_6_271_270 : Order 6 271 270 := by
  have h0 := Residue.one 6 271
  have h1 : Residue 6 271 1 6 := h0.bit (t:=0) rfl
  have h2 : Residue 6 271 2 36 := h1.sq (t:=0) rfl
  have h4 : Residue 6 271 4 212 := h2.sq (t:=4) rfl
  have h8 : Residue 6 271 8 229 := h4.sq (t:=165) rfl
  have h16 : Residue 6 271 16 138 := h8.sq (t:=193) rfl
  have h33 : Residue 6 271 33 173 := h16.bit (t:=421) rfl
  have h67 : Residue 6 271 67 172 := h33.bit (t:=662) rfl
  have h135 : Residue 6 271 135 270 := h67.bit (t:=654) rfl
  have h270 : Residue 6 271 270 1 := h135.sq (t:=269) rfl
  have f2 : Tests 6 271 270 2 := Tests.leaf primeTwo.arith (t:=135) rfl
    (h135.miss (by decide) (by decide) (by decide))
  have h5 : Residue 6 271 5 188 := h2.bit (t:=28) rfl
  have h11 : Residue 6 271 11 142 := h5.bit (t:=782) rfl
  have h22 : Residue 6 271 22 110 := h11.sq (t:=74) rfl
  have h45 : Residue 6 271 45 243 := h22.bit (t:=267) rfl
  have h90 : Residue 6 271 90 242 := h45.sq (t:=217) rfl
  have f3 : Tests 6 271 270 3 := Tests.leaf primeThree.arith (t:=90) rfl
    (h90.miss (by decide) (by decide) (by decide))
  have h3 : Residue 6 271 3 216 := h1.bit (t:=0) rfl
  have h6 : Residue 6 271 6 44 := h3.sq (t:=172) rfl
  have h13 : Residue 6 271 13 234 := h6.bit (t:=42) rfl
  have h27 : Residue 6 271 27 84 := h13.bit (t:=1212) rfl
  have h54 : Residue 6 271 54 10 := h27.sq (t:=26) rfl
  have f5 : Tests 6 271 270 5 := Tests.leaf five_prime.arith (t:=54) rfl
    (h54.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h270 ((f2.pair f3).pair (f3.pair (f3.pair f5)))

theorem prime_271 : Prime 271 := lucas (a:=6) (k:=270) (by decide) rfl ord_6_271_270

theorem ord_6_29269_29268 : Order 6 29269 29268 := by
  have h0 := Residue.one 6 29269
  have h1 : Residue 6 29269 1 6 := h0.bit (t:=0) rfl
  have h3 : Residue 6 29269 3 216 := h1.bit (t:=0) rfl
  have h7 : Residue 6 29269 7 16515 := h3.bit (t:=9) rfl
  have h14 : Residue 6 29269 14 16683 := h7.sq (t:=9318) rfl
  have h28 : Residue 6 29269 28 3568 := h14.sq (t:=9509) rfl
  have h57 : Residue 6 29269 57 20923 := h28.bit (t:=2609) rfl
  have h114 : Residue 6 29269 114 24765 := h57.sq (t:=14956) rfl
  have h228 : Residue 6 29269 228 2599 := h114.sq (t:=20954) rfl
  have h457 : Residue 6 29269 457 20510 := h228.bit (t:=1384) rfl
  have h914 : Residue 6 29269 914 6032 := h457.sq (t:=14372) rfl
  have h1829 : Residue 6 29269 1829 21942 := h914.bit (t:=7458) rfl
  have h3658 : Residue 6 29269 3658 5583 := h1829.sq (t:=16449) rfl
  have h7317 : Residue 6 29269 7317 19693 := h3658.bit (t:=6389) rfl
  have h14634 : Residue 6 29269 14634 29268 := h7317.sq (t:=13249) rfl
  have h29268 : Residue 6 29269 29268 1 := h14634.sq (t:=29267) rfl
  have f2 : Tests 6 29269 29268 2 := Tests.leaf primeTwo.arith (t:=14634) rfl
    (h14634.miss (by decide) (by decide) (by decide))
  have h2 : Residue 6 29269 2 36 := h1.sq (t:=0) rfl
  have h4 : Residue 6 29269 4 1296 := h2.sq (t:=0) rfl
  have h9 : Residue 6 29269 9 9160 := h4.bit (t:=344) rfl
  have h19 : Residue 6 29269 19 6800 := h9.bit (t:=17200) rfl
  have h38 : Residue 6 29269 38 24249 := h19.sq (t:=1579) rfl
  have h76 : Residue 6 29269 76 29060 := h38.sq (t:=20089) rfl
  have h152 : Residue 6 29269 152 14412 := h76.sq (t:=28852) rfl
  have h304 : Residue 6 29269 304 12920 := h152.sq (t:=7096) rfl
  have h609 : Residue 6 29269 609 2489 := h304.bit (t:=34219) rfl
  have h1219 : Residue 6 29269 1219 28365 := h609.bit (t:=1269) rfl
  have h2439 : Residue 6 29269 2439 15373 := h1219.bit (t:=164933) rfl
  have h4878 : Residue 6 29269 4878 11223 := h2439.sq (t:=8074) rfl
  have h9756 : Residue 6 29269 9756 11222 := h4878.sq (t:=4303) rfl
  have f3 : Tests 6 29269 29268 3 := Tests.leaf primeThree.arith (t:=9756) rfl
    (h9756.miss (by decide) (by decide) (by decide))
  have h6 : Residue 6 29269 6 17387 := h3.sq (t:=1) rfl
  have h13 : Residue 6 29269 13 17415 := h6.bit (t:=61971) rfl
  have h27 : Residue 6 29269 27 10351 := h13.bit (t:=62171) rfl
  have h54 : Residue 6 29269 54 18661 := h27.sq (t:=3660) rfl
  have h108 : Residue 6 29269 108 19628 := h54.sq (t:=11897) rfl
  have f271 : Tests 6 29269 29268 271 := Tests.leaf prime_271.arith (t:=108) rfl
    (h108.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h29268 ((f2.pair (f2.pair f3)).pair (f3.pair (f3.pair f271)))

theorem prime_29269 : Prime 29269 := lucas (a:=6) (k:=29268) (by decide) rfl ord_6_29269_29268

theorem ord_2_4741579_4741578 : Order 2 4741579 4741578 := by
  have h0 := Residue.one 2 4741579
  have h1 : Residue 2 4741579 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 4741579 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 4741579 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 4741579 9 512 := h4.bit (t:=0) rfl
  have h18 : Residue 2 4741579 18 262144 := h9.sq (t:=0) rfl
  have h36 : Residue 2 4741579 36 4513868 := h18.sq (t:=14492) rfl
  have h72 : Residue 2 4741579 72 3133156 := h36.sq (t:=4297092) rfl
  have h144 : Residue 2 4741579 144 78213 := h72.sq (t:=2070337) rfl
  have h289 : Residue 2 4741579 289 1272918 := h144.bit (t:=2580) rfl
  have h578 : Residue 2 4741579 578 4150949 := h289.sq (t:=341725) rfl
  have h1157 : Residue 2 4741579 1157 2176582 := h578.bit (t:=7267780) rfl
  have h2315 : Residue 2 4741579 2315 1696591 := h1157.bit (t:=1998283) rfl
  have h4630 : Residue 2 4741579 4630 2815120 := h2315.sq (t:=607059) rfl
  have h9260 : Residue 2 4741579 9260 912223 := h4630.sq (t:=1671363) rfl
  have h18521 : Residue 2 4741579 18521 2632879 := h9260.bit (t:=351001) rfl
  have h37043 : Residue 2 4741579 37043 1672864 := h18521.bit (t:=2923942) rfl
  have h74087 : Residue 2 4741579 74087 2298129 := h37043.bit (t:=1180397) rfl
  have h148174 : Residue 2 4741579 148174 3356228 := h74087.sq (t:=1113847) rfl
  have h296348 : Residue 2 4741579 296348 618740 := h148174.sq (t:=2375636) rfl
  have h592697 : Residue 2 4741579 592697 3456701 := h296348.bit (t:=161481) rfl
  have h1185394 : Residue 2 4741579 1185394 2723401 := h592697.sq (t:=2520000) rfl
  have h2370789 : Residue 2 4741579 2370789 4741578 := h1185394.bit (t:=3128456) rfl
  have h4741578 : Residue 2 4741579 4741578 1 := h2370789.sq (t:=4741577) rfl
  have f2 : Tests 2 4741579 4741578 2 := Tests.leaf primeTwo.arith (t:=2370789) rfl
    (h2370789.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 4741579 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 4741579 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 4741579 12 4096 := h6.sq (t:=0) rfl
  have h24 : Residue 2 4741579 24 2552479 := h12.sq (t:=3) rfl
  have h48 : Residue 2 4741579 48 1386807 := h24.sq (t:=1374046) rfl
  have h96 : Residue 2 4741579 96 1797059 := h48.sq (t:=405610) rfl
  have h192 : Residue 2 4741579 192 2716266 := h96.sq (t:=681085) rfl
  have h385 : Residue 2 4741579 385 341718 := h192.bit (t:=3112086) rfl
  have h771 : Residue 2 4741579 771 650982 := h385.bit (t:=49254) rfl
  have h1543 : Residue 2 4741579 1543 2623977 := h771.bit (t:=178749) rfl
  have h3086 : Residue 2 4741579 3086 3689050 := h1543.sq (t:=1452101) rfl
  have h6173 : Residue 2 4741579 6173 3781299 := h3086.bit (t:=5740319) rfl
  have h12347 : Residue 2 4741579 12347 272118 := h6173.bit (t:=6030996) rfl
  have h24695 : Residue 2 4741579 24695 2674941 := h12347.bit (t:=31233) rfl
  have h49391 : Residue 2 4741579 49391 2228114 := h24695.bit (t:=3018112) rfl
  have h98782 : Residue 2 4741579 98782 1885048 := h49391.sq (t:=1047012) rfl
  have h197565 : Residue 2 4741579 197565 555196 := h98782.bit (t:=1498828) rfl
  have h395131 : Residue 2 4741579 395131 4061568 := h197565.bit (t:=130016) rfl
  have h790263 : Residue 2 4741579 790263 3902608 := h395131.bit (t:=6958160) rfl
  have h1580526 : Residue 2 4741579 1580526 3902607 := h790263.sq (t:=3212083) rfl
  have f3 : Tests 2 4741579 4741578 3 := Tests.leaf primeThree.arith (t:=1580526) rfl
    (h1580526.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 4741579 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 4741579 10 1024 := h5.sq (t:=0) rfl
  have h20 : Residue 2 4741579 20 1048576 := h10.sq (t:=0) rfl
  have h40 : Residue 2 4741579 40 1098203 := h20.sq (t:=231887) rfl
  have h81 : Residue 2 4741579 81 1522170 := h40.bit (t:=508712) rfl
  have h162 : Residue 2 4741579 162 481076 := h81.sq (t:=488656) rfl
  have f29269 : Tests 2 4741579 4741578 29269 := Tests.leaf prime_29269.arith (t:=162) rfl
    (h162.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h4741578 ((f2.pair (f3.pair f3)).pair (f3.pair (f3.pair f29269)))

theorem prime_4741579 : Prime 4741579 := lucas (a:=2) (k:=4741578) (by decide) rfl ord_2_4741579_4741578

theorem test_8_4741579 : Case 720719999 Allowed 4741579 8 19 := by
  exact composite_q (nonprime (a:=3) (b:=51) (by decide) (by decide) rfl)

theorem node_8_90090000_1 : Node 720719999 26847 Allowed 8 90090000 1 :=
  leaf (split_factor (a:=4741579) (b:=19) (major (b:=19) prime_4741579 rfl test_8_4741579) (tiny (r:=19) (by decide) (by decide)))
theorem node_8_6930000_13 : Node 720719999 26847 Allowed 8 6930000 13 :=
  fork (r:=13) (m:=1) (a:=8) (b:=6930000) Spectrum.Records.prime_13 node_104_6930000_1 node_8_90090000_1
theorem node_8_630000_143 : Node 720719999 26847 Allowed 8 630000 143 :=
  fork (r:=11) (m:=13) (a:=8) (b:=630000) Spectrum.Records.prime_11 node_88_630000_13 node_8_6930000_13
theorem node_8_90000_1001 : Node 720719999 26847 Allowed 8 90000 1001 :=
  fork (r:=7) (m:=143) (a:=8) (b:=90000) Spectrum.Records.prime_7 node_56_90000_143 node_8_630000_143
theorem node_8_18000_5005 : Node 720719999 26847 Allowed 8 18000 5005 :=
  fork (r:=5) (m:=1001) (a:=8) (b:=18000) five_prime node_40_18000_1001 node_8_90000_1001
theorem node_8_3600_25025 : Node 720719999 26847 Allowed 8 3600 25025 :=
  fork (r:=5) (m:=5005) (a:=8) (b:=3600) five_prime node_40_3600_5005 node_8_18000_5005
theorem node_8_720_125125 : Node 720719999 26847 Allowed 8 720 125125 :=
  fork (r:=5) (m:=25025) (a:=8) (b:=720) five_prime node_40_720_25025 node_8_3600_25025
theorem node_8_144_625625 : Node 720719999 26847 Allowed 8 144 625625 :=
  fork (r:=5) (m:=125125) (a:=8) (b:=144) five_prime node_40_144_125125 node_8_720_125125
theorem node_8_48_1876875 : Node 720719999 26847 Allowed 8 48 1876875 :=
  fork (r:=3) (m:=625625) (a:=8) (b:=48) primeThree node_24_48_625625 node_8_144_625625
theorem node_8_16_5630625 : Node 720719999 26847 Allowed 8 16 5630625 :=
  fork (r:=3) (m:=1876875) (a:=8) (b:=16) primeThree node_24_16_1876875 node_8_48_1876875
theorem node_8_8_11261250 : Node 720719999 26847 Allowed 8 8 11261250 :=
  fork (r:=2) (m:=5630625) (a:=8) (b:=8) primeTwo node_16_8_5630625 node_8_16_5630625
theorem node_8_4_22522500 : Node 720719999 26847 Allowed 8 4 22522500 :=
  fork (r:=2) (m:=11261250) (a:=8) (b:=4) primeTwo node_16_4_11261250 node_8_8_11261250
theorem node_8_2_45045000 : Node 720719999 26847 Allowed 8 2 45045000 :=
  fork (r:=2) (m:=22522500) (a:=8) (b:=2) primeTwo node_16_2_22522500 node_8_4_22522500
theorem node_8_1_90090000 : Node 720719999 26847 Allowed 8 1 90090000 :=
  fork (r:=2) (m:=45045000) (a:=8) (b:=1) primeTwo node_16_1_45045000 node_8_2_45045000
theorem node_157500_32_143 : Node 720719999 26847 Allowed 157500 32 143 :=
  prune (by decide) (by decide)
theorem node_247500_224_13 : Node 720719999 26847 Allowed 247500 224 13 :=
  prune (by decide) (by decide)
theorem node_292500_2464_1 : Node 720719999 26847 Allowed 292500 2464 1 :=
  prune (by decide) (by decide)
theorem node_22500_32032_1 : Node 720719999 26847 Allowed 22500 32032 1 :=
  leaf (split_factor (a:=103) (b:=311) (tiny (r:=103) (by decide) (by decide)) (tiny (r:=311) (by decide) (by decide)))
theorem node_22500_2464_13 : Node 720719999 26847 Allowed 22500 2464 13 :=
  fork (r:=13) (m:=1) (a:=22500) (b:=2464) Spectrum.Records.prime_13 node_292500_2464_1 node_22500_32032_1
theorem node_22500_224_143 : Node 720719999 26847 Allowed 22500 224 143 :=
  fork (r:=11) (m:=13) (a:=22500) (b:=224) Spectrum.Records.prime_11 node_247500_224_13 node_22500_2464_13
theorem node_22500_32_1001 : Node 720719999 26847 Allowed 22500 32 1001 :=
  fork (r:=7) (m:=143) (a:=22500) (b:=32) Spectrum.Records.prime_7 node_157500_32_143 node_22500_224_143
theorem node_31500_160_143 : Node 720719999 26847 Allowed 31500 160 143 :=
  prune (by decide) (by decide)
theorem node_49500_1120_13 : Node 720719999 26847 Allowed 49500 1120 13 :=
  prune (by decide) (by decide)
theorem node_58500_12320_1 : Node 720719999 26847 Allowed 58500 12320 1 :=
  prune (by decide) (by decide)
theorem node_4500_160160_1 : Node 720719999 26847 Allowed 4500 160160 1 :=
  leaf (split_factor (a:=591) (b:=271) (tiny (r:=591) (by decide) (by decide)) (tiny (r:=271) (by decide) (by decide)))
theorem node_4500_12320_13 : Node 720719999 26847 Allowed 4500 12320 13 :=
  fork (r:=13) (m:=1) (a:=4500) (b:=12320) Spectrum.Records.prime_13 node_58500_12320_1 node_4500_160160_1
theorem node_4500_1120_143 : Node 720719999 26847 Allowed 4500 1120 143 :=
  fork (r:=11) (m:=13) (a:=4500) (b:=1120) Spectrum.Records.prime_11 node_49500_1120_13 node_4500_12320_13
theorem node_4500_160_1001 : Node 720719999 26847 Allowed 4500 160 1001 :=
  fork (r:=7) (m:=143) (a:=4500) (b:=160) Spectrum.Records.prime_7 node_31500_160_143 node_4500_1120_143
theorem node_4500_32_5005 : Node 720719999 26847 Allowed 4500 32 5005 :=
  fork (r:=5) (m:=1001) (a:=4500) (b:=32) five_prime node_22500_32_1001 node_4500_160_1001
theorem node_69300_800_13 : Node 720719999 26847 Allowed 69300 800 13 :=
  prune (by decide) (by decide)
theorem node_81900_8800_1 : Node 720719999 26847 Allowed 81900 8800 1 :=
  prune (by decide) (by decide)
theorem node_6300_114400_1 : Node 720719999 26847 Allowed 6300 114400 1 :=
  leaf (split_factor (a:=413) (b:=277) (tiny (r:=413) (by decide) (by decide)) (tiny (r:=277) (by decide) (by decide)))
theorem node_6300_8800_13 : Node 720719999 26847 Allowed 6300 8800 13 :=
  fork (r:=13) (m:=1) (a:=6300) (b:=8800) Spectrum.Records.prime_13 node_81900_8800_1 node_6300_114400_1
theorem node_6300_800_143 : Node 720719999 26847 Allowed 6300 800 143 :=
  fork (r:=11) (m:=13) (a:=6300) (b:=800) Spectrum.Records.prime_11 node_69300_800_13 node_6300_8800_13
theorem node_128700_5600_1 : Node 720719999 26847 Allowed 128700 5600 1 :=
  prune (by decide) (by decide)
theorem node_9900_72800_1 : Node 720719999 26847 Allowed 9900 72800 1 :=
  leaf (split_factor (a:=9) (b:=8089) (tiny (r:=9) (by decide) (by decide)) (tiny (r:=8089) (by decide) (by decide)))
theorem node_9900_5600_13 : Node 720719999 26847 Allowed 9900 5600 13 :=
  fork (r:=13) (m:=1) (a:=9900) (b:=5600) Spectrum.Records.prime_13 node_128700_5600_1 node_9900_72800_1
theorem node_11700_61600_1 : Node 720719999 26847 Allowed 11700 61600 1 :=
  leaf (split_factor (a:=229) (b:=269) (tiny (r:=229) (by decide) (by decide)) (tiny (r:=269) (by decide) (by decide)))
theorem ord_3_800801_800800 : Order 3 800801 800800 := by
  have h0 := Residue.one 3 800801
  have h1 : Residue 3 800801 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 800801 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 800801 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 800801 12 531441 := h6.sq (t:=0) rfl
  have h24 : Residue 3 800801 24 637398 := h12.sq (t:=352683) rfl
  have h48 : Residue 3 800801 48 233467 := h24.sq (t:=507337) rfl
  have h97 : Residue 3 800801 97 159271 := h48.bit (t:=204196) rfl
  have h195 : Residue 3 800801 195 33691 := h97.bit (t:=95032) rfl
  have h391 : Residue 3 800801 391 244591 := h195.bit (t:=4252) rfl
  have h782 : Residue 3 800801 782 117775 := h391.sq (t:=74706) rfl
  have h1564 : Residue 3 800801 1564 276504 := h782.sq (t:=17321) rfl
  have h3128 : Residue 3 800801 3128 388944 := h1564.sq (t:=95472) rfl
  have h6256 : Residue 3 800801 6256 520629 := h3128.sq (t:=188907) rfl
  have h12512 : Residue 3 800801 12512 233962 := h6256.sq (t:=338479) rfl
  have h25025 : Residue 3 800801 25025 797670 := h12512.bit (t:=205062) rfl
  have h50050 : Residue 3 800801 50050 193549 := h25025.sq (t:=794551) rfl
  have h100100 : Residue 3 800801 100100 545422 := h50050.sq (t:=46779) rfl
  have h200200 : Residue 3 800801 200200 399400 := h100100.sq (t:=371484) rfl
  have h400400 : Residue 3 800801 400400 800800 := h200200.sq (t:=199200) rfl
  have h800800 : Residue 3 800801 800800 1 := h400400.sq (t:=800799) rfl
  have f2 : Tests 3 800801 800800 2 := Tests.leaf primeTwo.arith (t:=400400) rfl
    (h400400.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 800801 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 800801 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 800801 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 800801 19 299216 := h9.bit (t:=1451) rfl
  have h39 : Residue 3 800801 39 386966 := h19.bit (t:=335402) rfl
  have h78 : Residue 3 800801 78 105365 := h39.sq (t:=186991) rfl
  have h156 : Residue 3 800801 156 278962 := h78.sq (t:=13863) rfl
  have h312 : Residue 3 800801 312 358667 := h156.sq (t:=97177) rfl
  have h625 : Residue 3 800801 625 28742 := h312.bit (t:=481925) rfl
  have h1251 : Residue 3 800801 1251 629398 := h625.bit (t:=3094) rfl
  have h2502 : Residue 3 800801 2502 2122 := h1251.sq (t:=494682) rfl
  have h5005 : Residue 3 800801 5005 695836 := h2502.bit (t:=16) rfl
  have h10010 : Residue 3 800801 10010 231067 := h5005.sq (t:=604629) rfl
  have h20020 : Residue 3 800801 20020 153416 := h10010.sq (t:=66673) rfl
  have h40040 : Residue 3 800801 40040 126865 := h20020.sq (t:=29391) rfl
  have h80080 : Residue 3 800801 80080 229727 := h40040.sq (t:=20098) rfl
  have h160160 : Residue 3 800801 160160 107027 := h80080.sq (t:=65902) rfl
  have f5 : Tests 3 800801 800800 5 := Tests.leaf five_prime.arith (t:=160160) rfl
    (h160160.miss (by decide) (by decide) (by decide))
  have h13 : Residue 3 800801 13 793522 := h6.bit (t:=1) rfl
  have h27 : Residue 3 800801 27 392925 := h13.bit (t:=2358927) rfl
  have h55 : Residue 3 800801 55 482092 := h27.bit (t:=578383) rfl
  have h111 : Residue 3 800801 111 678717 := h55.bit (t:=870675) rfl
  have h223 : Residue 3 800801 223 785333 := h111.bit (t:=1725734) rfl
  have h446 : Residue 3 800801 446 620326 := h223.sq (t:=770163) rfl
  have h893 : Residue 3 800801 893 739656 := h446.bit (t:=1441572) rfl
  have h1787 : Residue 3 800801 1787 114269 := h893.bit (t:=2049539) rfl
  have h3575 : Residue 3 800801 3575 231367 := h1787.bit (t:=48916) rfl
  have h7150 : Residue 3 800801 7150 345043 := h3575.sq (t:=66846) rfl
  have h14300 : Residue 3 800801 14300 387980 := h7150.sq (t:=148669) rfl
  have h28600 : Residue 3 800801 28600 314828 := h14300.sq (t:=187972) rfl
  have h57200 : Residue 3 800801 57200 729013 := h28600.sq (t:=123771) rfl
  have h114400 : Residue 3 800801 114400 362509 := h57200.sq (t:=663660) rfl
  have f7 : Tests 3 800801 800800 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=114400) rfl
    (h114400.miss (by decide) (by decide) (by decide))
  have h8 : Residue 3 800801 8 6561 := h4.sq (t:=0) rfl
  have h17 : Residue 3 800801 17 211202 := h8.bit (t:=161) rfl
  have h35 : Residue 3 800801 35 202506 := h17.bit (t:=167106) rfl
  have h71 : Residue 3 800801 71 584080 := h35.bit (t:=153628) rfl
  have h142 : Residue 3 800801 142 212390 := h71.sq (t:=426010) rfl
  have h284 : Residue 3 800801 284 391770 := h142.sq (t:=56330) rfl
  have h568 : Residue 3 800801 568 611638 := h284.sq (t:=191662) rfl
  have h1137 : Residue 3 800801 1137 547657 := h568.bit (t:=1401475) rfl
  have h2275 : Residue 3 800801 2275 561342 := h1137.bit (t:=1123605) rfl
  have h4550 : Residue 3 800801 4550 57877 := h2275.sq (t:=393487) rfl
  have h9100 : Residue 3 800801 9100 797347 := h4550.sq (t:=4182) rfl
  have h18200 : Residue 3 800801 18200 718902 := h9100.sq (t:=793907) rfl
  have h36400 : Residue 3 800801 36400 737826 := h18200.sq (t:=645378) rfl
  have h72800 : Residue 3 800801 72800 284073 := h36400.sq (t:=679803) rfl
  have f11 : Tests 3 800801 800800 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=72800) rfl
    (h72800.miss (by decide) (by decide) (by decide))
  have h7 : Residue 3 800801 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 800801 15 735290 := h7.bit (t:=17) rfl
  have h30 : Residue 3 800801 30 198562 := h15.sq (t:=675138) rfl
  have h60 : Residue 3 800801 60 231410 := h30.sq (t:=49234) rfl
  have h120 : Residue 3 800801 120 224429 := h60.sq (t:=66871) rfl
  have h240 : Residue 3 800801 240 395544 := h120.sq (t:=62897) rfl
  have h481 : Residue 3 800801 481 486489 := h240.bit (t:=586119) rfl
  have h962 : Residue 3 800801 962 417178 := h481.sq (t:=295543) rfl
  have h1925 : Residue 3 800801 1925 609465 := h962.bit (t:=651987) rfl
  have h3850 : Residue 3 800801 3850 46380 := h1925.sq (t:=463845) rfl
  have h7700 : Residue 3 800801 7700 152914 := h3850.sq (t:=2686) rfl
  have h15400 : Residue 3 800801 15400 102997 := h7700.sq (t:=29199) rfl
  have h30800 : Residue 3 800801 30800 171162 := h15400.sq (t:=13247) rfl
  have h61600 : Residue 3 800801 61600 727261 := h30800.sq (t:=36583) rfl
  have f13 : Tests 3 800801 800800 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=61600) rfl
    (h61600.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h800800 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f5.pair f5).pair (f7.pair (f11.pair f13))))

theorem prime_800801 : Prime 800801 := lucas (a:=3) (k:=800800) (by decide) rfl ord_3_800801_800800

theorem test_900_800801 : Case 720719999 Allowed 800801 900 1 := by
  exact composite_q (nonprime (a:=17) (b:=53) (by decide) (by decide) rfl)

theorem node_900_800800_1 : Node 720719999 26847 Allowed 900 800800 1 :=
  leaf (major (b:=1) prime_800801 rfl test_900_800801)
theorem node_900_61600_13 : Node 720719999 26847 Allowed 900 61600 13 :=
  fork (r:=13) (m:=1) (a:=900) (b:=61600) Spectrum.Records.prime_13 node_11700_61600_1 node_900_800800_1
theorem node_900_5600_143 : Node 720719999 26847 Allowed 900 5600 143 :=
  fork (r:=11) (m:=13) (a:=900) (b:=5600) Spectrum.Records.prime_11 node_9900_5600_13 node_900_61600_13
theorem node_900_800_1001 : Node 720719999 26847 Allowed 900 800 1001 :=
  fork (r:=7) (m:=143) (a:=900) (b:=800) Spectrum.Records.prime_7 node_6300_800_143 node_900_5600_143
theorem node_900_160_5005 : Node 720719999 26847 Allowed 900 160 5005 :=
  fork (r:=5) (m:=1001) (a:=900) (b:=160) five_prime node_4500_160_1001 node_900_800_1001
theorem node_900_32_25025 : Node 720719999 26847 Allowed 900 32 25025 :=
  fork (r:=5) (m:=5005) (a:=900) (b:=32) five_prime node_4500_32_5005 node_900_160_5005
theorem node_180180_4000_1 : Node 720719999 26847 Allowed 180180 4000 1 :=
  prune (by decide) (by decide)
theorem node_13860_52000_1 : Node 720719999 26847 Allowed 13860 52000 1 :=
  leaf (split_factor (a:=149) (b:=349) (tiny (r:=149) (by decide) (by decide)) (tiny (r:=349) (by decide) (by decide)))
theorem node_13860_4000_13 : Node 720719999 26847 Allowed 13860 4000 13 :=
  fork (r:=13) (m:=1) (a:=13860) (b:=4000) Spectrum.Records.prime_13 node_180180_4000_1 node_13860_52000_1
theorem node_16380_44000_1 : Node 720719999 26847 Allowed 16380 44000 1 :=
  leaf (split_factor (a:=9) (b:=4889) (tiny (r:=9) (by decide) (by decide)) (tiny (r:=4889) (by decide) (by decide)))
theorem ord_5_103_102 : Order 5 103 102 := by
  have h0 := Residue.one 5 103
  have h1 : Residue 5 103 1 5 := h0.bit (t:=0) rfl
  have h3 : Residue 5 103 3 22 := h1.bit (t:=1) rfl
  have h6 : Residue 5 103 6 72 := h3.sq (t:=4) rfl
  have h12 : Residue 5 103 12 34 := h6.sq (t:=50) rfl
  have h25 : Residue 5 103 25 12 := h12.bit (t:=56) rfl
  have h51 : Residue 5 103 51 102 := h25.bit (t:=6) rfl
  have h102 : Residue 5 103 102 1 := h51.sq (t:=101) rfl
  have f2 : Tests 5 103 102 2 := Tests.leaf primeTwo.arith (t:=51) rfl
    (h51.miss (by decide) (by decide) (by decide))
  have h2 : Residue 5 103 2 25 := h1.sq (t:=0) rfl
  have h4 : Residue 5 103 4 7 := h2.sq (t:=6) rfl
  have h8 : Residue 5 103 8 49 := h4.sq (t:=0) rfl
  have h17 : Residue 5 103 17 57 := h8.bit (t:=116) rfl
  have h34 : Residue 5 103 34 56 := h17.sq (t:=31) rfl
  have f3 : Tests 5 103 102 3 := Tests.leaf primeThree.arith (t:=34) rfl
    (h34.miss (by decide) (by decide) (by decide))
  have f17 : Tests 5 103 102 17 := Tests.leaf Spectrum.Records.prime_17.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h102 (f2.pair (f3.pair f17))

theorem prime_103 : Prime 103 := lucas (a:=5) (k:=102) (by decide) rfl ord_5_103_102

theorem ord_2_619_618 : Order 2 619 618 := by
  have h0 := Residue.one 2 619
  have h1 : Residue 2 619 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 619 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 619 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 619 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 619 19 614 := h9.bit (t:=846) rfl
  have h38 : Residue 2 619 38 25 := h19.sq (t:=609) rfl
  have h77 : Residue 2 619 77 12 := h38.bit (t:=2) rfl
  have h154 : Residue 2 619 154 144 := h77.sq (t:=0) rfl
  have h309 : Residue 2 619 309 618 := h154.bit (t:=66) rfl
  have h618 : Residue 2 619 618 1 := h309.sq (t:=617) rfl
  have f2 : Tests 2 619 618 2 := Tests.leaf primeTwo.arith (t:=309) rfl
    (h309.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 619 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 619 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 619 12 382 := h6.sq (t:=6) rfl
  have h25 : Residue 2 619 25 299 := h12.bit (t:=471) rfl
  have h51 : Residue 2 619 51 530 := h25.bit (t:=288) rfl
  have h103 : Residue 2 619 103 367 := h51.bit (t:=907) rfl
  have h206 : Residue 2 619 206 366 := h103.sq (t:=217) rfl
  have f3 : Tests 2 619 618 3 := Tests.leaf primeThree.arith (t:=206) rfl
    (h206.miss (by decide) (by decide) (by decide))
  have f103 : Tests 2 619 618 103 := Tests.leaf prime_103.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h618 (f2.pair (f3.pair f103))

theorem prime_619 : Prime 619 := lucas (a:=2) (k:=618) (by decide) rfl ord_2_619_618

theorem ord_2_13619_13618 : Order 2 13619 13618 := by
  have h0 := Residue.one 2 13619
  have h1 : Residue 2 13619 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 13619 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 13619 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 13619 13 8192 := h6.bit (t:=0) rfl
  have h26 : Residue 2 13619 26 8051 := h13.sq (t:=4927) rfl
  have h53 : Residue 2 13619 53 11560 := h26.bit (t:=9518) rfl
  have h106 : Residue 2 13619 106 3972 := h53.sq (t:=9812) rfl
  have h212 : Residue 2 13619 212 5982 := h106.sq (t:=1158) rfl
  have h425 : Residue 2 13619 425 803 := h212.bit (t:=5255) rfl
  have h851 : Residue 2 13619 851 9432 := h425.bit (t:=94) rfl
  have h1702 : Residue 2 13619 1702 3316 := h851.sq (t:=6532) rfl
  have h3404 : Residue 2 13619 3404 5323 := h1702.sq (t:=807) rfl
  have h6809 : Residue 2 13619 6809 13618 := h3404.bit (t:=4160) rfl
  have h13618 : Residue 2 13619 13618 1 := h6809.sq (t:=13617) rfl
  have f2 : Tests 2 13619 13618 2 := Tests.leaf primeTwo.arith (t:=6809) rfl
    (h6809.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 13619 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 13619 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 13619 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 13619 19 6766 := h9.bit (t:=38) rfl
  have h38 : Residue 2 13619 38 5297 := h19.sq (t:=3361) rfl
  have h77 : Residue 2 13619 77 6138 := h38.bit (t:=4120) rfl
  have h154 : Residue 2 13619 154 4890 := h77.sq (t:=2766) rfl
  have h309 : Residue 2 13619 309 7891 := h154.bit (t:=3511) rfl
  have h619 : Residue 2 13619 619 3626 := h309.bit (t:=9144) rfl
  have h1238 : Residue 2 13619 1238 5541 := h619.sq (t:=965) rfl
  have f11 : Tests 2 13619 13618 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=1238) rfl
    (h1238.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 13619 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 13619 11 2048 := h5.bit (t:=0) rfl
  have h22 : Residue 2 13619 22 13271 := h11.sq (t:=307) rfl
  have f619 : Tests 2 13619 13618 619 := Tests.leaf prime_619.arith (t:=22) rfl
    (h22.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h13618 (f2.pair (f11.pair f619))

theorem prime_13619 : Prime 13619 := lucas (a:=2) (k:=13618) (by decide) rfl ord_2_13619_13618

theorem ord_2_190667_190666 : Order 2 190667 190666 := by
  have h0 := Residue.one 2 190667
  have h1 : Residue 2 190667 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 190667 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 190667 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 190667 11 2048 := h5.bit (t:=0) rfl
  have h23 : Residue 2 190667 23 189927 := h11.bit (t:=43) rfl
  have h46 : Residue 2 190667 46 166266 := h23.sq (t:=189189) rfl
  have h93 : Residue 2 190667 93 102187 := h46.bit (t:=289975) rfl
  have h186 : Residue 2 190667 186 114047 := h93.sq (t:=54766) rfl
  have h372 : Residue 2 190667 372 178137 := h186.sq (t:=68216) rfl
  have h744 : Residue 2 190667 744 81959 := h372.sq (t:=166430) rfl
  have h1489 : Residue 2 190667 1489 158542 := h744.bit (t:=70460) rfl
  have h2979 : Residue 2 190667 2979 60975 := h1489.bit (t:=263659) rfl
  have h5958 : Residue 2 190667 5958 134792 := h2979.sq (t:=19499) rfl
  have h11916 : Residue 2 190667 11916 34167 := h5958.sq (t:=95291) rfl
  have h23833 : Residue 2 190667 23833 50363 := h11916.bit (t:=12245) rfl
  have h47666 : Residue 2 190667 47666 179335 := h23833.sq (t:=13302) rfl
  have h95333 : Residue 2 190667 95333 190666 := h47666.bit (t:=337352) rfl
  have h190666 : Residue 2 190667 190666 1 := h95333.sq (t:=190665) rfl
  have f2 : Tests 2 190667 190666 2 := Tests.leaf primeTwo.arith (t:=95333) rfl
    (h95333.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 190667 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 190667 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 190667 13 8192 := h6.bit (t:=0) rfl
  have h26 : Residue 2 190667 26 184747 := h13.sq (t:=351) rfl
  have h53 : Residue 2 190667 53 118011 := h26.bit (t:=358021) rfl
  have h106 : Residue 2 190667 106 87774 := h53.sq (t:=73041) rfl
  have h212 : Residue 2 190667 212 184274 := h106.sq (t:=40406) rfl
  have h425 : Residue 2 190667 425 135422 := h212.bit (t:=356190) rfl
  have h851 : Residue 2 190667 851 6712 := h425.bit (t:=192368) rfl
  have h1702 : Residue 2 190667 1702 53532 := h851.sq (t:=236) rfl
  have h3404 : Residue 2 190667 3404 140681 := h1702.sq (t:=15029) rfl
  have h6809 : Residue 2 190667 6809 8989 := h3404.bit (t:=207599) rfl
  have h13619 : Residue 2 190667 13619 109293 := h6809.bit (t:=847) rfl
  have h27238 : Residue 2 190667 27238 53633 := h13619.sq (t:=62648) rfl
  have f7 : Tests 2 190667 190666 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=27238) rfl
    (h27238.miss (by decide) (by decide) (by decide))
  have h7 : Residue 2 190667 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 190667 14 16384 := h7.sq (t:=0) rfl
  have f13619 : Tests 2 190667 190666 13619 := Tests.leaf prime_13619.arith (t:=14) rfl
    (h14.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h190666 (f2.pair (f7.pair f13619))

theorem prime_190667 : Prime 190667 := lucas (a:=2) (k:=190666) (by decide) rfl ord_2_190667_190666

theorem test_1260_190667 : Case 720719999 Allowed 190667 1260 3 := by
  exact composite_q (nonprime (a:=19) (b:=199) (by decide) (by decide) rfl)

theorem node_1260_572000_1 : Node 720719999 26847 Allowed 1260 572000 1 :=
  leaf (split_factor (a:=190667) (b:=3) (major (b:=3) prime_190667 rfl test_1260_190667) (tiny (r:=3) (by decide) (by decide)))
theorem node_1260_44000_13 : Node 720719999 26847 Allowed 1260 44000 13 :=
  fork (r:=13) (m:=1) (a:=1260) (b:=44000) Spectrum.Records.prime_13 node_16380_44000_1 node_1260_572000_1
theorem node_1260_4000_143 : Node 720719999 26847 Allowed 1260 4000 143 :=
  fork (r:=11) (m:=13) (a:=1260) (b:=4000) Spectrum.Records.prime_11 node_13860_4000_13 node_1260_44000_13
theorem ord_3_28001_28000 : Order 3 28001 28000 := by
  have h0 := Residue.one 3 28001
  have h1 : Residue 3 28001 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 28001 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 28001 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 28001 13 26267 := h6.bit (t:=56) rfl
  have h27 : Residue 3 28001 27 3946 := h13.bit (t:=73921) rfl
  have h54 : Residue 3 28001 54 2360 := h27.sq (t:=556) rfl
  have h109 : Residue 3 28001 109 20204 := h54.bit (t:=596) rfl
  have h218 : Residue 3 28001 218 3038 := h109.sq (t:=14578) rfl
  have h437 : Residue 3 28001 437 23344 := h218.bit (t:=988) rfl
  have h875 : Residue 3 28001 875 16624 := h437.bit (t:=58384) rfl
  have h1750 : Residue 3 28001 1750 15507 := h875.sq (t:=9869) rfl
  have h3500 : Residue 3 28001 3500 22462 := h1750.sq (t:=8587) rfl
  have h7000 : Residue 3 28001 7000 19426 := h3500.sq (t:=18018) rfl
  have h14000 : Residue 3 28001 14000 28000 := h7000.sq (t:=13476) rfl
  have h28000 : Residue 3 28001 28000 1 := h14000.sq (t:=27999) rfl
  have f2 : Tests 3 28001 28000 2 := Tests.leaf primeTwo.arith (t:=14000) rfl
    (h14000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 28001 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 28001 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 28001 10 3047 := h5.sq (t:=2) rfl
  have h21 : Residue 3 28001 21 19633 := h10.bit (t:=994) rfl
  have h43 : Residue 3 28001 43 6770 := h21.bit (t:=41297) rfl
  have h87 : Residue 3 28001 87 13790 := h43.bit (t:=4910) rfl
  have h175 : Residue 3 28001 175 27927 := h87.bit (t:=20373) rfl
  have h350 : Residue 3 28001 350 5476 := h175.sq (t:=27853) rfl
  have h700 : Residue 3 28001 700 25506 := h350.sq (t:=1070) rfl
  have h1400 : Residue 3 28001 1400 8803 := h700.sq (t:=23233) rfl
  have h2800 : Residue 3 28001 2800 14042 := h1400.sq (t:=2767) rfl
  have h5600 : Residue 3 28001 5600 22723 := h2800.sq (t:=7041) rfl
  have f5 : Tests 3 28001 28000 5 := Tests.leaf five_prime.arith (t:=5600) rfl
    (h5600.miss (by decide) (by decide) (by decide))
  have h7 : Residue 3 28001 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 28001 15 12395 := h7.bit (t:=512) rfl
  have h31 : Residue 3 28001 31 11615 := h15.bit (t:=16460) rfl
  have h62 : Residue 3 28001 62 27408 := h31.sq (t:=4817) rfl
  have h125 : Residue 3 28001 125 18910 := h62.bit (t:=80482) rfl
  have h250 : Residue 3 28001 250 15330 := h125.sq (t:=12770) rfl
  have h500 : Residue 3 28001 500 24508 := h250.sq (t:=8392) rfl
  have h1000 : Residue 3 28001 1000 20614 := h500.sq (t:=21450) rfl
  have h2000 : Residue 3 28001 2000 21821 := h1000.sq (t:=15175) rfl
  have h4000 : Residue 3 28001 4000 27037 := h2000.sq (t:=17004) rfl
  have f7 : Tests 3 28001 28000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=4000) rfl
    (h4000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h28000 (((f2.pair f2).pair (f2.pair f2)).pair ((f2.pair f5).pair (f5.pair (f5.pair f7))))

theorem prime_28001 : Prime 28001 := lucas (a:=3) (k:=28000) (by decide) rfl ord_3_28001_28000

theorem test_25740_28001 : Case 720719999 Allowed 28001 25740 1 := by
  exact lower_tail (by decide)

theorem node_25740_28000_1 : Node 720719999 26847 Allowed 25740 28000 1 :=
  leaf (major (b:=1) prime_28001 rfl test_25740_28001)
theorem ord_5_1103_1102 : Order 5 1103 1102 := by
  have h0 := Residue.one 5 1103
  have h1 : Residue 5 1103 1 5 := h0.bit (t:=0) rfl
  have h2 : Residue 5 1103 2 25 := h1.sq (t:=0) rfl
  have h4 : Residue 5 1103 4 625 := h2.sq (t:=0) rfl
  have h8 : Residue 5 1103 8 163 := h4.sq (t:=354) rfl
  have h17 : Residue 5 1103 17 485 := h8.bit (t:=120) rfl
  have h34 : Residue 5 1103 34 286 := h17.sq (t:=213) rfl
  have h68 : Residue 5 1103 68 174 := h34.sq (t:=74) rfl
  have h137 : Residue 5 1103 137 269 := h68.bit (t:=137) rfl
  have h275 : Residue 5 1103 275 21 := h137.bit (t:=328) rfl
  have h551 : Residue 5 1103 551 1102 := h275.bit (t:=1) rfl
  have h1102 : Residue 5 1103 1102 1 := h551.sq (t:=1101) rfl
  have f2 : Tests 5 1103 1102 2 := Tests.leaf primeTwo.arith (t:=551) rfl
    (h551.miss (by decide) (by decide) (by decide))
  have h3 : Residue 5 1103 3 125 := h1.bit (t:=0) rfl
  have h7 : Residue 5 1103 7 915 := h3.bit (t:=70) rfl
  have h14 : Residue 5 1103 14 48 := h7.sq (t:=759) rfl
  have h29 : Residue 5 1103 29 490 := h14.bit (t:=10) rfl
  have h58 : Residue 5 1103 58 749 := h29.sq (t:=217) rfl
  have f19 : Tests 5 1103 1102 19 := Tests.leaf prime_19.arith (t:=58) rfl
    (h58.miss (by decide) (by decide) (by decide))
  have h9 : Residue 5 1103 9 815 := h4.bit (t:=1770) rfl
  have h19 : Residue 5 1103 19 1095 := h9.bit (t:=3010) rfl
  have h38 : Residue 5 1103 38 64 := h19.sq (t:=1087) rfl
  have f29 : Tests 5 1103 1102 29 := Tests.leaf Spectrum.Records.prime_29.arith (t:=38) rfl
    (h38.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1102 (f2.pair (f19.pair f29))

theorem prime_1103 : Prime 1103 := lucas (a:=5) (k:=1102) (by decide) rfl ord_5_1103_1102

theorem ord_3_33091_33090 : Order 3 33091 33090 := by
  have h0 := Residue.one 3 33091
  have h1 : Residue 3 33091 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 33091 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 33091 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 33091 8 6561 := h4.sq (t:=0) rfl
  have h16 : Residue 3 33091 16 28421 := h8.sq (t:=1300) rfl
  have h32 : Residue 3 33091 32 1931 := h16.sq (t:=24410) rfl
  have h64 : Residue 3 33091 64 22569 := h32.sq (t:=112) rfl
  have h129 : Residue 3 33091 129 3085 := h64.bit (t:=46178) rfl
  have h258 : Residue 3 33091 258 20108 := h129.sq (t:=287) rfl
  have h517 : Residue 3 33091 517 11296 := h258.bit (t:=36656) rfl
  have h1034 : Residue 3 33091 1034 720 := h517.sq (t:=3856) rfl
  have h2068 : Residue 3 33091 2068 22035 := h1034.sq (t:=15) rfl
  have h4136 : Residue 3 33091 4136 30073 := h2068.sq (t:=14672) rfl
  have h8272 : Residue 3 33091 8272 8299 := h4136.sq (t:=27330) rfl
  have h16545 : Residue 3 33091 16545 33090 := h8272.bit (t:=6243) rfl
  have h33090 : Residue 3 33091 33090 1 := h16545.sq (t:=33089) rfl
  have f2 : Tests 3 33091 33090 2 := Tests.leaf primeTwo.arith (t:=16545) rfl
    (h16545.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 33091 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 33091 10 25958 := h5.sq (t:=1) rfl
  have h21 : Residue 3 33091 21 23375 := h10.bit (t:=61087) rfl
  have h43 : Residue 3 33091 43 9190 := h21.bit (t:=49535) rfl
  have h86 : Residue 3 33091 86 7868 := h43.sq (t:=2552) rfl
  have h172 : Residue 3 33091 172 25254 := h86.sq (t:=1870) rfl
  have h344 : Residue 3 33091 344 1673 := h172.sq (t:=19273) rfl
  have h689 : Residue 3 33091 689 24764 := h344.bit (t:=253) rfl
  have h1378 : Residue 3 33091 1378 13284 := h689.sq (t:=18532) rfl
  have h2757 : Residue 3 33091 2757 4150 := h1378.bit (t:=15998) rfl
  have h5515 : Residue 3 33091 5515 12449 := h2757.bit (t:=1561) rfl
  have h11030 : Residue 3 33091 11030 12448 := h5515.sq (t:=4683) rfl
  have f3 : Tests 3 33091 33090 3 := Tests.leaf primeThree.arith (t:=11030) rfl
    (h11030.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 33091 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 33091 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 33091 12 1985 := h6.sq (t:=16) rfl
  have h25 : Residue 3 33091 25 7188 := h12.bit (t:=357) rfl
  have h51 : Residue 3 33091 51 3788 := h25.bit (t:=4684) rfl
  have h103 : Residue 3 33091 103 28532 := h51.bit (t:=1300) rfl
  have h206 : Residue 3 33091 206 3333 := h103.sq (t:=24601) rfl
  have h413 : Residue 3 33091 413 4030 := h206.bit (t:=1007) rfl
  have h827 : Residue 3 33091 827 12748 := h413.bit (t:=1472) rfl
  have h1654 : Residue 3 33091 1654 1603 := h827.sq (t:=4911) rfl
  have h3309 : Residue 3 33091 3309 31715 := h1654.bit (t:=232) rfl
  have h6618 : Residue 3 33091 6618 7189 := h3309.sq (t:=30396) rfl
  have f5 : Tests 3 33091 33090 5 := Tests.leaf five_prime.arith (t:=6618) rfl
    (h6618.miss (by decide) (by decide) (by decide))
  have h7 : Residue 3 33091 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 33091 15 20504 := h7.bit (t:=433) rfl
  have h30 : Residue 3 33091 30 25952 := h15.sq (t:=12704) rfl
  have f1103 : Tests 3 33091 33090 1103 := Tests.leaf prime_1103.arith (t:=30) rfl
    (h30.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h33090 ((f2.pair f3).pair (f5.pair f1103))

theorem prime_33091 : Prime 33091 := lucas (a:=3) (k:=33090) (by decide) rfl ord_3_33091_33090

theorem test_1980_33091 : Case 720719999 Allowed 33091 1980 11 := by
  exact lower_tail (by decide)

theorem node_1980_364000_1 : Node 720719999 26847 Allowed 1980 364000 1 :=
  leaf (split_factor (a:=33091) (b:=11) (major (b:=11) prime_33091 rfl test_1980_33091) (tiny (r:=11) (by decide) (by decide)))
theorem node_1980_28000_13 : Node 720719999 26847 Allowed 1980 28000 13 :=
  fork (r:=13) (m:=1) (a:=1980) (b:=28000) Spectrum.Records.prime_13 node_25740_28000_1 node_1980_364000_1
theorem ord_7_241_240 : Order 7 241 240 := by
  have h0 := Residue.one 7 241
  have h1 : Residue 7 241 1 7 := h0.bit (t:=0) rfl
  have h3 : Residue 7 241 3 102 := h1.bit (t:=1) rfl
  have h7 : Residue 7 241 7 46 := h3.bit (t:=302) rfl
  have h15 : Residue 7 241 15 111 := h7.bit (t:=61) rfl
  have h30 : Residue 7 241 30 30 := h15.sq (t:=51) rfl
  have h60 : Residue 7 241 60 177 := h30.sq (t:=3) rfl
  have h120 : Residue 7 241 120 240 := h60.sq (t:=129) rfl
  have h240 : Residue 7 241 240 1 := h120.sq (t:=239) rfl
  have f2 : Tests 7 241 240 2 := Tests.leaf primeTwo.arith (t:=120) rfl
    (h120.miss (by decide) (by decide) (by decide))
  have h2 : Residue 7 241 2 49 := h1.sq (t:=0) rfl
  have h5 : Residue 7 241 5 178 := h2.bit (t:=69) rfl
  have h10 : Residue 7 241 10 113 := h5.sq (t:=131) rfl
  have h20 : Residue 7 241 20 237 := h10.sq (t:=52) rfl
  have h40 : Residue 7 241 40 16 := h20.sq (t:=233) rfl
  have h80 : Residue 7 241 80 15 := h40.sq (t:=1) rfl
  have f3 : Tests 7 241 240 3 := Tests.leaf primeThree.arith (t:=80) rfl
    (h80.miss (by decide) (by decide) (by decide))
  have h6 : Residue 7 241 6 41 := h3.sq (t:=43) rfl
  have h12 : Residue 7 241 12 235 := h6.sq (t:=6) rfl
  have h24 : Residue 7 241 24 36 := h12.sq (t:=229) rfl
  have h48 : Residue 7 241 48 91 := h24.sq (t:=5) rfl
  have f5 : Tests 7 241 240 5 := Tests.leaf five_prime.arith (t:=48) rfl
    (h48.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h240 ((f2.pair (f2.pair f2)).pair (f2.pair (f3.pair f5)))

theorem prime_241 : Prime 241 := lucas (a:=7) (k:=240) (by decide) rfl ord_7_241_240

theorem ord_3_102667_102666 : Order 3 102667 102666 := by
  have h0 := Residue.one 3 102667
  have h1 : Residue 3 102667 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 102667 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 102667 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 102667 12 18106 := h6.sq (t:=5) rfl
  have h25 : Residue 3 102667 25 34515 := h12.bit (t:=9579) rfl
  have h50 : Residue 3 102667 50 40024 := h25.sq (t:=11603) rfl
  have h100 : Residue 3 102667 100 7375 := h50.sq (t:=15603) rfl
  have h200 : Residue 3 102667 200 79782 := h100.sq (t:=529) rfl
  have h401 : Residue 3 102667 401 56574 := h200.bit (t:=185994) rfl
  have h802 : Residue 3 102667 802 76418 := h401.sq (t:=31174) rfl
  have h1604 : Residue 3 102667 1604 11764 := h802.sq (t:=56880) rfl
  have h3208 : Residue 3 102667 3208 99247 := h1604.sq (t:=1347) rfl
  have h6416 : Residue 3 102667 6416 95029 := h3208.sq (t:=95940) rfl
  have h12833 : Residue 3 102667 12833 72564 := h6416.bit (t:=263877) rfl
  have h25666 : Residue 3 102667 25666 51667 := h12833.sq (t:=51287) rfl
  have h51333 : Residue 3 102667 51333 102666 := h25666.bit (t:=78003) rfl
  have h102666 : Residue 3 102667 102666 1 := h51333.sq (t:=102665) rfl
  have f2 : Tests 3 102667 102666 2 := Tests.leaf primeTwo.arith (t:=51333) rfl
    (h51333.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 102667 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 102667 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 102667 8 6561 := h4.sq (t:=0) rfl
  have h16 : Residue 3 102667 16 29248 := h8.sq (t:=419) rfl
  have h33 : Residue 3 102667 33 72180 := h16.bit (t:=24996) rfl
  have h66 : Residue 3 102667 66 12818 := h33.sq (t:=50746) rfl
  have h133 : Residue 3 102667 133 101772 := h66.bit (t:=4800) rfl
  have h267 : Residue 3 102667 267 41734 := h133.bit (t:=302654) rfl
  have h534 : Residue 3 102667 534 83768 := h267.sq (t:=16964) rfl
  have h1069 : Residue 3 102667 1069 83791 := h534.bit (t:=205043) rfl
  have h2138 : Residue 3 102667 2138 48886 := h1069.sq (t:=68385) rfl
  have h4277 : Residue 3 102667 4277 81044 := h2138.bit (t:=69832) rfl
  have h8555 : Residue 3 102667 8555 25833 := h4277.bit (t:=191925) rfl
  have h17111 : Residue 3 102667 17111 25167 := h8555.bit (t:=19500) rfl
  have h34222 : Residue 3 102667 34222 25166 := h17111.sq (t:=6169) rfl
  have f3 : Tests 3 102667 102666 3 := Tests.leaf primeThree.arith (t:=34222) rfl
    (h34222.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 102667 5 243 := h2.bit (t:=0) rfl
  have h11 : Residue 3 102667 11 74480 := h5.bit (t:=1) rfl
  have h22 : Residue 3 102667 22 69723 := h11.sq (t:=54031) rfl
  have h45 : Residue 3 102667 45 42837 := h22.bit (t:=142050) rfl
  have h90 : Residue 3 102667 90 41278 := h45.sq (t:=17873) rfl
  have h180 : Residue 3 102667 180 11752 := h90.sq (t:=16596) rfl
  have h361 : Residue 3 102667 361 67167 := h180.bit (t:=4035) rfl
  have h723 : Residue 3 102667 723 37725 := h361.bit (t:=131826) rfl
  have h1446 : Residue 3 102667 1446 5671 := h723.sq (t:=13862) rfl
  have f71 : Tests 3 102667 102666 71 := Tests.leaf Spectrum.Records.prime_71.arith (t:=1446) rfl
    (h1446.miss (by decide) (by decide) (by decide))
  have h13 : Residue 3 102667 13 54318 := h6.bit (t:=15) rfl
  have h26 : Residue 3 102667 26 878 := h13.sq (t:=28738) rfl
  have h53 : Residue 3 102667 53 53978 := h26.bit (t:=22) rfl
  have h106 : Residue 3 102667 106 37691 := h53.sq (t:=28379) rfl
  have h213 : Residue 3 102667 213 24606 := h106.bit (t:=41511) rfl
  have h426 : Residue 3 102667 426 27937 := h213.sq (t:=5897) rfl
  have f241 : Tests 3 102667 102666 241 := Tests.leaf prime_241.arith (t:=426) rfl
    (h426.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h102666 ((f2.pair f3).pair (f71.pair f241))

theorem prime_102667 : Prime 102667 := lucas (a:=3) (k:=102666) (by decide) rfl ord_3_102667_102666

theorem test_2340_102667 : Case 720719999 Allowed 102667 2340 3 := by
  exact composite_q (nonprime (a:=7) (b:=1003) (by decide) (by decide) rfl)

theorem node_2340_308000_1 : Node 720719999 26847 Allowed 2340 308000 1 :=
  leaf (split_factor (a:=102667) (b:=3) (major (b:=3) prime_102667 rfl test_2340_102667) (tiny (r:=3) (by decide) (by decide)))
theorem node_180_4004000_1 : Node 720719999 26847 Allowed 180 4004000 1 :=
  leaf (split_factor (a:=4761) (b:=841) (tiny (r:=4761) (by decide) (by decide)) (tiny (r:=841) (by decide) (by decide)))
theorem node_180_308000_13 : Node 720719999 26847 Allowed 180 308000 13 :=
  fork (r:=13) (m:=1) (a:=180) (b:=308000) Spectrum.Records.prime_13 node_2340_308000_1 node_180_4004000_1
theorem node_180_28000_143 : Node 720719999 26847 Allowed 180 28000 143 :=
  fork (r:=11) (m:=13) (a:=180) (b:=28000) Spectrum.Records.prime_11 node_1980_28000_13 node_180_308000_13
theorem node_180_4000_1001 : Node 720719999 26847 Allowed 180 4000 1001 :=
  fork (r:=7) (m:=143) (a:=180) (b:=4000) Spectrum.Records.prime_7 node_1260_4000_143 node_180_28000_143
theorem node_180_800_5005 : Node 720719999 26847 Allowed 180 800 5005 :=
  fork (r:=5) (m:=1001) (a:=180) (b:=800) five_prime node_900_800_1001 node_180_4000_1001
theorem node_180_160_25025 : Node 720719999 26847 Allowed 180 160 25025 :=
  fork (r:=5) (m:=5005) (a:=180) (b:=160) five_prime node_900_160_5005 node_180_800_5005
theorem node_180_32_125125 : Node 720719999 26847 Allowed 180 32 125125 :=
  fork (r:=5) (m:=25025) (a:=180) (b:=32) five_prime node_900_32_25025 node_180_160_25025
theorem node_36036_20000_1 : Node 720719999 26847 Allowed 36036 20000 1 :=
  prune (by decide) (by decide)
theorem node_2772_260000_1 : Node 720719999 26847 Allowed 2772 260000 1 :=
  leaf (split_factor (a:=63) (b:=4127) (tiny (r:=63) (by decide) (by decide)) (tiny (r:=4127) (by decide) (by decide)))
theorem node_2772_20000_13 : Node 720719999 26847 Allowed 2772 20000 13 :=
  fork (r:=13) (m:=1) (a:=2772) (b:=20000) Spectrum.Records.prime_13 node_36036_20000_1 node_2772_260000_1
theorem node_3276_220000_1 : Node 720719999 26847 Allowed 3276 220000 1 :=
  leaf (split_factor (a:=19) (b:=11579) (tiny (r:=19) (by decide) (by decide)) (tiny (r:=11579) (by decide) (by decide)))
theorem ord_3_631_630 : Order 3 631 630 := by
  have h0 := Residue.one 3 631
  have h1 : Residue 3 631 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 631 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 631 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 631 9 122 := h4.bit (t:=31) rfl
  have h19 : Residue 3 631 19 482 := h9.bit (t:=70) rfl
  have h39 : Residue 3 631 39 348 := h19.bit (t:=1104) rfl
  have h78 : Residue 3 631 78 583 := h39.sq (t:=191) rfl
  have h157 : Residue 3 631 157 602 := h78.bit (t:=1615) rfl
  have h315 : Residue 3 631 315 630 := h157.bit (t:=1722) rfl
  have h630 : Residue 3 631 630 1 := h315.sq (t:=629) rfl
  have f2 : Tests 3 631 630 2 := Tests.leaf primeTwo.arith (t:=315) rfl
    (h315.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 631 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 631 6 98 := h3.sq (t:=1) rfl
  have h13 : Residue 3 631 13 417 := h6.bit (t:=45) rfl
  have h26 : Residue 3 631 26 364 := h13.sq (t:=275) rfl
  have h52 : Residue 3 631 52 617 := h26.sq (t:=209) rfl
  have h105 : Residue 3 631 105 588 := h52.bit (t:=1809) rfl
  have h210 : Residue 3 631 210 587 := h105.sq (t:=547) rfl
  have f3 : Tests 3 631 630 3 := Tests.leaf primeThree.arith (t:=210) rfl
    (h210.miss (by decide) (by decide) (by decide))
  have h7 : Residue 3 631 7 294 := h3.bit (t:=3) rfl
  have h15 : Residue 3 631 15 598 := h7.bit (t:=410) rfl
  have h31 : Residue 3 631 31 112 := h15.bit (t:=1700) rfl
  have h63 : Residue 3 631 63 403 := h31.bit (t:=59) rfl
  have h126 : Residue 3 631 126 242 := h63.sq (t:=257) rfl
  have f5 : Tests 3 631 630 5 := Tests.leaf five_prime.arith (t:=126) rfl
    (h126.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 631 5 243 := h2.bit (t:=0) rfl
  have h11 : Residue 3 631 11 467 := h5.bit (t:=280) rfl
  have h22 : Residue 3 631 22 394 := h11.sq (t:=345) rfl
  have h45 : Residue 3 631 45 30 := h22.bit (t:=738) rfl
  have h90 : Residue 3 631 90 269 := h45.sq (t:=1) rfl
  have f7 : Tests 3 631 630 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=90) rfl
    (h90.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h630 ((f2.pair f3).pair (f3.pair (f5.pair f7)))

theorem prime_631 : Prime 631 := lucas (a:=3) (k:=630) (by decide) rfl ord_3_631_630

theorem ord_2_13883_13882 : Order 2 13883 13882 := by
  have h0 := Residue.one 2 13883
  have h1 : Residue 2 13883 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 13883 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 13883 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 13883 13 8192 := h6.bit (t:=0) rfl
  have h27 : Residue 2 13883 27 10767 := h13.bit (t:=9667) rfl
  have h54 : Residue 2 13883 54 5239 := h27.sq (t:=8350) rfl
  have h108 : Residue 2 13883 108 430 := h54.sq (t:=1977) rfl
  have h216 : Residue 2 13883 216 4421 := h108.sq (t:=13) rfl
  have h433 : Residue 2 13883 433 9837 := h216.bit (t:=2815) rfl
  have h867 : Residue 2 13883 867 4118 := h433.bit (t:=13940) rfl
  have h1735 : Residue 2 13883 1735 13562 := h867.bit (t:=2442) rfl
  have h3470 : Residue 2 13883 3470 5860 := h1735.sq (t:=13248) rfl
  have h6941 : Residue 2 13883 6941 13882 := h3470.bit (t:=4946) rfl
  have h13882 : Residue 2 13883 13882 1 := h6941.sq (t:=13881) rfl
  have f2 : Tests 2 13883 13882 2 := Tests.leaf primeTwo.arith (t:=6941) rfl
    (h6941.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 13883 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 13883 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 13883 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 13883 19 10617 := h9.bit (t:=37) rfl
  have h39 : Residue 2 13883 39 9224 := h19.bit (t:=16238) rfl
  have h78 : Residue 2 13883 78 7152 := h39.sq (t:=6128) rfl
  have h157 : Residue 2 13883 157 12264 := h78.bit (t:=7368) rfl
  have h315 : Residue 2 13883 315 8431 := h157.bit (t:=21667) rfl
  have h631 : Residue 2 13883 631 1602 := h315.bit (t:=10240) rfl
  have h1262 : Residue 2 13883 1262 11932 := h631.sq (t:=184) rfl
  have f11 : Tests 2 13883 13882 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=1262) rfl
    (h1262.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 13883 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 13883 11 2048 := h5.bit (t:=0) rfl
  have h22 : Residue 2 13883 22 1638 := h11.sq (t:=302) rfl
  have f631 : Tests 2 13883 13882 631 := Tests.leaf prime_631.arith (t:=22) rfl
    (h22.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h13882 (f2.pair (f11.pair f631))

theorem prime_13883 : Prime 13883 := lucas (a:=2) (k:=13882) (by decide) rfl ord_2_13883_13882

theorem ord_5_27767_27766 : Order 5 27767 27766 := by
  have h0 := Residue.one 5 27767
  have h1 : Residue 5 27767 1 5 := h0.bit (t:=0) rfl
  have h3 : Residue 5 27767 3 125 := h1.bit (t:=0) rfl
  have h6 : Residue 5 27767 6 15625 := h3.sq (t:=0) rfl
  have h13 : Residue 5 27767 13 10271 := h6.bit (t:=43962) rfl
  have h27 : Residue 5 27767 27 5273 := h13.bit (t:=18996) rfl
  have h54 : Residue 5 27767 54 9762 := h27.sq (t:=1001) rfl
  have h108 : Residue 5 27767 108 300 := h54.sq (t:=3432) rfl
  have h216 : Residue 5 27767 216 6699 := h108.sq (t:=3) rfl
  have h433 : Residue 5 27767 433 25645 := h216.bit (t:=8080) rfl
  have h867 : Residue 5 27767 867 23150 := h433.bit (t:=118425) rfl
  have h1735 : Residue 5 27767 1735 13699 := h867.bit (t:=96503) rfl
  have h3470 : Residue 5 27767 3470 13215 := h1735.sq (t:=6758) rfl
  have h6941 : Residue 5 27767 6941 20043 := h3470.bit (t:=31446) rfl
  have h13883 : Residue 5 27767 13883 27766 := h6941.bit (t:=72337) rfl
  have h27766 : Residue 5 27767 27766 1 := h13883.sq (t:=27765) rfl
  have f2 : Tests 5 27767 27766 2 := Tests.leaf primeTwo.arith (t:=13883) rfl
    (h13883.miss (by decide) (by decide) (by decide))
  have h2 : Residue 5 27767 2 25 := h1.sq (t:=0) rfl
  have f13883 : Tests 5 27767 27766 13883 := Tests.leaf prime_13883.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h27766 (f2.pair f13883)

theorem prime_27767 : Prime 27767 := lucas (a:=5) (k:=27766) (by decide) rfl ord_5_27767_27766

theorem test_252_27767 : Case 720719999 Allowed 27767 252 103 := by
  exact lower_tail (by decide)

theorem node_252_2860000_1 : Node 720719999 26847 Allowed 252 2860000 1 :=
  leaf (split_factor (a:=27767) (b:=103) (major (b:=103) prime_27767 rfl test_252_27767) (tiny (r:=103) (by decide) (by decide)))
theorem node_252_220000_13 : Node 720719999 26847 Allowed 252 220000 13 :=
  fork (r:=13) (m:=1) (a:=252) (b:=220000) Spectrum.Records.prime_13 node_3276_220000_1 node_252_2860000_1
theorem node_252_20000_143 : Node 720719999 26847 Allowed 252 20000 143 :=
  fork (r:=11) (m:=13) (a:=252) (b:=20000) Spectrum.Records.prime_11 node_2772_20000_13 node_252_220000_13
theorem node_5148_140000_1 : Node 720719999 26847 Allowed 5148 140000 1 :=
  leaf (split_factor (a:=69) (b:=2029) (tiny (r:=69) (by decide) (by decide)) (tiny (r:=2029) (by decide) (by decide)))
theorem node_396_1820000_1 : Node 720719999 26847 Allowed 396 1820000 1 :=
  leaf (split_factor (a:=753) (b:=2417) (tiny (r:=753) (by decide) (by decide)) (tiny (r:=2417) (by decide) (by decide)))
theorem node_396_140000_13 : Node 720719999 26847 Allowed 396 140000 13 :=
  fork (r:=13) (m:=1) (a:=396) (b:=140000) Spectrum.Records.prime_13 node_5148_140000_1 node_396_1820000_1
theorem ord_10_313_312 : Order 10 313 312 := by
  have h0 := Residue.one 10 313
  have h1 : Residue 10 313 1 10 := h0.bit (t:=0) rfl
  have h2 : Residue 10 313 2 100 := h1.sq (t:=0) rfl
  have h4 : Residue 10 313 4 297 := h2.sq (t:=31) rfl
  have h9 : Residue 10 313 9 56 := h4.bit (t:=2818) rfl
  have h19 : Residue 10 313 19 60 := h9.bit (t:=100) rfl
  have h39 : Residue 10 313 39 5 := h19.bit (t:=115) rfl
  have h78 : Residue 10 313 78 25 := h39.sq (t:=0) rfl
  have h156 : Residue 10 313 156 312 := h78.sq (t:=1) rfl
  have h312 : Residue 10 313 312 1 := h156.sq (t:=311) rfl
  have f2 : Tests 10 313 312 2 := Tests.leaf primeTwo.arith (t:=156) rfl
    (h156.miss (by decide) (by decide) (by decide))
  have h3 : Residue 10 313 3 61 := h1.bit (t:=3) rfl
  have h6 : Residue 10 313 6 278 := h3.sq (t:=11) rfl
  have h13 : Residue 10 313 13 43 := h6.bit (t:=2469) rfl
  have h26 : Residue 10 313 26 284 := h13.sq (t:=5) rfl
  have h52 : Residue 10 313 52 215 := h26.sq (t:=257) rfl
  have h104 : Residue 10 313 104 214 := h52.sq (t:=147) rfl
  have f3 : Tests 10 313 312 3 := Tests.leaf primeThree.arith (t:=104) rfl
    (h104.miss (by decide) (by decide) (by decide))
  have h12 : Residue 10 313 12 286 := h6.sq (t:=246) rfl
  have h24 : Residue 10 313 24 103 := h12.sq (t:=261) rfl
  have f13 : Tests 10 313 312 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=24) rfl
    (h24.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h312 ((f2.pair f2).pair (f2.pair (f3.pair f13)))

theorem prime_313 : Prime 313 := lucas (a:=10) (k:=312) (by decide) rfl ord_10_313_312

theorem ord_11_37561_37560 : Order 11 37561 37560 := by
  have h0 := Residue.one 11 37561
  have h1 : Residue 11 37561 1 11 := h0.bit (t:=0) rfl
  have h2 : Residue 11 37561 2 121 := h1.sq (t:=0) rfl
  have h4 : Residue 11 37561 4 14641 := h2.sq (t:=0) rfl
  have h9 : Residue 11 37561 9 18355 := h4.bit (t:=62776) rfl
  have h18 : Residue 11 37561 18 21416 := h9.sq (t:=8969) rfl
  have h36 : Residue 11 37561 36 25246 := h18.sq (t:=12210) rfl
  have h73 : Residue 11 37561 73 17221 := h36.bit (t:=186655) rfl
  have h146 : Residue 11 37561 146 18746 := h73.sq (t:=7895) rfl
  have h293 : Residue 11 37561 293 22483 := h146.bit (t:=102913) rfl
  have h586 : Residue 11 37561 586 26912 := h293.sq (t:=13457) rfl
  have h1173 : Residue 11 37561 1173 12401 := h586.bit (t:=212103) rfl
  have h2347 : Residue 11 37561 2347 35615 := h1173.bit (t:=45036) rfl
  have h4695 : Residue 11 37561 4695 927 := h2347.bit (t:=371468) rfl
  have h9390 : Residue 11 37561 9390 32987 := h4695.sq (t:=22) rfl
  have h18780 : Residue 11 37561 18780 37560 := h9390.sq (t:=28969) rfl
  have h37560 : Residue 11 37561 37560 1 := h18780.sq (t:=37559) rfl
  have f2 : Tests 11 37561 37560 2 := Tests.leaf primeTwo.arith (t:=18780) rfl
    (h18780.miss (by decide) (by decide) (by decide))
  have h3 : Residue 11 37561 3 1331 := h1.bit (t:=0) rfl
  have h6 : Residue 11 37561 6 6194 := h3.sq (t:=47) rfl
  have h12 : Residue 11 37561 12 15855 := h6.sq (t:=1021) rfl
  have h24 : Residue 11 37561 24 22813 := h12.sq (t:=6692) rfl
  have h48 : Residue 11 37561 48 25314 := h24.sq (t:=13855) rfl
  have h97 : Residue 11 37561 97 12174 := h48.bit (t:=187662) rfl
  have h195 : Residue 11 37561 195 8953 := h97.bit (t:=43403) rfl
  have h391 : Residue 11 37561 391 11385 := h195.bit (t:=23474) rfl
  have h782 : Residue 11 37561 782 32775 := h391.sq (t:=3450) rfl
  have h1565 : Residue 11 37561 1565 4568 := h782.bit (t:=314587) rfl
  have h3130 : Residue 11 37561 3130 20269 := h1565.sq (t:=555) rfl
  have h6260 : Residue 11 37561 6260 27704 := h3130.sq (t:=10937) rfl
  have h12520 : Residue 11 37561 12520 27703 := h6260.sq (t:=20433) rfl
  have f3 : Tests 11 37561 37560 3 := Tests.leaf primeThree.arith (t:=12520) rfl
    (h12520.miss (by decide) (by decide) (by decide))
  have h7 : Residue 11 37561 7 30573 := h3.bit (t:=518) rfl
  have h14 : Residue 11 37561 14 2844 := h7.sq (t:=24885) rfl
  have h29 : Residue 11 37561 29 27248 := h14.bit (t:=2368) rfl
  have h58 : Residue 11 37561 58 22778 := h29.sq (t:=19766) rfl
  have h117 : Residue 11 37561 117 3979 := h58.bit (t:=151945) rfl
  have h234 : Residue 11 37561 234 19260 := h117.sq (t:=421) rfl
  have h469 : Residue 11 37561 469 21926 := h234.bit (t:=108634) rfl
  have h939 : Residue 11 37561 939 31046 := h469.bit (t:=140790) rfl
  have h1878 : Residue 11 37561 1878 1295 := h939.sq (t:=25661) rfl
  have h3756 : Residue 11 37561 3756 24341 := h1878.sq (t:=44) rfl
  have h7512 : Residue 11 37561 7512 34628 := h3756.sq (t:=15773) rfl
  have f5 : Tests 11 37561 37560 5 := Tests.leaf five_prime.arith (t:=7512) rfl
    (h7512.miss (by decide) (by decide) (by decide))
  have h15 : Residue 11 37561 15 31284 := h7.bit (t:=273735) rfl
  have h30 : Residue 11 37561 30 36801 := h15.sq (t:=26055) rfl
  have h60 : Residue 11 37561 60 14185 := h30.sq (t:=36056) rfl
  have h120 : Residue 11 37561 120 37509 := h60.sq (t:=5356) rfl
  have f313 : Tests 11 37561 37560 313 := Tests.leaf prime_313.arith (t:=120) rfl
    (h120.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h37560 ((f2.pair (f2.pair f2)).pair (f3.pair (f5.pair f313)))

theorem prime_37561 : Prime 37561 := lucas (a:=11) (k:=37560) (by decide) rfl ord_11_37561_37560

theorem test_468_37561 : Case 720719999 Allowed 37561 468 41 := by
  exact lower_tail (by decide)

theorem node_468_1540000_1 : Node 720719999 26847 Allowed 468 1540000 1 :=
  leaf (split_factor (a:=37561) (b:=41) (major (b:=41) prime_37561 rfl test_468_37561) (tiny (r:=41) (by decide) (by decide)))
theorem ord_3_20020001_20020000 : Order 3 20020001 20020000 := by
  have h0 := Residue.one 3 20020001
  have h1 : Residue 3 20020001 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 20020001 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 20020001 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 20020001 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 20020001 19 1101409 := h9.bit (t:=58) rfl
  have h38 : Residue 3 20020001 38 9844687 := h19.sq (t:=60594) rfl
  have h76 : Residue 3 20020001 76 16266918 := h38.sq (t:=4841051) rfl
  have h152 : Residue 3 20020001 152 19761312 := h76.sq (t:=13217412) rfl
  have h305 : Residue 3 20020001 305 19446136 := h152.bit (t:=58517896) rfl
  have h610 : Residue 3 20020001 610 12041776 := h305.sq (t:=18888720) rfl
  have h1221 : Residue 3 20020001 1221 7473603 := h610.bit (t:=21728925) rfl
  have h2443 : Residue 3 20020001 2443 214986 := h1221.bit (t:=8369841) rfl
  have h4887 : Residue 3 20020001 4887 18433663 := h2443.bit (t:=6925) rfl
  have h9775 : Residue 3 20020001 9775 2513639 := h4887.bit (t:=50919068) rfl
  have h19550 : Residue 3 20020001 19550 8646718 := h9775.sq (t:=315603) rfl
  have h39101 : Residue 3 20020001 39101 12210917 := h19550.bit (t:=11203655) rfl
  have h78203 : Residue 3 20020001 78203 7019038 := h39101.bit (t:=22343629) rfl
  have h156406 : Residue 3 20020001 156406 14324561 := h78203.sq (t:=2460883) rfl
  have h312812 : Residue 3 20020001 312812 9553319 := h156406.sq (t:=10249402) rfl
  have h625625 : Residue 3 20020001 625625 13911075 := h312812.bit (t:=13676208) rfl
  have h1251250 : Residue 3 20020001 1251250 13329392 := h625625.sq (t:=9666233) rfl
  have h2502500 : Residue 3 20020001 2502500 7034905 := h1251250.sq (t:=8874759) rfl
  have h5005000 : Residue 3 20020001 5005000 5447003 := h2502500.sq (t:=2472022) rfl
  have h10010000 : Residue 3 20020001 10010000 20020000 := h5005000.sq (t:=1482009) rfl
  have h20020000 : Residue 3 20020001 20020000 1 := h10010000.sq (t:=20019999) rfl
  have f2 : Tests 3 20020001 20020000 2 := Tests.leaf primeTwo.arith (t:=10010000) rfl
    (h10010000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 20020001 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 20020001 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 20020001 15 14348907 := h7.bit (t:=0) rfl
  have h30 : Residue 3 20020001 30 16390378 := h15.sq (t:=10284271) rfl
  have h61 : Residue 3 20020001 61 4392237 := h30.bit (t:=40256415) rfl
  have h122 : Residue 3 20020001 122 12440546 := h61.sq (t:=963623) rfl
  have h244 : Residue 3 20020001 244 4487488 := h122.sq (t:=7730628) rfl
  have h488 : Residue 3 20020001 488 10124273 := h244.sq (t:=1005871) rfl
  have h977 : Residue 3 20020001 977 475812 := h488.bit (t:=15359775) rfl
  have h1955 : Residue 3 20020001 1955 12644107 := h977.bit (t:=33925) rfl
  have h3910 : Residue 3 20020001 3910 121763 := h1955.sq (t:=7985686) rfl
  have h7820 : Residue 3 20020001 7820 11427429 := h3910.sq (t:=740) rfl
  have h15640 : Residue 3 20020001 15640 11367258 := h7820.sq (t:=6522783) rfl
  have h31281 : Residue 3 20020001 31281 7572873 := h15640.bit (t:=19362819) rfl
  have h62562 : Residue 3 20020001 62562 11509574 := h31281.sq (t:=2864555) rfl
  have h125125 : Residue 3 20020001 125125 7293736 := h62562.bit (t:=19850692) rfl
  have h250250 : Residue 3 20020001 250250 16760425 := h125125.sq (t:=2657271) rfl
  have h500500 : Residue 3 20020001 500500 949065 := h250250.sq (t:=14031560) rfl
  have h1001000 : Residue 3 20020001 1001000 4509234 := h500500.sq (t:=44991) rfl
  have h2002000 : Residue 3 20020001 2002000 17391113 := h1001000.sq (t:=1015643) rfl
  have h4004000 : Residue 3 20020001 4004000 7631337 := h2002000.sq (t:=15107432) rfl
  have f5 : Tests 3 20020001 20020000 5 := Tests.leaf five_prime.arith (t:=4004000) rfl
    (h4004000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 20020001 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 20020001 10 59049 := h5.sq (t:=0) rfl
  have h21 : Residue 3 20020001 21 9912681 := h10.bit (t:=522) rfl
  have h43 : Residue 3 20020001 43 9878822 := h21.bit (t:=14724461) rfl
  have h87 : Residue 3 20020001 87 16839009 := h43.bit (t:=14624043) rfl
  have h174 : Residue 3 20020001 174 998634 := h87.sq (t:=14163447) rfl
  have h349 : Residue 3 20020001 349 628427 := h174.bit (t:=149441) rfl
  have h698 : Residue 3 20020001 698 5954603 := h349.sq (t:=19726) rfl
  have h1396 : Residue 3 20020001 1396 13256516 := h698.sq (t:=1771093) rfl
  have h2792 : Residue 3 20020001 2792 8040274 := h1396.sq (t:=8777982) rfl
  have h5585 : Residue 3 20020001 5585 4038015 := h2792.bit (t:=9687213) rfl
  have h11171 : Residue 3 20020001 11171 5157284 := h5585.bit (t:=2443391) rfl
  have h22343 : Residue 3 20020001 22343 17784318 := h11171.bit (t:=3985650) rfl
  have h44687 : Residue 3 20020001 44687 14840475 := h22343.bit (t:=47394897) rfl
  have h89375 : Residue 3 20020001 89375 2673925 := h44687.bit (t:=33002950) rfl
  have h178750 : Residue 3 20020001 178750 11828489 := h89375.sq (t:=357136) rfl
  have h357500 : Residue 3 20020001 357500 11674453 := h178750.sq (t:=6988668) rfl
  have h715000 : Residue 3 20020001 715000 9361375 := h357500.sq (t:=6807834) rfl
  have h1430000 : Residue 3 20020001 1430000 9733236 := h715000.sq (t:=4377389) rfl
  have h2860000 : Residue 3 20020001 2860000 17079635 := h1430000.sq (t:=4732061) rfl
  have f7 : Tests 3 20020001 20020000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=2860000) rfl
    (h2860000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 3 20020001 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 20020001 13 1594323 := h6.bit (t:=0) rfl
  have h27 : Residue 3 20020001 27 19144089 := h13.bit (t:=380898) rfl
  have h55 : Residue 3 20020001 55 6020264 := h27.bit (t:=54919499) rfl
  have h111 : Residue 3 20020001 111 8357983 := h55.bit (t:=5431105) rfl
  have h222 : Residue 3 20020001 222 10258985 := h111.sq (t:=3489304) rfl
  have h444 : Residue 3 20020001 444 6353144 := h222.sq (t:=5257081) rfl
  have h888 : Residue 3 20020001 888 14568631 := h444.sq (t:=2016105) rfl
  have h1777 : Residue 3 20020001 1777 16957539 := h888.bit (t:=31804944) rfl
  have h3554 : Residue 3 20020001 3554 3732979 := h1777.sq (t:=14363542) rfl
  have h7109 : Residue 3 20020001 7109 10935142 := h3554.bit (t:=2088181) rfl
  have h14218 : Residue 3 20020001 14218 6727271 := h7109.sq (t:=5972893) rfl
  have h28437 : Residue 3 20020001 28437 5660679 := h14218.bit (t:=6781644) rfl
  have h56875 : Residue 3 20020001 56875 1601432 := h28437.bit (t:=4801691) rfl
  have h113750 : Residue 3 20020001 113750 2302523 := h56875.sq (t:=128101) rfl
  have h227500 : Residue 3 20020001 227500 15600714 := h113750.sq (t:=264815) rfl
  have h455000 : Residue 3 20020001 455000 6032840 := h227500.sq (t:=12156956) rfl
  have h910000 : Residue 3 20020001 910000 17867661 := h455000.sq (t:=1817939) rfl
  have h1820000 : Residue 3 20020001 1820000 19324204 := h910000.sq (t:=15946717) rfl
  have f11 : Tests 3 20020001 20020000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=1820000) rfl
    (h1820000.miss (by decide) (by decide) (by decide))
  have h11 : Residue 3 20020001 11 177147 := h5.bit (t:=0) rfl
  have h23 : Residue 3 20020001 23 9134125 := h11.bit (t:=4702) rfl
  have h46 : Residue 3 20020001 46 6468181 := h23.sq (t:=4167444) rfl
  have h93 : Residue 3 20020001 93 3376948 := h46.bit (t:=6269335) rfl
  have h187 : Residue 3 20020001 187 14535255 := h93.bit (t:=1708857) rfl
  have h375 : Residue 3 20020001 375 14405691 := h187.bit (t:=31659384) rfl
  have h751 : Residue 3 20020001 751 18664953 := h375.bit (t:=31097490) rfl
  have h1503 : Residue 3 20020001 1503 2011764 := h751.bit (t:=52204863) rfl
  have h3007 : Residue 3 20020001 3007 13128616 := h1503.bit (t:=606472) rfl
  have h6015 : Residue 3 20020001 6015 3318114 := h3007.bit (t:=25828254) rfl
  have h12031 : Residue 3 20020001 12031 3261156 := h6015.bit (t:=1649832) rfl
  have h24062 : Residue 3 20020001 24062 13425111 := h12031.sq (t:=531225) rfl
  have h48125 : Residue 3 20020001 48125 8458932 := h24062.bit (t:=27008031) rfl
  have h96250 : Residue 3 20020001 96250 4966522 := h48125.sq (t:=3574102) rfl
  have h192500 : Residue 3 20020001 192500 17864400 := h96250.sq (t:=1232084) rfl
  have h385000 : Residue 3 20020001 385000 13479103 := h192500.sq (t:=15940897) rfl
  have h770000 : Residue 3 20020001 770000 3909374 := h385000.sq (t:=9075235) rfl
  have h1540000 : Residue 3 20020001 1540000 16388480 := h770000.sq (t:=763396) rfl
  have f13 : Tests 3 20020001 20020000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=1540000) rfl
    (h1540000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h20020000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f5))).pair ((f5.pair (f5.pair f5)).pair (f7.pair (f11.pair f13))))

theorem prime_20020001 : Prime 20020001 := lucas (a:=3) (k:=20020000) (by decide) rfl ord_3_20020001_20020000

theorem test_36_20020001 : Case 720719999 Allowed 20020001 36 1 := by
  have h0 := Residue.one 20020001 37
  have h1 : Residue 20020001 37 1 4 := h0.bit (t:=541081) rfl
  have h2 : Residue 20020001 37 2 16 := h1.sq (t:=0) rfl
  have h4 : Residue 20020001 37 4 34 := h2.sq (t:=6) rfl
  have h9 : Residue 20020001 37 9 36 := h4.bit (t:=625489760) rfl
  have h18 : Residue 20020001 37 18 1 := h9.sq (t:=35) rfl
  exact early (i:=18) (by decide) (by decide) h18

theorem node_36_20020000_1 : Node 720719999 26847 Allowed 36 20020000 1 :=
  leaf (major (b:=1) prime_20020001 rfl test_36_20020001)
theorem node_36_1540000_13 : Node 720719999 26847 Allowed 36 1540000 13 :=
  fork (r:=13) (m:=1) (a:=36) (b:=1540000) Spectrum.Records.prime_13 node_468_1540000_1 node_36_20020000_1
theorem node_36_140000_143 : Node 720719999 26847 Allowed 36 140000 143 :=
  fork (r:=11) (m:=13) (a:=36) (b:=140000) Spectrum.Records.prime_11 node_396_140000_13 node_36_1540000_13
theorem node_36_20000_1001 : Node 720719999 26847 Allowed 36 20000 1001 :=
  fork (r:=7) (m:=143) (a:=36) (b:=20000) Spectrum.Records.prime_7 node_252_20000_143 node_36_140000_143
theorem node_36_4000_5005 : Node 720719999 26847 Allowed 36 4000 5005 :=
  fork (r:=5) (m:=1001) (a:=36) (b:=4000) five_prime node_180_4000_1001 node_36_20000_1001
theorem node_36_800_25025 : Node 720719999 26847 Allowed 36 800 25025 :=
  fork (r:=5) (m:=5005) (a:=36) (b:=800) five_prime node_180_800_5005 node_36_4000_5005
theorem node_36_160_125125 : Node 720719999 26847 Allowed 36 160 125125 :=
  fork (r:=5) (m:=25025) (a:=36) (b:=160) five_prime node_180_160_25025 node_36_800_25025
theorem node_36_32_625625 : Node 720719999 26847 Allowed 36 32 625625 :=
  fork (r:=5) (m:=125125) (a:=36) (b:=32) five_prime node_180_32_125125 node_36_160_125125
theorem node_52500_96_143 : Node 720719999 26847 Allowed 52500 96 143 :=
  prune (by decide) (by decide)
theorem node_82500_672_13 : Node 720719999 26847 Allowed 82500 672 13 :=
  prune (by decide) (by decide)
theorem node_97500_7392_1 : Node 720719999 26847 Allowed 97500 7392 1 :=
  prune (by decide) (by decide)
theorem ord_5_96097_96096 : Order 5 96097 96096 := by
  have h0 := Residue.one 5 96097
  have h1 : Residue 5 96097 1 5 := h0.bit (t:=0) rfl
  have h2 : Residue 5 96097 2 25 := h1.sq (t:=0) rfl
  have h5 : Residue 5 96097 5 3125 := h2.bit (t:=0) rfl
  have h11 : Residue 5 96097 11 10849 := h5.bit (t:=508) rfl
  have h23 : Residue 5 96097 23 5977 := h11.bit (t:=6124) rfl
  have h46 : Residue 5 96097 46 72542 := h23.sq (t:=371) rfl
  have h93 : Residue 5 96097 93 61929 := h46.bit (t:=273803) rfl
  have h187 : Residue 5 96097 187 41049 := h93.bit (t:=199548) rfl
  have h375 : Residue 5 96097 375 85821 := h187.bit (t:=87672) rfl
  have h750 : Residue 5 96097 750 81670 := h375.sq (t:=76643) rfl
  have h1501 : Residue 5 96097 1501 57232 := h750.bit (t:=347044) rfl
  have h3003 : Residue 5 96097 3003 81798 := h1501.bit (t:=170426) rfl
  have h6006 : Residue 5 96097 6006 63082 := h3003.sq (t:=69626) rfl
  have h12012 : Residue 5 96097 12012 58051 := h6006.sq (t:=41409) rfl
  have h24024 : Residue 5 96097 24024 85102 := h12012.sq (t:=35067) rfl
  have h48048 : Residue 5 96097 48048 96096 := h24024.sq (t:=75364) rfl
  have h96096 : Residue 5 96097 96096 1 := h48048.sq (t:=96095) rfl
  have f2 : Tests 5 96097 96096 2 := Tests.leaf primeTwo.arith (t:=48048) rfl
    (h48048.miss (by decide) (by decide) (by decide))
  have h3 : Residue 5 96097 3 125 := h1.bit (t:=0) rfl
  have h7 : Residue 5 96097 7 78125 := h3.bit (t:=0) rfl
  have h15 : Residue 5 96097 15 53835 := h7.bit (t:=317570) rfl
  have h31 : Residue 5 96097 31 89010 := h15.bit (t:=150795) rfl
  have h62 : Residue 5 96097 62 62935 := h31.sq (t:=82445) rfl
  have h125 : Residue 5 96097 125 16977 := h62.bit (t:=206084) rfl
  have h250 : Residue 5 96097 250 23626 := h125.sq (t:=2999) rfl
  have h500 : Residue 5 96097 500 56500 := h250.sq (t:=5808) rfl
  have h1001 : Residue 5 96097 1001 18785 := h500.bit (t:=166095) rfl
  have h2002 : Residue 5 96097 2002 8041 := h1001.sq (t:=3672) rfl
  have h4004 : Residue 5 96097 4004 80497 := h2002.sq (t:=672) rfl
  have h8008 : Residue 5 96097 8008 42396 := h4004.sq (t:=67429) rfl
  have h16016 : Residue 5 96097 16016 22528 := h8008.sq (t:=18704) rfl
  have h32032 : Residue 5 96097 32032 22527 := h16016.sq (t:=5281) rfl
  have f3 : Tests 5 96097 96096 3 := Tests.leaf primeThree.arith (t:=32032) rfl
    (h32032.miss (by decide) (by decide) (by decide))
  have h6 : Residue 5 96097 6 15625 := h3.sq (t:=0) rfl
  have h13 : Residue 5 96097 13 79031 := h6.bit (t:=12702) rfl
  have h26 : Residue 5 96097 26 74446 := h13.sq (t:=64995) rfl
  have h53 : Residue 5 96097 53 23175 := h26.bit (t:=288365) rfl
  have h107 : Residue 5 96097 107 68557 := h53.bit (t:=27944) rfl
  have h214 : Residue 5 96097 214 54076 := h107.sq (t:=48909) rfl
  have h429 : Residue 5 96097 429 6427 := h214.bit (t:=152149) rfl
  have h858 : Residue 5 96097 858 80716 := h429.sq (t:=429) rfl
  have h1716 : Residue 5 96097 1716 80444 := h858.sq (t:=67796) rfl
  have h3432 : Residue 5 96097 3432 65156 := h1716.sq (t:=67340) rfl
  have h6864 : Residue 5 96097 6864 27167 := h3432.sq (t:=44177) rfl
  have h13728 : Residue 5 96097 13728 20929 := h6864.sq (t:=7680) rfl
  have f7 : Tests 5 96097 96096 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=13728) rfl
    (h13728.miss (by decide) (by decide) (by decide))
  have h4 : Residue 5 96097 4 625 := h2.sq (t:=0) rfl
  have h8 : Residue 5 96097 8 6237 := h4.sq (t:=4) rfl
  have h17 : Residue 5 96097 17 517 := h8.bit (t:=2024) rfl
  have h34 : Residue 5 96097 34 75095 := h17.sq (t:=2) rfl
  have h68 : Residue 5 96097 68 94871 := h34.sq (t:=58682) rfl
  have h136 : Residue 5 96097 136 61621 := h68.sq (t:=93660) rfl
  have h273 : Residue 5 96097 273 46109 := h136.bit (t:=197568) rfl
  have h546 : Residue 5 96097 546 85950 := h273.sq (t:=22123) rfl
  have h1092 : Residue 5 96097 1092 41722 := h546.sq (t:=76874) rfl
  have h2184 : Residue 5 96097 2184 24226 := h1092.sq (t:=18114) rfl
  have h4368 : Residue 5 96097 4368 34697 := h2184.sq (t:=6107) rfl
  have h8736 : Residue 5 96097 8736 74690 := h4368.sq (t:=12527) rfl
  have f11 : Tests 5 96097 96096 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=8736) rfl
    (h8736.miss (by decide) (by decide) (by decide))
  have h14 : Residue 5 96097 14 10767 := h7.sq (t:=63514) rfl
  have h28 : Residue 5 96097 28 35307 := h14.sq (t:=1206) rfl
  have h57 : Residue 5 96097 57 69825 := h28.bit (t:=64860) rfl
  have h115 : Residue 5 96097 115 54456 := h57.bit (t:=253677) rfl
  have h231 : Residue 5 96097 231 89162 := h115.bit (t:=154294) rfl
  have h462 : Residue 5 96097 462 45725 := h231.sq (t:=82727) rfl
  have h924 : Residue 5 96097 924 89293 := h462.sq (t:=21756) rfl
  have h1848 : Residue 5 96097 1848 71759 := h924.sq (t:=82970) rfl
  have h3696 : Residue 5 96097 3696 92433 := h1848.sq (t:=53584) rfl
  have h7392 : Residue 5 96097 7392 67413 := h3696.sq (t:=88908) rfl
  have f13 : Tests 5 96097 96096 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=7392) rfl
    (h7392.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h96096 (((f2.pair f2).pair (f2.pair f2)).pair ((f2.pair f3).pair (f7.pair (f11.pair f13))))

theorem prime_96097 : Prime 96097 := lucas (a:=5) (k:=96096) (by decide) rfl ord_5_96097_96096

theorem test_7500_96097 : Case 720719999 Allowed 96097 7500 1 := by
  exact composite_q (nonprime (a:=13) (b:=577) (by decide) (by decide) rfl)

theorem node_7500_96096_1 : Node 720719999 26847 Allowed 7500 96096 1 :=
  leaf (major (b:=1) prime_96097 rfl test_7500_96097)
theorem node_7500_7392_13 : Node 720719999 26847 Allowed 7500 7392 13 :=
  fork (r:=13) (m:=1) (a:=7500) (b:=7392) Spectrum.Records.prime_13 node_97500_7392_1 node_7500_96096_1
theorem node_7500_672_143 : Node 720719999 26847 Allowed 7500 672 143 :=
  fork (r:=11) (m:=13) (a:=7500) (b:=672) Spectrum.Records.prime_11 node_82500_672_13 node_7500_7392_13
theorem node_7500_96_1001 : Node 720719999 26847 Allowed 7500 96 1001 :=
  fork (r:=7) (m:=143) (a:=7500) (b:=96) Spectrum.Records.prime_7 node_52500_96_143 node_7500_672_143
theorem node_115500_480_13 : Node 720719999 26847 Allowed 115500 480 13 :=
  prune (by decide) (by decide)
theorem node_136500_5280_1 : Node 720719999 26847 Allowed 136500 5280 1 :=
  prune (by decide) (by decide)
theorem node_10500_68640_1 : Node 720719999 26847 Allowed 10500 68640 1 :=
  leaf (split_factor (a:=83) (b:=827) (tiny (r:=83) (by decide) (by decide)) (tiny (r:=827) (by decide) (by decide)))
theorem node_10500_5280_13 : Node 720719999 26847 Allowed 10500 5280 13 :=
  fork (r:=13) (m:=1) (a:=10500) (b:=5280) Spectrum.Records.prime_13 node_136500_5280_1 node_10500_68640_1
theorem node_10500_480_143 : Node 720719999 26847 Allowed 10500 480 143 :=
  fork (r:=11) (m:=13) (a:=10500) (b:=480) Spectrum.Records.prime_11 node_115500_480_13 node_10500_5280_13
theorem node_214500_3360_1 : Node 720719999 26847 Allowed 214500 3360 1 :=
  prune (by decide) (by decide)
theorem node_16500_43680_1 : Node 720719999 26847 Allowed 16500 43680 1 :=
  leaf (split_factor (a:=2299) (b:=19) (tiny (r:=2299) (by decide) (by decide)) (tiny (r:=19) (by decide) (by decide)))
theorem node_16500_3360_13 : Node 720719999 26847 Allowed 16500 3360 13 :=
  fork (r:=13) (m:=1) (a:=16500) (b:=3360) Spectrum.Records.prime_13 node_214500_3360_1 node_16500_43680_1
theorem node_19500_36960_1 : Node 720719999 26847 Allowed 19500 36960 1 :=
  leaf (split_factor (a:=23) (b:=1607) (tiny (r:=23) (by decide) (by decide)) (tiny (r:=1607) (by decide) (by decide)))
theorem node_1500_480480_1 : Node 720719999 26847 Allowed 1500 480480 1 :=
  leaf (split_factor (a:=47) (b:=10223) (tiny (r:=47) (by decide) (by decide)) (tiny (r:=10223) (by decide) (by decide)))
theorem node_1500_36960_13 : Node 720719999 26847 Allowed 1500 36960 13 :=
  fork (r:=13) (m:=1) (a:=1500) (b:=36960) Spectrum.Records.prime_13 node_19500_36960_1 node_1500_480480_1
theorem node_1500_3360_143 : Node 720719999 26847 Allowed 1500 3360 143 :=
  fork (r:=11) (m:=13) (a:=1500) (b:=3360) Spectrum.Records.prime_11 node_16500_3360_13 node_1500_36960_13
theorem node_1500_480_1001 : Node 720719999 26847 Allowed 1500 480 1001 :=
  fork (r:=7) (m:=143) (a:=1500) (b:=480) Spectrum.Records.prime_7 node_10500_480_143 node_1500_3360_143
theorem node_1500_96_5005 : Node 720719999 26847 Allowed 1500 96 5005 :=
  fork (r:=5) (m:=1001) (a:=1500) (b:=96) five_prime node_7500_96_1001 node_1500_480_1001
theorem node_300300_2400_1 : Node 720719999 26847 Allowed 300300 2400 1 :=
  prune (by decide) (by decide)
theorem node_23100_31200_1 : Node 720719999 26847 Allowed 23100 31200 1 :=
  leaf (split_factor (a:=41) (b:=761) (tiny (r:=41) (by decide) (by decide)) (tiny (r:=761) (by decide) (by decide)))
theorem node_23100_2400_13 : Node 720719999 26847 Allowed 23100 2400 13 :=
  fork (r:=13) (m:=1) (a:=23100) (b:=2400) Spectrum.Records.prime_13 node_300300_2400_1 node_23100_31200_1
theorem node_27300_26400_1 : Node 720719999 26847 Allowed 27300 26400 1 :=
  prune (by decide) (by decide)
theorem node_2100_343200_1 : Node 720719999 26847 Allowed 2100 343200 1 :=
  leaf (split_factor (a:=31) (b:=11071) (tiny (r:=31) (by decide) (by decide)) (tiny (r:=11071) (by decide) (by decide)))
theorem node_2100_26400_13 : Node 720719999 26847 Allowed 2100 26400 13 :=
  fork (r:=13) (m:=1) (a:=2100) (b:=26400) Spectrum.Records.prime_13 node_27300_26400_1 node_2100_343200_1
theorem node_2100_2400_143 : Node 720719999 26847 Allowed 2100 2400 143 :=
  fork (r:=11) (m:=13) (a:=2100) (b:=2400) Spectrum.Records.prime_11 node_23100_2400_13 node_2100_26400_13
theorem node_42900_16800_1 : Node 720719999 26847 Allowed 42900 16800 1 :=
  prune (by decide) (by decide)
theorem test_3300_218401 : Case 720719999 Allowed 218401 3300 1 := by
  exact fun _ => ⟨3,by decide,rfl⟩

theorem node_3300_218400_1 : Node 720719999 26847 Allowed 3300 218400 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_218401 rfl test_3300_218401)
theorem node_3300_16800_13 : Node 720719999 26847 Allowed 3300 16800 13 :=
  fork (r:=13) (m:=1) (a:=3300) (b:=16800) Spectrum.Records.prime_13 node_42900_16800_1 node_3300_218400_1
theorem node_3900_184800_1 : Node 720719999 26847 Allowed 3900 184800 1 :=
  leaf (split_factor (a:=181) (b:=1021) (tiny (r:=181) (by decide) (by decide)) (tiny (r:=1021) (by decide) (by decide)))
theorem ord_19_2402401_2402400 : Order 19 2402401 2402400 := by
  have h0 := Residue.one 19 2402401
  have h1 : Residue 19 2402401 1 19 := h0.bit (t:=0) rfl
  have h2 : Residue 19 2402401 2 361 := h1.sq (t:=0) rfl
  have h4 : Residue 19 2402401 4 130321 := h2.sq (t:=0) rfl
  have h9 : Residue 19 2402401 9 2000261 := h4.bit (t:=134318) rfl
  have h18 : Residue 19 2402401 18 1358686 := h9.sq (t:=1665435) rfl
  have h36 : Residue 19 2402401 36 1096587 := h18.sq (t:=768409) rfl
  have h73 : Residue 19 2402401 73 1290110 := h36.bit (t:=9510301) rfl
  have h146 : Residue 19 2402401 146 399300 := h73.sq (t:=692800) rfl
  have h293 : Residue 19 2402401 293 1709025 := h146.bit (t:=1260975) rfl
  have h586 : Residue 19 2402401 586 1789256 := h293.sq (t:=1215769) rfl
  have h1173 : Residue 19 2402401 1173 2208205 := h586.bit (t:=25319379) rfl
  have h2346 : Residue 19 2402401 2346 1597919 := h1173.sq (t:=2029706) rfl
  have h4692 : Residue 19 2402401 4692 1275731 := h2346.sq (t:=1062830) rfl
  have h9384 : Residue 19 2402401 9384 2246119 := h4692.sq (t:=677442) rfl
  have h18768 : Residue 19 2402401 18768 1254958 := h9384.sq (t:=2100003) rfl
  have h37537 : Residue 19 2402401 37537 1233064 := h18768.bit (t:=12455652) rfl
  have h75075 : Residue 19 2402401 75075 2092984 := h37537.bit (t:=12024840) rfl
  have h150150 : Residue 19 2402401 150150 797638 := h75075.sq (t:=1823418) rfl
  have h300300 : Residue 19 2402401 300300 924615 := h150150.sq (t:=264829) rfl
  have h600600 : Residue 19 2402401 600600 1685568 := h300300.sq (t:=355857) rfl
  have h1201200 : Residue 19 2402401 1201200 2402400 := h600600.sq (t:=1182624) rfl
  have h2402400 : Residue 19 2402401 2402400 1 := h1201200.sq (t:=2402399) rfl
  have f2 : Tests 19 2402401 2402400 2 := Tests.leaf primeTwo.arith (t:=1201200) rfl
    (h1201200.miss (by decide) (by decide) (by decide))
  have h3 : Residue 19 2402401 3 6859 := h1.bit (t:=0) rfl
  have h6 : Residue 19 2402401 6 1400262 := h3.sq (t:=19) rfl
  have h12 : Residue 19 2402401 12 2080489 := h6.sq (t:=816155) rfl
  have h24 : Residue 19 2402401 24 2171010 := h12.sq (t:=1801711) rfl
  have h48 : Residue 19 2402401 48 1886195 := h24.sq (t:=1961905) rfl
  have h97 : Residue 19 2402401 97 102849 := h48.bit (t:=28137226) rfl
  have h195 : Residue 19 2402401 195 356361 := h97.bit (t:=83658) rfl
  have h391 : Residue 19 2402401 391 1822942 := h195.bit (t:=1004357) rfl
  have h782 : Residue 19 2402401 782 1156916 := h391.sq (t:=1383248) rfl
  have h1564 : Residue 19 2402401 1564 157124 := h782.sq (t:=557132) rfl
  have h3128 : Residue 19 2402401 3128 878700 := h1564.sq (t:=10276) rfl
  have h6256 : Residue 19 2402401 6256 1227808 := h3128.sq (t:=321392) rfl
  have h12512 : Residue 19 2402401 12512 1052562 := h6256.sq (t:=627502) rfl
  have h25025 : Residue 19 2402401 25025 1341432 := h12512.bit (t:=8762004) rfl
  have h50050 : Residue 19 2402401 50050 620807 := h25025.sq (t:=749017) rfl
  have h100100 : Residue 19 2402401 100100 955626 := h50050.sq (t:=160423) rfl
  have h200200 : Residue 19 2402401 200200 1164548 := h100100.sq (t:=380128) rfl
  have h400400 : Residue 19 2402401 400400 2265398 := h200200.sq (t:=564506) rfl
  have h800800 : Residue 19 2402401 800800 2265397 := h400400.sq (t:=2136207) rfl
  have f3 : Tests 19 2402401 2402400 3 := Tests.leaf primeThree.arith (t:=800800) rfl
    (h800800.miss (by decide) (by decide) (by decide))
  have h7 : Residue 19 2402401 7 178567 := h3.bit (t:=372) rfl
  have h14 : Residue 19 2402401 14 1507417 := h7.sq (t:=13272) rfl
  have h29 : Residue 19 2402401 29 1590781 := h14.bit (t:=17971110) rfl
  have h58 : Residue 19 2402401 58 682205 := h29.sq (t:=1053356) rfl
  have h117 : Residue 19 2402401 117 866512 := h58.bit (t:=3680763) rfl
  have h234 : Residue 19 2402401 234 1442406 := h117.sq (t:=312538) rfl
  have h469 : Residue 19 2402401 469 795043 := h234.bit (t:=16454441) rfl
  have h938 : Residue 19 2402401 938 47140 := h469.sq (t:=263109) rfl
  have h1876 : Residue 19 2402401 1876 2361076 := h938.sq (t:=924) rfl
  have h3753 : Residue 19 2402401 3753 528969 := h1876.bit (t:=44088775) rfl
  have h7507 : Residue 19 2402401 7507 1001725 := h3753.bit (t:=2212934) rfl
  have h15015 : Residue 19 2402401 15015 849612 := h7507.bit (t:=7936063) rfl
  have h30030 : Residue 19 2402401 30030 731678 := h15015.sq (t:=300466) rfl
  have h60060 : Residue 19 2402401 60060 1656844 := h30030.sq (t:=222840) rfl
  have h120120 : Residue 19 2402401 120120 2111275 := h60060.sq (t:=1142661) rfl
  have h240240 : Residue 19 2402401 240240 42997 := h120120.sq (t:=1855428) rfl
  have h480480 : Residue 19 2402401 480480 1295640 := h240240.sq (t:=769) rfl
  have f5 : Tests 19 2402401 2402400 5 := Tests.leaf five_prime.arith (t:=480480) rfl
    (h480480.miss (by decide) (by decide) (by decide))
  have h5 : Residue 19 2402401 5 73698 := h2.bit (t:=1) rfl
  have h10 : Residue 19 2402401 10 1968944 := h5.sq (t:=2260) rfl
  have h20 : Residue 19 2402401 20 395842 := h10.sq (t:=1613694) rfl
  have h41 : Residue 19 2402401 41 1901487 := h20.bit (t:=1239229) rfl
  have h83 : Residue 19 2402401 83 2072901 := h41.bit (t:=28595310) rfl
  have h167 : Residue 19 2402401 167 1119345 := h83.bit (t:=33983274) rfl
  have h335 : Residue 19 2402401 335 1103934 := h167.bit (t:=9909141) rfl
  have h670 : Residue 19 2402401 670 1918685 := h335.sq (t:=507271) rfl
  have h1340 : Residue 19 2402401 1340 1725662 := h670.sq (t:=1532363) rfl
  have h2681 : Residue 19 2402401 2681 545482 := h1340.bit (t:=23551554) rfl
  have h5362 : Residue 19 2402401 5362 1236469 := h2681.sq (t:=123855) rfl
  have h10725 : Residue 19 2402401 10725 1656716 := h5362.bit (t:=12091343) rfl
  have h21450 : Residue 19 2402401 21450 798171 := h10725.sq (t:=1142485) rfl
  have h42900 : Residue 19 2402401 42900 1040858 := h21450.sq (t:=265183) rfl
  have h85800 : Residue 19 2402401 85800 1023605 := h42900.sq (t:=450959) rfl
  have h171600 : Residue 19 2402401 171600 840692 := h85800.sq (t:=436133) rfl
  have h343200 : Residue 19 2402401 343200 688674 := h171600.sq (t:=294190) rfl
  have f7 : Tests 19 2402401 2402400 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=343200) rfl
    (h343200.miss (by decide) (by decide) (by decide))
  have h13 : Residue 19 2402401 13 1090875 := h6.bit (t:=15506961) rfl
  have h26 : Residue 19 2402401 26 551884 := h13.sq (t:=495341) rfl
  have h53 : Residue 19 2402401 53 1072448 := h26.bit (t:=2408816) rfl
  have h106 : Residue 19 2402401 106 38756 := h53.sq (t:=478748) rfl
  have h213 : Residue 19 2402401 213 401705 := h106.bit (t:=11879) rfl
  have h426 : Residue 19 2402401 426 34256 := h213.sq (t:=67169) rfl
  have h853 : Residue 19 2402401 853 1715904 := h426.bit (t:=9280) rfl
  have h1706 : Residue 19 2402401 1706 1529240 := h853.sq (t:=1225576) rfl
  have h3412 : Residue 19 2402401 3412 967368 := h1706.sq (t:=973432) rfl
  have h6825 : Residue 19 2402401 6825 654437 := h3412.bit (t:=7401019) rfl
  have h13650 : Residue 19 2402401 13650 2151095 := h6825.sq (t:=178274) rfl
  have h27300 : Residue 19 2402401 27300 388148 := h13650.sq (t:=1926077) rfl
  have h54600 : Residue 19 2402401 54600 1900793 := h27300.sq (t:=62711) rfl
  have h109200 : Residue 19 2402401 109200 2324132 := h54600.sq (t:=1503917) rfl
  have h218400 : Residue 19 2402401 218400 2316212 := h109200.sq (t:=2248412) rfl
  have f11 : Tests 19 2402401 2402400 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=218400) rfl
    (h218400.miss (by decide) (by decide) (by decide))
  have h11 : Residue 19 2402401 11 1373921 := h5.bit (t:=42955) rfl
  have h22 : Residue 19 2402401 22 1157303 := h11.sq (t:=785738) rfl
  have h45 : Residue 19 2402401 45 828979 := h22.bit (t:=10592592) rfl
  have h90 : Residue 19 2402401 90 1778792 := h45.sq (t:=286049) rfl
  have h180 : Residue 19 2402401 180 1925407 := h90.sq (t:=1317057) rfl
  have h360 : Residue 19 2402401 360 1486930 := h180.sq (t:=1543119) rfl
  have h721 : Residue 19 2402401 721 1516754 := h360.bit (t:=17485946) rfl
  have h1443 : Residue 19 2402401 1443 1614577 := h721.bit (t:=18194427) rfl
  have h2887 : Residue 19 2402401 2887 655844 := h1443.bit (t:=20617007) rfl
  have h5775 : Residue 19 2402401 5775 765381 := h2887.bit (t:=3401803) rfl
  have h11550 : Residue 19 2402401 11550 1810519 := h5775.sq (t:=243842) rfl
  have h23100 : Residue 19 2402401 23100 1383302 := h11550.sq (t:=1364459) rfl
  have h46200 : Residue 19 2402401 46200 14699 := h23100.sq (t:=796505) rfl
  have h92400 : Residue 19 2402401 92400 2246912 := h46200.sq (t:=89) rfl
  have h184800 : Residue 19 2402401 184800 1467858 := h92400.sq (t:=2101486) rfl
  have f13 : Tests 19 2402401 2402400 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=184800) rfl
    (h184800.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h2402400 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f5.pair f5)).pair (f7.pair (f11.pair f13))))

theorem prime_2402401 : Prime 2402401 := lucas (a:=19) (k:=2402400) (by decide) rfl ord_19_2402401_2402400

theorem test_300_2402401 : Case 720719999 Allowed 2402401 300 1 := by
  exact composite_q (nonprime (a:=7) (b:=43) (by decide) (by decide) rfl)

theorem node_300_2402400_1 : Node 720719999 26847 Allowed 300 2402400 1 :=
  leaf (major (b:=1) prime_2402401 rfl test_300_2402401)
theorem node_300_184800_13 : Node 720719999 26847 Allowed 300 184800 13 :=
  fork (r:=13) (m:=1) (a:=300) (b:=184800) Spectrum.Records.prime_13 node_3900_184800_1 node_300_2402400_1
theorem node_300_16800_143 : Node 720719999 26847 Allowed 300 16800 143 :=
  fork (r:=11) (m:=13) (a:=300) (b:=16800) Spectrum.Records.prime_11 node_3300_16800_13 node_300_184800_13
theorem node_300_2400_1001 : Node 720719999 26847 Allowed 300 2400 1001 :=
  fork (r:=7) (m:=143) (a:=300) (b:=2400) Spectrum.Records.prime_7 node_2100_2400_143 node_300_16800_143
theorem node_300_480_5005 : Node 720719999 26847 Allowed 300 480 5005 :=
  fork (r:=5) (m:=1001) (a:=300) (b:=480) five_prime node_1500_480_1001 node_300_2400_1001
theorem node_300_96_25025 : Node 720719999 26847 Allowed 300 96 25025 :=
  fork (r:=5) (m:=5005) (a:=300) (b:=96) five_prime node_1500_96_5005 node_300_480_5005
theorem node_60060_12000_1 : Node 720719999 26847 Allowed 60060 12000 1 :=
  prune (by decide) (by decide)
theorem node_4620_156000_1 : Node 720719999 26847 Allowed 4620 156000 1 :=
  leaf (split_factor (a:=73) (b:=2137) (tiny (r:=73) (by decide) (by decide)) (tiny (r:=2137) (by decide) (by decide)))
theorem node_4620_12000_13 : Node 720719999 26847 Allowed 4620 12000 13 :=
  fork (r:=13) (m:=1) (a:=4620) (b:=12000) Spectrum.Records.prime_13 node_60060_12000_1 node_4620_156000_1
theorem ord_19_132001_132000 : Order 19 132001 132000 := by
  have h0 := Residue.one 19 132001
  have h1 : Residue 19 132001 1 19 := h0.bit (t:=0) rfl
  have h2 : Residue 19 132001 2 361 := h1.sq (t:=0) rfl
  have h4 : Residue 19 132001 4 130321 := h2.sq (t:=0) rfl
  have h8 : Residue 19 132001 8 50379 := h4.sq (t:=128662) rfl
  have h16 : Residue 19 132001 16 60414 := h8.sq (t:=19227) rfl
  have h32 : Residue 19 132001 32 23746 := h16.sq (t:=27650) rfl
  have h64 : Residue 19 132001 64 96245 := h32.sq (t:=4271) rfl
  have h128 : Residue 19 132001 128 61851 := h64.sq (t:=70174) rfl
  have h257 : Residue 19 132001 257 83177 := h128.bit (t:=550642) rfl
  have h515 : Residue 19 132001 515 89427 := h257.bit (t:=995824) rfl
  have h1031 : Residue 19 132001 1031 95150 := h515.bit (t:=1151101) rfl
  have h2062 : Residue 19 132001 2062 101914 := h1031.sq (t:=68586) rfl
  have h4125 : Residue 19 132001 4125 121515 := h2062.bit (t:=1495009) rfl
  have h8250 : Residue 19 132001 8250 131364 := h4125.sq (t:=111861) rfl
  have h16500 : Residue 19 132001 16500 9766 := h8250.sq (t:=130730) rfl
  have h33000 : Residue 19 132001 33000 70034 := h16500.sq (t:=722) rfl
  have h66000 : Residue 19 132001 66000 132000 := h33000.sq (t:=37156) rfl
  have h132000 : Residue 19 132001 132000 1 := h66000.sq (t:=131999) rfl
  have f2 : Tests 19 132001 132000 2 := Tests.leaf primeTwo.arith (t:=66000) rfl
    (h66000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 19 132001 5 100081 := h2.bit (t:=18) rfl
  have h10 : Residue 19 132001 10 102682 := h5.sq (t:=75879) rfl
  have h21 : Residue 19 132001 21 119730 := h10.bit (t:=1517626) rfl
  have h42 : Residue 19 132001 42 96301 := h21.sq (t:=108599) rfl
  have h85 : Residue 19 132001 85 122553 := h42.bit (t:=1334866) rfl
  have h171 : Residue 19 132001 171 80528 := h85.bit (t:=2161843) rfl
  have h343 : Residue 19 132001 343 23491 := h171.bit (t:=933405) rfl
  have h687 : Residue 19 132001 687 7110 := h343.bit (t:=79429) rfl
  have h1375 : Residue 19 132001 1375 50624 := h687.bit (t:=7276) rfl
  have h2750 : Residue 19 132001 2750 121962 := h1375.sq (t:=19414) rfl
  have h5500 : Residue 19 132001 5500 64758 := h2750.sq (t:=112686) rfl
  have h11000 : Residue 19 132001 11000 58795 := h5500.sq (t:=31769) rfl
  have h22000 : Residue 19 132001 22000 9837 := h11000.sq (t:=26188) rfl
  have h44000 : Residue 19 132001 44000 9836 := h22000.sq (t:=733) rfl
  have f3 : Tests 19 132001 132000 3 := Tests.leaf primeThree.arith (t:=44000) rfl
    (h44000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 19 132001 3 6859 := h1.bit (t:=0) rfl
  have h6 : Residue 19 132001 6 53525 := h3.sq (t:=356) rfl
  have h12 : Residue 19 132001 12 107922 := h6.sq (t:=21703) rfl
  have h25 : Residue 19 132001 25 23124 := h12.bit (t:=1676472) rfl
  have h51 : Residue 19 132001 51 79178 := h25.bit (t:=76966) rfl
  have h103 : Residue 19 132001 103 83625 := h51.bit (t:=902371) rfl
  have h206 : Residue 19 132001 206 123648 := h103.sq (t:=52977) rfl
  have h412 : Residue 19 132001 412 76081 := h206.sq (t:=115823) rfl
  have h825 : Residue 19 132001 825 99499 := h412.bit (t:=833160) rfl
  have h1650 : Residue 19 132001 1650 108002 := h825.sq (t:=74999) rfl
  have h3300 : Residue 19 132001 3300 31638 := h1650.sq (t:=88366) rfl
  have h6600 : Residue 19 132001 6600 131462 := h3300.sq (t:=7582) rfl
  have h13200 : Residue 19 132001 13200 26519 := h6600.sq (t:=130925) rfl
  have h26400 : Residue 19 132001 26400 88034 := h13200.sq (t:=5327) rfl
  have f5 : Tests 19 132001 132000 5 := Tests.leaf five_prime.arith (t:=26400) rfl
    (h26400.miss (by decide) (by decide) (by decide))
  have h11 : Residue 19 132001 11 102944 := h5.bit (t:=1441715) rfl
  have h23 : Residue 19 132001 23 58203 := h11.bit (t:=1525381) rfl
  have h46 : Residue 19 132001 46 47546 := h23.sq (t:=25663) rfl
  have h93 : Residue 19 132001 93 14814 := h46.bit (t:=325390) rfl
  have h187 : Residue 19 132001 187 121737 := h93.bit (t:=31587) rfl
  have h375 : Residue 19 132001 375 113061 := h187.bit (t:=2133150) rfl
  have h750 : Residue 19 132001 750 76883 := h375.sq (t:=96838) rfl
  have h1500 : Residue 19 132001 1500 122910 := h750.sq (t:=44779) rfl
  have h3000 : Residue 19 132001 3000 13655 := h1500.sq (t:=114445) rfl
  have h6000 : Residue 19 132001 6000 73613 := h3000.sq (t:=1412) rfl
  have h12000 : Residue 19 132001 12000 100718 := h6000.sq (t:=41051) rfl
  have f11 : Tests 19 132001 132000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=12000) rfl
    (h12000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h132000 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f3.pair f5).pair (f5.pair (f5.pair f11))))

theorem prime_132001 : Prime 132001 := lucas (a:=19) (k:=132000) (by decide) rfl ord_19_132001_132000

theorem test_5460_132001 : Case 720719999 Allowed 132001 5460 1 := by
  exact composite_q (nonprime (a:=43) (b:=127) (by decide) (by decide) rfl)

theorem node_5460_132000_1 : Node 720719999 26847 Allowed 5460 132000 1 :=
  leaf (major (b:=1) prime_132001 rfl test_5460_132001)
theorem node_420_1716000_1 : Node 720719999 26847 Allowed 420 1716000 1 :=
  leaf (split_factor (a:=301) (b:=5701) (tiny (r:=301) (by decide) (by decide)) (tiny (r:=5701) (by decide) (by decide)))
theorem node_420_132000_13 : Node 720719999 26847 Allowed 420 132000 13 :=
  fork (r:=13) (m:=1) (a:=420) (b:=132000) Spectrum.Records.prime_13 node_5460_132000_1 node_420_1716000_1
theorem node_420_12000_143 : Node 720719999 26847 Allowed 420 12000 143 :=
  fork (r:=11) (m:=13) (a:=420) (b:=12000) Spectrum.Records.prime_11 node_4620_12000_13 node_420_132000_13
theorem node_8580_84000_1 : Node 720719999 26847 Allowed 8580 84000 1 :=
  leaf (split_factor (a:=167) (b:=503) (tiny (r:=167) (by decide) (by decide)) (tiny (r:=503) (by decide) (by decide)))
theorem node_660_1092000_1 : Node 720719999 26847 Allowed 660 1092000 1 :=
  leaf (split_factor (a:=677) (b:=1613) (tiny (r:=677) (by decide) (by decide)) (tiny (r:=1613) (by decide) (by decide)))
theorem node_660_84000_13 : Node 720719999 26847 Allowed 660 84000 13 :=
  fork (r:=13) (m:=1) (a:=660) (b:=84000) Spectrum.Records.prime_13 node_8580_84000_1 node_660_1092000_1
theorem node_780_924000_1 : Node 720719999 26847 Allowed 780 924000 1 :=
  leaf (split_factor (a:=8177) (b:=113) (tiny (r:=8177) (by decide) (by decide)) (tiny (r:=113) (by decide) (by decide)))
theorem ord_5_38377_38376 : Order 5 38377 38376 := by
  have h0 := Residue.one 5 38377
  have h1 : Residue 5 38377 1 5 := h0.bit (t:=0) rfl
  have h2 : Residue 5 38377 2 25 := h1.sq (t:=0) rfl
  have h4 : Residue 5 38377 4 625 := h2.sq (t:=0) rfl
  have h9 : Residue 5 38377 9 34275 := h4.bit (t:=50) rfl
  have h18 : Residue 5 38377 18 17278 := h9.sq (t:=30611) rfl
  have h37 : Residue 5 38377 37 11382 := h18.bit (t:=38894) rfl
  have h74 : Residue 5 38377 74 27549 := h37.sq (t:=3375) rfl
  have h149 : Residue 5 38377 149 19245 := h74.bit (t:=98880) rfl
  have h299 : Residue 5 38377 299 6367 := h149.bit (t:=48254) rfl
  have h599 : Residue 5 38377 599 24508 := h299.bit (t:=5281) rfl
  have h1199 : Residue 5 38377 1199 18185 := h599.bit (t:=78255) rfl
  have h2398 : Residue 5 38377 2398 37993 := h1199.sq (t:=8616) rfl
  have h4797 : Residue 5 38377 4797 8117 := h2398.bit (t:=188064) rfl
  have h9594 : Residue 5 38377 9594 30757 := h4797.sq (t:=1716) rfl
  have h19188 : Residue 5 38377 19188 38376 := h9594.sq (t:=24649) rfl
  have h38376 : Residue 5 38377 38376 1 := h19188.sq (t:=38375) rfl
  have f2 : Tests 5 38377 38376 2 := Tests.leaf primeTwo.arith (t:=19188) rfl
    (h19188.miss (by decide) (by decide) (by decide))
  have h3 : Residue 5 38377 3 125 := h1.bit (t:=0) rfl
  have h6 : Residue 5 38377 6 15625 := h3.sq (t:=0) rfl
  have h12 : Residue 5 38377 12 24528 := h6.sq (t:=6361) rfl
  have h24 : Residue 5 38377 24 24932 := h12.sq (t:=15676) rfl
  have h49 : Residue 5 38377 49 23398 := h24.bit (t:=80986) rfl
  have h99 : Residue 5 38377 99 15741 := h49.bit (t:=71327) rfl
  have h199 : Residue 5 38377 199 9091 := h99.bit (t:=32282) rfl
  have h399 : Residue 5 38377 399 26246 := h199.bit (t:=10767) rfl
  have h799 : Residue 5 38377 799 3584 := h399.bit (t:=89748) rfl
  have h1599 : Residue 5 38377 1599 20559 := h799.bit (t:=1673) rfl
  have h3198 : Residue 5 38377 3198 26580 := h1599.sq (t:=11013) rfl
  have h6396 : Residue 5 38377 6396 14207 := h3198.sq (t:=18409) rfl
  have h12792 : Residue 5 38377 12792 14206 := h6396.sq (t:=5259) rfl
  have f3 : Tests 5 38377 38376 3 := Tests.leaf primeThree.arith (t:=12792) rfl
    (h12792.miss (by decide) (by decide) (by decide))
  have h5 : Residue 5 38377 5 3125 := h2.bit (t:=0) rfl
  have h11 : Residue 5 38377 11 12581 := h5.bit (t:=1272) rfl
  have h23 : Residue 5 38377 23 35688 := h11.bit (t:=20621) rfl
  have h46 : Residue 5 38377 46 15845 := h23.sq (t:=33187) rfl
  have h92 : Residue 5 38377 92 1691 := h46.sq (t:=6542) rfl
  have h184 : Residue 5 38377 184 19583 := h92.sq (t:=74) rfl
  have h369 : Residue 5 38377 369 1017 := h184.bit (t:=49964) rfl
  have h738 : Residue 5 38377 738 36487 := h369.sq (t:=26) rfl
  have h1476 : Residue 5 38377 1476 3039 := h738.sq (t:=34690) rfl
  have h2952 : Residue 5 38377 2952 25041 := h1476.sq (t:=240) rfl
  have f13 : Tests 5 38377 38376 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=2952) rfl
    (h2952.miss (by decide) (by decide) (by decide))
  have h7 : Residue 5 38377 7 1371 := h3.bit (t:=2) rfl
  have h14 : Residue 5 38377 14 37545 := h7.sq (t:=48) rfl
  have h29 : Residue 5 38377 29 7190 := h14.bit (t:=183655) rfl
  have h58 : Residue 5 38377 58 2281 := h29.sq (t:=1347) rfl
  have h117 : Residue 5 38377 117 33576 := h58.bit (t:=677) rfl
  have h234 : Residue 5 38377 234 23401 := h117.sq (t:=29375) rfl
  have h468 : Residue 5 38377 468 5388 := h234.sq (t:=14269) rfl
  have h936 : Residue 5 38377 936 17532 := h468.sq (t:=756) rfl
  have f41 : Tests 5 38377 38376 41 := Tests.leaf Spectrum.Records.prime_41.arith (t:=936) rfl
    (h936.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h38376 ((f2.pair (f2.pair f2)).pair ((f3.pair f3).pair (f13.pair f41)))

theorem prime_38377 : Prime 38377 := lucas (a:=5) (k:=38376) (by decide) rfl ord_5_38377_38376

theorem test_60_38377 : Case 720719999 Allowed 38377 60 313 := by
  exact lower_tail (by decide)

theorem node_60_12012000_1 : Node 720719999 26847 Allowed 60 12012000 1 :=
  leaf (split_factor (a:=38377) (b:=313) (major (b:=313) prime_38377 rfl test_60_38377) (tiny (r:=313) (by decide) (by decide)))
theorem node_60_924000_13 : Node 720719999 26847 Allowed 60 924000 13 :=
  fork (r:=13) (m:=1) (a:=60) (b:=924000) Spectrum.Records.prime_13 node_780_924000_1 node_60_12012000_1
theorem node_60_84000_143 : Node 720719999 26847 Allowed 60 84000 143 :=
  fork (r:=11) (m:=13) (a:=60) (b:=84000) Spectrum.Records.prime_11 node_660_84000_13 node_60_924000_13
theorem node_60_12000_1001 : Node 720719999 26847 Allowed 60 12000 1001 :=
  fork (r:=7) (m:=143) (a:=60) (b:=12000) Spectrum.Records.prime_7 node_420_12000_143 node_60_84000_143
theorem node_60_2400_5005 : Node 720719999 26847 Allowed 60 2400 5005 :=
  fork (r:=5) (m:=1001) (a:=60) (b:=2400) five_prime node_300_2400_1001 node_60_12000_1001
theorem node_60_480_25025 : Node 720719999 26847 Allowed 60 480 25025 :=
  fork (r:=5) (m:=5005) (a:=60) (b:=480) five_prime node_300_480_5005 node_60_2400_5005
theorem node_60_96_125125 : Node 720719999 26847 Allowed 60 96 125125 :=
  fork (r:=5) (m:=25025) (a:=60) (b:=96) five_prime node_300_96_25025 node_60_480_25025
theorem node_12012_60000_1 : Node 720719999 26847 Allowed 12012 60000 1 :=
  leaf (split_factor (a:=29) (b:=2069) (tiny (r:=29) (by decide) (by decide)) (tiny (r:=2069) (by decide) (by decide)))
theorem node_924_780000_1 : Node 720719999 26847 Allowed 924 780000 1 :=
  leaf (split_factor (a:=53) (b:=14717) (tiny (r:=53) (by decide) (by decide)) (tiny (r:=14717) (by decide) (by decide)))
theorem node_924_60000_13 : Node 720719999 26847 Allowed 924 60000 13 :=
  fork (r:=13) (m:=1) (a:=924) (b:=60000) Spectrum.Records.prime_13 node_12012_60000_1 node_924_780000_1
theorem test_1092_660001 : Case 720719999 Allowed 660001 1092 1 := by
  exact fun _ => ⟨7,by decide,rfl⟩

theorem node_1092_660000_1 : Node 720719999 26847 Allowed 1092 660000 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_660001 rfl test_1092_660001)
theorem ord_5_73_72 : Order 5 73 72 := by
  have h0 := Residue.one 5 73
  have h1 : Residue 5 73 1 5 := h0.bit (t:=0) rfl
  have h2 : Residue 5 73 2 25 := h1.sq (t:=0) rfl
  have h4 : Residue 5 73 4 41 := h2.sq (t:=8) rfl
  have h9 : Residue 5 73 9 10 := h4.bit (t:=115) rfl
  have h18 : Residue 5 73 18 27 := h9.sq (t:=1) rfl
  have h36 : Residue 5 73 36 72 := h18.sq (t:=9) rfl
  have h72 : Residue 5 73 72 1 := h36.sq (t:=71) rfl
  have f2 : Tests 5 73 72 2 := Tests.leaf primeTwo.arith (t:=36) rfl
    (h36.miss (by decide) (by decide) (by decide))
  have h3 : Residue 5 73 3 52 := h1.bit (t:=1) rfl
  have h6 : Residue 5 73 6 3 := h3.sq (t:=37) rfl
  have h12 : Residue 5 73 12 9 := h6.sq (t:=0) rfl
  have h24 : Residue 5 73 24 8 := h12.sq (t:=1) rfl
  have f3 : Tests 5 73 72 3 := Tests.leaf primeThree.arith (t:=24) rfl
    (h24.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h72 ((f2.pair f2).pair (f2.pair (f3.pair f3)))

theorem prime_73 : Prime 73 := lucas (a:=5) (k:=72) (by decide) rfl ord_5_73_72

theorem ord_14_1031_1030 : Order 14 1031 1030 := by
  have h0 := Residue.one 14 1031
  have h1 : Residue 14 1031 1 14 := h0.bit (t:=0) rfl
  have h2 : Residue 14 1031 2 196 := h1.sq (t:=0) rfl
  have h4 : Residue 14 1031 4 269 := h2.sq (t:=37) rfl
  have h8 : Residue 14 1031 8 191 := h4.sq (t:=70) rfl
  have h16 : Residue 14 1031 16 396 := h8.sq (t:=35) rfl
  have h32 : Residue 14 1031 32 104 := h16.sq (t:=152) rfl
  have h64 : Residue 14 1031 64 506 := h32.sq (t:=10) rfl
  have h128 : Residue 14 1031 128 348 := h64.sq (t:=248) rfl
  have h257 : Residue 14 1031 257 492 := h128.bit (t:=1644) rfl
  have h515 : Residue 14 1031 515 1030 := h257.bit (t:=3286) rfl
  have h1030 : Residue 14 1031 1030 1 := h515.sq (t:=1029) rfl
  have f2 : Tests 14 1031 1030 2 := Tests.leaf primeTwo.arith (t:=515) rfl
    (h515.miss (by decide) (by decide) (by decide))
  have h3 : Residue 14 1031 3 682 := h1.bit (t:=2) rfl
  have h6 : Residue 14 1031 6 143 := h3.sq (t:=451) rfl
  have h12 : Residue 14 1031 12 860 := h6.sq (t:=19) rfl
  have h25 : Residue 14 1031 25 67 := h12.bit (t:=10043) rfl
  have h51 : Residue 14 1031 51 986 := h25.bit (t:=60) rfl
  have h103 : Residue 14 1031 103 513 := h51.bit (t:=13201) rfl
  have h206 : Residue 14 1031 206 264 := h103.sq (t:=255) rfl
  have f5 : Tests 14 1031 1030 5 := Tests.leaf five_prime.arith (t:=206) rfl
    (h206.miss (by decide) (by decide) (by decide))
  have h5 : Residue 14 1031 5 673 := h2.bit (t:=521) rfl
  have h10 : Residue 14 1031 10 320 := h5.sq (t:=439) rfl
  have f103 : Tests 14 1031 1030 103 := Tests.leaf prime_103.arith (t:=10) rfl
    (h10.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1030 (f2.pair (f5.pair f103))

theorem prime_1031 : Prime 1031 := lucas (a:=14) (k:=1030) (by decide) rfl ord_14_1031_1030

theorem ord_2_451579_451578 : Order 2 451579 451578 := by
  have h0 := Residue.one 2 451579
  have h1 : Residue 2 451579 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 451579 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 451579 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 451579 13 8192 := h6.bit (t:=0) rfl
  have h27 : Residue 2 451579 27 98765 := h13.bit (t:=297) rfl
  have h55 : Residue 2 451579 55 386071 := h27.bit (t:=43201) rfl
  have h110 : Residue 2 451579 110 394406 := h55.sq (t:=330065) rfl
  have h220 : Residue 2 451579 220 223127 := h110.sq (t:=344471) rfl
  have h440 : Residue 2 451579 440 428116 := h220.sq (t:=110247) rfl
  have h881 : Residue 2 451579 881 75136 := h440.bit (t:=811744) rfl
  have h1763 : Residue 2 451579 1763 7255 := h881.bit (t:=25003) rfl
  have h3527 : Residue 2 451579 3527 52143 := h1763.bit (t:=233) rfl
  have h7055 : Residue 2 451579 7055 322159 := h3527.bit (t:=12041) rfl
  have h14111 : Residue 2 451579 14111 39422 := h7055.bit (t:=459660) rfl
  have h28223 : Residue 2 451579 28223 421490 := h14111.bit (t:=6882) rfl
  have h56447 : Residue 2 451579 56447 315631 := h28223.bit (t:=786811) rfl
  have h112894 : Residue 2 451579 112894 84971 := h56447.sq (t:=220610) rfl
  have h225789 : Residue 2 451579 225789 451578 := h112894.bit (t:=31976) rfl
  have h451578 : Residue 2 451579 451578 1 := h225789.sq (t:=451577) rfl
  have f2 : Tests 2 451579 451578 2 := Tests.leaf primeTwo.arith (t:=225789) rfl
    (h225789.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 451579 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 451579 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 451579 9 512 := h4.bit (t:=0) rfl
  have h18 : Residue 2 451579 18 262144 := h9.sq (t:=0) rfl
  have h36 : Residue 2 451579 36 442411 := h18.sq (t:=152175) rfl
  have h73 : Residue 2 451579 73 117060 := h36.bit (t:=866858) rfl
  have h146 : Residue 2 451579 146 330424 := h73.sq (t:=30344) rfl
  have h293 : Residue 2 451579 293 368839 := h146.bit (t:=483547) rfl
  have h587 : Residue 2 451579 587 391499 := h293.bit (t:=602517) rfl
  have h1175 : Residue 2 451579 1175 270906 := h587.bit (t:=678824) rfl
  have h2351 : Residue 2 451579 2351 238249 := h1175.bit (t:=325037) rfl
  have h4703 : Residue 2 451579 4703 17718 := h2351.bit (t:=251396) rfl
  have h9407 : Residue 2 451579 9407 160238 := h4703.bit (t:=1390) rfl
  have h18815 : Residue 2 451579 18815 224145 := h9407.bit (t:=113717) rfl
  have h37631 : Residue 2 451579 37631 215602 := h18815.bit (t:=222512) rfl
  have h75263 : Residue 2 451579 75263 69762 := h37631.bit (t:=205874) rfl
  have h150526 : Residue 2 451579 150526 69761 := h75263.sq (t:=10777) rfl
  have f3 : Tests 2 451579 451578 3 := Tests.leaf primeThree.arith (t:=150526) rfl
    (h150526.miss (by decide) (by decide) (by decide))
  have h12 : Residue 2 451579 12 4096 := h6.sq (t:=0) rfl
  have h24 : Residue 2 451579 24 68793 := h12.sq (t:=37) rfl
  have h48 : Residue 2 451579 48 380508 := h24.sq (t:=10479) rfl
  have h96 : Residue 2 451579 96 175926 := h48.sq (t:=320622) rfl
  have h193 : Residue 2 451579 193 175106 := h96.bit (t:=137074) rfl
  have h386 : Residue 2 451579 386 348715 := h193.sq (t:=67899) rfl
  have h773 : Residue 2 451579 773 109894 := h386.bit (t:=538564) rfl
  have h1546 : Residue 2 451579 1546 114039 := h773.sq (t:=26743) rfl
  have h3093 : Residue 2 451579 3093 191379 := h1546.bit (t:=57597) rfl
  have h6186 : Residue 2 451579 6186 155267 := h3093.sq (t:=81106) rfl
  have f73 : Tests 2 451579 451578 73 := Tests.leaf prime_73.arith (t:=6186) rfl
    (h6186.miss (by decide) (by decide) (by decide))
  have h54 : Residue 2 451579 54 418825 := h27.sq (t:=21600) rfl
  have h109 : Residue 2 451579 109 197203 := h54.bit (t:=776893) rfl
  have h219 : Residue 2 451579 219 337353 := h109.bit (t:=172235) rfl
  have h438 : Residue 2 451579 438 107029 := h219.sq (t:=252020) rfl
  have f1031 : Tests 2 451579 451578 1031 := Tests.leaf prime_1031.arith (t:=438) rfl
    (h438.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h451578 ((f2.pair f3).pair (f73.pair f1031))

theorem prime_451579 : Prime 451579 := lucas (a:=2) (k:=451578) (by decide) rfl ord_2_451579_451578

theorem test_84_451579 : Case 720719999 Allowed 451579 84 19 := by
  have h0 := Residue.one 451579 1597
  have h1 : Residue 451579 1597 1 1225 := h0.bit (t:=282) rfl
  have h2 : Residue 451579 1597 2 1042 := h1.sq (t:=939) rfl
  have h5 : Residue 451579 1597 5 1047 := h2.bit (t:=307018297) rfl
  have h10 : Residue 451579 1597 10 667 := h5.sq (t:=686) rfl
  have h21 : Residue 451579 1597 21 1596 := h10.bit (t:=125799955) rfl
  have h42 : Residue 451579 1597 42 1 := h21.sq (t:=1595) rfl
  exact early (i:=42) (by decide) (by decide) h42

theorem node_84_8580000_1 : Node 720719999 26847 Allowed 84 8580000 1 :=
  leaf (split_factor (a:=451579) (b:=19) (major (b:=19) prime_451579 rfl test_84_451579) (tiny (r:=19) (by decide) (by decide)))
theorem node_84_660000_13 : Node 720719999 26847 Allowed 84 660000 13 :=
  fork (r:=13) (m:=1) (a:=84) (b:=660000) Spectrum.Records.prime_13 node_1092_660000_1 node_84_8580000_1
theorem node_84_60000_143 : Node 720719999 26847 Allowed 84 60000 143 :=
  fork (r:=11) (m:=13) (a:=84) (b:=60000) Spectrum.Records.prime_11 node_924_60000_13 node_84_660000_13
theorem ord_11_420001_420000 : Order 11 420001 420000 := by
  have h0 := Residue.one 11 420001
  have h1 : Residue 11 420001 1 11 := h0.bit (t:=0) rfl
  have h3 : Residue 11 420001 3 1331 := h1.bit (t:=0) rfl
  have h6 : Residue 11 420001 6 91557 := h3.sq (t:=4) rfl
  have h12 : Residue 11 420001 12 304291 := h6.sq (t:=19958) rfl
  have h25 : Residue 11 420001 25 134442 := h12.bit (t:=2425049) rfl
  have h51 : Residue 11 420001 51 251622 := h25.bit (t:=473382) rfl
  have h102 : Residue 11 420001 102 160138 := h51.sq (t:=150746) rfl
  have h205 : Residue 11 420001 205 277853 := h102.bit (t:=671631) rfl
  have h410 : Residue 11 420001 410 225795 := h205.sq (t:=183814) rfl
  have h820 : Residue 11 420001 820 300637 := h410.sq (t:=121388) rfl
  have h1640 : Residue 11 420001 1640 70573 := h820.sq (t:=215196) rfl
  have h3281 : Residue 11 420001 3281 261177 := h1640.bit (t:=130442) rfl
  have h6562 : Residue 11 420001 6562 222917 := h3281.sq (t:=162412) rfl
  have h13125 : Residue 11 420001 13125 316326 := h6562.bit (t:=1301453) rfl
  have h26250 : Residue 11 420001 26250 260034 := h13125.sq (t:=238242) rfl
  have h52500 : Residue 11 420001 52500 40162 := h26250.sq (t:=160994) rfl
  have h105000 : Residue 11 420001 105000 182404 := h52500.sq (t:=3840) rfl
  have h210000 : Residue 11 420001 210000 420000 := h105000.sq (t:=79216) rfl
  have h420000 : Residue 11 420001 420000 1 := h210000.sq (t:=419999) rfl
  have f2 : Tests 11 420001 420000 2 := Tests.leaf primeTwo.arith (t:=210000) rfl
    (h210000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 11 420001 2 121 := h1.sq (t:=0) rfl
  have h4 : Residue 11 420001 4 14641 := h2.sq (t:=0) rfl
  have h8 : Residue 11 420001 8 158371 := h4.sq (t:=510) rfl
  have h17 : Residue 11 420001 17 233160 := h8.bit (t:=656891) rfl
  have h34 : Residue 11 420001 34 336164 := h17.sq (t:=129436) rfl
  have h68 : Residue 11 420001 68 345835 := h34.sq (t:=269061) rfl
  have h136 : Residue 11 420001 136 262460 := h68.sq (t:=284765) rfl
  have h273 : Residue 11 420001 273 103467 := h136.bit (t:=1804133) rfl
  have h546 : Residue 11 420001 546 14600 := h273.sq (t:=25489) rfl
  have h1093 : Residue 11 420001 1093 314418 := h546.bit (t:=5582) rfl
  have h2187 : Residue 11 420001 2187 296815 := h1093.bit (t:=2589149) rfl
  have h4375 : Residue 11 420001 4375 19122 := h2187.bit (t:=2307353) rfl
  have h8750 : Residue 11 420001 8750 250014 := h4375.sq (t:=870) rfl
  have h17500 : Residue 11 420001 17500 351371 := h8750.sq (t:=148825) rfl
  have h35000 : Residue 11 420001 35000 185686 := h17500.sq (t:=293955) rfl
  have h70000 : Residue 11 420001 70000 148503 := h35000.sq (t:=82093) rfl
  have h140000 : Residue 11 420001 140000 148502 := h70000.sq (t:=52507) rfl
  have f3 : Tests 11 420001 420000 3 := Tests.leaf primeThree.arith (t:=140000) rfl
    (h140000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 11 420001 5 161051 := h2.bit (t:=0) rfl
  have h10 : Residue 11 420001 10 262846 := h5.sq (t:=61755) rfl
  have h20 : Residue 11 420001 20 375222 := h10.sq (t:=164494) rfl
  have h41 : Residue 11 420001 41 394736 := h20.bit (t:=3687388) rfl
  have h82 : Residue 11 420001 82 338706 := h41.sq (t:=370990) rfl
  have h164 : Residue 11 420001 164 161290 := h82.sq (t:=273146) rfl
  have h328 : Residue 11 420001 328 22161 := h164.sq (t:=61939) rfl
  have h656 : Residue 11 420001 656 128752 := h328.sq (t:=1169) rfl
  have h1312 : Residue 11 420001 1312 58035 := h656.sq (t:=39469) rfl
  have h2625 : Residue 11 420001 2625 385265 := h1312.bit (t:=88210) rfl
  have h5250 : Residue 11 420001 5250 346824 := h2625.sq (t:=353401) rfl
  have h10500 : Residue 11 420001 10500 280580 := h5250.sq (t:=286396) rfl
  have h21000 : Residue 11 420001 21000 148960 := h10500.sq (t:=187440) rfl
  have h42000 : Residue 11 420001 42000 8769 := h21000.sq (t:=52831) rfl
  have h84000 : Residue 11 420001 84000 35178 := h42000.sq (t:=183) rfl
  have f5 : Tests 11 420001 420000 5 := Tests.leaf five_prime.arith (t:=84000) rfl
    (h84000.miss (by decide) (by decide) (by decide))
  have h7 : Residue 11 420001 7 167125 := h3.bit (t:=46) rfl
  have h14 : Residue 11 420001 14 279124 := h7.sq (t:=66501) rfl
  have h29 : Residue 11 420001 29 240636 := h14.bit (t:=2040500) rfl
  have h58 : Residue 11 420001 58 146626 := h29.sq (t:=137870) rfl
  have h117 : Residue 11 420001 117 219564 := h58.bit (t:=563072) rfl
  have h234 : Residue 11 420001 234 215315 := h117.sq (t:=114781) rfl
  have h468 : Residue 11 420001 468 418844 := h234.sq (t:=110381) rfl
  have h937 : Residue 11 420001 937 25104 := h468.bit (t:=4594592) rfl
  have h1875 : Residue 11 420001 1875 202471 := h937.bit (t:=16505) rfl
  have h3750 : Residue 11 420001 3750 308236 := h1875.sq (t:=97605) rfl
  have h7500 : Residue 11 420001 7500 165484 := h3750.sq (t:=226212) rfl
  have h15000 : Residue 11 420001 15000 49054 := h7500.sq (t:=65202) rfl
  have h30000 : Residue 11 420001 30000 109187 := h15000.sq (t:=5729) rfl
  have h60000 : Residue 11 420001 60000 72584 := h30000.sq (t:=28385) rfl
  have f7 : Tests 11 420001 420000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=60000) rfl
    (h60000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h420000 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f5.pair f5)).pair (f5.pair (f5.pair f7))))

theorem prime_420001 : Prime 420001 := lucas (a:=11) (k:=420000) (by decide) rfl ord_11_420001_420000

theorem test_1716_420001 : Case 720719999 Allowed 420001 1716 1 := by
  exact composite_q (nonprime (a:=17) (b:=101) (by decide) (by decide) rfl)

theorem node_1716_420000_1 : Node 720719999 26847 Allowed 1716 420000 1 :=
  leaf (major (b:=1) prime_420001 rfl test_1716_420001)
theorem node_132_5460000_1 : Node 720719999 26847 Allowed 132 5460000 1 :=
  leaf (split_factor (a:=1087) (b:=5023) (tiny (r:=1087) (by decide) (by decide)) (tiny (r:=5023) (by decide) (by decide)))
theorem node_132_420000_13 : Node 720719999 26847 Allowed 132 420000 13 :=
  fork (r:=13) (m:=1) (a:=132) (b:=420000) Spectrum.Records.prime_13 node_1716_420000_1 node_132_5460000_1
theorem test_156_4620001 : Case 720719999 Allowed 4620001 156 1 := by
  exact fun _ => ⟨10,by decide,rfl⟩

theorem node_156_4620000_1 : Node 720719999 26847 Allowed 156 4620000 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_4620001 rfl test_156_4620001)
theorem ord_2_53_52 : Order 2 53 52 := by
  have h0 := Residue.one 2 53
  have h1 : Residue 2 53 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 53 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 53 6 11 := h3.sq (t:=1) rfl
  have h13 : Residue 2 53 13 30 := h6.bit (t:=4) rfl
  have h26 : Residue 2 53 26 52 := h13.sq (t:=16) rfl
  have h52 : Residue 2 53 52 1 := h26.sq (t:=51) rfl
  have f2 : Tests 2 53 52 2 := Tests.leaf primeTwo.arith (t:=26) rfl
    (h26.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 53 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 53 4 16 := h2.sq (t:=0) rfl
  have f13 : Tests 2 53 52 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=4) rfl
    (h4.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h52 (f2.pair (f2.pair f13))

theorem prime_53 : Prime 53 := lucas (a:=2) (k:=52) (by decide) rfl ord_2_53_52

theorem ord_2_107_106 : Order 2 107 106 := by
  have h0 := Residue.one 2 107
  have h1 : Residue 2 107 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 107 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 107 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 107 13 60 := h6.bit (t:=76) rfl
  have h26 : Residue 2 107 26 69 := h13.sq (t:=33) rfl
  have h53 : Residue 2 107 53 106 := h26.bit (t:=88) rfl
  have h106 : Residue 2 107 106 1 := h53.sq (t:=105) rfl
  have f2 : Tests 2 107 106 2 := Tests.leaf primeTwo.arith (t:=53) rfl
    (h53.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 107 2 4 := h1.sq (t:=0) rfl
  have f53 : Tests 2 107 106 53 := Tests.leaf prime_53.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h106 (f2.pair f53)

theorem prime_107 : Prime 107 := lucas (a:=2) (k:=106) (by decide) rfl ord_2_107_106

theorem ord_11_643_642 : Order 11 643 642 := by
  have h0 := Residue.one 11 643
  have h1 : Residue 11 643 1 11 := h0.bit (t:=0) rfl
  have h2 : Residue 11 643 2 121 := h1.sq (t:=0) rfl
  have h5 : Residue 11 643 5 301 := h2.bit (t:=250) rfl
  have h10 : Residue 11 643 10 581 := h5.sq (t:=140) rfl
  have h20 : Residue 11 643 20 629 := h10.sq (t:=524) rfl
  have h40 : Residue 11 643 40 196 := h20.sq (t:=615) rfl
  have h80 : Residue 11 643 80 479 := h40.sq (t:=59) rfl
  have h160 : Residue 11 643 160 533 := h80.sq (t:=356) rfl
  have h321 : Residue 11 643 321 642 := h160.bit (t:=4859) rfl
  have h642 : Residue 11 643 642 1 := h321.sq (t:=641) rfl
  have f2 : Tests 11 643 642 2 := Tests.leaf primeTwo.arith (t:=321) rfl
    (h321.miss (by decide) (by decide) (by decide))
  have h3 : Residue 11 643 3 45 := h1.bit (t:=2) rfl
  have h6 : Residue 11 643 6 96 := h3.sq (t:=3) rfl
  have h13 : Residue 11 643 13 425 := h6.bit (t:=157) rfl
  have h26 : Residue 11 643 26 585 := h13.sq (t:=280) rfl
  have h53 : Residue 11 643 53 353 := h26.bit (t:=5854) rfl
  have h107 : Residue 11 643 107 466 := h53.bit (t:=2131) rfl
  have h214 : Residue 11 643 214 465 := h107.sq (t:=337) rfl
  have f3 : Tests 11 643 642 3 := Tests.leaf primeThree.arith (t:=214) rfl
    (h214.miss (by decide) (by decide) (by decide))
  have f107 : Tests 11 643 642 107 := Tests.leaf prime_107.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h642 (f2.pair (f3.pair f107))

theorem prime_643 : Prime 643 := lucas (a:=11) (k:=642) (by decide) rfl ord_11_643_642

theorem ord_2_48869_48868 : Order 2 48869 48868 := by
  have h0 := Residue.one 2 48869
  have h1 : Residue 2 48869 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 48869 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 48869 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 48869 11 2048 := h5.bit (t:=0) rfl
  have h23 : Residue 2 48869 23 32009 := h11.bit (t:=171) rfl
  have h47 : Residue 2 48869 47 26123 := h23.bit (t:=41931) rfl
  have h95 : Residue 2 48869 95 8826 := h47.bit (t:=27928) rfl
  have h190 : Residue 2 48869 190 1090 := h95.sq (t:=1594) rfl
  have h381 : Residue 2 48869 381 30488 := h190.bit (t:=48) rfl
  have h763 : Residue 2 48869 763 10659 := h381.bit (t:=38041) rfl
  have h1527 : Residue 2 48869 1527 36581 := h763.bit (t:=4649) rfl
  have h3054 : Residue 2 48869 3054 38603 := h1527.sq (t:=27382) rfl
  have h6108 : Residue 2 48869 6108 29192 := h3054.sq (t:=30493) rfl
  have h12217 : Residue 2 48869 12217 39353 := h6108.bit (t:=34875) rfl
  have h24434 : Residue 2 48869 24434 48868 := h12217.sq (t:=31689) rfl
  have h48868 : Residue 2 48869 48868 1 := h24434.sq (t:=48867) rfl
  have f2 : Tests 2 48869 48868 2 := Tests.leaf primeTwo.arith (t:=24434) rfl
    (h24434.miss (by decide) (by decide) (by decide))
  have h10 : Residue 2 48869 10 1024 := h5.sq (t:=0) rfl
  have h20 : Residue 2 48869 20 22327 := h10.sq (t:=21) rfl
  have h40 : Residue 2 48869 40 31129 := h20.sq (t:=10200) rfl
  have h80 : Residue 2 48869 80 40109 := h40.sq (t:=19828) rfl
  have h160 : Residue 2 48869 160 13270 := h80.sq (t:=32919) rfl
  have h321 : Residue 2 48869 321 35786 := h160.bit (t:=7206) rfl
  have h643 : Residue 2 48869 643 2433 := h321.bit (t:=52411) rfl
  have h1286 : Residue 2 48869 1286 6340 := h643.sq (t:=121) rfl
  have h2572 : Residue 2 48869 2572 25282 := h1286.sq (t:=822) rfl
  have f19 : Tests 2 48869 48868 19 := Tests.leaf prime_19.arith (t:=2572) rfl
    (h2572.miss (by decide) (by decide) (by decide))
  have h4 : Residue 2 48869 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 48869 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 48869 19 35598 := h9.bit (t:=10) rfl
  have h38 : Residue 2 48869 38 44434 := h19.sq (t:=25930) rfl
  have h76 : Residue 2 48869 76 23887 := h38.sq (t:=40401) rfl
  have f643 : Tests 2 48869 48868 643 := Tests.leaf prime_643.arith (t:=76) rfl
    (h76.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h48868 ((f2.pair f2).pair (f19.pair f643))

theorem prime_48869 : Prime 48869 := lucas (a:=2) (k:=48868) (by decide) rfl ord_2_48869_48868

theorem test_12_48869 : Case 720719999 Allowed 48869 12 1229 := by
  exact lower_tail (by decide)

theorem node_12_60060000_1 : Node 720719999 26847 Allowed 12 60060000 1 :=
  leaf (split_factor (a:=48869) (b:=1229) (major (b:=1229) prime_48869 rfl test_12_48869) (tiny (r:=1229) (by decide) (by decide)))
theorem node_12_4620000_13 : Node 720719999 26847 Allowed 12 4620000 13 :=
  fork (r:=13) (m:=1) (a:=12) (b:=4620000) Spectrum.Records.prime_13 node_156_4620000_1 node_12_60060000_1
theorem node_12_420000_143 : Node 720719999 26847 Allowed 12 420000 143 :=
  fork (r:=11) (m:=13) (a:=12) (b:=420000) Spectrum.Records.prime_11 node_132_420000_13 node_12_4620000_13
theorem node_12_60000_1001 : Node 720719999 26847 Allowed 12 60000 1001 :=
  fork (r:=7) (m:=143) (a:=12) (b:=60000) Spectrum.Records.prime_7 node_84_60000_143 node_12_420000_143
theorem node_12_12000_5005 : Node 720719999 26847 Allowed 12 12000 5005 :=
  fork (r:=5) (m:=1001) (a:=12) (b:=12000) five_prime node_60_12000_1001 node_12_60000_1001
theorem node_12_2400_25025 : Node 720719999 26847 Allowed 12 2400 25025 :=
  fork (r:=5) (m:=5005) (a:=12) (b:=2400) five_prime node_60_2400_5005 node_12_12000_5005
theorem node_12_480_125125 : Node 720719999 26847 Allowed 12 480 125125 :=
  fork (r:=5) (m:=25025) (a:=12) (b:=480) five_prime node_60_480_25025 node_12_2400_25025
theorem node_12_96_625625 : Node 720719999 26847 Allowed 12 96 625625 :=
  fork (r:=5) (m:=125125) (a:=12) (b:=96) five_prime node_60_96_125125 node_12_480_125125
theorem node_12_32_1876875 : Node 720719999 26847 Allowed 12 32 1876875 :=
  fork (r:=3) (m:=625625) (a:=12) (b:=32) primeThree node_36_32_625625 node_12_96_625625
theorem node_192500_288_13 : Node 720719999 26847 Allowed 192500 288 13 :=
  prune (by decide) (by decide)
theorem node_227500_3168_1 : Node 720719999 26847 Allowed 227500 3168 1 :=
  prune (by decide) (by decide)
theorem node_17500_41184_1 : Node 720719999 26847 Allowed 17500 41184 1 :=
  leaf (split_factor (a:=5) (b:=8237) (tiny (r:=5) (by decide) (by decide)) (tiny (r:=8237) (by decide) (by decide)))
theorem node_17500_3168_13 : Node 720719999 26847 Allowed 17500 3168 13 :=
  fork (r:=13) (m:=1) (a:=17500) (b:=3168) Spectrum.Records.prime_13 node_227500_3168_1 node_17500_41184_1
theorem node_17500_288_143 : Node 720719999 26847 Allowed 17500 288 143 :=
  fork (r:=11) (m:=13) (a:=17500) (b:=288) Spectrum.Records.prime_11 node_192500_288_13 node_17500_3168_13
theorem node_27500_2016_13 : Node 720719999 26847 Allowed 27500 2016 13 :=
  prune (by decide) (by decide)
theorem node_32500_22176_1 : Node 720719999 26847 Allowed 32500 22176 1 :=
  prune (by decide) (by decide)
theorem node_2500_288288_1 : Node 720719999 26847 Allowed 2500 288288 1 :=
  leaf (split_factor (a:=29) (b:=9941) (tiny (r:=29) (by decide) (by decide)) (tiny (r:=9941) (by decide) (by decide)))
theorem node_2500_22176_13 : Node 720719999 26847 Allowed 2500 22176 13 :=
  fork (r:=13) (m:=1) (a:=2500) (b:=22176) Spectrum.Records.prime_13 node_32500_22176_1 node_2500_288288_1
theorem node_2500_2016_143 : Node 720719999 26847 Allowed 2500 2016 143 :=
  fork (r:=11) (m:=13) (a:=2500) (b:=2016) Spectrum.Records.prime_11 node_27500_2016_13 node_2500_22176_13
theorem node_2500_288_1001 : Node 720719999 26847 Allowed 2500 288 1001 :=
  fork (r:=7) (m:=143) (a:=2500) (b:=288) Spectrum.Records.prime_7 node_17500_288_143 node_2500_2016_143
theorem node_38500_1440_13 : Node 720719999 26847 Allowed 38500 1440 13 :=
  prune (by decide) (by decide)
theorem node_45500_15840_1 : Node 720719999 26847 Allowed 45500 15840 1 :=
  prune (by decide) (by decide)
theorem node_3500_205920_1 : Node 720719999 26847 Allowed 3500 205920 1 :=
  leaf (split_factor (a:=17) (b:=12113) (tiny (r:=17) (by decide) (by decide)) (tiny (r:=12113) (by decide) (by decide)))
theorem node_3500_15840_13 : Node 720719999 26847 Allowed 3500 15840 13 :=
  fork (r:=13) (m:=1) (a:=3500) (b:=15840) Spectrum.Records.prime_13 node_45500_15840_1 node_3500_205920_1
theorem node_3500_1440_143 : Node 720719999 26847 Allowed 3500 1440 143 :=
  fork (r:=11) (m:=13) (a:=3500) (b:=1440) Spectrum.Records.prime_11 node_38500_1440_13 node_3500_15840_13
theorem node_71500_10080_1 : Node 720719999 26847 Allowed 71500 10080 1 :=
  prune (by decide) (by decide)
theorem ord_17_131041_131040 : Order 17 131041 131040 := by
  have h0 := Residue.one 17 131041
  have h1 : Residue 17 131041 1 17 := h0.bit (t:=0) rfl
  have h3 : Residue 17 131041 3 4913 := h1.bit (t:=0) rfl
  have h7 : Residue 17 131041 7 49302 := h3.bit (t:=3131) rfl
  have h15 : Residue 17 131041 15 130815 := h7.bit (t:=315333) rfl
  have h31 : Residue 17 131041 31 82046 := h15.bit (t:=2220019) rfl
  have h63 : Residue 17 131041 63 13246 := h31.bit (t:=873286) rfl
  have h127 : Residue 17 131041 127 5530 := h63.bit (t:=22762) rfl
  have h255 : Residue 17 131041 255 35653 := h127.bit (t:=3967) rfl
  have h511 : Residue 17 131041 511 2848 := h255.bit (t:=164905) rfl
  have h1023 : Residue 17 131041 1023 33636 := h511.bit (t:=1052) rfl
  have h2047 : Residue 17 131041 2047 56698 := h1023.bit (t:=146774) rfl
  have h4095 : Residue 17 131041 4095 66869 := h2047.bit (t:=417039) rfl
  have h8190 : Residue 17 131041 8190 82159 := h4095.sq (t:=34122) rfl
  have h16380 : Residue 17 131041 16380 48330 := h8190.sq (t:=51511) rfl
  have h32760 : Residue 17 131041 32760 114116 := h16380.sq (t:=17824) rfl
  have h65520 : Residue 17 131041 65520 131040 := h32760.sq (t:=99376) rfl
  have h131040 : Residue 17 131041 131040 1 := h65520.sq (t:=131039) rfl
  have f2 : Tests 17 131041 131040 2 := Tests.leaf primeTwo.arith (t:=65520) rfl
    (h65520.miss (by decide) (by decide) (by decide))
  have h2 : Residue 17 131041 2 289 := h1.sq (t:=0) rfl
  have h5 : Residue 17 131041 5 109447 := h2.bit (t:=10) rfl
  have h10 : Residue 17 131041 10 56958 := h5.sq (t:=91411) rfl
  have h21 : Residue 17 131041 21 15195 := h10.bit (t:=420873) rfl
  have h42 : Residue 17 131041 42 124824 := h21.sq (t:=1761) rfl
  have h85 : Residue 17 131041 85 28939 := h42.bit (t:=2021333) rfl
  have h170 : Residue 17 131041 170 113731 := h85.sq (t:=6390) rfl
  have h341 : Residue 17 131041 341 118989 := h170.bit (t:=1678028) rfl
  have h682 : Residue 17 131041 682 57276 := h341.sq (t:=108045) rfl
  have h1365 : Residue 17 131041 1365 99007 := h682.bit (t:=425585) rfl
  have h2730 : Residue 17 131041 2730 126126 := h1365.sq (t:=74803) rfl
  have h5460 : Residue 17 131041 5460 45681 := h2730.sq (t:=121395) rfl
  have h10920 : Residue 17 131041 10920 56877 := h5460.sq (t:=15924) rfl
  have h21840 : Residue 17 131041 21840 115003 := h10920.sq (t:=24686) rfl
  have h43680 : Residue 17 131041 43680 115002 := h21840.sq (t:=100927) rfl
  have f3 : Tests 17 131041 131040 3 := Tests.leaf primeThree.arith (t:=43680) rfl
    (h43680.miss (by decide) (by decide) (by decide))
  have h6 : Residue 17 131041 6 26025 := h3.sq (t:=184) rfl
  have h12 : Residue 17 131041 12 80737 := h6.sq (t:=5168) rfl
  have h25 : Residue 17 131041 25 100551 := h12.bit (t:=845642) rfl
  have h51 : Residue 17 131041 51 75018 := h25.bit (t:=1311639) rfl
  have h102 : Residue 17 131041 102 13538 := h51.sq (t:=42946) rfl
  have h204 : Residue 17 131041 204 82126 := h102.sq (t:=1398) rfl
  have h409 : Residue 17 131041 409 124343 := h204.bit (t:=874989) rfl
  have h819 : Residue 17 131041 819 15848 := h409.bit (t:=2005785) rfl
  have h1638 : Residue 17 131041 1638 84548 := h819.sq (t:=1916) rfl
  have h3276 : Residue 17 131041 3276 77754 := h1638.sq (t:=54550) rfl
  have h6552 : Residue 17 131041 6552 107981 := h3276.sq (t:=46135) rfl
  have h13104 : Residue 17 131041 13104 130263 := h6552.sq (t:=88978) rfl
  have h26208 : Residue 17 131041 26208 81120 := h13104.sq (t:=129489) rfl
  have f5 : Tests 17 131041 131040 5 := Tests.leaf five_prime.arith (t:=26208) rfl
    (h26208.miss (by decide) (by decide) (by decide))
  have h4 : Residue 17 131041 4 83521 := h2.sq (t:=0) rfl
  have h9 : Residue 17 131041 9 95850 := h4.bit (t:=904967) rfl
  have h18 : Residue 17 131041 18 69031 := h9.sq (t:=70109) rfl
  have h36 : Residue 17 131041 36 104037 := h18.sq (t:=36364) rfl
  have h73 : Residue 17 131041 73 62631 := h36.bit (t:=1404162) rfl
  have h146 : Residue 17 131041 146 60867 := h73.sq (t:=29934) rfl
  have h292 : Residue 17 131041 292 537 := h146.sq (t:=28272) rfl
  have h585 : Residue 17 131041 585 53756 := h292.bit (t:=37) rfl
  have h1170 : Residue 17 131041 1170 122445 := h585.sq (t:=22051) rfl
  have h2340 : Residue 17 131041 2340 115133 := h1170.sq (t:=114412) rfl
  have h4680 : Residue 17 131041 4680 24293 := h2340.sq (t:=101156) rfl
  have h9360 : Residue 17 131041 9360 72226 := h4680.sq (t:=4503) rfl
  have h18720 : Residue 17 131041 18720 114948 := h9360.sq (t:=39808) rfl
  have f7 : Tests 17 131041 131040 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=18720) rfl
    (h18720.miss (by decide) (by decide) (by decide))
  have h19 : Residue 17 131041 19 125199 := h9.bit (t:=1191861) rfl
  have h39 : Residue 17 131041 39 73881 := h19.bit (t:=2033496) rfl
  have h78 : Residue 17 131041 78 20347 := h39.sq (t:=41654) rfl
  have h157 : Residue 17 131041 157 56925 := h78.bit (t:=53708) rfl
  have h315 : Residue 17 131041 315 74840 := h157.bit (t:=420385) rfl
  have h630 : Residue 17 131041 630 71178 := h315.sq (t:=42742) rfl
  have h1260 : Residue 17 131041 1260 542 := h630.sq (t:=38662) rfl
  have h2520 : Residue 17 131041 2520 31682 := h1260.sq (t:=2) rfl
  have h5040 : Residue 17 131041 5040 106105 := h2520.sq (t:=7659) rfl
  have h10080 : Residue 17 131041 10080 14551 := h5040.sq (t:=85914) rfl
  have f13 : Tests 17 131041 131040 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=10080) rfl
    (h10080.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h131040 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f3.pair f3).pair (f5.pair (f7.pair f13))))

theorem prime_131041 : Prime 131041 := lucas (a:=17) (k:=131040) (by decide) rfl ord_17_131041_131040

theorem test_5500_131041 : Case 720719999 Allowed 131041 5500 1 := by
  have h0 := Residue.one 131041 5501
  have h1 : Residue 131041 5501 1 4518 := h0.bit (t:=23) rfl
  have h2 : Residue 131041 5501 2 3614 := h1.sq (t:=3710) rfl
  have h5 : Residue 131041 5501 5 864 := h2.bit (t:=311129972) rfl
  have h10 : Residue 131041 5501 10 3861 := h5.sq (t:=135) rfl
  have h21 : Residue 131041 5501 21 2818 := h10.bit (t:=355111843) rfl
  have h42 : Residue 131041 5501 42 3181 := h21.sq (t:=1443) rfl
  have h85 : Residue 131041 5501 85 1107 := h42.bit (t:=241042094) rfl
  have h171 : Residue 131041 5501 171 3615 := h85.bit (t:=29191794) rfl
  have h343 : Residue 131041 5501 343 2049 := h171.bit (t:=311302176) rfl
  have h687 : Residue 131041 5501 687 3550 := h343.bit (t:=100011391) rfl
  have h1375 : Residue 131041 5501 1375 1 := h687.bit (t:=300207999) rfl
  have h2750 : Residue 131041 5501 2750 1 := h1375.sq (t:=0) rfl
  exact early (i:=2750) (by decide) (by decide) h2750

theorem node_5500_131040_1 : Node 720719999 26847 Allowed 5500 131040 1 :=
  leaf (major (b:=1) prime_131041 rfl test_5500_131041)
theorem node_5500_10080_13 : Node 720719999 26847 Allowed 5500 10080 13 :=
  fork (r:=13) (m:=1) (a:=5500) (b:=10080) Spectrum.Records.prime_13 node_71500_10080_1 node_5500_131040_1
theorem ord_69_110881_110880 : Order 69 110881 110880 := by
  have h0 := Residue.one 69 110881
  have h1 : Residue 69 110881 1 69 := h0.bit (t:=0) rfl
  have h3 : Residue 69 110881 3 106747 := h1.bit (t:=2) rfl
  have h6 : Residue 69 110881 6 14282 := h3.sq (t:=102767) rfl
  have h13 : Residue 69 110881 13 74945 := h6.bit (t:=126931) rfl
  have h27 : Residue 69 110881 27 30523 := h13.bit (t:=3495242) rfl
  have h54 : Residue 69 110881 54 31367 := h27.sq (t:=8402) rfl
  have h108 : Residue 69 110881 108 41576 := h54.sq (t:=8873) rfl
  have h216 : Residue 69 110881 216 39867 := h108.sq (t:=15589) rfl
  have h433 : Residue 69 110881 433 96610 := h216.bit (t:=989051) rfl
  have h866 : Residue 69 110881 866 83925 := h433.sq (t:=84175) rfl
  have h1732 : Residue 69 110881 1732 22743 := h866.sq (t:=63522) rfl
  have h3465 : Residue 69 110881 3465 17506 := h1732.bit (t:=321875) rfl
  have h6930 : Residue 69 110881 6930 95833 := h3465.sq (t:=2763) rfl
  have h13860 : Residue 69 110881 13860 23302 := h6930.sq (t:=82827) rfl
  have h27720 : Residue 69 110881 27720 109828 := h13860.sq (t:=4896) rfl
  have h55440 : Residue 69 110881 55440 110880 := h27720.sq (t:=108784) rfl
  have h110880 : Residue 69 110881 110880 1 := h55440.sq (t:=110879) rfl
  have f2 : Tests 69 110881 110880 2 := Tests.leaf primeTwo.arith (t:=55440) rfl
    (h55440.miss (by decide) (by decide) (by decide))
  have h2 : Residue 69 110881 2 4761 := h1.sq (t:=0) rfl
  have h4 : Residue 69 110881 4 47397 := h2.sq (t:=204) rfl
  have h9 : Residue 69 110881 9 57785 := h4.bit (t:=1397956) rfl
  have h18 : Residue 69 110881 18 35791 := h9.sq (t:=30114) rfl
  have h36 : Residue 69 110881 36 98369 := h18.sq (t:=11552) rfl
  have h72 : Residue 69 110881 72 97053 := h36.sq (t:=87268) rfl
  have h144 : Residue 69 110881 144 54740 := h72.sq (t:=84949) rfl
  have h288 : Residue 69 110881 288 19456 := h144.sq (t:=27024) rfl
  have h577 : Residue 69 110881 577 72986 := h288.bit (t:=235558) rfl
  have h1155 : Residue 69 110881 1155 107100 := h577.bit (t:=3314904) rfl
  have h2310 : Residue 69 110881 2310 103193 := h1155.sq (t:=103447) rfl
  have h4620 : Residue 69 110881 4620 5771 := h2310.sq (t:=96038) rfl
  have h9240 : Residue 69 110881 9240 40141 := h4620.sq (t:=300) rfl
  have h18480 : Residue 69 110881 18480 88070 := h9240.sq (t:=14531) rfl
  have h36960 : Residue 69 110881 36960 88069 := h18480.sq (t:=69951) rfl
  have f3 : Tests 69 110881 110880 3 := Tests.leaf primeThree.arith (t:=36960) rfl
    (h36960.miss (by decide) (by decide) (by decide))
  have h5 : Residue 69 110881 5 54844 := h2.bit (t:=14105) rfl
  have h10 : Residue 69 110881 10 106330 := h5.sq (t:=27126) rfl
  have h21 : Residue 69 110881 21 66141 := h10.bit (t:=7035639) rfl
  have h43 : Residue 69 110881 43 27585 := h21.bit (t:=2722284) rfl
  have h86 : Residue 69 110881 86 66803 := h43.sq (t:=6862) rfl
  have h173 : Residue 69 110881 173 23890 := h86.bit (t:=2777051) rfl
  have h346 : Residue 69 110881 346 27593 := h173.sq (t:=5147) rfl
  have h693 : Residue 69 110881 693 29267 := h346.bit (t:=473794) rfl
  have h1386 : Residue 69 110881 1386 1564 := h693.sq (t:=7725) rfl
  have h2772 : Residue 69 110881 2772 6714 := h1386.sq (t:=22) rfl
  have h5544 : Residue 69 110881 5544 60110 := h2772.sq (t:=406) rfl
  have h11088 : Residue 69 110881 11088 43834 := h5544.sq (t:=32586) rfl
  have h22176 : Residue 69 110881 22176 73588 := h11088.sq (t:=17328) rfl
  have f5 : Tests 69 110881 110880 5 := Tests.leaf five_prime.arith (t:=22176) rfl
    (h22176.miss (by decide) (by decide) (by decide))
  have h7 : Residue 69 110881 7 98410 := h3.bit (t:=7090931) rfl
  have h15 : Residue 69 110881 15 108968 := h7.bit (t:=6026572) rfl
  have h30 : Residue 69 110881 30 496 := h15.sq (t:=107088) rfl
  have h61 : Residue 69 110881 61 10311 := h30.bit (t:=153) rfl
  have h123 : Residue 69 110881 123 77670 := h61.bit (t:=66159) rfl
  have h247 : Residue 69 110881 247 17503 := h123.bit (t:=3754037) rfl
  have h495 : Residue 69 110881 495 30900 := h247.bit (t:=190641) rfl
  have h990 : Residue 69 110881 990 13709 := h495.sq (t:=8611) rfl
  have h1980 : Residue 69 110881 1980 104267 := h990.sq (t:=1694) rfl
  have h3960 : Residue 69 110881 3960 57882 := h1980.sq (t:=98047) rfl
  have h7920 : Residue 69 110881 7920 56509 := h3960.sq (t:=30215) rfl
  have h15840 : Residue 69 110881 15840 5162 := h7920.sq (t:=28799) rfl
  have f7 : Tests 69 110881 110880 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=15840) rfl
    (h15840.miss (by decide) (by decide) (by decide))
  have h19 : Residue 69 110881 19 30197 := h9.bit (t:=2077888) rfl
  have h39 : Residue 69 110881 39 54062 := h19.bit (t:=567439) rfl
  have h78 : Residue 69 110881 78 98446 := h39.sq (t:=26358) rfl
  have h157 : Residue 69 110881 157 3181 := h78.bit (t:=6030983) rfl
  have h315 : Residue 69 110881 315 87733 := h157.bit (t:=6296) rfl
  have h630 : Residue 69 110881 630 52912 := h315.sq (t:=69417) rfl
  have h1260 : Residue 69 110881 1260 45375 := h630.sq (t:=25249) rfl
  have h2520 : Residue 69 110881 2520 52217 := h1260.sq (t:=18568) rfl
  have h5040 : Residue 69 110881 5040 51299 := h2520.sq (t:=24590) rfl
  have h10080 : Residue 69 110881 10080 48628 := h5040.sq (t:=23733) rfl
  have f11 : Tests 69 110881 110880 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=10080) rfl
    (h10080.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h110880 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f3.pair f3).pair (f5.pair (f7.pair f11))))

theorem prime_110881 : Prime 110881 := lucas (a:=69) (k:=110880) (by decide) rfl ord_69_110881_110880

theorem test_6500_110881 : Case 720719999 Allowed 110881 6500 1 := by
  exact composite_q (nonprime (a:=3) (b:=2167) (by decide) (by decide) rfl)

theorem node_6500_110880_1 : Node 720719999 26847 Allowed 6500 110880 1 :=
  leaf (major (b:=1) prime_110881 rfl test_6500_110881)
theorem ord_2_523_522 : Order 2 523 522 := by
  have h0 := Residue.one 2 523
  have h1 : Residue 2 523 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 523 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 523 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 523 8 256 := h4.sq (t:=0) rfl
  have h16 : Residue 2 523 16 161 := h8.sq (t:=125) rfl
  have h32 : Residue 2 523 32 294 := h16.sq (t:=49) rfl
  have h65 : Residue 2 523 65 282 := h32.bit (t:=330) rfl
  have h130 : Residue 2 523 130 28 := h65.sq (t:=152) rfl
  have h261 : Residue 2 523 261 522 := h130.bit (t:=2) rfl
  have h522 : Residue 2 523 522 1 := h261.sq (t:=521) rfl
  have f2 : Tests 2 523 522 2 := Tests.leaf primeTwo.arith (t:=261) rfl
    (h261.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 523 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 523 10 501 := h5.sq (t:=1) rfl
  have h21 : Residue 2 523 21 445 := h10.bit (t:=959) rfl
  have h43 : Residue 2 523 43 139 := h21.bit (t:=757) rfl
  have h87 : Residue 2 523 87 463 := h43.bit (t:=73) rfl
  have h174 : Residue 2 523 174 462 := h87.sq (t:=409) rfl
  have f3 : Tests 2 523 522 3 := Tests.leaf primeThree.arith (t:=174) rfl
    (h174.miss (by decide) (by decide) (by decide))
  have h9 : Residue 2 523 9 512 := h4.bit (t:=0) rfl
  have h18 : Residue 2 523 18 121 := h9.sq (t:=501) rfl
  have f29 : Tests 2 523 522 29 := Tests.leaf Spectrum.Records.prime_29.arith (t:=18) rfl
    (h18.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h522 ((f2.pair f3).pair (f3.pair f29))

theorem prime_523 : Prime 523 := lucas (a:=2) (k:=522) (by decide) rfl ord_2_523_522

theorem ord_2_27197_27196 : Order 2 27197 27196 := by
  have h0 := Residue.one 2 27197
  have h1 : Residue 2 27197 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 27197 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 27197 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 27197 13 8192 := h6.bit (t:=0) rfl
  have h26 : Residue 2 27197 26 13865 := h13.sq (t:=2467) rfl
  have h53 : Residue 2 27197 53 19658 := h26.bit (t:=14136) rfl
  have h106 : Residue 2 27197 106 21988 := h53.sq (t:=14208) rfl
  have h212 : Residue 2 27197 212 18272 := h106.sq (t:=17776) rfl
  have h424 : Residue 2 27197 424 22809 := h212.sq (t:=12275) rfl
  have h849 : Residue 2 27197 849 25333 := h424.bit (t:=38257) rfl
  have h1699 : Residue 2 27197 1699 13757 := h849.bit (t:=47193) rfl
  have h3399 : Residue 2 27197 3399 9449 := h1699.bit (t:=13917) rfl
  have h6799 : Residue 2 27197 6799 18897 := h3399.bit (t:=6565) rfl
  have h13598 : Residue 2 27197 13598 27196 := h6799.sq (t:=13129) rfl
  have h27196 : Residue 2 27197 27196 1 := h13598.sq (t:=27195) rfl
  have f2 : Tests 2 27197 27196 2 := Tests.leaf primeTwo.arith (t:=13598) rfl
    (h13598.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 27197 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 27197 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 27197 8 256 := h4.sq (t:=0) rfl
  have h16 : Residue 2 27197 16 11142 := h8.sq (t:=2) rfl
  have h32 : Residue 2 27197 32 17056 := h16.sq (t:=4564) rfl
  have h65 : Residue 2 27197 65 16048 := h32.bit (t:=21392) rfl
  have h130 : Residue 2 27197 130 9911 := h65.sq (t:=9469) rfl
  have h261 : Residue 2 27197 261 11911 := h130.bit (t:=7223) rfl
  have h523 : Residue 2 27197 523 24738 := h261.bit (t:=10432) rfl
  have h1046 : Residue 2 27197 1046 8947 := h523.sq (t:=22501) rfl
  have h2092 : Residue 2 27197 2092 8038 := h1046.sq (t:=2943) rfl
  have f13 : Tests 2 27197 27196 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=2092) rfl
    (h2092.miss (by decide) (by decide) (by decide))
  have h52 : Residue 2 27197 52 9829 := h26.sq (t:=7068) rfl
  have f523 : Tests 2 27197 27196 523 := Tests.leaf prime_523.arith (t:=52) rfl
    (h52.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h27196 ((f2.pair f2).pair (f13.pair f523))

theorem prime_27197 : Prime 27197 := lucas (a:=2) (k:=27196) (by decide) rfl ord_2_27197_27196

theorem test_500_27197 : Case 720719999 Allowed 27197 500 53 := by
  exact lower_tail (by decide)

theorem node_500_1441440_1 : Node 720719999 26847 Allowed 500 1441440 1 :=
  leaf (split_factor (a:=27197) (b:=53) (major (b:=53) prime_27197 rfl test_500_27197) (tiny (r:=53) (by decide) (by decide)))
theorem node_500_110880_13 : Node 720719999 26847 Allowed 500 110880 13 :=
  fork (r:=13) (m:=1) (a:=500) (b:=110880) Spectrum.Records.prime_13 node_6500_110880_1 node_500_1441440_1
theorem node_500_10080_143 : Node 720719999 26847 Allowed 500 10080 143 :=
  fork (r:=11) (m:=13) (a:=500) (b:=10080) Spectrum.Records.prime_11 node_5500_10080_13 node_500_110880_13
theorem node_500_1440_1001 : Node 720719999 26847 Allowed 500 1440 1001 :=
  fork (r:=7) (m:=143) (a:=500) (b:=1440) Spectrum.Records.prime_7 node_3500_1440_143 node_500_10080_143
theorem node_500_288_5005 : Node 720719999 26847 Allowed 500 288 5005 :=
  fork (r:=5) (m:=1001) (a:=500) (b:=288) five_prime node_2500_288_1001 node_500_1440_1001
theorem node_100100_7200_1 : Node 720719999 26847 Allowed 100100 7200 1 :=
  prune (by decide) (by decide)
theorem ord_22_93601_93600 : Order 22 93601 93600 := by
  have h0 := Residue.one 22 93601
  have h1 : Residue 22 93601 1 22 := h0.bit (t:=0) rfl
  have h2 : Residue 22 93601 2 484 := h1.sq (t:=0) rfl
  have h5 : Residue 22 93601 5 5577 := h2.bit (t:=55) rfl
  have h11 : Residue 22 93601 11 41128 := h5.bit (t:=7310) rfl
  have h22 : Residue 22 93601 22 48713 := h11.sq (t:=18071) rfl
  have h45 : Residue 22 93601 45 18378 := h22.bit (t:=557740) rfl
  have h91 : Residue 22 93601 91 4063 := h45.bit (t:=79385) rfl
  have h182 : Residue 22 93601 182 34193 := h91.sq (t:=176) rfl
  have h365 : Residue 22 93601 365 86279 := h182.bit (t:=274799) rfl
  have h731 : Residue 22 93601 731 84448 := h365.bit (t:=1749654) rfl
  have h1462 : Residue 22 93601 1462 4514 := h731.sq (t:=76190) rfl
  have h2925 : Residue 22 93601 2925 21123 := h1462.bit (t:=4789) rfl
  have h5850 : Residue 22 93601 5850 78763 := h2925.sq (t:=4766) rfl
  have h11700 : Residue 22 93601 11700 16692 := h5850.sq (t:=66277) rfl
  have h23400 : Residue 22 93601 23400 66288 := h11700.sq (t:=2976) rfl
  have h46800 : Residue 22 93601 46800 93600 := h23400.sq (t:=46944) rfl
  have h93600 : Residue 22 93601 93600 1 := h46800.sq (t:=93599) rfl
  have f2 : Tests 22 93601 93600 2 := Tests.leaf primeTwo.arith (t:=46800) rfl
    (h46800.miss (by decide) (by decide) (by decide))
  have h3 : Residue 22 93601 3 10648 := h1.bit (t:=0) rfl
  have h7 : Residue 22 93601 7 78440 := h3.bit (t:=26648) rfl
  have h15 : Residue 22 93601 15 36237 := h7.bit (t:=1446163) rfl
  have h30 : Residue 22 93601 30 85341 := h15.sq (t:=14028) rfl
  have h60 : Residue 22 93601 60 86072 := h30.sq (t:=77809) rfl
  have h121 : Residue 22 93601 121 42379 := h60.bit (t:=1741269) rfl
  have h243 : Residue 22 93601 243 42775 := h121.bit (t:=422127) rfl
  have h487 : Residue 22 93601 487 22897 := h243.bit (t:=430053) rfl
  have h975 : Residue 22 93601 975 14173 := h487.bit (t:=123225) rfl
  have h1950 : Residue 22 93601 1950 6183 := h975.sq (t:=2146) rfl
  have h3900 : Residue 22 93601 3900 40281 := h1950.sq (t:=408) rfl
  have h7800 : Residue 22 93601 7800 79227 := h3900.sq (t:=17334) rfl
  have h15600 : Residue 22 93601 15600 34469 := h7800.sq (t:=67060) rfl
  have h31200 : Residue 22 93601 31200 34468 := h15600.sq (t:=12693) rfl
  have f3 : Tests 22 93601 93600 3 := Tests.leaf primeThree.arith (t:=31200) rfl
    (h31200.miss (by decide) (by decide) (by decide))
  have h4 : Residue 22 93601 4 47054 := h2.sq (t:=2) rfl
  have h9 : Residue 22 93601 9 56555 := h4.bit (t:=520397) rfl
  have h18 : Residue 22 93601 18 28254 := h9.sq (t:=34171) rfl
  have h36 : Residue 22 93601 36 59188 := h18.sq (t:=8528) rfl
  have h73 : Residue 22 93601 73 42971 := h36.bit (t:=823397) rfl
  have h146 : Residue 22 93601 146 39914 := h73.sq (t:=19727) rfl
  have h292 : Residue 22 93601 292 38376 := h146.sq (t:=17020) rfl
  have h585 : Residue 22 93601 585 76925 := h292.bit (t:=346147) rfl
  have h1170 : Residue 22 93601 1170 405 := h585.sq (t:=63220) rfl
  have h2340 : Residue 22 93601 2340 70424 := h1170.sq (t:=1) rfl
  have h4680 : Residue 22 93601 4680 90791 := h2340.sq (t:=52985) rfl
  have h9360 : Residue 22 93601 9360 33616 := h4680.sq (t:=88065) rfl
  have h18720 : Residue 22 93601 18720 84184 := h9360.sq (t:=12072) rfl
  have f5 : Tests 22 93601 93600 5 := Tests.leaf five_prime.arith (t:=18720) rfl
    (h18720.miss (by decide) (by decide) (by decide))
  have h14 : Residue 22 93601 14 65466 := h7.sq (t:=65734) rfl
  have h28 : Residue 22 93601 28 88169 := h14.sq (t:=45787) rfl
  have h56 : Residue 22 93601 56 22309 := h28.sq (t:=83052) rfl
  have h112 : Residue 22 93601 112 14964 := h56.sq (t:=5317) rfl
  have h225 : Residue 22 93601 225 47882 := h112.bit (t:=52630) rfl
  have h450 : Residue 22 93601 450 23030 := h225.sq (t:=24494) rfl
  have h900 : Residue 22 93601 900 37634 := h450.sq (t:=5666) rfl
  have h1800 : Residue 22 93601 1800 41225 := h900.sq (t:=15131) rfl
  have h3600 : Residue 22 93601 3600 80869 := h1800.sq (t:=18156) rfl
  have h7200 : Residue 22 93601 7200 80493 := h3600.sq (t:=69868) rfl
  have f13 : Tests 22 93601 93600 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=7200) rfl
    (h7200.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h93600 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f3.pair f3).pair (f5.pair (f5.pair f13))))

theorem prime_93601 : Prime 93601 := lucas (a:=22) (k:=93600) (by decide) rfl ord_22_93601_93600

theorem test_7700_93601 : Case 720719999 Allowed 93601 7700 1 := by
  exact composite_q (nonprime (a:=3) (b:=2567) (by decide) (by decide) rfl)

theorem node_7700_93600_1 : Node 720719999 26847 Allowed 7700 93600 1 :=
  leaf (major (b:=1) prime_93601 rfl test_7700_93601)
theorem node_7700_7200_13 : Node 720719999 26847 Allowed 7700 7200 13 :=
  fork (r:=13) (m:=1) (a:=7700) (b:=7200) Spectrum.Records.prime_13 node_100100_7200_1 node_7700_93600_1
theorem ord_13_79201_79200 : Order 13 79201 79200 := by
  have h0 := Residue.one 13 79201
  have h1 : Residue 13 79201 1 13 := h0.bit (t:=0) rfl
  have h2 : Residue 13 79201 2 169 := h1.sq (t:=0) rfl
  have h4 : Residue 13 79201 4 28561 := h2.sq (t:=0) rfl
  have h9 : Residue 13 79201 9 39880 := h4.bit (t:=133893) rfl
  have h19 : Residue 13 79201 19 45351 := h9.bit (t:=261049) rfl
  have h38 : Residue 13 79201 38 21633 := h19.sq (t:=25968) rfl
  have h77 : Residue 13 79201 77 2142 := h38.bit (t:=76815) rfl
  have h154 : Residue 13 79201 154 73707 := h77.sq (t:=57) rfl
  have h309 : Residue 13 79201 309 30714 := h154.bit (t:=891723) rfl
  have h618 : Residue 13 79201 618 65886 := h309.sq (t:=11910) rfl
  have h1237 : Residue 13 79201 1237 10825 := h618.bit (t:=712523) rfl
  have h2475 : Residue 13 79201 2475 75292 := h1237.bit (t:=19233) rfl
  have h4950 : Residue 13 79201 4950 73689 := h2475.sq (t:=71575) rfl
  have h9900 : Residue 13 79201 9900 48161 := h4950.sq (t:=68560) rfl
  have h19800 : Residue 13 79201 19800 1435 := h9900.sq (t:=29286) rfl
  have h39600 : Residue 13 79201 39600 79200 := h19800.sq (t:=25) rfl
  have h79200 : Residue 13 79201 79200 1 := h39600.sq (t:=79199) rfl
  have f2 : Tests 13 79201 79200 2 := Tests.leaf primeTwo.arith (t:=39600) rfl
    (h39600.miss (by decide) (by decide) (by decide))
  have h3 : Residue 13 79201 3 2197 := h1.bit (t:=0) rfl
  have h6 : Residue 13 79201 6 74749 := h3.sq (t:=60) rfl
  have h12 : Residue 13 79201 12 20054 := h6.sq (t:=70547) rfl
  have h25 : Residue 13 79201 25 59898 := h12.bit (t:=66010) rfl
  have h51 : Residue 13 79201 51 21558 := h25.bit (t:=588894) rfl
  have h103 : Residue 13 79201 103 25849 := h51.bit (t:=76283) rfl
  have h206 : Residue 13 79201 206 31165 := h103.sq (t:=8436) rfl
  have h412 : Residue 13 79201 412 15362 := h206.sq (t:=12263) rfl
  have h825 : Residue 13 79201 825 32837 := h412.bit (t:=38735) rfl
  have h1650 : Residue 13 79201 1650 26155 := h825.sq (t:=13614) rfl
  have h3300 : Residue 13 79201 3300 24988 := h1650.sq (t:=8637) rfl
  have h6600 : Residue 13 79201 6600 58661 := h3300.sq (t:=7883) rfl
  have h13200 : Residue 13 79201 13200 67074 := h6600.sq (t:=43447) rfl
  have h26400 : Residue 13 79201 26400 67073 := h13200.sq (t:=56803) rfl
  have f3 : Tests 13 79201 79200 3 := Tests.leaf primeThree.arith (t:=26400) rfl
    (h26400.miss (by decide) (by decide) (by decide))
  have h7 : Residue 13 79201 7 21325 := h3.bit (t:=792) rfl
  have h15 : Residue 13 79201 15 22882 := h7.bit (t:=74643) rfl
  have h30 : Residue 13 79201 30 67314 := h15.sq (t:=6610) rfl
  have h61 : Residue 13 79201 61 1204 := h30.bit (t:=743744) rfl
  have h123 : Residue 13 79201 123 74371 := h61.bit (t:=237) rfl
  have h247 : Residue 13 79201 247 15071 := h123.bit (t:=907862) rfl
  have h495 : Residue 13 79201 495 63052 := h247.bit (t:=37281) rfl
  have h990 : Residue 13 79201 990 60509 := h495.sq (t:=50195) rfl
  have h1980 : Residue 13 79201 1980 35253 := h990.sq (t:=46228) rfl
  have h3960 : Residue 13 79201 3960 31118 := h1980.sq (t:=15691) rfl
  have h7920 : Residue 13 79201 7920 18498 := h3960.sq (t:=12226) rfl
  have h15840 : Residue 13 79201 15840 27684 := h7920.sq (t:=4320) rfl
  have f5 : Tests 13 79201 79200 5 := Tests.leaf five_prime.arith (t:=15840) rfl
    (h15840.miss (by decide) (by decide) (by decide))
  have h14 : Residue 13 79201 14 62684 := h7.sq (t:=5741) rfl
  have h28 : Residue 13 79201 28 43045 := h14.sq (t:=49611) rfl
  have h56 : Residue 13 79201 56 43831 := h28.sq (t:=23394) rfl
  have h112 : Residue 13 79201 112 57105 := h56.sq (t:=24256) rfl
  have h225 : Residue 13 79201 225 22070 := h112.bit (t:=535255) rfl
  have h450 : Residue 13 79201 450 77951 := h225.sq (t:=6149) rfl
  have h900 : Residue 13 79201 900 57681 := h450.sq (t:=76720) rfl
  have h1800 : Residue 13 79201 1800 22153 := h900.sq (t:=42008) rfl
  have h3600 : Residue 13 79201 3600 26013 := h1800.sq (t:=6196) rfl
  have h7200 : Residue 13 79201 7200 62026 := h3600.sq (t:=8543) rfl
  have f11 : Tests 13 79201 79200 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=7200) rfl
    (h7200.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h79200 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f3.pair f3).pair (f5.pair (f5.pair f11))))

theorem prime_79201 : Prime 79201 := lucas (a:=13) (k:=79200) (by decide) rfl ord_13_79201_79200

theorem test_9100_79201 : Case 720719999 Allowed 79201 9100 1 := by
  exact composite_q (nonprime (a:=19) (b:=479) (by decide) (by decide) rfl)

theorem node_9100_79200_1 : Node 720719999 26847 Allowed 9100 79200 1 :=
  leaf (major (b:=1) prime_79201 rfl test_9100_79201)
theorem ord_7_1029601_1029600 : Order 7 1029601 1029600 := by
  have h0 := Residue.one 7 1029601
  have h1 : Residue 7 1029601 1 7 := h0.bit (t:=0) rfl
  have h3 : Residue 7 1029601 3 343 := h1.bit (t:=0) rfl
  have h7 : Residue 7 1029601 7 823543 := h3.bit (t:=0) rfl
  have h15 : Residue 7 1029601 15 256474 := h7.bit (t:=4611069) rfl
  have h31 : Residue 7 1029601 31 407118 := h15.bit (t:=447214) rfl
  have h62 : Residue 7 1029601 62 926545 := h31.sq (t:=160979) rfl
  have h125 : Residue 7 1029601 125 404146 := h62.bit (t:=5836629) rfl
  have h251 : Residue 7 1029601 251 1021146 := h125.bit (t:=1110466) rfl
  have h502 : Residue 7 1029601 502 444556 := h251.sq (t:=1012760) rfl
  have h1005 : Residue 7 1029601 1005 261115 := h502.bit (t:=1343637) rfl
  have h2010 : Residue 7 1029601 2010 865005 := h1005.sq (t:=66220) rfl
  have h4021 : Residue 7 1029601 4021 694322 := h2010.bit (t:=5087053) rfl
  have h8043 : Residue 7 1029601 8043 165026 := h4021.bit (t:=3277562) rfl
  have h16087 : Residue 7 1029601 16087 321178 := h8043.bit (t:=185154) rfl
  have h32175 : Residue 7 1029601 32175 173261 := h16087.bit (t:=701327) rfl
  have h64350 : Residue 7 1029601 64350 327365 := h32175.sq (t:=29156) rfl
  have h128700 : Residue 7 1029601 128700 793539 := h64350.sq (t:=104086) rfl
  have h257400 : Residue 7 1029601 257400 172921 := h128700.sq (t:=611600) rfl
  have h514800 : Residue 7 1029601 514800 1029600 := h257400.sq (t:=29041) rfl
  have h1029600 : Residue 7 1029601 1029600 1 := h514800.sq (t:=1029599) rfl
  have f2 : Tests 7 1029601 1029600 2 := Tests.leaf primeTwo.arith (t:=514800) rfl
    (h514800.miss (by decide) (by decide) (by decide))
  have h2 : Residue 7 1029601 2 49 := h1.sq (t:=0) rfl
  have h5 : Residue 7 1029601 5 16807 := h2.bit (t:=0) rfl
  have h10 : Residue 7 1029601 10 364575 := h5.sq (t:=274) rfl
  have h20 : Residue 7 1029601 20 648732 := h10.sq (t:=129093) rfl
  have h41 : Residue 7 1029601 41 853493 := h20.bit (t:=2861275) rfl
  have h83 : Residue 7 1029601 83 645192 := h41.bit (t:=4952551) rfl
  have h167 : Residue 7 1029601 167 221514 := h83.bit (t:=2830134) rfl
  have h335 : Residue 7 1029601 335 153368 := h167.bit (t:=333604) rfl
  have h670 : Residue 7 1029601 670 508579 := h335.sq (t:=22845) rfl
  have h1340 : Residue 7 1029601 1340 354425 := h670.sq (t:=251216) rfl
  have h2681 : Residue 7 1029601 2681 155936 := h1340.bit (t:=854039) rfl
  have h5362 : Residue 7 1029601 5362 978880 := h2681.sq (t:=23616) rfl
  have h10725 : Residue 7 1029601 10725 617397 := h5362.bit (t:=6514603) rfl
  have h21450 : Residue 7 1029601 21450 173389 := h10725.sq (t:=370220) rfl
  have h42900 : Residue 7 1029601 42900 425722 := h21450.sq (t:=29199) rfl
  have h85800 : Residue 7 1029601 85800 616456 := h42900.sq (t:=176028) rfl
  have h171600 : Residue 7 1029601 171600 507644 := h85800.sq (t:=369092) rfl
  have h343200 : Residue 7 1029601 343200 507643 := h171600.sq (t:=250293) rfl
  have f3 : Tests 7 1029601 1029600 3 := Tests.leaf primeThree.arith (t:=343200) rfl
    (h343200.miss (by decide) (by decide) (by decide))
  have h6 : Residue 7 1029601 6 117649 := h3.sq (t:=0) rfl
  have h12 : Residue 7 1029601 12 360958 := h6.sq (t:=13443) rfl
  have h25 : Residue 7 1029601 25 793735 := h12.bit (t:=885813) rfl
  have h50 : Residue 7 1029601 50 339123 := h25.sq (t:=611902) rfl
  have h100 : Residue 7 1029601 100 36631 := h50.sq (t:=111698) rfl
  have h201 : Residue 7 1029601 201 790805 := h100.bit (t:=9122) rfl
  have h402 : Residue 7 1029601 402 107832 := h201.sq (t:=607393) rfl
  have h804 : Residue 7 1029601 804 456131 := h402.sq (t:=11293) rfl
  have h1608 : Residue 7 1029601 1608 926288 := h804.sq (t:=202073) rfl
  have h3217 : Residue 7 1029601 3217 1005617 := h1608.bit (t:=5833391) rfl
  have h6435 : Residue 7 1029601 6435 885882 := h3217.bit (t:=6875341) rfl
  have h12870 : Residue 7 1029601 12870 325300 := h6435.sq (t:=762224) rfl
  have h25740 : Residue 7 1029601 25740 788023 := h12870.sq (t:=102777) rfl
  have h51480 : Residue 7 1029601 51480 86202 := h25740.sq (t:=603127) rfl
  have h102960 : Residue 7 1029601 102960 154387 := h51480.sq (t:=7217) rfl
  have h205920 : Residue 7 1029601 205920 82619 := h102960.sq (t:=23150) rfl
  have f5 : Tests 7 1029601 1029600 5 := Tests.leaf five_prime.arith (t:=205920) rfl
    (h205920.miss (by decide) (by decide) (by decide))
  have h11 : Residue 7 1029601 11 492823 := h5.bit (t:=1920) rfl
  have h22 : Residue 7 1029601 22 899838 := h11.sq (t:=235891) rfl
  have h45 : Residue 7 1029601 45 330703 := h22.bit (t:=5505005) rfl
  have h91 : Residue 7 1029601 91 762322 := h45.bit (t:=743541) rfl
  have h182 : Residue 7 1029601 182 228057 := h91.sq (t:=564427) rfl
  have h365 : Residue 7 1029601 365 993941 := h182.bit (t:=353602) rfl
  have h731 : Residue 7 1029601 731 548555 := h365.bit (t:=6716612) rfl
  have h1462 : Residue 7 1029601 1462 370164 := h731.sq (t:=292261) rfl
  have h2925 : Residue 7 1029601 2925 186298 := h1462.bit (t:=931574) rfl
  have h5850 : Residue 7 1029601 5850 124695 := h2925.sq (t:=33709) rfl
  have h11700 : Residue 7 1029601 11700 838324 := h5850.sq (t:=15101) rfl
  have h23400 : Residue 7 1029601 23400 19194 := h11700.sq (t:=682582) rfl
  have h46800 : Residue 7 1029601 46800 842079 := h23400.sq (t:=357) rfl
  have h93600 : Residue 7 1029601 93600 537531 := h46800.sq (t:=688710) rfl
  have f11 : Tests 7 1029601 1029600 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=93600) rfl
    (h93600.miss (by decide) (by decide) (by decide))
  have h4 : Residue 7 1029601 4 2401 := h2.sq (t:=0) rfl
  have h9 : Residue 7 1029601 9 199168 := h4.bit (t:=39) rfl
  have h19 : Residue 7 1029601 19 92676 := h9.bit (t:=269692) rfl
  have h38 : Residue 7 1029601 38 939035 := h19.sq (t:=8341) rfl
  have h77 : Residue 7 1029601 77 732328 := h38.bit (t:=5995047) rfl
  have h154 : Residue 7 1029601 154 582699 := h77.sq (t:=520885) rfl
  have h309 : Residue 7 1029601 309 917373 := h154.bit (t:=2308434) rfl
  have h618 : Residue 7 1029601 618 14951 := h309.sq (t:=817378) rfl
  have h1237 : Residue 7 1029601 1237 762888 := h618.bit (t:=1519) rfl
  have h2475 : Residue 7 1029601 2475 720549 := h1237.bit (t:=3956859) rfl
  have h4950 : Residue 7 1029601 4950 142737 := h2475.sq (t:=504264) rfl
  have h9900 : Residue 7 1029601 9900 106581 := h4950.sq (t:=19788) rfl
  have h19800 : Residue 7 1029601 19800 951329 := h9900.sq (t:=11032) rfl
  have h39600 : Residue 7 1029601 39600 380034 := h19800.sq (t:=879007) rfl
  have h79200 : Residue 7 1029601 79200 620083 := h39600.sq (t:=140273) rfl
  have f13 : Tests 7 1029601 1029600 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=79200) rfl
    (h79200.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1029600 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f3.pair f5)).pair (f5.pair (f11.pair f13))))

theorem prime_1029601 : Prime 1029601 := lucas (a:=7) (k:=1029600) (by decide) rfl ord_7_1029601_1029600

theorem test_700_1029601 : Case 720719999 Allowed 1029601 700 1 := by
  have h0 := Residue.one 1029601 701
  have h1 : Residue 1029601 701 1 533 := h0.bit (t:=1468) rfl
  have h2 : Residue 1029601 701 2 184 := h1.sq (t:=405) rfl
  have h5 : Residue 1029601 701 5 106 := h2.bit (t:=49726350) rfl
  have h10 : Residue 1029601 701 10 20 := h5.sq (t:=16) rfl
  have h21 : Residue 1029601 701 21 96 := h10.bit (t:=587504) rfl
  have h43 : Residue 1029601 701 43 221 := h21.bit (t:=13536095) rfl
  have h87 : Residue 1029601 701 87 618 := h43.bit (t:=71735723) rfl
  have h175 : Residue 1029601 701 175 700 := h87.bit (t:=560954824) rfl
  have h350 : Residue 1029601 701 350 1 := h175.sq (t:=699) rfl
  exact early (i:=350) (by decide) (by decide) h350

theorem node_700_1029600_1 : Node 720719999 26847 Allowed 700 1029600 1 :=
  leaf (major (b:=1) prime_1029601 rfl test_700_1029601)
theorem node_700_79200_13 : Node 720719999 26847 Allowed 700 79200 13 :=
  fork (r:=13) (m:=1) (a:=700) (b:=79200) Spectrum.Records.prime_13 node_9100_79200_1 node_700_1029600_1
theorem node_700_7200_143 : Node 720719999 26847 Allowed 700 7200 143 :=
  fork (r:=11) (m:=13) (a:=700) (b:=7200) Spectrum.Records.prime_11 node_7700_7200_13 node_700_79200_13
theorem node_14300_50400_1 : Node 720719999 26847 Allowed 14300 50400 1 :=
  leaf (split_factor (a:=13) (b:=3877) (tiny (r:=13) (by decide) (by decide)) (tiny (r:=3877) (by decide) (by decide)))
theorem node_1100_655200_1 : Node 720719999 26847 Allowed 1100 655200 1 :=
  leaf (split_factor (a:=1403) (b:=467) (tiny (r:=1403) (by decide) (by decide)) (tiny (r:=467) (by decide) (by decide)))
theorem node_1100_50400_13 : Node 720719999 26847 Allowed 1100 50400 13 :=
  fork (r:=13) (m:=1) (a:=1100) (b:=50400) Spectrum.Records.prime_13 node_14300_50400_1 node_1100_655200_1
theorem ord_2_1621_1620 : Order 2 1621 1620 := by
  have h0 := Residue.one 2 1621
  have h1 : Residue 2 1621 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 1621 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 1621 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 1621 12 854 := h6.sq (t:=2) rfl
  have h25 : Residue 2 1621 25 1353 := h12.bit (t:=899) rfl
  have h50 : Residue 2 1621 50 500 := h25.sq (t:=1129) rfl
  have h101 : Residue 2 1621 101 732 := h50.bit (t:=308) rfl
  have h202 : Residue 2 1621 202 894 := h101.sq (t:=330) rfl
  have h405 : Residue 2 1621 405 166 := h202.bit (t:=986) rfl
  have h810 : Residue 2 1621 810 1620 := h405.sq (t:=16) rfl
  have h1620 : Residue 2 1621 1620 1 := h810.sq (t:=1619) rfl
  have f2 : Tests 2 1621 1620 2 := Tests.leaf primeTwo.arith (t:=810) rfl
    (h810.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 1621 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 1621 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 1621 8 256 := h4.sq (t:=0) rfl
  have h16 : Residue 2 1621 16 696 := h8.sq (t:=40) rfl
  have h33 : Residue 2 1621 33 1095 := h16.bit (t:=597) rfl
  have h67 : Residue 2 1621 67 591 := h33.bit (t:=1479) rfl
  have h135 : Residue 2 1621 135 1532 := h67.bit (t:=430) rfl
  have h270 : Residue 2 1621 270 1437 := h135.sq (t:=1447) rfl
  have h540 : Residue 2 1621 540 1436 := h270.sq (t:=1273) rfl
  have f3 : Tests 2 1621 1620 3 := Tests.leaf primeThree.arith (t:=540) rfl
    (h540.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 1621 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 1621 10 1024 := h5.sq (t:=0) rfl
  have h20 : Residue 2 1621 20 1410 := h10.sq (t:=646) rfl
  have h40 : Residue 2 1621 40 754 := h20.sq (t:=1226) rfl
  have h81 : Residue 2 1621 81 711 := h40.bit (t:=701) rfl
  have h162 : Residue 2 1621 162 1390 := h81.sq (t:=311) rfl
  have h324 : Residue 2 1621 324 1489 := h162.sq (t:=1191) rfl
  have f5 : Tests 2 1621 1620 5 := Tests.leaf five_prime.arith (t:=324) rfl
    (h324.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1620 ((f2.pair (f2.pair f3)).pair ((f3.pair f3).pair (f3.pair f5)))

theorem prime_1621 : Prime 1621 := lucas (a:=2) (k:=1620) (by decide) rfl ord_2_1621_1620

theorem ord_13_29179_29178 : Order 13 29179 29178 := by
  have h0 := Residue.one 13 29179
  have h1 : Residue 13 29179 1 13 := h0.bit (t:=0) rfl
  have h3 : Residue 13 29179 3 2197 := h1.bit (t:=0) rfl
  have h7 : Residue 13 29179 7 13667 := h3.bit (t:=2150) rfl
  have h14 : Residue 13 29179 14 12110 := h7.sq (t:=6401) rfl
  have h28 : Residue 13 29179 28 27625 := h14.sq (t:=5025) rfl
  have h56 : Residue 13 29179 56 22238 := h28.sq (t:=26153) rfl
  have h113 : Residue 13 29179 113 9197 := h56.bit (t:=220325) rfl
  have h227 : Residue 13 29179 227 21081 := h113.bit (t:=37684) rfl
  have h455 : Residue 13 29179 455 15188 := h227.bit (t:=197995) rfl
  have h911 : Residue 13 29179 911 24463 := h455.bit (t:=102771) rfl
  have h1823 : Residue 13 29179 1823 22996 := h911.bit (t:=266619) rfl
  have h3647 : Residue 13 29179 3647 6629 := h1823.bit (t:=235601) rfl
  have h7294 : Residue 13 29179 7294 67 := h3647.sq (t:=1506) rfl
  have h14589 : Residue 13 29179 14589 29178 := h7294.bit (t:=1) rfl
  have h29178 : Residue 13 29179 29178 1 := h14589.sq (t:=29177) rfl
  have f2 : Tests 13 29179 29178 2 := Tests.leaf primeTwo.arith (t:=14589) rfl
    (h14589.miss (by decide) (by decide) (by decide))
  have h2 : Residue 13 29179 2 169 := h1.sq (t:=0) rfl
  have h4 : Residue 13 29179 4 28561 := h2.sq (t:=0) rfl
  have h9 : Residue 13 29179 9 4582 := h4.bit (t:=363429) rfl
  have h18 : Residue 13 29179 18 15023 := h9.sq (t:=719) rfl
  have h37 : Residue 13 29179 37 28427 := h18.bit (t:=100550) rfl
  have h75 : Residue 13 29179 75 27623 := h37.bit (t:=360026) rfl
  have h151 : Residue 13 29179 151 19806 := h75.bit (t:=339949) rfl
  have h303 : Residue 13 29179 303 24617 := h151.bit (t:=174769) rfl
  have h607 : Residue 13 29179 607 6284 := h303.bit (t:=269987) rfl
  have h1215 : Residue 13 29179 1215 6381 := h607.bit (t:=17593) rfl
  have h2431 : Residue 13 29179 2431 16033 := h1215.bit (t:=18140) rfl
  have h4863 : Residue 13 29179 4863 17182 := h2431.bit (t:=114525) rfl
  have h9726 : Residue 13 29179 9726 17181 := h4863.sq (t:=10117) rfl
  have f3 : Tests 13 29179 29178 3 := Tests.leaf primeThree.arith (t:=9726) rfl
    (h9726.miss (by decide) (by decide) (by decide))
  have f1621 : Tests 13 29179 29178 1621 := Tests.leaf prime_1621.arith (t:=18) rfl
    (h18.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h29178 ((f2.pair f3).pair (f3.pair f1621))

theorem prime_29179 : Prime 29179 := lucas (a:=13) (k:=29178) (by decide) rfl ord_13_29179_29178

theorem test_1300_29179 : Case 720719999 Allowed 29179 1300 19 := by
  exact lower_tail (by decide)

theorem node_1300_554400_1 : Node 720719999 26847 Allowed 1300 554400 1 :=
  leaf (split_factor (a:=29179) (b:=19) (major (b:=19) prime_29179 rfl test_1300_29179) (tiny (r:=19) (by decide) (by decide)))
theorem node_100_7207200_1 : Node 720719999 26847 Allowed 100 7207200 1 :=
  leaf (split_factor (a:=6001) (b:=1201) (tiny (r:=6001) (by decide) (by decide)) (tiny (r:=1201) (by decide) (by decide)))
theorem node_100_554400_13 : Node 720719999 26847 Allowed 100 554400 13 :=
  fork (r:=13) (m:=1) (a:=100) (b:=554400) Spectrum.Records.prime_13 node_1300_554400_1 node_100_7207200_1
theorem node_100_50400_143 : Node 720719999 26847 Allowed 100 50400 143 :=
  fork (r:=11) (m:=13) (a:=100) (b:=50400) Spectrum.Records.prime_11 node_1100_50400_13 node_100_554400_13
theorem node_100_7200_1001 : Node 720719999 26847 Allowed 100 7200 1001 :=
  fork (r:=7) (m:=143) (a:=100) (b:=7200) Spectrum.Records.prime_7 node_700_7200_143 node_100_50400_143
theorem node_100_1440_5005 : Node 720719999 26847 Allowed 100 1440 5005 :=
  fork (r:=5) (m:=1001) (a:=100) (b:=1440) five_prime node_500_1440_1001 node_100_7200_1001
theorem node_100_288_25025 : Node 720719999 26847 Allowed 100 288 25025 :=
  fork (r:=5) (m:=5005) (a:=100) (b:=288) five_prime node_500_288_5005 node_100_1440_5005
theorem node_20020_36000_1 : Node 720719999 26847 Allowed 20020 36000 1 :=
  leaf (split_factor (a:=259) (b:=139) (tiny (r:=259) (by decide) (by decide)) (tiny (r:=139) (by decide) (by decide)))
theorem ord_11_468001_468000 : Order 11 468001 468000 := by
  have h0 := Residue.one 11 468001
  have h1 : Residue 11 468001 1 11 := h0.bit (t:=0) rfl
  have h3 : Residue 11 468001 3 1331 := h1.bit (t:=0) rfl
  have h7 : Residue 11 468001 7 299130 := h3.bit (t:=41) rfl
  have h14 : Residue 11 468001 14 241707 := h7.sq (t:=191193) rfl
  have h28 : Residue 11 468001 28 305016 := h14.sq (t:=124833) rfl
  have h57 : Residue 11 468001 57 364107 := h28.bit (t:=2186709) rfl
  have h114 : Residue 11 468001 114 456173 := h57.sq (t:=283276) rfl
  have h228 : Residue 11 468001 228 437286 := h114.sq (t:=444643) rfl
  have h457 : Residue 11 468001 457 69301 := h228.bit (t:=4494455) rfl
  have h914 : Residue 11 468001 914 2339 := h457.sq (t:=10262) rfl
  have h1828 : Residue 11 468001 1828 322910 := h914.sq (t:=11) rfl
  have h3656 : Residue 11 468001 3656 245300 := h1828.sq (t:=222800) rfl
  have h7312 : Residue 11 468001 7312 265428 := h3656.sq (t:=128572) rfl
  have h14625 : Residue 11 468001 14625 39104 := h7312.bit (t:=1655920) rfl
  have h29250 : Residue 11 468001 29250 163549 := h14625.sq (t:=3267) rfl
  have h58500 : Residue 11 468001 58500 146247 := h29250.sq (t:=57154) rfl
  have h117000 : Residue 11 468001 117000 71308 := h58500.sq (t:=45701) rfl
  have h234000 : Residue 11 468001 234000 468000 := h117000.sq (t:=10864) rfl
  have h468000 : Residue 11 468001 468000 1 := h234000.sq (t:=467999) rfl
  have f2 : Tests 11 468001 468000 2 := Tests.leaf primeTwo.arith (t:=234000) rfl
    (h234000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 11 468001 2 121 := h1.sq (t:=0) rfl
  have h4 : Residue 11 468001 4 14641 := h2.sq (t:=0) rfl
  have h9 : Residue 11 468001 9 158653 := h4.bit (t:=5038) rfl
  have h19 : Residue 11 468001 19 234880 := h9.bit (t:=591619) rfl
  have h38 : Residue 11 468001 38 188519 := h19.sq (t:=117881) rfl
  have h76 : Residue 11 468001 76 353423 := h38.sq (t:=75938) rfl
  have h152 : Residue 11 468001 152 222033 := h76.sq (t:=266896) rfl
  have h304 : Residue 11 468001 304 363751 := h152.sq (t:=105338) rfl
  have h609 : Residue 11 468001 609 172055 := h304.bit (t:=3109956) rfl
  have h1218 : Residue 11 468001 1218 455772 := h609.sq (t:=63253) rfl
  have h2437 : Residue 11 468001 2437 9336 := h1218.bit (t:=4882488) rfl
  have h4875 : Residue 11 468001 4875 303808 := h2437.bit (t:=2048) rfl
  have h9750 : Residue 11 468001 9750 143644 := h4875.sq (t:=197220) rfl
  have h19500 : Residue 11 468001 19500 370648 := h9750.sq (t:=44088) rfl
  have h39000 : Residue 11 468001 39000 118358 := h19500.sq (t:=293546) rfl
  have h78000 : Residue 11 468001 78000 410232 := h39000.sq (t:=29932) rfl
  have h156000 : Residue 11 468001 156000 410231 := h78000.sq (t:=359593) rfl
  have f3 : Tests 11 468001 468000 3 := Tests.leaf primeThree.arith (t:=156000) rfl
    (h156000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 11 468001 5 161051 := h2.bit (t:=0) rfl
  have h11 : Residue 11 468001 11 8972 := h5.bit (t:=609639) rfl
  have h22 : Residue 11 468001 22 612 := h11.sq (t:=172) rfl
  have h45 : Residue 11 468001 45 375976 := h22.bit (t:=8) rfl
  have h91 : Residue 11 468001 91 411828 := h45.bit (t:=3322508) rfl
  have h182 : Residue 11 468001 182 143187 := h91.sq (t:=362397) rfl
  have h365 : Residue 11 468001 365 344764 := h182.bit (t:=481895) rfl
  have h731 : Residue 11 468001 731 26892 := h365.bit (t:=2793764) rfl
  have h1462 : Residue 11 468001 1462 118119 := h731.sq (t:=1545) rfl
  have h2925 : Residue 11 468001 2925 107838 := h1462.bit (t:=327933) rfl
  have h5850 : Residue 11 468001 5850 145396 := h2925.sq (t:=24848) rfl
  have h11700 : Residue 11 468001 11700 391646 := h5850.sq (t:=45170) rfl
  have h23400 : Residue 11 468001 23400 197568 := h11700.sq (t:=327748) rfl
  have h46800 : Residue 11 468001 46800 427221 := h23400.sq (t:=83403) rfl
  have h93600 : Residue 11 468001 93600 200847 := h46800.sq (t:=389994) rfl
  have f5 : Tests 11 468001 468000 5 := Tests.leaf five_prime.arith (t:=93600) rfl
    (h93600.miss (by decide) (by decide) (by decide))
  have h8 : Residue 11 468001 8 14423 := h4.sq (t:=458) rfl
  have h17 : Residue 11 468001 17 195330 := h8.bit (t:=4889) rfl
  have h35 : Residue 11 468001 35 301125 := h17.bit (t:=896775) rfl
  have h70 : Residue 11 468001 70 135873 := h35.sq (t:=193752) rfl
  have h140 : Residue 11 468001 140 236682 := h70.sq (t:=39447) rfl
  have h281 : Residue 11 468001 281 119696 := h140.bit (t:=1316668) rfl
  have h562 : Residue 11 468001 562 217803 := h281.sq (t:=30613) rfl
  have h1125 : Residue 11 468001 1125 371903 := h562.bit (t:=1114996) rfl
  have h2250 : Residue 11 468001 2250 229872 := h1125.sq (t:=295537) rfl
  have h4500 : Residue 11 468001 4500 79476 := h2250.sq (t:=112908) rfl
  have h9000 : Residue 11 468001 9000 293080 := h4500.sq (t:=13496) rfl
  have h18000 : Residue 11 468001 18000 386863 := h9000.sq (t:=183537) rfl
  have h36000 : Residue 11 468001 36000 4977 := h18000.sq (t:=319792) rfl
  have f13 : Tests 11 468001 468000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=36000) rfl
    (h36000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h468000 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f3.pair f5)).pair (f5.pair (f5.pair f13))))

theorem prime_468001 : Prime 468001 := lucas (a:=11) (k:=468000) (by decide) rfl ord_11_468001_468000

theorem test_1540_468001 : Case 720719999 Allowed 468001 1540 1 := by
  exact composite_q (nonprime (a:=23) (b:=67) (by decide) (by decide) rfl)

theorem node_1540_468000_1 : Node 720719999 26847 Allowed 1540 468000 1 :=
  leaf (major (b:=1) prime_468001 rfl test_1540_468001)
theorem node_1540_36000_13 : Node 720719999 26847 Allowed 1540 36000 13 :=
  fork (r:=13) (m:=1) (a:=1540) (b:=36000) Spectrum.Records.prime_13 node_20020_36000_1 node_1540_468000_1
theorem ord_13_396001_396000 : Order 13 396001 396000 := by
  have h0 := Residue.one 13 396001
  have h1 : Residue 13 396001 1 13 := h0.bit (t:=0) rfl
  have h3 : Residue 13 396001 3 2197 := h1.bit (t:=0) rfl
  have h6 : Residue 13 396001 6 74797 := h3.sq (t:=12) rfl
  have h12 : Residue 13 396001 12 285082 := h6.sq (t:=14127) rfl
  have h24 : Residue 13 396001 24 65493 := h12.sq (t:=205231) rfl
  have h48 : Residue 13 396001 48 246218 := h24.sq (t:=10831) rfl
  have h96 : Residue 13 396001 96 302436 := h48.sq (t:=153088) rfl
  have h193 : Residue 13 396001 193 196534 := h96.bit (t:=3002714) rfl
  have h386 : Residue 13 396001 386 71617 := h193.sq (t:=97539) rfl
  have h773 : Residue 13 396001 773 262582 := h386.bit (t:=168375) rfl
  have h1546 : Residue 13 396001 1546 384611 := h773.sq (t:=174113) rfl
  have h3093 : Residue 13 396001 3093 345042 := h1546.bit (t:=4856131) rfl
  have h6187 : Residue 13 396001 6187 362605 := h3093.bit (t:=3908327) rfl
  have h12375 : Residue 13 396001 12375 21995 := h6187.bit (t:=4316330) rfl
  have h24750 : Residue 13 396001 24750 262804 := h12375.sq (t:=1221) rfl
  have h49500 : Residue 13 396001 49500 200008 := h24750.sq (t:=174408) rfl
  have h99000 : Residue 13 396001 99000 367047 := h49500.sq (t:=101017) rfl
  have h198000 : Residue 13 396001 198000 396000 := h99000.sq (t:=340209) rfl
  have h396000 : Residue 13 396001 396000 1 := h198000.sq (t:=395999) rfl
  have f2 : Tests 13 396001 396000 2 := Tests.leaf primeTwo.arith (t:=198000) rfl
    (h198000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 13 396001 2 169 := h1.sq (t:=0) rfl
  have h4 : Residue 13 396001 4 28561 := h2.sq (t:=0) rfl
  have h8 : Residue 13 396001 8 364662 := h4.sq (t:=2059) rfl
  have h16 : Residue 13 396001 16 50441 := h8.sq (t:=335803) rfl
  have h32 : Residue 13 396001 32 384057 := h16.sq (t:=6424) rfl
  have h64 : Residue 13 396001 64 98776 := h32.sq (t:=372473) rfl
  have h128 : Residue 13 396001 128 25538 := h64.sq (t:=24638) rfl
  have h257 : Residue 13 396001 257 81362 := h128.bit (t:=21410) rfl
  have h515 : Residue 13 396001 515 118257 := h257.bit (t:=217315) rfl
  have h1031 : Residue 13 396001 1031 47544 := h515.bit (t:=459093) rfl
  have h2062 : Residue 13 396001 2062 58228 := h1031.sq (t:=5708) rfl
  have h4125 : Residue 13 396001 4125 4488 := h2062.bit (t:=111304) rfl
  have h8250 : Residue 13 396001 8250 342094 := h4125.sq (t:=50) rfl
  have h16500 : Residue 13 396001 16500 109311 := h8250.sq (t:=295525) rfl
  have h33000 : Residue 13 396001 33000 356548 := h16500.sq (t:=30173) rfl
  have h66000 : Residue 13 396001 66000 255279 := h33000.sq (t:=321025) rfl
  have h132000 : Residue 13 396001 132000 255278 := h66000.sq (t:=164563) rfl
  have f3 : Tests 13 396001 396000 3 := Tests.leaf primeThree.arith (t:=132000) rfl
    (h132000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 13 396001 9 384595 := h4.bit (t:=26778) rfl
  have h19 : Residue 13 396001 19 334598 := h9.bit (t:=4855727) rfl
  have h38 : Residue 13 396001 38 2888 := h19.sq (t:=282716) rfl
  have h77 : Residue 13 396001 77 318799 := h38.bit (t:=273) rfl
  have h154 : Residue 13 396001 154 333754 := h77.sq (t:=256647) rfl
  have h309 : Residue 13 396001 309 25918 := h154.bit (t:=3656790) rfl
  have h618 : Residue 13 396001 618 125028 := h309.sq (t:=1696) rfl
  have h1237 : Residue 13 396001 1237 177022 := h618.bit (t:=513170) rfl
  have h2475 : Residue 13 396001 2475 141562 := h1237.bit (t:=1028730) rfl
  have h4950 : Residue 13 396001 4950 169239 := h2475.sq (t:=50605) rfl
  have h9900 : Residue 13 396001 9900 274794 := h4950.sq (t:=72327) rfl
  have h19800 : Residue 13 396001 19800 291751 := h9900.sq (t:=190685) rfl
  have h39600 : Residue 13 396001 39600 211056 := h19800.sq (t:=214945) rfl
  have h79200 : Residue 13 396001 79200 66650 := h39600.sq (t:=112486) rfl
  have f5 : Tests 13 396001 396000 5 := Tests.leaf five_prime.arith (t:=79200) rfl
    (h79200.miss (by decide) (by decide) (by decide))
  have h17 : Residue 13 396001 17 259732 := h8.bit (t:=4365440) rfl
  have h35 : Residue 13 396001 35 291099 := h17.bit (t:=2214613) rfl
  have h70 : Residue 13 396001 70 353816 := h35.sq (t:=213985) rfl
  have h140 : Residue 13 396001 140 341732 := h70.sq (t:=316124) rfl
  have h281 : Residue 13 396001 281 52010 := h140.bit (t:=3833702) rfl
  have h562 : Residue 13 396001 562 353270 := h281.sq (t:=6830) rfl
  have h1125 : Residue 13 396001 1125 106751 := h562.bit (t:=4096949) rfl
  have h2250 : Residue 13 396001 2250 55224 := h1125.sq (t:=28777) rfl
  have h4500 : Residue 13 396001 4500 86475 := h2250.sq (t:=7701) rfl
  have h9000 : Residue 13 396001 9000 238742 := h4500.sq (t:=18883) rfl
  have h18000 : Residue 13 396001 18000 130631 := h9000.sq (t:=143933) rfl
  have h36000 : Residue 13 396001 36000 379070 := h18000.sq (t:=43091) rfl
  have f11 : Tests 13 396001 396000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=36000) rfl
    (h36000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h396000 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f3.pair f5)).pair (f5.pair (f5.pair f11))))

theorem prime_396001 : Prime 396001 := lucas (a:=13) (k:=396000) (by decide) rfl ord_13_396001_396000

theorem test_1820_396001 : Case 720719999 Allowed 396001 1820 1 := by
  exact composite_q (nonprime (a:=3) (b:=607) (by decide) (by decide) rfl)

theorem node_1820_396000_1 : Node 720719999 26847 Allowed 1820 396000 1 :=
  leaf (major (b:=1) prime_396001 rfl test_1820_396001)
theorem node_140_5148000_1 : Node 720719999 26847 Allowed 140 5148000 1 :=
  leaf (split_factor (a:=9881) (b:=521) (tiny (r:=9881) (by decide) (by decide)) (tiny (r:=521) (by decide) (by decide)))
theorem node_140_396000_13 : Node 720719999 26847 Allowed 140 396000 13 :=
  fork (r:=13) (m:=1) (a:=140) (b:=396000) Spectrum.Records.prime_13 node_1820_396000_1 node_140_5148000_1
theorem node_140_36000_143 : Node 720719999 26847 Allowed 140 36000 143 :=
  fork (r:=11) (m:=13) (a:=140) (b:=36000) Spectrum.Records.prime_11 node_1540_36000_13 node_140_396000_13
theorem test_2860_252001 : Case 720719999 Allowed 252001 2860 1 := by
  exact fun _ => ⟨4,by decide,rfl⟩

theorem node_2860_252000_1 : Node 720719999 26847 Allowed 2860 252000 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_252001 rfl test_2860_252001)
theorem ord_3_36809_36808 : Order 3 36809 36808 := by
  have h0 := Residue.one 3 36809
  have h1 : Residue 3 36809 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 36809 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 36809 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 36809 8 6561 := h4.sq (t:=0) rfl
  have h17 : Residue 3 36809 17 14191 := h8.bit (t:=3508) rfl
  have h35 : Residue 3 36809 35 7326 := h17.bit (t:=16413) rfl
  have h71 : Residue 3 36809 71 8262 := h35.bit (t:=4374) rfl
  have h143 : Residue 3 36809 143 13465 := h71.bit (t:=5563) rfl
  have h287 : Residue 3 36809 287 28891 := h143.bit (t:=14776) rfl
  have h575 : Residue 3 36809 575 26991 := h287.bit (t:=68028) rfl
  have h1150 : Residue 3 36809 1150 27162 := h575.sq (t:=19791) rfl
  have h2300 : Residue 3 36809 2300 11457 := h1150.sq (t:=20043) rfl
  have h4601 : Residue 3 36809 4601 5865 := h2300.bit (t:=10698) rfl
  have h9202 : Residue 3 36809 9202 18619 := h4601.sq (t:=934) rfl
  have h18404 : Residue 3 36809 18404 36808 := h9202.sq (t:=9417) rfl
  have h36808 : Residue 3 36809 36808 1 := h18404.sq (t:=36807) rfl
  have f2 : Tests 3 36809 36808 2 := Tests.leaf primeTwo.arith (t:=18404) rfl
    (h18404.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 36809 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 36809 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 36809 13 11536 := h6.bit (t:=43) rfl
  have h26 : Residue 3 36809 26 14761 := h13.sq (t:=3615) rfl
  have h53 : Residue 3 36809 53 7141 := h26.bit (t:=17758) rfl
  have h107 : Residue 3 36809 107 3439 := h53.bit (t:=4156) rfl
  have h214 : Residue 3 36809 214 11032 := h107.sq (t:=321) rfl
  have h428 : Residue 3 36809 428 14470 := h214.sq (t:=3306) rfl
  have h856 : Residue 3 36809 856 11308 := h428.sq (t:=5688) rfl
  have f43 : Tests 3 36809 36808 43 := Tests.leaf prime_43.arith (t:=856) rfl
    (h856.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 36809 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 36809 10 22240 := h5.sq (t:=1) rfl
  have h21 : Residue 3 36809 21 8392 := h10.bit (t:=40312) rfl
  have h43 : Residue 3 36809 43 30141 := h21.bit (t:=5739) rfl
  have h86 : Residue 3 36809 86 33761 := h43.sq (t:=24680) rfl
  have h172 : Residue 3 36809 172 14436 := h86.sq (t:=30965) rfl
  have h344 : Residue 3 36809 344 22347 := h172.sq (t:=5661) rfl
  have f107 : Tests 3 36809 36808 107 := Tests.leaf prime_107.arith (t:=344) rfl
    (h344.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h36808 ((f2.pair f2).pair (f2.pair (f43.pair f107)))

theorem prime_36809 : Prime 36809 := lucas (a:=3) (k:=36808) (by decide) rfl ord_3_36809_36808

theorem test_220_36809 : Case 720719999 Allowed 36809 220 89 := by
  exact lower_tail (by decide)

theorem node_220_3276000_1 : Node 720719999 26847 Allowed 220 3276000 1 :=
  leaf (split_factor (a:=36809) (b:=89) (major (b:=89) prime_36809 rfl test_220_36809) (tiny (r:=89) (by decide) (by decide)))
theorem node_220_252000_13 : Node 720719999 26847 Allowed 220 252000 13 :=
  fork (r:=13) (m:=1) (a:=220) (b:=252000) Spectrum.Records.prime_13 node_2860_252000_1 node_220_3276000_1
theorem node_260_2772000_1 : Node 720719999 26847 Allowed 260 2772000 1 :=
  leaf (split_factor (a:=233) (b:=11897) (tiny (r:=233) (by decide) (by decide)) (tiny (r:=11897) (by decide) (by decide)))
theorem ord_46_36036001_36036000 : Order 46 36036001 36036000 := by
  have h0 := Residue.one 46 36036001
  have h1 : Residue 46 36036001 1 46 := h0.bit (t:=0) rfl
  have h2 : Residue 46 36036001 2 2116 := h1.sq (t:=0) rfl
  have h4 : Residue 46 36036001 4 4477456 := h2.sq (t:=0) rfl
  have h8 : Residue 46 36036001 8 28119615 := h4.sq (t:=556321) rfl
  have h17 : Residue 46 36036001 17 30164547 := h8.bit (t:=1009345803) rfl
  have h34 : Residue 46 36036001 34 23609463 := h17.sq (t:=25249746) rfl
  have h68 : Residue 46 36036001 68 5808317 := h34.sq (t:=15468052) rfl
  have h137 : Residue 46 36036001 137 11321751 := h68.bit (t:=43064743) rfl
  have h274 : Residue 46 36036001 274 8168946 := h137.sq (t:=3557055) rfl
  have h549 : Residue 46 36036001 549 26839066 := h274.bit (t:=85183070) rfl
  have h1099 : Residue 46 36036001 1099 17031263 := h549.bit (t:=919509113) rfl
  have h2199 : Residue 46 36036001 2199 2682821 := h1099.bit (t:=370266953) rfl
  have h4398 : Residue 46 36036001 4398 22002310 := h2199.sq (t:=199731) rfl
  have h8797 : Residue 46 36036001 8797 2868249 := h4398.bit (t:=617956351) rfl
  have h17595 : Residue 46 36036001 17595 7362459 := h8797.bit (t:=10501587) rfl
  have h35191 : Residue 46 36036001 35191 7169552 := h17595.bit (t:=69193774) rfl
  have h70382 : Residue 46 36036001 70382 3334284 := h35191.sq (t:=1426420) rfl
  have h140765 : Residue 46 36036001 140765 16502738 := h70382.bit (t:=14191438) rfl
  have h281531 : Residue 46 36036001 281531 16078815 := h140765.bit (t:=347642809) rfl
  have h563062 : Residue 46 36036001 563062 2618058 := h281531.sq (t:=7174167) rfl
  have h1126125 : Residue 46 36036001 1126125 5573314 := h563062.bit (t:=8749430) rfl
  have h2252250 : Residue 46 36036001 2252250 21304630 := h1126125.sq (t:=861966) rfl
  have h4504500 : Residue 46 36036001 4504500 25053517 := h2252250.sq (t:=12595383) rfl
  have h9009000 : Residue 46 36036001 9009000 9015188 := h4504500.sq (t:=17418101) rfl
  have h18018000 : Residue 46 36036001 18018000 36036000 := h9009000.sq (t:=2255344) rfl
  have h36036000 : Residue 46 36036001 36036000 1 := h18018000.sq (t:=36035999) rfl
  have f2 : Tests 46 36036001 36036000 2 := Tests.leaf primeTwo.arith (t:=18018000) rfl
    (h18018000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 46 36036001 5 25782971 := h2.bit (t:=5) rfl
  have h11 : Residue 46 36036001 11 8461687 := h5.bit (t:=848568999) rfl
  have h22 : Residue 46 36036001 22 283063 := h11.sq (t:=1986906) rfl
  have h45 : Residue 46 36036001 45 8304295 := h22.bit (t:=102279) rfl
  have h91 : Residue 46 36036001 91 27189946 := h45.bit (t:=88029204) rfl
  have h183 : Residue 46 36036001 183 25465496 := h91.bit (t:=943708640) rfl
  have h366 : Residue 46 36036001 366 8914360 := h183.sq (t:=17995656) rfl
  have h733 : Residue 46 36036001 733 16643390 := h366.bit (t:=101438210) rfl
  have h1466 : Residue 46 36036001 1466 33341276 := h733.sq (t:=7686824) rfl
  have h2932 : Residue 46 36036001 2932 336117 := h1466.sq (t:=30848059) rfl
  have h5865 : Residue 46 36036001 5865 9557482 := h2932.bit (t:=144212) rfl
  have h11730 : Residue 46 36036001 11730 1441485 := h5865.sq (t:=2534839) rfl
  have h23460 : Residue 46 36036001 23460 7151564 := h11730.sq (t:=57661) rfl
  have h46921 : Residue 46 36036001 46921 901929 := h23460.bit (t:=65286487) rfl
  have h93843 : Residue 46 36036001 93843 821483 := h46921.bit (t:=1038403) rfl
  have h187687 : Residue 46 36036001 187687 30489868 := h93843.bit (t:=861426) rfl
  have h375375 : Residue 46 36036001 375375 14789038 := h187687.bit (t:=1186676466) rfl
  have h750750 : Residue 46 36036001 750750 1756079 := h375375.sq (t:=6069365) rfl
  have h1501500 : Residue 46 36036001 1501500 32668666 := h750750.sq (t:=85575) rfl
  have h3003000 : Residue 46 36036001 3003000 1071569 := h1501500.sq (t:=29615987) rfl
  have h6006000 : Residue 46 36036001 6006000 8985897 := h3003000.sq (t:=31864) rfl
  have h12012000 : Residue 46 36036001 12012000 8985896 := h6006000.sq (t:=2240713) rfl
  have f3 : Tests 46 36036001 36036000 3 := Tests.leaf primeThree.arith (t:=12012000) rfl
    (h12012000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 46 36036001 3 97336 := h1.bit (t:=0) rfl
  have h6 : Residue 46 36036001 6 32864634 := h3.sq (t:=262) rfl
  have h13 : Residue 46 36036001 13 31073196 := h6.bit (t:=1378728780) rfl
  have h27 : Residue 46 36036001 27 14017648 := h13.bit (t:=1232517488) rfl
  have h54 : Residue 46 36036001 54 15863178 := h27.sq (t:=5452726) rfl
  have h109 : Residue 46 36036001 109 23818161 := h54.bit (t:=321219303) rfl
  have h219 : Residue 46 36036001 219 31451094 := h109.bit (t:=724165272) rfl
  have h439 : Residue 46 36036001 439 25252047 := h219.bit (t:=1262678409) rfl
  have h879 : Residue 46 36036001 879 9544330 := h439.bit (t:=813981284) rfl
  have h1759 : Residue 46 36036001 1759 8023496 := h879.bit (t:=116281904) rfl
  have h3519 : Residue 46 36036001 3519 32700070 := h1759.bit (t:=82176666) rfl
  have h7038 : Residue 46 36036001 7038 14023947 := h3519.sq (t:=29672953) rfl
  have h14076 : Residue 46 36036001 14076 1393181 := h7038.sq (t:=5457628) rfl
  have h28153 : Residue 46 36036001 28153 10621377 := h14076.bit (t:=2477629) rfl
  have h56306 : Residue 46 36036001 56306 29329548 := h28153.sq (t:=3130581) rfl
  have h112612 : Residue 46 36036001 112612 15029110 := h56306.sq (t:=23871194) rfl
  have h225225 : Residue 46 36036001 225225 17063971 := h112612.bit (t:=288328629) rfl
  have h450450 : Residue 46 36036001 450450 2000613 := h225225.sq (t:=8080228) rfl
  have h900900 : Residue 46 36036001 900900 5816701 := h450450.sq (t:=111068) rfl
  have h1801800 : Residue 46 36036001 1801800 25400507 := h900900.sq (t:=938894) rfl
  have h3603600 : Residue 46 36036001 3603600 4761127 := h1801800.sq (t:=17903922) rfl
  have h7207200 : Residue 46 36036001 7207200 28025083 := h3603600.sq (t:=629046) rfl
  have f5 : Tests 46 36036001 36036000 5 := Tests.leaf five_prime.arith (t:=7207200) rfl
    (h7207200.miss (by decide) (by decide) (by decide))
  have h9 : Residue 46 36036001 9 32242255 := h4.bit (t:=25590801) rfl
  have h19 : Residue 46 36036001 19 8423681 := h9.bit (t:=1327003469) rfl
  have h39 : Residue 46 36036001 39 25018519 := h19.bit (t:=90578487) rfl
  have h78 : Residue 46 36036001 78 18627890 := h39.sq (t:=17369471) rfl
  have h157 : Residue 46 36036001 157 19540858 := h78.bit (t:=442943742) rfl
  have h314 : Residue 46 36036001 314 25147952 := h157.sq (t:=10596212) rfl
  have h628 : Residue 46 36036001 628 32592647 := h314.sq (t:=17549657) rfl
  have h1256 : Residue 46 36036001 1256 13612293 := h628.sq (t:=29478316) rfl
  have h2513 : Residue 46 36036001 2513 23832369 := h1256.bit (t:=236528685) rfl
  have h5027 : Residue 46 36036001 5027 4401918 := h2513.bit (t:=725029488) rfl
  have h10054 : Residue 46 36036001 10054 17015 := h5027.sq (t:=537709) rfl
  have h20109 : Residue 46 36036001 20109 20185981 := h10054.bit (t:=369) rfl
  have h40218 : Residue 46 36036001 40218 26900952 := h20109.sq (t:=11307409) rfl
  have h80437 : Residue 46 36036001 80437 19587541 := h40218.bit (t:=923754443) rfl
  have h160875 : Residue 46 36036001 160875 32589846 := h80437.bit (t:=489757480) rfl
  have h321750 : Residue 46 36036001 321750 31866467 := h160875.sq (t:=29473249) rfl
  have h643500 : Residue 46 36036001 643500 21670722 := h321750.sq (t:=28179367) rfl
  have h1287000 : Residue 46 36036001 1287000 35977312 := h643500.sq (t:=13031972) rfl
  have h2574000 : Residue 46 36036001 2574000 20978626 := h1287000.sq (t:=35918718) rfl
  have h5148000 : Residue 46 36036001 5148000 5567013 := h2574000.sq (t:=12212863) rfl
  have f7 : Tests 46 36036001 36036000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=5148000) rfl
    (h5148000.miss (by decide) (by decide) (by decide))
  have h12 : Residue 46 36036001 12 28877592 := h6.sq (t:=29972364) rfl
  have h24 : Residue 46 36036001 24 22385292 := h12.sq (t:=23141172) rfl
  have h49 : Residue 46 36036001 49 25497716 := h24.bit (t:=639656428) rfl
  have h99 : Residue 46 36036001 99 25213930 := h49.bit (t:=829896246) rfl
  have h199 : Residue 46 36036001 199 22063609 := h99.bit (t:=811525791) rfl
  have h399 : Residue 46 36036001 399 3868094 := h199.bit (t:=621404432) rfl
  have h799 : Residue 46 36036001 799 20427252 := h399.bit (t:=19099204) rfl
  have h1599 : Residue 46 36036001 1599 27048162 := h799.bit (t:=532649022) rfl
  have h3199 : Residue 46 36036001 3199 26679001 := h1599.bit (t:=933892223) rfl
  have h6398 : Residue 46 36036001 6398 20610390 := h3199.sq (t:=19751611) rfl
  have h12796 : Residue 46 36036001 12796 12376217 := h6398.sq (t:=11787883) rfl
  have h25593 : Residue 46 36036001 25593 33779446 := h12796.bit (t:=195522648) rfl
  have h51187 : Residue 46 36036001 51187 35209155 := h25593.bit (t:=1456552981) rfl
  have h102375 : Residue 46 36036001 102375 3686225 := h51187.bit (t:=1582458925) rfl
  have h204750 : Residue 46 36036001 204750 15709551 := h102375.sq (t:=377074) rfl
  have h409500 : Residue 46 36036001 409500 34365173 := h204750.sq (t:=6848428) rfl
  have h819000 : Residue 46 36036001 819000 29280116 := h409500.sq (t:=32771813) rfl
  have h1638000 : Residue 46 36036001 1638000 8490659 := h819000.sq (t:=23790797) rfl
  have h3276000 : Residue 46 36036001 3276000 8993746 := h1638000.sq (t:=2000535) rfl
  have f11 : Tests 46 36036001 36036000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=3276000) rfl
    (h3276000.miss (by decide) (by decide) (by decide))
  have h10 : Residue 46 36036001 10 5667689 := h5.sq (t:=18447152) rfl
  have h21 : Residue 46 36036001 21 22724502 := h10.bit (t:=41004664) rfl
  have h42 : Residue 46 36036001 42 33761808 := h21.sq (t:=14330196) rfl
  have h84 : Residue 46 36036001 84 30901728 := h42.sq (t:=31631136) rfl
  have h169 : Residue 46 36036001 169 31846793 := h84.bit (t:=1218952471) rfl
  have h338 : Residue 46 36036001 338 3252266 := h169.sq (t:=28144583) rfl
  have h676 : Residue 46 36036001 676 19193238 := h338.sq (t:=293518) rfl
  have h1353 : Residue 46 36036001 1353 19647606 := h676.bit (t:=470238018) rfl
  have h2707 : Residue 46 36036001 2707 6347097 := h1353.bit (t:=492765759) rfl
  have h5414 : Residue 46 36036001 5414 21837482 := h2707.sq (t:=1117927) rfl
  have h10828 : Residue 46 36036001 10828 11671013 := h5414.sq (t:=13233311) rfl
  have h21656 : Residue 46 36036001 21656 28230268 := h10828.sq (t:=3779901) rfl
  have h43312 : Residue 46 36036001 43312 13392495 := h21656.sq (t:=22115329) rfl
  have h86625 : Residue 46 36036001 86625 34103264 := h43312.bit (t:=228951886) rfl
  have h173250 : Residue 46 36036001 173250 16483510 := h86625.sq (t:=32274186) rfl
  have h346500 : Residue 46 36036001 346500 23744249 := h173250.sq (t:=7539851) rfl
  have h693000 : Residue 46 36036001 693000 34844832 := h346500.sq (t:=15645169) rfl
  have h1386000 : Residue 46 36036001 1386000 2083187 := h693000.sq (t:=33693037) rfl
  have h2772000 : Residue 46 36036001 2772000 32656544 := h1386000.sq (t:=120425) rfl
  have f13 : Tests 46 36036001 36036000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=2772000) rfl
    (h2772000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h36036000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f3))).pair ((f3.pair (f5.pair f5)).pair ((f5.pair f7).pair (f11.pair f13))))

theorem prime_36036001 : Prime 36036001 := lucas (a:=46) (k:=36036000) (by decide) rfl ord_46_36036001_36036000

theorem test_20_36036001 : Case 720719999 Allowed 36036001 20 1 := by
  exact composite_q (nonprime (a:=3) (b:=7) (by decide) (by decide) rfl)

theorem node_20_36036000_1 : Node 720719999 26847 Allowed 20 36036000 1 :=
  leaf (major (b:=1) prime_36036001 rfl test_20_36036001)
theorem node_20_2772000_13 : Node 720719999 26847 Allowed 20 2772000 13 :=
  fork (r:=13) (m:=1) (a:=20) (b:=2772000) Spectrum.Records.prime_13 node_260_2772000_1 node_20_36036000_1
theorem node_20_252000_143 : Node 720719999 26847 Allowed 20 252000 143 :=
  fork (r:=11) (m:=13) (a:=20) (b:=252000) Spectrum.Records.prime_11 node_220_252000_13 node_20_2772000_13
theorem node_20_36000_1001 : Node 720719999 26847 Allowed 20 36000 1001 :=
  fork (r:=7) (m:=143) (a:=20) (b:=36000) Spectrum.Records.prime_7 node_140_36000_143 node_20_252000_143
theorem node_20_7200_5005 : Node 720719999 26847 Allowed 20 7200 5005 :=
  fork (r:=5) (m:=1001) (a:=20) (b:=7200) five_prime node_100_7200_1001 node_20_36000_1001
theorem node_20_1440_25025 : Node 720719999 26847 Allowed 20 1440 25025 :=
  fork (r:=5) (m:=5005) (a:=20) (b:=1440) five_prime node_100_1440_5005 node_20_7200_5005
theorem node_20_288_125125 : Node 720719999 26847 Allowed 20 288 125125 :=
  fork (r:=5) (m:=25025) (a:=20) (b:=288) five_prime node_100_288_25025 node_20_1440_25025
theorem ord_7_180001_180000 : Order 7 180001 180000 := by
  have h0 := Residue.one 7 180001
  have h1 : Residue 7 180001 1 7 := h0.bit (t:=0) rfl
  have h2 : Residue 7 180001 2 49 := h1.sq (t:=0) rfl
  have h5 : Residue 7 180001 5 16807 := h2.bit (t:=0) rfl
  have h10 : Residue 7 180001 10 53680 := h5.sq (t:=1569) rfl
  have h21 : Residue 7 180001 21 64741 := h10.bit (t:=112059) rfl
  have h43 : Residue 7 180001 43 156570 := h21.bit (t:=162997) rfl
  have h87 : Residue 7 180001 87 60977 := h43.bit (t:=953323) rfl
  have h175 : Residue 7 180001 175 117108 := h87.bit (t:=144595) rfl
  have h351 : Residue 7 180001 351 52318 := h175.bit (t:=533330) rfl
  have h703 : Residue 7 180001 703 5423 := h351.bit (t:=106445) rfl
  have h1406 : Residue 7 180001 1406 68766 := h703.sq (t:=163) rfl
  have h2812 : Residue 7 180001 2812 136486 := h1406.sq (t:=26270) rfl
  have h5625 : Residue 7 180001 5625 152938 := h2812.bit (t:=724434) rfl
  have h11250 : Residue 7 180001 11250 161901 := h5625.sq (t:=129943) rfl
  have h22500 : Residue 7 180001 22500 8180 := h11250.sq (t:=145621) rfl
  have h45000 : Residue 7 180001 45000 132029 := h22500.sq (t:=371) rfl
  have h90000 : Residue 7 180001 90000 180000 := h45000.sq (t:=96841) rfl
  have h180000 : Residue 7 180001 180000 1 := h90000.sq (t:=179999) rfl
  have f2 : Tests 7 180001 180000 2 := Tests.leaf primeTwo.arith (t:=90000) rfl
    (h90000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 7 180001 3 343 := h1.bit (t:=0) rfl
  have h7 : Residue 7 180001 7 103539 := h3.bit (t:=4) rfl
  have h14 : Residue 7 180001 14 4964 := h7.sq (t:=59557) rfl
  have h29 : Residue 7 180001 29 48114 := h14.bit (t:=958) rfl
  have h58 : Residue 7 180001 58 144136 := h29.sq (t:=12860) rfl
  have h117 : Residue 7 180001 117 77553 := h58.bit (t:=807919) rfl
  have h234 : Residue 7 180001 234 94396 := h117.sq (t:=33413) rfl
  have h468 : Residue 7 180001 468 15313 := h234.sq (t:=49503) rfl
  have h937 : Residue 7 180001 937 166665 := h468.bit (t:=9118) rfl
  have h1875 : Residue 7 180001 1875 55356 := h937.bit (t:=1080219) rfl
  have h3750 : Residue 7 180001 3750 129713 := h1875.sq (t:=17023) rfl
  have h7500 : Residue 7 180001 7500 48895 := h3750.sq (t:=93474) rfl
  have h15000 : Residue 7 180001 15000 127744 := h7500.sq (t:=13281) rfl
  have h30000 : Residue 7 180001 30000 178879 := h15000.sq (t:=90657) rfl
  have h60000 : Residue 7 180001 60000 178878 := h30000.sq (t:=177763) rfl
  have f3 : Tests 7 180001 180000 3 := Tests.leaf primeThree.arith (t:=60000) rfl
    (h60000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 7 180001 4 2401 := h2.sq (t:=0) rfl
  have h8 : Residue 7 180001 8 4769 := h4.sq (t:=32) rfl
  have h17 : Residue 7 180001 17 82643 := h8.bit (t:=884) rfl
  have h35 : Residue 7 180001 35 72539 := h17.bit (t:=265604) rfl
  have h70 : Residue 7 180001 70 117289 := h35.sq (t:=29232) rfl
  have h140 : Residue 7 180001 140 133096 := h70.sq (t:=76425) rfl
  have h281 : Residue 7 180001 281 27617 := h140.bit (t:=688895) rfl
  have h562 : Residue 7 180001 562 34452 := h281.sq (t:=4237) rfl
  have h1125 : Residue 7 180001 1125 95970 := h562.bit (t:=46158) rfl
  have h2250 : Residue 7 180001 2250 129733 := h1125.sq (t:=51167) rfl
  have h4500 : Residue 7 180001 4500 17786 := h2250.sq (t:=93503) rfl
  have h9000 : Residue 7 180001 9000 80039 := h4500.sq (t:=1757) rfl
  have h18000 : Residue 7 180001 18000 5931 := h9000.sq (t:=35590) rfl
  have h36000 : Residue 7 180001 36000 76566 := h18000.sq (t:=195) rfl
  have f5 : Tests 7 180001 180000 5 := Tests.leaf five_prime.arith (t:=36000) rfl
    (h36000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h180000 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f3.pair f5)).pair (f5.pair (f5.pair f5))))

theorem prime_180001 : Prime 180001 := lucas (a:=7) (k:=180000) (by decide) rfl ord_7_180001_180000

theorem test_4004_180001 : Case 720719999 Allowed 180001 4004 1 := by
  exact composite_q (nonprime (a:=3) (b:=1335) (by decide) (by decide) rfl)

theorem node_4004_180000_1 : Node 720719999 26847 Allowed 4004 180000 1 :=
  leaf (major (b:=1) prime_180001 rfl test_4004_180001)
theorem ord_7_2340001_2340000 : Order 7 2340001 2340000 := by
  have h0 := Residue.one 7 2340001
  have h1 : Residue 7 2340001 1 7 := h0.bit (t:=0) rfl
  have h2 : Residue 7 2340001 2 49 := h1.sq (t:=0) rfl
  have h4 : Residue 7 2340001 4 2401 := h2.sq (t:=0) rfl
  have h8 : Residue 7 2340001 8 1084799 := h4.sq (t:=2) rfl
  have h17 : Residue 7 2340001 17 192500 := h8.bit (t:=3520307) rfl
  have h35 : Residue 7 2340001 35 2299149 := h17.bit (t:=110851) rfl
  have h71 : Residue 7 2340001 71 916336 := h35.bit (t:=15813071) rfl
  have h142 : Residue 7 2340001 142 2086063 := h71.sq (t:=358833) rfl
  have h285 : Residue 7 2340001 285 682006 := h142.bit (t:=13017777) rfl
  have h571 : Residue 7 2340001 571 1096832 := h285.bit (t:=1391420) rfl
  have h1142 : Residue 7 2340001 1142 1462105 := h571.sq (t:=514119) rfl
  have h2285 : Residue 7 2340001 2285 2302197 := h1142.bit (t:=6394978) rfl
  have h4570 : Residue 7 2340001 4570 1741806 := h2285.sq (t:=2265003) rfl
  have h9140 : Residue 7 2340001 9140 1965104 := h4570.sq (t:=1296532) rfl
  have h18281 : Residue 7 2340001 18281 1963822 := h9140.bit (t:=11551890) rfl
  have h36562 : Residue 7 2340001 36562 1419567 := h18281.sq (t:=1648117) rfl
  have h73125 : Residue 7 2340001 73125 344138 := h36562.bit (t:=6028285) rfl
  have h146250 : Residue 7 2340001 146250 1172433 := h73125.sq (t:=50611) rfl
  have h292500 : Residue 7 2340001 292500 652054 := h146250.sq (t:=587435) rfl
  have h585000 : Residue 7 2340001 585000 917218 := h292500.sq (t:=181698) rfl
  have h1170000 : Residue 7 2340001 1170000 2340000 := h585000.sq (t:=359524) rfl
  have h2340000 : Residue 7 2340001 2340000 1 := h1170000.sq (t:=2339999) rfl
  have f2 : Tests 7 2340001 2340000 2 := Tests.leaf primeTwo.arith (t:=1170000) rfl
    (h1170000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 7 2340001 5 16807 := h2.bit (t:=0) rfl
  have h11 : Residue 7 2340001 11 25898 := h5.bit (t:=845) rfl
  have h23 : Residue 7 2340001 23 902822 := h11.bit (t:=2006) rfl
  have h47 : Residue 7 2340001 47 207493 := h23.bit (t:=2438295) rfl
  have h95 : Residue 7 2340001 95 6551 := h47.bit (t:=128792) rfl
  have h190 : Residue 7 2340001 190 795583 := h95.sq (t:=18) rfl
  have h380 : Residue 7 2340001 380 759397 := h190.sq (t:=270492) rfl
  have h761 : Residue 7 2340001 761 1760142 := h380.bit (t:=1725121) rfl
  have h1523 : Residue 7 2340001 1523 313332 := h761.bit (t:=9267816) rfl
  have h3046 : Residue 7 2340001 3046 2200269 := h1523.sq (t:=41955) rfl
  have h6093 : Residue 7 2340001 6093 444360 := h3046.bit (t:=14482167) rfl
  have h12187 : Residue 7 2340001 12187 1216521 := h6093.bit (t:=590679) rfl
  have h24375 : Residue 7 2340001 24375 516968 := h12187.bit (t:=4427119) rfl
  have h48750 : Residue 7 2340001 48750 2058813 := h24375.sq (t:=114211) rfl
  have h97500 : Residue 7 2340001 97500 397555 := h48750.sq (t:=1811414) rfl
  have h195000 : Residue 7 2340001 195000 1630483 := h97500.sq (t:=67542) rfl
  have h390000 : Residue 7 2340001 390000 2017190 := h195000.sq (t:=1136099) rfl
  have h780000 : Residue 7 2340001 780000 2017189 := h390000.sq (t:=1738911) rfl
  have f3 : Tests 7 2340001 2340000 3 := Tests.leaf primeThree.arith (t:=780000) rfl
    (h780000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 7 2340001 3 343 := h1.bit (t:=0) rfl
  have h7 : Residue 7 2340001 7 823543 := h3.bit (t:=0) rfl
  have h14 : Residue 7 2340001 14 1863011 := h7.sq (t:=289838) rfl
  have h28 : Residue 7 2340001 28 1162870 := h14.sq (t:=1483251) rfl
  have h57 : Residue 7 2340001 57 813060 := h28.bit (t:=4045240) rfl
  have h114 : Residue 7 2340001 114 2241094 := h57.sq (t:=282506) rfl
  have h228 : Residue 7 2340001 228 1390469 := h114.sq (t:=2146367) rfl
  have h457 : Residue 7 2340001 457 1936043 := h228.bit (t:=5783684) rfl
  have h914 : Residue 7 2340001 914 2096029 := h457.sq (t:=1601820) rfl
  have h1828 : Residue 7 2340001 1828 2071348 := h914.sq (t:=1877493) rfl
  have h3656 : Residue 7 2340001 3656 1783566 := h1828.sq (t:=1833538) rfl
  have h7312 : Residue 7 2340001 7312 336909 := h3656.sq (t:=1359447) rfl
  have h14625 : Residue 7 2340001 14625 1700415 := h7312.bit (t:=339552) rfl
  have h29250 : Residue 7 2340001 29250 636580 := h14625.sq (t:=1235645) rfl
  have h58500 : Residue 7 2340001 58500 2083224 := h29250.sq (t:=173176) rfl
  have h117000 : Residue 7 2340001 117000 219552 := h58500.sq (t:=1854624) rfl
  have h234000 : Residue 7 2340001 234000 1400105 := h117000.sq (t:=20599) rfl
  have h468000 : Residue 7 2340001 468000 293293 := h234000.sq (t:=837732) rfl
  have f5 : Tests 7 2340001 2340000 5 := Tests.leaf five_prime.arith (t:=468000) rfl
    (h468000.miss (by decide) (by decide) (by decide))
  have h10 : Residue 7 2340001 10 1675129 := h5.sq (t:=120) rfl
  have h21 : Residue 7 2340001 21 1212303 := h10.bit (t:=8394184) rfl
  have h43 : Residue 7 2340001 43 1070191 := h21.bit (t:=4396472) rfl
  have h87 : Residue 7 2340001 87 2109232 := h43.bit (t:=3426135) rfl
  have h175 : Residue 7 2340001 175 1780220 := h87.bit (t:=13308548) rfl
  have h351 : Residue 7 2340001 351 1538342 := h175.bit (t:=9480458) rfl
  have h703 : Residue 7 2340001 703 1963490 := h351.bit (t:=7079258) rfl
  have h1406 : Residue 7 2340001 1406 932540 := h703.sq (t:=1647560) rfl
  have h2812 : Residue 7 2340001 2812 2239964 := h1406.sq (t:=371636) rfl
  have h5625 : Residue 7 2340001 5625 1539647 := h2812.bit (t:=15009425) rfl
  have h11250 : Residue 7 2340001 11250 611570 := h5625.sq (t:=1013039) rfl
  have h22500 : Residue 7 2340001 22500 1465064 := h11250.sq (t:=159836) rfl
  have h45000 : Residue 7 2340001 45000 2146827 := h22500.sq (t:=917269) rfl
  have h90000 : Residue 7 2340001 90000 198329 := h45000.sq (t:=1969600) rfl
  have h180000 : Residue 7 2340001 180000 1315432 := h90000.sq (t:=16809) rfl
  have f13 : Tests 7 2340001 2340000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=180000) rfl
    (h180000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h2340000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f3))).pair ((f3.pair (f5.pair f5)).pair (f5.pair (f5.pair f13))))

theorem prime_2340001 : Prime 2340001 := lucas (a:=7) (k:=2340000) (by decide) rfl ord_7_2340001_2340000

theorem test_308_2340001 : Case 720719999 Allowed 2340001 308 1 := by
  exact composite_q (nonprime (a:=3) (b:=103) (by decide) (by decide) rfl)

theorem node_308_2340000_1 : Node 720719999 26847 Allowed 308 2340000 1 :=
  leaf (major (b:=1) prime_2340001 rfl test_308_2340001)
theorem node_308_180000_13 : Node 720719999 26847 Allowed 308 180000 13 :=
  fork (r:=13) (m:=1) (a:=308) (b:=180000) Spectrum.Records.prime_13 node_4004_180000_1 node_308_2340000_1
theorem node_364_1980000_1 : Node 720719999 26847 Allowed 364 1980000 1 :=
  leaf (split_factor (a:=713) (b:=2777) (tiny (r:=713) (by decide) (by decide)) (tiny (r:=2777) (by decide) (by decide)))
theorem node_28_25740000_1 : Node 720719999 26847 Allowed 28 25740000 1 :=
  leaf (split_factor (a:=4627) (b:=5563) (tiny (r:=4627) (by decide) (by decide)) (tiny (r:=5563) (by decide) (by decide)))
theorem node_28_1980000_13 : Node 720719999 26847 Allowed 28 1980000 13 :=
  fork (r:=13) (m:=1) (a:=28) (b:=1980000) Spectrum.Records.prime_13 node_364_1980000_1 node_28_25740000_1
theorem node_28_180000_143 : Node 720719999 26847 Allowed 28 180000 143 :=
  fork (r:=11) (m:=13) (a:=28) (b:=180000) Spectrum.Records.prime_11 node_308_180000_13 node_28_1980000_13
theorem node_572_1260000_1 : Node 720719999 26847 Allowed 572 1260000 1 :=
  leaf (split_factor (a:=967) (b:=1303) (tiny (r:=967) (by decide) (by decide)) (tiny (r:=1303) (by decide) (by decide)))
theorem node_44_16380000_1 : Node 720719999 26847 Allowed 44 16380000 1 :=
  leaf (split_factor (a:=4169) (b:=3929) (tiny (r:=4169) (by decide) (by decide)) (tiny (r:=3929) (by decide) (by decide)))
theorem node_44_1260000_13 : Node 720719999 26847 Allowed 44 1260000 13 :=
  fork (r:=13) (m:=1) (a:=44) (b:=1260000) Spectrum.Records.prime_13 node_572_1260000_1 node_44_16380000_1
theorem ord_17_13860001_13860000 : Order 17 13860001 13860000 := by
  have h0 := Residue.one 17 13860001
  have h1 : Residue 17 13860001 1 17 := h0.bit (t:=0) rfl
  have h3 : Residue 17 13860001 3 4913 := h1.bit (t:=0) rfl
  have h6 : Residue 17 13860001 6 10277568 := h3.sq (t:=1) rfl
  have h13 : Residue 17 13860001 13 1809969 := h6.bit (t:=129558639) rfl
  have h26 : Residue 17 13860001 26 10224599 := h13.sq (t:=236362) rfl
  have h52 : Residue 17 13860001 52 13048059 := h26.sq (t:=7542742) rfl
  have h105 : Residue 17 13860001 105 8404585 := h52.bit (t:=208822592) rfl
  have h211 : Residue 17 13860001 211 12017873 := h105.bit (t:=86639952) rfl
  have h422 : Residue 17 13860001 422 8363548 := h211.sq (t:=10420581) rfl
  have h845 : Residue 17 13860001 845 165222 := h422.bit (t:=85795946) rfl
  have h1691 : Residue 17 13860001 1691 10704346 := h845.bit (t:=33482) rfl
  have h3383 : Residue 17 13860001 3383 8529235 := h1691.bit (t:=140541937) rfl
  have h6767 : Residue 17 13860001 6767 11399868 := h3383.bit (t:=89228957) rfl
  have h13535 : Residue 17 13860001 13535 6857314 := h6767.bit (t:=159398894) rfl
  have h27070 : Residue 17 13860001 27070 13061902 := h13535.sq (t:=3392694) rfl
  have h54140 : Residue 17 13860001 54140 11807845 := h27070.sq (t:=12309759) rfl
  have h108281 : Residue 17 13860001 108281 1116283 := h54140.bit (t:=171012142) rfl
  have h216562 : Residue 17 13860001 216562 4346184 := h108281.sq (t:=89905) rfl
  have h433125 : Residue 17 13860001 433125 3522841 := h216562.bit (t:=23168711) rfl
  have h866250 : Residue 17 13860001 866250 11355870 := h433125.sq (t:=895411) rfl
  have h1732500 : Residue 17 13860001 1732500 5672732 := h866250.sq (t:=9304168) rfl
  have h3465000 : Residue 17 13860001 3465000 1362043 := h1732500.sq (t:=2321781) rfl
  have h6930000 : Residue 17 13860001 6930000 13860000 := h3465000.sq (t:=133849) rfl
  have h13860000 : Residue 17 13860001 13860000 1 := h6930000.sq (t:=13859999) rfl
  have f2 : Tests 17 13860001 13860000 2 := Tests.leaf primeTwo.arith (t:=6930000) rfl
    (h6930000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 17 13860001 2 289 := h1.sq (t:=0) rfl
  have h4 : Residue 17 13860001 4 83521 := h2.sq (t:=0) rfl
  have h8 : Residue 17 13860001 8 4176938 := h4.sq (t:=503) rfl
  have h17 : Residue 17 13860001 17 13249943 := h8.bit (t:=21399405) rfl
  have h35 : Residue 17 13860001 35 6560702 := h17.bit (t:=215334531) rfl
  have h70 : Residue 17 13860001 70 9367263 := h35.sq (t:=3105541) rfl
  have h140 : Residue 17 13860001 140 1060317 := h70.sq (t:=6330852) rfl
  have h281 : Residue 17 13860001 281 3789336 := h140.bit (t:=1378977) rfl
  have h563 : Residue 17 13860001 563 5043102 := h281.bit (t:=17612130) rfl
  have h1127 : Residue 17 13860001 1127 2606143 := h563.bit (t:=31194725) rfl
  have h2255 : Residue 17 13860001 2255 6068921 := h1127.bit (t:=8330712) rfl
  have h4511 : Residue 17 13860001 4511 10916009 := h2255.bit (t:=45176088) rfl
  have h9023 : Residue 17 13860001 9023 10382461 := h4511.bit (t:=146154916) rfl
  have h18046 : Residue 17 13860001 18046 3919069 := h9023.sq (t:=7777452) rfl
  have h36093 : Residue 17 13860001 36093 11436214 := h18046.bit (t:=18838723) rfl
  have h72187 : Residue 17 13860001 72187 3177600 := h36093.bit (t:=160416932) rfl
  have h144375 : Residue 17 13860001 144375 9935340 := h72187.bit (t:=12384660) rfl
  have h288750 : Residue 17 13860001 288750 12213597 := h144375.sq (t:=7122003) rfl
  have h577500 : Residue 17 13860001 577500 4155643 := h288750.sq (t:=10762766) rfl
  have h1155000 : Residue 17 13860001 1155000 1537463 := h577500.sq (t:=1245986) rfl
  have h2310000 : Residue 17 13860001 2310000 10885822 := h1155000.sq (t:=170547) rfl
  have h4620000 : Residue 17 13860001 4620000 10885821 := h2310000.sq (t:=8549863) rfl
  have f3 : Tests 17 13860001 13860000 3 := Tests.leaf primeThree.arith (t:=4620000) rfl
    (h4620000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 17 13860001 5 1419857 := h2.bit (t:=0) rfl
  have h10 : Residue 17 13860001 10 1314995 := h5.sq (t:=145454) rfl
  have h21 : Residue 17 13860001 21 10569459 := h10.bit (t:=2120966) rfl
  have h42 : Residue 17 13860001 42 12112548 := h21.sq (t:=8060133) rfl
  have h84 : Residue 17 13860001 84 12006893 := h42.sq (t:=10585411) rfl
  have h169 : Residue 17 13860001 169 13382301 := h84.bit (t:=176826332) rfl
  have h338 : Residue 17 13860001 338 6233536 := h169.sq (t:=12921065) rfl
  have h676 : Residue 17 13860001 676 879763 := h338.sq (t:=2803533) rfl
  have h1353 : Residue 17 13860001 1353 9025544 := h676.bit (t:=949329) rfl
  have h2707 : Residue 17 13860001 2707 12515512 := h1353.bit (t:=99915400) rfl
  have h5414 : Residue 17 13860001 5414 1620699 := h2707.sq (t:=11301445) rfl
  have h10828 : Residue 17 13860001 10828 1019087 := h5414.sq (t:=189514) rfl
  have h21656 : Residue 17 13860001 21656 8438639 := h10828.sq (t:=74930) rfl
  have h43312 : Residue 17 13860001 43312 8174470 := h21656.sq (t:=5137851) rfl
  have h86625 : Residue 17 13860001 86625 11314750 := h43312.bit (t:=81960550) rfl
  have h173250 : Residue 17 13860001 173250 13445592 := h86625.sq (t:=9236908) rfl
  have h346500 : Residue 17 13860001 346500 9406891 := h173250.sq (t:=13043573) rfl
  have h693000 : Residue 17 13860001 693000 6101351 := h346500.sq (t:=6384530) rfl
  have h1386000 : Residue 17 13860001 1386000 4359308 := h693000.sq (t:=2685893) rfl
  have h2772000 : Residue 17 13860001 2772000 7987756 := h1386000.sq (t:=1371108) rfl
  have f5 : Tests 17 13860001 13860000 5 := Tests.leaf five_prime.arith (t:=2772000) rfl
    (h2772000.miss (by decide) (by decide) (by decide))
  have h7 : Residue 17 13860001 7 8398644 := h3.bit (t:=29) rfl
  have h15 : Residue 17 13860001 15 10261004 := h7.bit (t:=86517508) rfl
  have h30 : Residue 17 13860001 30 12491466 := h15.sq (t:=7596550) rfl
  have h60 : Residue 17 13860001 60 13831097 := h30.sq (t:=11258059) rfl
  have h120 : Residue 17 13860001 120 3841156 := h60.sq (t:=13802253) rfl
  have h241 : Residue 17 13860001 241 7200589 := h120.bit (t:=18097123) rfl
  have h483 : Residue 17 13860001 483 7462843 := h241.bit (t:=63594814) rfl
  have h966 : Residue 17 13860001 966 9404322 := h483.sq (t:=4018327) rfl
  have h1933 : Residue 17 13860001 1933 2296885 := h966.bit (t:=108477743) rfl
  have h3867 : Residue 17 13860001 3867 2363933 := h1933.bit (t:=6470892) rfl
  have h7734 : Residue 17 13860001 7734 7005302 := h3867.sq (t:=403187) rfl
  have h15468 : Residue 17 13860001 15468 11970494 := h7734.sq (t:=3540710) rfl
  have h30937 : Residue 17 13860001 30937 12352756 := h15468.bit (t:=175755856) rfl
  have h61875 : Residue 17 13860001 61875 7363962 := h30937.bit (t:=187160150) rfl
  have h123750 : Residue 17 13860001 123750 3284895 := h61875.sq (t:=3912549) rfl
  have h247500 : Residue 17 13860001 247500 11562488 := h123750.sq (t:=778537) rfl
  have h495000 : Residue 17 13860001 495000 12324321 := h247500.sq (t:=9645823) rfl
  have h990000 : Residue 17 13860001 990000 6172248 := h495000.sq (t:=10958793) rfl
  have h1980000 : Residue 17 13860001 1980000 7124829 := h990000.sq (t:=2748675) rfl
  have f7 : Tests 17 13860001 13860000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=1980000) rfl
    (h1980000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 17 13860001 9 1707941 := h4.bit (t:=8556) rfl
  have h19 : Residue 17 13860001 19 3873251 := h9.bit (t:=3577926) rfl
  have h38 : Residue 17 13860001 38 8226601 := h19.sq (t:=1082400) rfl
  have h76 : Residue 17 13860001 76 6710304 := h38.sq (t:=4882897) rfl
  have h153 : Residue 17 13860001 153 2001707 := h76.bit (t:=55229365) rfl
  have h307 : Residue 17 13860001 307 240850 := h153.bit (t:=4914583) rfl
  have h615 : Residue 17 13860001 615 9211350 := h307.bit (t:=71150) rfl
  have h1230 : Residue 17 13860001 1230 10820642 := h615.sq (t:=6121858) rfl
  have h2460 : Residue 17 13860001 2460 12464381 := h1230.sq (t:=8447783) rfl
  have h4921 : Residue 17 13860001 4921 4685779 := h2460.bit (t:=190557958) rfl
  have h9843 : Residue 17 13860001 9843 7295497 := h4921.bit (t:=26930800) rfl
  have h19687 : Residue 17 13860001 19687 12266857 := h9843.bit (t:=65282296) rfl
  have h39375 : Residue 17 13860001 39375 227393 := h19687.bit (t:=184566240) rfl
  have h78750 : Residue 17 13860001 78750 9772719 := h39375.sq (t:=3730) rfl
  have h157500 : Residue 17 13860001 157500 13002195 := h78750.sq (t:=6890766) rfl
  have h315000 : Residue 17 13860001 315000 3680546 := h157500.sq (t:=12197479) rfl
  have h630000 : Residue 17 13860001 630000 380741 := h315000.sq (t:=977375) rfl
  have h1260000 : Residue 17 13860001 1260000 1958622 := h630000.sq (t:=10459) rfl
  have f11 : Tests 17 13860001 13860000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=1260000) rfl
    (h1260000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h13860000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f3))).pair ((f3.pair (f5.pair f5)).pair ((f5.pair f5).pair (f7.pair f11))))

theorem prime_13860001 : Prime 13860001 := lucas (a:=17) (k:=13860000) (by decide) rfl ord_17_13860001_13860000

theorem test_52_13860001 : Case 720719999 Allowed 13860001 52 1 := by
  have h0 := Residue.one 13860001 53
  have h1 : Residue 13860001 53 1 24 := h0.bit (t:=261509) rfl
  have h3 : Residue 13860001 53 3 44 := h1.bit (t:=150629444) rfl
  have h6 : Residue 13860001 53 6 28 := h3.sq (t:=36) rfl
  have h13 : Residue 13860001 53 13 1 := h6.bit (t:=205023411) rfl
  have h26 : Residue 13860001 53 26 1 := h13.sq (t:=0) rfl
  exact early (i:=26) (by decide) (by decide) h26

theorem node_52_13860000_1 : Node 720719999 26847 Allowed 52 13860000 1 :=
  leaf (major (b:=1) prime_13860001 rfl test_52_13860001)
theorem node_4_180180000_1 : Node 720719999 26847 Allowed 4 180180000 1 :=
  leaf (split_factor (a:=58519) (b:=3079) (split_factor (a:=139) (b:=421) (tiny (r:=139) (by decide) (by decide)) (tiny (r:=421) (by decide) (by decide))) (tiny (r:=3079) (by decide) (by decide)))
theorem node_4_13860000_13 : Node 720719999 26847 Allowed 4 13860000 13 :=
  fork (r:=13) (m:=1) (a:=4) (b:=13860000) Spectrum.Records.prime_13 node_52_13860000_1 node_4_180180000_1
theorem node_4_1260000_143 : Node 720719999 26847 Allowed 4 1260000 143 :=
  fork (r:=11) (m:=13) (a:=4) (b:=1260000) Spectrum.Records.prime_11 node_44_1260000_13 node_4_13860000_13
theorem node_4_180000_1001 : Node 720719999 26847 Allowed 4 180000 1001 :=
  fork (r:=7) (m:=143) (a:=4) (b:=180000) Spectrum.Records.prime_7 node_28_180000_143 node_4_1260000_143
theorem node_4_36000_5005 : Node 720719999 26847 Allowed 4 36000 5005 :=
  fork (r:=5) (m:=1001) (a:=4) (b:=36000) five_prime node_20_36000_1001 node_4_180000_1001
theorem node_4_7200_25025 : Node 720719999 26847 Allowed 4 7200 25025 :=
  fork (r:=5) (m:=5005) (a:=4) (b:=7200) five_prime node_20_7200_5005 node_4_36000_5005
theorem node_4_1440_125125 : Node 720719999 26847 Allowed 4 1440 125125 :=
  fork (r:=5) (m:=25025) (a:=4) (b:=1440) five_prime node_20_1440_25025 node_4_7200_25025
theorem node_4_288_625625 : Node 720719999 26847 Allowed 4 288 625625 :=
  fork (r:=5) (m:=125125) (a:=4) (b:=288) five_prime node_20_288_125125 node_4_1440_125125
theorem node_4_96_1876875 : Node 720719999 26847 Allowed 4 96 1876875 :=
  fork (r:=3) (m:=625625) (a:=4) (b:=96) primeThree node_12_96_625625 node_4_288_625625
theorem node_4_32_5630625 : Node 720719999 26847 Allowed 4 32 5630625 :=
  fork (r:=3) (m:=1876875) (a:=4) (b:=32) primeThree node_12_32_1876875 node_4_96_1876875
theorem node_4_16_11261250 : Node 720719999 26847 Allowed 4 16 11261250 :=
  fork (r:=2) (m:=5630625) (a:=4) (b:=16) primeTwo node_8_16_5630625 node_4_32_5630625
theorem node_4_8_22522500 : Node 720719999 26847 Allowed 4 8 22522500 :=
  fork (r:=2) (m:=11261250) (a:=4) (b:=8) primeTwo node_8_8_11261250 node_4_16_11261250
theorem node_4_4_45045000 : Node 720719999 26847 Allowed 4 4 45045000 :=
  fork (r:=2) (m:=22522500) (a:=4) (b:=4) primeTwo node_8_4_22522500 node_4_8_22522500
theorem node_4_2_90090000 : Node 720719999 26847 Allowed 4 2 90090000 :=
  fork (r:=2) (m:=45045000) (a:=4) (b:=2) primeTwo node_8_2_45045000 node_4_4_45045000
theorem node_4_1_180180000 : Node 720719999 26847 Allowed 4 1 180180000 :=
  fork (r:=2) (m:=90090000) (a:=4) (b:=1) primeTwo node_8_1_90090000 node_4_2_90090000
theorem node_78750_64_143 : Node 720719999 26847 Allowed 78750 64 143 :=
  prune (by decide) (by decide)
theorem node_123750_448_13 : Node 720719999 26847 Allowed 123750 448 13 :=
  prune (by decide) (by decide)
theorem node_146250_4928_1 : Node 720719999 26847 Allowed 146250 4928 1 :=
  prune (by decide) (by decide)
theorem node_11250_64064_1 : Node 720719999 26847 Allowed 11250 64064 1 :=
  leaf (split_factor (a:=15) (b:=4271) (tiny (r:=15) (by decide) (by decide)) (tiny (r:=4271) (by decide) (by decide)))
theorem node_11250_4928_13 : Node 720719999 26847 Allowed 11250 4928 13 :=
  fork (r:=13) (m:=1) (a:=11250) (b:=4928) Spectrum.Records.prime_13 node_146250_4928_1 node_11250_64064_1
theorem node_11250_448_143 : Node 720719999 26847 Allowed 11250 448 143 :=
  fork (r:=11) (m:=13) (a:=11250) (b:=448) Spectrum.Records.prime_11 node_123750_448_13 node_11250_4928_13
theorem node_11250_64_1001 : Node 720719999 26847 Allowed 11250 64 1001 :=
  fork (r:=7) (m:=143) (a:=11250) (b:=64) Spectrum.Records.prime_7 node_78750_64_143 node_11250_448_143
theorem node_173250_320_13 : Node 720719999 26847 Allowed 173250 320 13 :=
  prune (by decide) (by decide)
theorem node_204750_3520_1 : Node 720719999 26847 Allowed 204750 3520 1 :=
  prune (by decide) (by decide)
theorem node_15750_45760_1 : Node 720719999 26847 Allowed 15750 45760 1 :=
  leaf (split_factor (a:=67) (b:=683) (tiny (r:=67) (by decide) (by decide)) (tiny (r:=683) (by decide) (by decide)))
theorem node_15750_3520_13 : Node 720719999 26847 Allowed 15750 3520 13 :=
  fork (r:=13) (m:=1) (a:=15750) (b:=3520) Spectrum.Records.prime_13 node_204750_3520_1 node_15750_45760_1
theorem node_15750_320_143 : Node 720719999 26847 Allowed 15750 320 143 :=
  fork (r:=11) (m:=13) (a:=15750) (b:=320) Spectrum.Records.prime_11 node_173250_320_13 node_15750_3520_13
theorem node_321750_2240_1 : Node 720719999 26847 Allowed 321750 2240 1 :=
  prune (by decide) (by decide)
theorem node_24750_29120_1 : Node 720719999 26847 Allowed 24750 29120 1 :=
  leaf (split_factor (a:=51) (b:=571) (tiny (r:=51) (by decide) (by decide)) (tiny (r:=571) (by decide) (by decide)))
theorem node_24750_2240_13 : Node 720719999 26847 Allowed 24750 2240 13 :=
  fork (r:=13) (m:=1) (a:=24750) (b:=2240) Spectrum.Records.prime_13 node_321750_2240_1 node_24750_29120_1
theorem node_29250_24640_1 : Node 720719999 26847 Allowed 29250 24640 1 :=
  prune (by decide) (by decide)
theorem node_2250_320320_1 : Node 720719999 26847 Allowed 2250 320320 1 :=
  leaf (split_factor (a:=437) (b:=733) (tiny (r:=437) (by decide) (by decide)) (tiny (r:=733) (by decide) (by decide)))
theorem node_2250_24640_13 : Node 720719999 26847 Allowed 2250 24640 13 :=
  fork (r:=13) (m:=1) (a:=2250) (b:=24640) Spectrum.Records.prime_13 node_29250_24640_1 node_2250_320320_1
theorem node_2250_2240_143 : Node 720719999 26847 Allowed 2250 2240 143 :=
  fork (r:=11) (m:=13) (a:=2250) (b:=2240) Spectrum.Records.prime_11 node_24750_2240_13 node_2250_24640_13
theorem node_2250_320_1001 : Node 720719999 26847 Allowed 2250 320 1001 :=
  fork (r:=7) (m:=143) (a:=2250) (b:=320) Spectrum.Records.prime_7 node_15750_320_143 node_2250_2240_143
theorem node_2250_64_5005 : Node 720719999 26847 Allowed 2250 64 5005 :=
  fork (r:=5) (m:=1001) (a:=2250) (b:=64) five_prime node_11250_64_1001 node_2250_320_1001
theorem node_34650_1600_13 : Node 720719999 26847 Allowed 34650 1600 13 :=
  prune (by decide) (by decide)
theorem node_40950_17600_1 : Node 720719999 26847 Allowed 40950 17600 1 :=
  prune (by decide) (by decide)
theorem node_3150_228800_1 : Node 720719999 26847 Allowed 3150 228800 1 :=
  leaf (split_factor (a:=159) (b:=1439) (tiny (r:=159) (by decide) (by decide)) (tiny (r:=1439) (by decide) (by decide)))
theorem node_3150_17600_13 : Node 720719999 26847 Allowed 3150 17600 13 :=
  fork (r:=13) (m:=1) (a:=3150) (b:=17600) Spectrum.Records.prime_13 node_40950_17600_1 node_3150_228800_1
theorem node_3150_1600_143 : Node 720719999 26847 Allowed 3150 1600 143 :=
  fork (r:=11) (m:=13) (a:=3150) (b:=1600) Spectrum.Records.prime_11 node_34650_1600_13 node_3150_17600_13
theorem node_64350_11200_1 : Node 720719999 26847 Allowed 64350 11200 1 :=
  prune (by decide) (by decide)
theorem ord_23_145601_145600 : Order 23 145601 145600 := by
  have h0 := Residue.one 23 145601
  have h1 : Residue 23 145601 1 23 := h0.bit (t:=0) rfl
  have h2 : Residue 23 145601 2 529 := h1.sq (t:=0) rfl
  have h4 : Residue 23 145601 4 134240 := h2.sq (t:=1) rfl
  have h8 : Residue 23 145601 8 69835 := h4.sq (t:=123765) rfl
  have h17 : Residue 23 145601 17 62987 := h8.bit (t:=770388) rfl
  have h35 : Residue 23 145601 35 18379 := h17.bit (t:=626708) rfl
  have h71 : Residue 23 145601 71 137585 := h35.bit (t:=53358) rfl
  have h142 : Residue 23 145601 142 46215 := h71.sq (t:=130010) rfl
  have h284 : Residue 23 145601 284 5156 := h142.sq (t:=14669) rfl
  have h568 : Residue 23 145601 568 84954 := h284.sq (t:=182) rfl
  have h1137 : Residue 23 145601 1137 2199 := h568.bit (t:=1140069) rfl
  have h2275 : Residue 23 145601 2275 125260 := h1137.bit (t:=763) rfl
  have h4550 : Residue 23 145601 4550 103840 := h2275.sq (t:=107760) rfl
  have h9100 : Residue 23 145601 9100 117944 := h4550.sq (t:=74056) rfl
  have h18200 : Residue 23 145601 18200 67596 := h9100.sq (t:=95540) rfl
  have h36400 : Residue 23 145601 36400 114235 := h18200.sq (t:=31381) rfl
  have h72800 : Residue 23 145601 72800 145600 := h36400.sq (t:=89625) rfl
  have h145600 : Residue 23 145601 145600 1 := h72800.sq (t:=145599) rfl
  have f2 : Tests 23 145601 145600 2 := Tests.leaf primeTwo.arith (t:=72800) rfl
    (h72800.miss (by decide) (by decide) (by decide))
  have h3 : Residue 23 145601 3 12167 := h1.bit (t:=0) rfl
  have h7 : Residue 23 145601 7 91663 := h3.bit (t:=23384) rfl
  have h14 : Residue 23 145601 14 54263 := h7.sq (t:=57706) rfl
  have h28 : Residue 23 145601 28 129747 := h14.sq (t:=20222) rfl
  have h56 : Residue 23 145601 56 41990 := h28.sq (t:=115619) rfl
  have h113 : Residue 23 145601 113 37381 := h56.bit (t:=278519) rfl
  have h227 : Residue 23 145601 227 771 := h113.bit (t:=220732) rfl
  have h455 : Residue 23 145601 455 131250 := h227.bit (t:=93) rfl
  have h910 : Residue 23 145601 910 71387 := h455.sq (t:=118313) rfl
  have h1820 : Residue 23 145601 1820 68769 := h910.sq (t:=35000) rfl
  have h3640 : Residue 23 145601 3640 54881 := h1820.sq (t:=32480) rfl
  have h7280 : Residue 23 145601 7280 21875 := h3640.sq (t:=20686) rfl
  have h14560 : Residue 23 145601 14560 70739 := h7280.sq (t:=3286) rfl
  have h29120 : Residue 23 145601 29120 136554 := h14560.sq (t:=34367) rfl
  have f5 : Tests 23 145601 145600 5 := Tests.leaf five_prime.arith (t:=29120) rfl
    (h29120.miss (by decide) (by decide) (by decide))
  have h5 : Residue 23 145601 5 29899 := h2.bit (t:=44) rfl
  have h10 : Residue 23 145601 10 105662 := h5.sq (t:=6139) rfl
  have h20 : Residue 23 145601 20 64766 := h10.sq (t:=76678) rfl
  have h40 : Residue 23 145601 40 15547 := h20.sq (t:=28809) rfl
  have h81 : Residue 23 145601 81 120026 := h40.bit (t:=38181) rfl
  have h162 : Residue 23 145601 162 40933 := h81.sq (t:=98943) rfl
  have h325 : Residue 23 145601 325 87774 := h162.bit (t:=264673) rfl
  have h650 : Residue 23 145601 650 89363 := h325.sq (t:=52913) rfl
  have h1300 : Residue 23 145601 1300 113323 := h650.sq (t:=54846) rfl
  have h2600 : Residue 23 145601 2600 94129 := h1300.sq (t:=88200) rfl
  have h5200 : Residue 23 145601 5200 10988 := h2600.sq (t:=60853) rfl
  have h10400 : Residue 23 145601 10400 32915 := h5200.sq (t:=829) rfl
  have h20800 : Residue 23 145601 20800 125785 := h10400.sq (t:=7440) rfl
  have f7 : Tests 23 145601 145600 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=20800) rfl
    (h20800.miss (by decide) (by decide) (by decide))
  have h21 : Residue 23 145601 21 33608 := h10.bit (t:=1763604) rfl
  have h43 : Residue 23 145601 43 24650 := h21.bit (t:=178422) rfl
  have h87 : Residue 23 145601 87 96717 := h43.bit (t:=95983) rfl
  have h175 : Residue 23 145601 175 88806 := h87.bit (t:=1477641) rfl
  have h350 : Residue 23 145601 350 27471 := h175.sq (t:=54165) rfl
  have h700 : Residue 23 145601 700 5858 := h350.sq (t:=5183) rfl
  have h1400 : Residue 23 145601 1400 99929 := h700.sq (t:=235) rfl
  have h2800 : Residue 23 145601 2800 51658 := h1400.sq (t:=68583) rfl
  have h5600 : Residue 23 145601 5600 119437 := h2800.sq (t:=18327) rfl
  have h11200 : Residue 23 145601 11200 84595 := h5600.sq (t:=97974) rfl
  have f13 : Tests 23 145601 145600 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=11200) rfl
    (h11200.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h145600 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair f5).pair (f5.pair (f7.pair f13))))

theorem prime_145601 : Prime 145601 := lucas (a:=23) (k:=145600) (by decide) rfl ord_23_145601_145600

theorem test_4950_145601 : Case 720719999 Allowed 145601 4950 1 := by
  have h0 := Residue.one 4951 21199651201
  have h1 : Residue 4951 21199651201 1 4951 := h0.bit (t:=0) rfl
  have h3 : Residue 4951 21199651201 3 15362641346 := h1.bit (t:=5) rfl
  have h7 : Residue 4951 21199651201 7 15767670025 := h3.bit (t:=55118322836691) rfl
  have h15 : Residue 4951 21199651201 15 5584024241 := h7.bit (t:=58062971269334) rfl
  have h31 : Residue 4951 21199651201 31 543390113 := h15.bit (t:=7282136255318) rfl
  have h63 : Residue 4951 21199651201 63 18151979310 := h31.bit (t:=68958479209) rfl
  have h126 : Residue 4951 21199651201 126 12555227528 := h63.sq (t:=15542442172) rfl
  have h252 : Residue 4951 21199651201 252 212578754 := h126.sq (t:=7435676030) rfl
  have h505 : Residue 4951 21199651201 505 8464417033 := h252.bit (t:=10553680083) rfl
  have h1010 : Residue 4951 21199651201 1010 9079501605 := h505.sq (t:=3379600684) rfl
  have h2021 : Residue 4951 21199651201 2021 2433325017 := h1010.bit (t:=19252548685158) rfl
  have h4043 : Residue 4951 21199651201 4043 1323218180 := h2021.bit (t:=1382816181859) rfl
  have h8086 : Residue 4951 21199651201 8086 2438733919 := h4043.sq (t:=82591281) rfl
  have h16173 : Residue 4951 21199651201 16173 12579924505 := h8086.bit (t:=1388970583806) rfl
  have h32347 : Residue 4951 21199651201 32347 19231825952 := h16173.bit (t:=36959005825223) rfl
  have h64695 : Residue 4951 21199651201 64695 9661753982 := h32347.bit (t:=86378418990722) rfl
  have h129391 : Residue 4951 21199651201 129391 14645086718 := h64695.bit (t:=21800987226206) rfl
  have h258783 : Residue 4951 21199651201 258783 18645351919 := h129391.bit (t:=50089662567405) rfl
  have h517566 : Residue 4951 21199651201 517566 16266580830 := h258783.sq (t:=16398814531) rfl
  have h1035132 : Residue 4951 21199651201 1035132 5315804751 := h517566.sq (t:=12481415349) rfl
  have h2070264 : Residue 4951 21199651201 2070264 11928730313 := h1035132.sq (t:=1332936088) rfl
  have h4140528 : Residue 4951 21199651201 4140528 11895578578 := h2070264.sq (t:=6712120191) rfl
  have h8281056 : Residue 4951 21199651201 8281056 10078626833 := h4140528.sq (t:=6674864051) rfl
  have h16562113 : Residue 4951 21199651201 16562113 14572034188 := h8281056.bit (t:=23722854315051) rfl
  have h33124227 : Residue 4951 21199651201 33124227 5315498782 := h16562113.bit (t:=49591195018962) rfl
  have h66248455 : Residue 4951 21199651201 66248455 20534012 := h33124227.bit (t:=6598606898912) rfl
  have h132496910 : Residue 4951 21199651201 132496910 5786079455 := h66248455.sq (t:=19889) rfl
  have h264993820 : Residue 4951 21199651201 264993820 19076628752 := h132496910.sq (t:=1579210673) rfl
  have h529987640 : Residue 4951 21199651201 529987640 14961547583 := h264993820.sq (t:=17166214721) rfl
  have h1059975280 : Residue 4951 21199651201 1059975280 17196091870 := h529987640.sq (t:=10559037219) rfl
  have h2119950560 : Residue 4951 21199651201 2119950560 21199651200 := h1059975280.sq (t:=13948605700) rfl
  have h4239901120 : Residue 4951 21199651201 4239901120 1 := h2119950560.sq (t:=21199651199) rfl
  exact early_square (a:=145600) (i:=4239901120) (q:=4951) (m:=21199651201) (by decide) rfl (by decide) rfl rfl h4239901120

theorem node_4950_145600_1 : Node 720719999 26847 Allowed 4950 145600 1 :=
  leaf (major (b:=1) prime_145601 rfl test_4950_145601)
theorem node_4950_11200_13 : Node 720719999 26847 Allowed 4950 11200 13 :=
  fork (r:=13) (m:=1) (a:=4950) (b:=11200) Spectrum.Records.prime_13 node_64350_11200_1 node_4950_145600_1
theorem node_5850_123200_1 : Node 720719999 26847 Allowed 5850 123200 1 :=
  leaf (split_factor (a:=9477) (b:=13) (tiny (r:=9477) (by decide) (by decide)) (tiny (r:=13) (by decide) (by decide)))
theorem node_450_1601600_1 : Node 720719999 26847 Allowed 450 1601600 1 :=
  leaf (split_factor (a:=447) (b:=3583) (tiny (r:=447) (by decide) (by decide)) (tiny (r:=3583) (by decide) (by decide)))
theorem node_450_123200_13 : Node 720719999 26847 Allowed 450 123200 13 :=
  fork (r:=13) (m:=1) (a:=450) (b:=123200) Spectrum.Records.prime_13 node_5850_123200_1 node_450_1601600_1
theorem node_450_11200_143 : Node 720719999 26847 Allowed 450 11200 143 :=
  fork (r:=11) (m:=13) (a:=450) (b:=11200) Spectrum.Records.prime_11 node_4950_11200_13 node_450_123200_13
theorem node_450_1600_1001 : Node 720719999 26847 Allowed 450 1600 1001 :=
  fork (r:=7) (m:=143) (a:=450) (b:=1600) Spectrum.Records.prime_7 node_3150_1600_143 node_450_11200_143
theorem node_450_320_5005 : Node 720719999 26847 Allowed 450 320 5005 :=
  fork (r:=5) (m:=1001) (a:=450) (b:=320) five_prime node_2250_320_1001 node_450_1600_1001
theorem node_450_64_25025 : Node 720719999 26847 Allowed 450 64 25025 :=
  fork (r:=5) (m:=5005) (a:=450) (b:=64) five_prime node_2250_64_5005 node_450_320_5005
theorem node_90090_8000_1 : Node 720719999 26847 Allowed 90090 8000 1 :=
  prune (by decide) (by decide)
theorem ord_2_17333_17332 : Order 2 17333 17332 := by
  have h0 := Residue.one 2 17333
  have h1 : Residue 2 17333 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 17333 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 17333 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 17333 8 256 := h4.sq (t:=0) rfl
  have h16 : Residue 2 17333 16 13537 := h8.sq (t:=3) rfl
  have h33 : Residue 2 17333 33 11786 := h16.bit (t:=21144) rfl
  have h67 : Residue 2 17333 67 6268 := h33.bit (t:=16028) rfl
  have h135 : Residue 2 17333 135 5159 := h67.bit (t:=4533) rfl
  have h270 : Residue 2 17333 270 9126 := h135.sq (t:=1535) rfl
  have h541 : Residue 2 17333 541 14955 := h270.bit (t:=9609) rfl
  have h1083 : Residue 2 17333 1083 8652 := h541.bit (t:=25806) rfl
  have h2166 : Residue 2 17333 2166 13210 := h1083.sq (t:=4318) rfl
  have h4333 : Residue 2 17333 4333 8245 := h2166.bit (t:=20135) rfl
  have h8666 : Residue 2 17333 8666 17332 := h4333.sq (t:=3921) rfl
  have h17332 : Residue 2 17333 17332 1 := h8666.sq (t:=17331) rfl
  have f2 : Tests 2 17333 17332 2 := Tests.leaf primeTwo.arith (t:=8666) rfl
    (h8666.miss (by decide) (by decide) (by decide))
  have h9 : Residue 2 17333 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 17333 19 4298 := h9.bit (t:=30) rfl
  have h38 : Residue 2 17333 38 13159 := h19.sq (t:=1065) rfl
  have h77 : Residue 2 17333 77 5222 := h38.bit (t:=19980) rfl
  have h154 : Residue 2 17333 154 4475 := h77.sq (t:=1573) rfl
  have h309 : Residue 2 17333 309 12020 := h154.bit (t:=2310) rfl
  have h619 : Residue 2 17333 619 2357 := h309.bit (t:=16671) rfl
  have h1238 : Residue 2 17333 1238 8889 := h619.sq (t:=320) rfl
  have h2476 : Residue 2 17333 2476 10507 := h1238.sq (t:=4558) rfl
  have f7 : Tests 2 17333 17332 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=2476) rfl
    (h2476.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 17333 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 17333 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 17333 14 16384 := h7.sq (t:=0) rfl
  have h28 : Residue 2 17333 28 16618 := h14.sq (t:=15486) rfl
  have f619 : Tests 2 17333 17332 619 := Tests.leaf prime_619.arith (t:=28) rfl
    (h28.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h17332 ((f2.pair f2).pair (f7.pair f619))

theorem prime_17333 : Prime 17333 := lucas (a:=2) (k:=17332) (by decide) rfl ord_2_17333_17332

theorem ord_2_34667_34666 : Order 2 34667 34666 := by
  have h0 := Residue.one 2 34667
  have h1 : Residue 2 34667 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 34667 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 34667 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 34667 8 256 := h4.sq (t:=0) rfl
  have h16 : Residue 2 34667 16 30869 := h8.sq (t:=1) rfl
  have h33 : Residue 2 34667 33 6664 := h16.bit (t:=54974) rfl
  have h67 : Residue 2 34667 67 938 := h33.bit (t:=2562) rfl
  have h135 : Residue 2 34667 135 26338 := h67.bit (t:=50) rfl
  have h270 : Residue 2 34667 270 3574 := h135.sq (t:=20010) rfl
  have h541 : Residue 2 34667 541 32040 := h270.bit (t:=736) rfl
  have h1083 : Residue 2 34667 1083 4792 := h541.bit (t:=59224) rfl
  have h2166 : Residue 2 34667 2166 13710 := h1083.sq (t:=662) rfl
  have h4333 : Residue 2 34667 4333 33919 := h2166.bit (t:=10843) rfl
  have h8666 : Residue 2 34667 8666 4832 := h4333.sq (t:=33187) rfl
  have h17333 : Residue 2 34667 17333 34666 := h8666.bit (t:=1346) rfl
  have h34666 : Residue 2 34667 34666 1 := h17333.sq (t:=34665) rfl
  have f2 : Tests 2 34667 34666 2 := Tests.leaf primeTwo.arith (t:=17333) rfl
    (h17333.miss (by decide) (by decide) (by decide))
  have f17333 : Tests 2 34667 34666 17333 := Tests.leaf prime_17333.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h34666 (f2.pair f17333)

theorem prime_34667 : Prime 34667 := lucas (a:=2) (k:=34666) (by decide) rfl ord_2_34667_34666

theorem test_6930_34667 : Case 720719999 Allowed 34667 6930 3 := by
  exact lower_tail (by decide)

theorem node_6930_104000_1 : Node 720719999 26847 Allowed 6930 104000 1 :=
  leaf (split_factor (a:=34667) (b:=3) (major (b:=3) prime_34667 rfl test_6930_34667) (tiny (r:=3) (by decide) (by decide)))
theorem node_6930_8000_13 : Node 720719999 26847 Allowed 6930 8000 13 :=
  fork (r:=13) (m:=1) (a:=6930) (b:=8000) Spectrum.Records.prime_13 node_90090_8000_1 node_6930_104000_1
theorem ord_6_88001_88000 : Order 6 88001 88000 := by
  have h0 := Residue.one 6 88001
  have h1 : Residue 6 88001 1 6 := h0.bit (t:=0) rfl
  have h2 : Residue 6 88001 2 36 := h1.sq (t:=0) rfl
  have h5 : Residue 6 88001 5 7776 := h2.bit (t:=0) rfl
  have h10 : Residue 6 88001 10 9489 := h5.sq (t:=687) rfl
  have h21 : Residue 6 88001 21 8587 := h10.bit (t:=6139) rfl
  have h42 : Residue 6 88001 42 79732 := h21.sq (t:=837) rfl
  have h85 : Residue 6 88001 85 85505 := h42.bit (t:=433439) rfl
  have h171 : Residue 6 88001 171 67672 := h85.bit (t:=498478) rfl
  have h343 : Residue 6 88001 343 5269 := h171.bit (t:=312235) rfl
  have h687 : Residue 6 88001 687 76274 := h343.bit (t:=1892) rfl
  have h1375 : Residue 6 88001 1375 37798 := h687.bit (t:=396658) rfl
  have h2750 : Residue 6 88001 2750 80570 := h1375.sq (t:=16234) rfl
  have h5500 : Residue 6 88001 5500 43134 := h2750.sq (t:=73766) rfl
  have h11000 : Residue 6 88001 11000 24814 := h5500.sq (t:=21142) rfl
  have h22000 : Residue 6 88001 22000 79600 := h11000.sq (t:=6996) rfl
  have h44000 : Residue 6 88001 44000 88000 := h22000.sq (t:=72000) rfl
  have h88000 : Residue 6 88001 88000 1 := h44000.sq (t:=87999) rfl
  have f2 : Tests 6 88001 88000 2 := Tests.leaf primeTwo.arith (t:=44000) rfl
    (h44000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 6 88001 4 1296 := h2.sq (t:=0) rfl
  have h8 : Residue 6 88001 8 7597 := h4.sq (t:=19) rfl
  have h17 : Residue 6 88001 17 2519 := h8.bit (t:=3935) rfl
  have h34 : Residue 6 88001 34 9289 := h17.sq (t:=72) rfl
  have h68 : Residue 6 88001 68 44541 := h34.sq (t:=980) rfl
  have h137 : Residue 6 88001 137 36822 := h68.bit (t:=135264) rfl
  have h275 : Residue 6 88001 275 81661 := h137.bit (t:=92443) rfl
  have h550 : Residue 6 88001 550 67144 := h275.sq (t:=75777) rfl
  have h1100 : Residue 6 88001 1100 25506 := h550.sq (t:=51230) rfl
  have h2200 : Residue 6 88001 2200 52644 := h1100.sq (t:=7392) rfl
  have h4400 : Residue 6 88001 4400 63244 := h2200.sq (t:=31492) rfl
  have h8800 : Residue 6 88001 8800 70085 := h4400.sq (t:=45451) rfl
  have h17600 : Residue 6 88001 17600 43409 := h8800.sq (t:=55816) rfl
  have f5 : Tests 6 88001 88000 5 := Tests.leaf five_prime.arith (t:=17600) rfl
    (h17600.miss (by decide) (by decide) (by decide))
  have h3 : Residue 6 88001 3 216 := h1.bit (t:=0) rfl
  have h7 : Residue 6 88001 7 15933 := h3.bit (t:=3) rfl
  have h15 : Residue 6 88001 15 41626 := h7.bit (t:=17308) rfl
  have h31 : Residue 6 88001 31 81118 := h15.bit (t:=118138) rfl
  have h62 : Residue 6 88001 62 31151 := h31.sq (t:=74773) rfl
  have h125 : Residue 6 88001 125 74645 := h62.bit (t:=66161) rfl
  have h250 : Residue 6 88001 250 4709 := h125.sq (t:=63316) rfl
  have h500 : Residue 6 88001 500 86430 := h250.sq (t:=251) rfl
  have h1000 : Residue 6 88001 1000 4013 := h500.sq (t:=84887) rfl
  have h2000 : Residue 6 88001 2000 87987 := h1000.sq (t:=182) rfl
  have h4000 : Residue 6 88001 4000 196 := h2000.sq (t:=87973) rfl
  have h8000 : Residue 6 88001 8000 38416 := h4000.sq (t:=0) rfl
  have f11 : Tests 6 88001 88000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=8000) rfl
    (h8000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h88000 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair f5).pair (f5.pair (f5.pair f11))))

theorem prime_88001 : Prime 88001 := lucas (a:=6) (k:=88000) (by decide) rfl ord_6_88001_88000

theorem test_8190_88001 : Case 720719999 Allowed 88001 8190 1 := by
  have h0 := Residue.one 8191 7744176001
  have h1 : Residue 8191 7744176001 1 8191 := h0.bit (t:=0) rfl
  have h2 : Residue 8191 7744176001 2 67092481 := h1.sq (t:=0) rfl
  have h5 : Residue 8191 7744176001 5 2389642800 := h2.bit (t:=4761123151) rfl
  have h11 : Residue 8191 7744176001 11 3308977380 := h5.bit (t:=6039871342620) rfl
  have h23 : Residue 8191 7744176001 23 1947985306 := h11.bit (t:=11581086571094) rfl
  have h46 : Residue 8191 7744176001 46 786297570 := h23.sq (t:=490000066) rfl
  have h92 : Residue 8191 7744176001 92 3743940922 := h46.sq (t:=79835978) rfl
  have h184 : Residue 8191 7744176001 184 7186752644 := h92.sq (t:=1810017440) rfl
  have h369 : Residue 8191 7744176001 369 521787824 := h184.bit (t:=54629484978752) rfl
  have h738 : Residue 8191 7744176001 738 3259353907 := h369.sq (t:=35157069) rfl
  have h1477 : Residue 8191 7744176001 1477 3425272422 := h738.bit (t:=11236336855537) rfl
  have h2954 : Residue 8191 7744176001 2954 6668481753 := h1477.sq (t:=1515008331) rfl
  have h5908 : Residue 8191 7744176001 5908 2577619656 := h2954.sq (t:=5742205353) rfl
  have h11816 : Residue 8191 7744176001 11816 3669991395 := h5908.sq (t:=857950941) rfl
  have h23633 : Residue 8191 7744176001 23633 474166013 := h11816.bit (t:=14245962712762) rfl
  have h47266 : Residue 8191 7744176001 47266 6345379590 := h23633.sq (t:=29032579) rfl
  have h94532 : Residue 8191 7744176001 94532 2905086485 := h47266.sq (t:=5199241615) rfl
  have h189064 : Residue 8191 7744176001 189064 644216977 := h94532.sq (t:=1089790248) rfl
  have h378129 : Residue 8191 7744176001 378129 4892223974 := h189064.bit (t:=438961107065) rfl
  have h756258 : Residue 8191 7744176001 756258 32750761 := h378129.sq (t:=3090561915) rfl
  have h1512517 : Residue 8191 7744176001 1512517 7134524105 := h756258.bit (t:=1134500006) rfl
  have h3025034 : Residue 8191 7744176001 3025034 3143488629 := h1512517.sq (t:=6572866396) rfl
  have h6050068 : Residue 8191 7744176001 6050068 3663105816 := h3025034.sq (t:=1275993825) rfl
  have h12100137 : Residue 8191 7744176001 12100137 5381812563 := h6050068.bit (t:=14192556765933) rfl
  have h24200275 : Residue 8191 7744176001 24200275 370644617 := h12100137.bit (t:=30635067928462) rfl
  have h48400550 : Residue 8191 7744176001 48400550 1405961238 := h24200275.sq (t:=17739451) rfl
  have h96801100 : Residue 8191 7744176001 96801100 3862647277 := h48400550.sq (t:=255253367) rfl
  have h193602200 : Residue 8191 7744176001 193602200 5346739944 := h96801100.sq (t:=1926614785) rfl
  have h387204400 : Residue 8191 7744176001 387204400 5564998837 := h193602200.sq (t:=3691500299) rfl
  have h774408800 : Residue 8191 7744176001 774408800 7744176000 := h387204400.sq (t:=3999032569) rfl
  have h1548817600 : Residue 8191 7744176001 1548817600 1 := h774408800.sq (t:=7744175999) rfl
  exact early_square (a:=88000) (i:=1548817600) (q:=8191) (m:=7744176001) (by decide) rfl (by decide) rfl rfl h1548817600

theorem node_8190_88000_1 : Node 720719999 26847 Allowed 8190 88000 1 :=
  leaf (major (b:=1) prime_88001 rfl test_8190_88001)
theorem ord_3_1144001_1144000 : Order 3 1144001 1144000 := by
  have h0 := Residue.one 3 1144001
  have h1 : Residue 3 1144001 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 1144001 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 1144001 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 1144001 8 6561 := h4.sq (t:=0) rfl
  have h17 : Residue 3 1144001 17 1012051 := h8.bit (t:=112) rfl
  have h34 : Residue 3 1144001 34 251281 := h17.sq (t:=895320) rfl
  have h69 : Residue 3 1144001 69 449301 := h34.bit (t:=165582) rfl
  have h139 : Residue 3 1144001 139 628421 := h69.bit (t:=529382) rfl
  have h279 : Residue 3 1144001 279 1128114 := h139.bit (t:=1035609) rfl
  have h558 : Residue 3 1144001 558 716549 := h279.sq (t:=1112447) rfl
  have h1117 : Residue 3 1144001 1117 989765 := h558.bit (t:=1346438) rfl
  have h2234 : Residue 3 1144001 2234 386902 := h1117.sq (t:=856323) rfl
  have h4468 : Residue 3 1144001 4468 626754 := h2234.sq (t:=130850) rfl
  have h8937 : Residue 3 1144001 8937 1131426 := h4468.bit (t:=1030122) rfl
  have h17875 : Residue 3 1144001 17875 775461 := h8937.bit (t:=3356967) rfl
  have h35750 : Residue 3 1144001 35750 212875 := h17875.sq (t:=525646) rfl
  have h71500 : Residue 3 1144001 71500 742014 := h35750.sq (t:=39611) rfl
  have h143000 : Residue 3 1144001 143000 1118917 := h71500.sq (t:=481279) rfl
  have h286000 : Residue 3 1144001 286000 6506 := h143000.sq (t:=1094383) rfl
  have h572000 : Residue 3 1144001 572000 1144000 := h286000.sq (t:=36) rfl
  have h1144000 : Residue 3 1144001 1144000 1 := h572000.sq (t:=1143999) rfl
  have f2 : Tests 3 1144001 1144000 2 := Tests.leaf primeTwo.arith (t:=572000) rfl
    (h572000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 1144001 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 1144001 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 1144001 13 450322 := h6.bit (t:=1) rfl
  have h27 : Residue 3 1144001 27 275261 := h13.bit (t:=531791) rfl
  have h55 : Residue 3 1144001 55 863670 := h27.bit (t:=198693) rfl
  have h111 : Residue 3 1144001 111 682603 := h55.bit (t:=1956097) rfl
  have h223 : Residue 3 1144001 223 616940 := h111.bit (t:=1221887) rfl
  have h446 : Residue 3 1144001 446 110895 := h223.sq (t:=332705) rfl
  have h893 : Residue 3 1144001 893 214826 := h446.bit (t:=32249) rfl
  have h1787 : Residue 3 1144001 1787 197805 := h893.bit (t:=121023) rfl
  have h3575 : Residue 3 1144001 3575 231470 := h1787.bit (t:=102605) rfl
  have h7150 : Residue 3 1144001 7150 218066 := h3575.sq (t:=46834) rfl
  have h14300 : Residue 3 1144001 14300 90789 := h7150.sq (t:=41567) rfl
  have h28600 : Residue 3 1144001 28600 115316 := h14300.sq (t:=7205) rfl
  have h57200 : Residue 3 1144001 57200 1056233 := h28600.sq (t:=11623) rfl
  have h114400 : Residue 3 1144001 114400 663091 := h57200.sq (t:=975198) rfl
  have h228800 : Residue 3 1144001 228800 897938 := h114400.sq (t:=384343) rfl
  have f5 : Tests 3 1144001 1144000 5 := Tests.leaf five_prime.arith (t:=228800) rfl
    (h228800.miss (by decide) (by decide) (by decide))
  have h12 : Residue 3 1144001 12 531441 := h6.sq (t:=0) rfl
  have h25 : Residue 3 1144001 25 284807 := h12.bit (t:=740636) rfl
  have h50 : Residue 3 1144001 50 780345 := h25.sq (t:=70904) rfl
  have h101 : Residue 3 1144001 101 944211 := h50.bit (t:=1596864) rfl
  have h203 : Residue 3 1144001 203 971626 := h101.bit (t:=2337937) rfl
  have h406 : Residue 3 1144001 406 2652 := h203.sq (t:=825224) rfl
  have h812 : Residue 3 1144001 812 169098 := h406.sq (t:=6) rfl
  have h1625 : Residue 3 1144001 1625 629828 := h812.bit (t:=74984) rfl
  have h3250 : Residue 3 1144001 3250 962834 := h1625.sq (t:=346750) rfl
  have h6500 : Residue 3 1144001 6500 93199 := h3250.sq (t:=810357) rfl
  have h13000 : Residue 3 1144001 13000 798009 := h6500.sq (t:=7592) rfl
  have h26000 : Residue 3 1144001 26000 1055423 := h13000.sq (t:=556658) rfl
  have h52000 : Residue 3 1144001 52000 503226 := h26000.sq (t:=973703) rfl
  have h104000 : Residue 3 1144001 104000 345716 := h52000.sq (t:=221360) rfl
  have f11 : Tests 3 1144001 1144000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=104000) rfl
    (h104000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 1144001 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 1144001 10 59049 := h5.sq (t:=0) rfl
  have h21 : Residue 3 1144001 21 752060 := h10.bit (t:=9143) rfl
  have h42 : Residue 3 1144001 42 149200 := h21.sq (t:=494400) rfl
  have h85 : Residue 3 1144001 85 861625 := h42.bit (t:=58375) rfl
  have h171 : Residue 3 1144001 171 295030 := h85.bit (t:=1946845) rfl
  have h343 : Residue 3 1144001 343 722442 := h171.bit (t:=228258) rfl
  have h687 : Residue 3 1144001 687 617416 := h343.bit (t:=1368676) rfl
  have h1375 : Residue 3 1144001 1375 87512 := h687.bit (t:=999656) rfl
  have h2750 : Residue 3 1144001 2750 407450 := h1375.sq (t:=6694) rfl
  have h5500 : Residue 3 1144001 5500 365382 := h2750.sq (t:=145118) rfl
  have h11000 : Residue 3 1144001 11000 233225 := h5500.sq (t:=116699) rfl
  have h22000 : Residue 3 1144001 22000 85078 := h11000.sq (t:=47547) rfl
  have h44000 : Residue 3 1144001 44000 171757 := h22000.sq (t:=6327) rfl
  have h88000 : Residue 3 1144001 88000 113262 := h44000.sq (t:=25787) rfl
  have f13 : Tests 3 1144001 1144000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=88000) rfl
    (h88000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1144000 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f5.pair f5)).pair (f5.pair (f11.pair f13))))

theorem prime_1144001 : Prime 1144001 := lucas (a:=3) (k:=1144000) (by decide) rfl ord_3_1144001_1144000

theorem test_630_1144001 : Case 720719999 Allowed 1144001 630 1 := by
  have h0 := Residue.one 1144001 631
  have h1 : Residue 1144001 631 1 629 := h0.bit (t:=1812) rfl
  have h2 : Residue 1144001 631 2 4 := h1.sq (t:=627) rfl
  have h5 : Residue 1144001 631 5 599 := h2.bit (t:=29007) rfl
  have h11 : Residue 1144001 631 11 476 := h5.bit (t:=650505075) rfl
  have h22 : Residue 1144001 631 22 47 := h11.sq (t:=359) rfl
  have h45 : Residue 1144001 631 45 630 := h22.bit (t:=4004909) rfl
  have h90 : Residue 1144001 631 90 1 := h45.sq (t:=629) rfl
  exact early (i:=90) (by decide) (by decide) h90

theorem node_630_1144000_1 : Node 720719999 26847 Allowed 630 1144000 1 :=
  leaf (major (b:=1) prime_1144001 rfl test_630_1144001)
theorem node_630_88000_13 : Node 720719999 26847 Allowed 630 88000 13 :=
  fork (r:=13) (m:=1) (a:=630) (b:=88000) Spectrum.Records.prime_13 node_8190_88000_1 node_630_1144000_1
theorem node_630_8000_143 : Node 720719999 26847 Allowed 630 8000 143 :=
  fork (r:=11) (m:=13) (a:=630) (b:=8000) Spectrum.Records.prime_11 node_6930_8000_13 node_630_88000_13
theorem node_12870_56000_1 : Node 720719999 26847 Allowed 12870 56000 1 :=
  leaf (split_factor (a:=33) (b:=1697) (tiny (r:=33) (by decide) (by decide)) (tiny (r:=1697) (by decide) (by decide)))
theorem node_990_728000_1 : Node 720719999 26847 Allowed 990 728000 1 :=
  leaf (split_factor (a:=1593) (b:=457) (tiny (r:=1593) (by decide) (by decide)) (tiny (r:=457) (by decide) (by decide)))
theorem node_990_56000_13 : Node 720719999 26847 Allowed 990 56000 13 :=
  fork (r:=13) (m:=1) (a:=990) (b:=56000) Spectrum.Records.prime_13 node_12870_56000_1 node_990_728000_1
theorem node_1170_616000_1 : Node 720719999 26847 Allowed 1170 616000 1 :=
  leaf (split_factor (a:=961) (b:=641) (tiny (r:=961) (by decide) (by decide)) (tiny (r:=641) (by decide) (by decide)))
theorem ord_2_389_388 : Order 2 389 388 := by
  have h0 := Residue.one 2 389
  have h1 : Residue 2 389 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 389 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 389 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 389 12 206 := h6.sq (t:=10) rfl
  have h24 : Residue 2 389 24 35 := h12.sq (t:=109) rfl
  have h48 : Residue 2 389 48 58 := h24.sq (t:=3) rfl
  have h97 : Residue 2 389 97 115 := h48.bit (t:=17) rfl
  have h194 : Residue 2 389 194 388 := h97.sq (t:=33) rfl
  have h388 : Residue 2 389 388 1 := h194.sq (t:=387) rfl
  have f2 : Tests 2 389 388 2 := Tests.leaf primeTwo.arith (t:=194) rfl
    (h194.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 389 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 389 4 16 := h2.sq (t:=0) rfl
  have f97 : Tests 2 389 388 97 := Tests.leaf prime_97.arith (t:=4) rfl
    (h4.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h388 (f2.pair (f2.pair f97))

theorem prime_389 : Prime 389 := lucas (a:=2) (k:=388) (by decide) rfl ord_2_389_388

theorem ord_3_170383_170382 : Order 3 170383 170382 := by
  have h0 := Residue.one 3 170383
  have h1 : Residue 3 170383 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 170383 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 170383 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 170383 10 59049 := h5.sq (t:=0) rfl
  have h20 : Residue 3 170383 20 66689 := h10.sq (t:=20464) rfl
  have h41 : Residue 3 170383 41 86582 := h20.bit (t:=78307) rfl
  have h83 : Residue 3 170383 83 135236 := h41.bit (t:=131992) rfl
  have h166 : Residue 3 170383 166 34859 := h83.sq (t:=107339) rfl
  have h332 : Residue 3 170383 332 148708 := h166.sq (t:=7131) rfl
  have h665 : Residue 3 170383 665 8699 := h332.bit (t:=389371) rfl
  have h1331 : Residue 3 170383 1331 67647 := h665.bit (t:=1332) rfl
  have h2662 : Residue 3 170383 2662 140378 := h1331.sq (t:=26857) rfl
  have h5324 : Residue 3 170383 5324 166636 := h2662.sq (t:=115656) rfl
  have h10648 : Residue 3 170383 10648 68603 := h5324.sq (t:=162971) rfl
  have h21297 : Residue 3 170383 21297 157149 := h10648.bit (t:=82866) rfl
  have h42595 : Residue 3 170383 42595 125479 := h21297.bit (t:=434828) rfl
  have h85191 : Residue 3 170383 85191 170382 := h42595.bit (t:=277227) rfl
  have h170382 : Residue 3 170383 170382 1 := h85191.sq (t:=170381) rfl
  have f2 : Tests 3 170383 170382 2 := Tests.leaf primeTwo.arith (t:=85191) rfl
    (h85191.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 170383 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 170383 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 170383 13 60876 := h6.bit (t:=9) rfl
  have h27 : Residue 3 170383 27 995 := h13.bit (t:=65251) rfl
  have h55 : Residue 3 170383 55 73564 := h27.bit (t:=17) rfl
  have h110 : Residue 3 170383 110 127633 := h55.sq (t:=31761) rfl
  have h221 : Residue 3 170383 221 103326 := h110.bit (t:=286827) rfl
  have h443 : Residue 3 170383 443 20105 := h221.bit (t:=187981) rfl
  have h887 : Residue 3 170383 887 17264 := h443.bit (t:=7117) rfl
  have h1774 : Residue 3 170383 1774 45829 := h887.sq (t:=1749) rfl
  have h3549 : Residue 3 170383 3549 128383 := h1774.bit (t:=36980) rfl
  have h7099 : Residue 3 170383 7099 74403 := h3549.bit (t:=290208) rfl
  have h14198 : Residue 3 170383 14198 62739 := h7099.sq (t:=32490) rfl
  have h28397 : Residue 3 170383 28397 152548 := h14198.bit (t:=69305) rfl
  have h56794 : Residue 3 170383 56794 152547 := h28397.sq (t:=136579) rfl
  have f3 : Tests 3 170383 170382 3 := Tests.leaf primeThree.arith (t:=56794) rfl
    (h56794.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 170383 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 170383 9 19683 := h4.bit (t:=0) rfl
  have h18 : Residue 3 170383 18 139930 := h9.sq (t:=2273) rfl
  have h36 : Residue 3 170383 36 160923 := h18.sq (t:=114919) rfl
  have h72 : Residue 3 170383 72 40525 := h36.sq (t:=151988) rfl
  have h145 : Residue 3 170383 145 32047 := h72.bit (t:=28916) rfl
  have h291 : Residue 3 170383 291 165221 := h145.bit (t:=18082) rfl
  have h583 : Residue 3 170383 583 29105 := h291.bit (t:=480646) rfl
  have h1167 : Residue 3 170383 1167 40630 := h583.bit (t:=14915) rfl
  have h2334 : Residue 3 170383 2334 126396 := h1167.sq (t:=9688) rfl
  have f73 : Tests 3 170383 170382 73 := Tests.leaf prime_73.arith (t:=2334) rfl
    (h2334.miss (by decide) (by decide) (by decide))
  have h54 : Residue 3 170383 54 138110 := h27.sq (t:=5) rfl
  have h109 : Residue 3 170383 109 156133 := h54.bit (t:=335849) rfl
  have h219 : Residue 3 170383 219 68275 := h109.bit (t:=429224) rfl
  have h438 : Residue 3 170383 438 137511 := h219.sq (t:=27358) rfl
  have f389 : Tests 3 170383 170382 389 := Tests.leaf prime_389.arith (t:=438) rfl
    (h438.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h170382 ((f2.pair f3).pair (f73.pair f389))

theorem prime_170383 : Prime 170383 := lucas (a:=3) (k:=170382) (by decide) rfl ord_3_170383_170382

theorem test_90_170383 : Case 720719999 Allowed 170383 90 47 := by
  have h0 := Residue.one 170383 4231
  have h1 : Residue 170383 4231 1 1143 := h0.bit (t:=40) rfl
  have h2 : Residue 170383 4231 2 3301 := h1.sq (t:=308) rfl
  have h5 : Residue 170383 4231 5 3319 := h2.bit (t:=438807744) rfl
  have h11 : Residue 170383 4231 11 3078 := h5.bit (t:=443606335) rfl
  have h22 : Residue 170383 4231 22 875 := h11.sq (t:=2239) rfl
  have h45 : Residue 170383 4231 45 3183 := h22.bit (t:=30831832) rfl
  have h90 : Residue 170383 4231 90 2475 := h45.sq (t:=2394) rfl
  exact no_return (h90.miss (by decide) (by decide) (by decide))

theorem node_90_8008000_1 : Node 720719999 26847 Allowed 90 8008000 1 :=
  leaf (split_factor (a:=170383) (b:=47) (major (b:=47) prime_170383 rfl test_90_170383) (tiny (r:=47) (by decide) (by decide)))
theorem node_90_616000_13 : Node 720719999 26847 Allowed 90 616000 13 :=
  fork (r:=13) (m:=1) (a:=90) (b:=616000) Spectrum.Records.prime_13 node_1170_616000_1 node_90_8008000_1
theorem node_90_56000_143 : Node 720719999 26847 Allowed 90 56000 143 :=
  fork (r:=11) (m:=13) (a:=90) (b:=56000) Spectrum.Records.prime_11 node_990_56000_13 node_90_616000_13
theorem node_90_8000_1001 : Node 720719999 26847 Allowed 90 8000 1001 :=
  fork (r:=7) (m:=143) (a:=90) (b:=8000) Spectrum.Records.prime_7 node_630_8000_143 node_90_56000_143
theorem node_90_1600_5005 : Node 720719999 26847 Allowed 90 1600 5005 :=
  fork (r:=5) (m:=1001) (a:=90) (b:=1600) five_prime node_450_1600_1001 node_90_8000_1001
theorem node_90_320_25025 : Node 720719999 26847 Allowed 90 320 25025 :=
  fork (r:=5) (m:=5005) (a:=90) (b:=320) five_prime node_450_320_5005 node_90_1600_5005
theorem node_90_64_125125 : Node 720719999 26847 Allowed 90 64 125125 :=
  fork (r:=5) (m:=25025) (a:=90) (b:=64) five_prime node_450_64_25025 node_90_320_25025
theorem node_18018_40000_1 : Node 720719999 26847 Allowed 18018 40000 1 :=
  leaf (split_factor (a:=221) (b:=181) (tiny (r:=221) (by decide) (by decide)) (tiny (r:=181) (by decide) (by decide)))
theorem node_1386_520000_1 : Node 720719999 26847 Allowed 1386 520000 1 :=
  leaf (split_factor (a:=331) (b:=1571) (tiny (r:=331) (by decide) (by decide)) (tiny (r:=1571) (by decide) (by decide)))
theorem node_1386_40000_13 : Node 720719999 26847 Allowed 1386 40000 13 :=
  fork (r:=13) (m:=1) (a:=1386) (b:=40000) Spectrum.Records.prime_13 node_18018_40000_1 node_1386_520000_1
theorem ord_34_48889_48888 : Order 34 48889 48888 := by
  have h0 := Residue.one 34 48889
  have h1 : Residue 34 48889 1 34 := h0.bit (t:=0) rfl
  have h2 : Residue 34 48889 2 1156 := h1.sq (t:=0) rfl
  have h5 : Residue 34 48889 5 17543 := h2.bit (t:=929) rfl
  have h11 : Residue 34 48889 11 20196 := h5.bit (t:=214030) rfl
  have h23 : Residue 34 48889 23 12404 := h11.bit (t:=283660) rfl
  have h47 : Residue 34 48889 47 41455 := h23.bit (t:=107001) rfl
  have h95 : Residue 34 48889 95 37167 := h47.bit (t:=1195147) rfl
  have h190 : Residue 34 48889 190 27194 := h95.sq (t:=28255) rfl
  have h381 : Residue 34 48889 381 46480 := h190.bit (t:=514296) rfl
  have h763 : Residue 34 48889 763 44439 := h381.bit (t:=1502449) rfl
  have h1527 : Residue 34 48889 1527 34581 := h763.bit (t:=1373397) rfl
  have h3055 : Residue 34 48889 3055 16668 := h1527.bit (t:=831654) rfl
  have h6111 : Residue 34 48889 6111 14148 := h3055.bit (t:=193212) rfl
  have h12222 : Residue 34 48889 12222 14338 := h6111.sq (t:=4094) rfl
  have h24444 : Residue 34 48889 24444 48888 := h12222.sq (t:=4204) rfl
  have h48888 : Residue 34 48889 48888 1 := h24444.sq (t:=48887) rfl
  have f2 : Tests 34 48889 48888 2 := Tests.leaf primeTwo.arith (t:=24444) rfl
    (h24444.miss (by decide) (by decide) (by decide))
  have h3 : Residue 34 48889 3 39304 := h1.bit (t:=0) rfl
  have h7 : Residue 34 48889 7 39662 := h3.bit (t:=1074338) rfl
  have h15 : Residue 34 48889 15 7185 := h7.bit (t:=1093999) rfl
  have h31 : Residue 34 48889 31 10772 := h15.bit (t:=35902) rfl
  have h63 : Residue 34 48889 63 27823 := h31.bit (t:=80697) rfl
  have h127 : Residue 34 48889 127 28479 := h63.bit (t:=538363) rfl
  have h254 : Residue 34 48889 254 33820 := h127.sq (t:=16589) rfl
  have h509 : Residue 34 48889 509 39883 := h254.bit (t:=795453) rfl
  have h1018 : Residue 34 48889 1018 1185 := h509.sq (t:=32536) rfl
  have h2037 : Residue 34 48889 2037 27986 := h1018.bit (t:=976) rfl
  have h4074 : Residue 34 48889 4074 14416 := h2037.sq (t:=16020) rfl
  have h8148 : Residue 34 48889 8148 42806 := h4074.sq (t:=4250) rfl
  have h16296 : Residue 34 48889 16296 42805 := h8148.sq (t:=37479) rfl
  have f3 : Tests 34 48889 48888 3 := Tests.leaf primeThree.arith (t:=16296) rfl
    (h16296.miss (by decide) (by decide) (by decide))
  have h6 : Residue 34 48889 6 9794 := h3.sq (t:=31598) rfl
  have h13 : Residue 34 48889 13 26523 := h6.bit (t:=66709) rfl
  have h27 : Residue 34 48889 27 47405 := h13.bit (t:=489229) rfl
  have h54 : Residue 34 48889 54 2251 := h27.sq (t:=45966) rfl
  have h109 : Residue 34 48889 109 42087 := h54.bit (t:=3523) rfl
  have h218 : Residue 34 48889 218 18210 := h109.sq (t:=36231) rfl
  have h436 : Residue 34 48889 436 38902 := h218.sq (t:=6782) rfl
  have h873 : Residue 34 48889 873 29150 := h436.bit (t:=1052474) rfl
  have h1746 : Residue 34 48889 1746 31680 := h873.sq (t:=17380) rfl
  have h3492 : Residue 34 48889 3492 29008 := h1746.sq (t:=20528) rfl
  have h6984 : Residue 34 48889 6984 35485 := h3492.sq (t:=17211) rfl
  have f7 : Tests 34 48889 48888 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=6984) rfl
    (h6984.miss (by decide) (by decide) (by decide))
  have h126 : Residue 34 48889 126 10903 := h63.sq (t:=15834) rfl
  have h252 : Residue 34 48889 252 26250 := h126.sq (t:=2431) rfl
  have h504 : Residue 34 48889 504 20934 := h252.sq (t:=14094) rfl
  have f97 : Tests 34 48889 48888 97 := Tests.leaf prime_97.arith (t:=504) rfl
    (h504.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h48888 ((f2.pair (f2.pair f2)).pair ((f3.pair f3).pair (f7.pair f97)))

theorem prime_48889 : Prime 48889 := lucas (a:=34) (k:=48888) (by decide) rfl ord_34_48889_48888

theorem test_1638_48889 : Case 720719999 Allowed 48889 1638 9 := by
  exact lower_tail (by decide)

theorem node_1638_440000_1 : Node 720719999 26847 Allowed 1638 440000 1 :=
  leaf (split_factor (a:=48889) (b:=9) (major (b:=9) prime_48889 rfl test_1638_48889) (tiny (r:=9) (by decide) (by decide)))
theorem ord_2_272381_272380 : Order 2 272381 272380 := by
  have h0 := Residue.one 2 272381
  have h1 : Residue 2 272381 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 272381 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 272381 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 272381 8 256 := h4.sq (t:=0) rfl
  have h16 : Residue 2 272381 16 65536 := h8.sq (t:=0) rfl
  have h33 : Residue 2 272381 33 127376 := h16.bit (t:=31536) rfl
  have h66 : Residue 2 272381 66 271111 := h33.sq (t:=59565) rfl
  have h132 : Residue 2 272381 132 250995 := h66.sq (t:=269846) rfl
  have h265 : Residue 2 272381 265 66594 := h132.bit (t:=462576) rfl
  have h531 : Residue 2 272381 531 251550 := h265.bit (t:=32562) rfl
  have h1063 : Residue 2 272381 1063 55256 := h531.bit (t:=464624) rfl
  have h2127 : Residue 2 272381 2127 213814 := h1063.bit (t:=22418) rfl
  have h4255 : Residue 2 272381 4255 271493 := h2127.bit (t:=335679) rfl
  have h8511 : Residue 2 272381 8511 215183 := h4255.bit (t:=541215) rfl
  have h17023 : Residue 2 272381 17023 86026 := h8511.bit (t:=339992) rfl
  have h34047 : Residue 2 272381 34047 34193 := h17023.bit (t:=54339) rfl
  have h68095 : Residue 2 272381 68095 203994 := h34047.bit (t:=8584) rfl
  have h136190 : Residue 2 272381 136190 272380 := h68095.sq (t:=152776) rfl
  have h272380 : Residue 2 272381 272380 1 := h136190.sq (t:=272379) rfl
  have f2 : Tests 2 272381 272380 2 := Tests.leaf primeTwo.arith (t:=136190) rfl
    (h136190.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 272381 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 272381 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 272381 13 8192 := h6.bit (t:=0) rfl
  have h26 : Residue 2 272381 26 103138 := h13.sq (t:=246) rfl
  have h53 : Residue 2 272381 53 31321 := h26.bit (t:=78107) rfl
  have h106 : Residue 2 272381 106 161060 := h53.sq (t:=3601) rfl
  have h212 : Residue 2 272381 212 119065 := h106.sq (t:=95235) rfl
  have h425 : Residue 2 272381 425 265398 := h212.bit (t:=104092) rfl
  have h851 : Residue 2 272381 851 12180 := h425.bit (t:=517188) rfl
  have h1702 : Residue 2 272381 1702 177136 := h851.sq (t:=544) rfl
  have h3404 : Residue 2 272381 3404 233201 := h1702.sq (t:=115195) rfl
  have h6809 : Residue 2 272381 6809 138549 := h3404.bit (t:=399313) rfl
  have h13619 : Residue 2 272381 13619 93614 := h6809.bit (t:=140948) rfl
  have h27238 : Residue 2 272381 27238 267083 := h13619.sq (t:=32173) rfl
  have h54476 : Residue 2 272381 54476 13561 := h27238.sq (t:=261888) rfl
  have f5 : Tests 2 272381 272380 5 := Tests.leaf five_prime.arith (t:=54476) rfl
    (h54476.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 272381 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 272381 10 1024 := h5.sq (t:=0) rfl
  have h20 : Residue 2 272381 20 231433 := h10.sq (t:=3) rfl
  have f13619 : Tests 2 272381 272380 13619 := Tests.leaf prime_13619.arith (t:=20) rfl
    (h20.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h272380 ((f2.pair f2).pair (f5.pair f13619))

theorem prime_272381 : Prime 272381 := lucas (a:=2) (k:=272380) (by decide) rfl ord_2_272381_272380

theorem test_126_272381 : Case 720719999 Allowed 272381 126 21 := by
  have h0 := Residue.one 272381 2647
  have h1 : Residue 272381 2647 1 2387 := h0.bit (t:=102) rfl
  have h3 : Residue 272381 2647 3 80 := h1.bit (t:=586310547) rfl
  have h7 : Residue 272381 2647 7 963 := h3.bit (t:=658571) rfl
  have h15 : Residue 272381 2647 15 1937 := h7.bit (t:=95427916) rfl
  have h31 : Residue 272381 2647 31 205 := h15.bit (t:=386084272) rfl
  have h63 : Residue 272381 2647 63 316 := h31.bit (t:=4324447) rfl
  have h126 : Residue 272381 2647 126 1917 := h63.sq (t:=37) rfl
  exact no_return (h126.miss (by decide) (by decide) (by decide))

theorem node_126_5720000_1 : Node 720719999 26847 Allowed 126 5720000 1 :=
  leaf (split_factor (a:=272381) (b:=21) (major (b:=21) prime_272381 rfl test_126_272381) (tiny (r:=21) (by decide) (by decide)))
theorem node_126_440000_13 : Node 720719999 26847 Allowed 126 440000 13 :=
  fork (r:=13) (m:=1) (a:=126) (b:=440000) Spectrum.Records.prime_13 node_1638_440000_1 node_126_5720000_1
theorem node_126_40000_143 : Node 720719999 26847 Allowed 126 40000 143 :=
  fork (r:=11) (m:=13) (a:=126) (b:=40000) Spectrum.Records.prime_11 node_1386_40000_13 node_126_440000_13
theorem ord_3_280001_280000 : Order 3 280001 280000 := by
  have h0 := Residue.one 3 280001
  have h1 : Residue 3 280001 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 280001 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 280001 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 280001 8 6561 := h4.sq (t:=0) rfl
  have h17 : Residue 3 280001 17 59702 := h8.bit (t:=461) rfl
  have h34 : Residue 3 280001 34 196075 := h17.sq (t:=12729) rfl
  have h68 : Residue 3 280001 68 148321 := h34.sq (t:=137304) rfl
  have h136 : Residue 3 280001 136 473 := h68.sq (t:=78568) rfl
  have h273 : Residue 3 280001 273 111185 := h136.bit (t:=2) rfl
  have h546 : Residue 3 280001 546 60075 := h273.sq (t:=44150) rfl
  have h1093 : Residue 3 280001 1093 218208 := h546.bit (t:=38667) rfl
  have h2187 : Residue 3 280001 2187 3636 := h1093.bit (t:=510156) rfl
  have h4375 : Residue 3 280001 4375 181347 := h2187.bit (t:=141) rfl
  have h8750 : Residue 3 280001 8750 56957 := h4375.sq (t:=117452) rfl
  have h17500 : Residue 3 280001 17500 8263 := h8750.sq (t:=11586) rfl
  have h35000 : Residue 3 280001 35000 236926 := h17500.sq (t:=243) rfl
  have h70000 : Residue 3 280001 70000 168999 := h35000.sq (t:=200477) rfl
  have h140000 : Residue 3 280001 140000 280000 := h70000.sq (t:=102001) rfl
  have h280000 : Residue 3 280001 280000 1 := h140000.sq (t:=279999) rfl
  have f2 : Tests 3 280001 280000 2 := Tests.leaf primeTwo.arith (t:=140000) rfl
    (h140000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 280001 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 280001 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 280001 13 194318 := h6.bit (t:=5) rfl
  have h27 : Residue 3 280001 27 130808 := h13.bit (t:=404564) rfl
  have h54 : Residue 3 280001 54 151755 := h27.sq (t:=61109) rfl
  have h109 : Residue 3 280001 109 173331 := h54.bit (t:=246744) rfl
  have h218 : Residue 3 280001 218 88263 := h109.sq (t:=107298) rfl
  have h437 : Residue 3 280001 437 228040 := h218.bit (t:=83467) rfl
  have h875 : Residue 3 280001 875 247636 := h437.bit (t:=557164) rfl
  have h1750 : Residue 3 280001 1750 9484 := h875.sq (t:=219012) rfl
  have h3500 : Residue 3 280001 3500 65935 := h1750.sq (t:=321) rfl
  have h7000 : Residue 3 280001 7000 128699 := h3500.sq (t:=15526) rfl
  have h14000 : Residue 3 280001 14000 253447 := h7000.sq (t:=59154) rfl
  have h28000 : Residue 3 280001 28000 72398 := h14000.sq (t:=229411) rfl
  have h56000 : Residue 3 280001 56000 131685 := h28000.sq (t:=18719) rfl
  have f5 : Tests 3 280001 280000 5 := Tests.leaf five_prime.arith (t:=56000) rfl
    (h56000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 3 280001 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 280001 19 257317 := h9.bit (t:=4150) rfl
  have h39 : Residue 3 280001 39 46055 := h19.bit (t:=709412) rfl
  have h78 : Residue 3 280001 78 55450 := h39.sq (t:=7575) rfl
  have h156 : Residue 3 280001 156 11519 := h78.sq (t:=10981) rfl
  have h312 : Residue 3 280001 312 246888 := h156.sq (t:=473) rfl
  have h625 : Residue 3 280001 625 240560 := h312.bit (t:=653072) rfl
  have h1250 : Residue 3 280001 1250 186926 := h625.sq (t:=206674) rfl
  have h2500 : Residue 3 280001 2500 4686 := h1250.sq (t:=124790) rfl
  have h5000 : Residue 3 280001 5000 118518 := h2500.sq (t:=78) rfl
  have h10000 : Residue 3 280001 10000 266159 := h5000.sq (t:=50165) rfl
  have h20000 : Residue 3 280001 20000 80280 := h10000.sq (t:=253001) rfl
  have h40000 : Residue 3 280001 40000 95383 := h20000.sq (t:=23017) rfl
  have f7 : Tests 3 280001 280000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=40000) rfl
    (h40000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h280000 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f5.pair f5)).pair (f5.pair (f5.pair f7))))

theorem prime_280001 : Prime 280001 := lucas (a:=3) (k:=280000) (by decide) rfl ord_3_280001_280000

theorem test_2574_280001 : Case 720719999 Allowed 280001 2574 1 := by
  exact composite_q (nonprime (a:=5) (b:=515) (by decide) (by decide) rfl)

theorem node_2574_280000_1 : Node 720719999 26847 Allowed 2574 280000 1 :=
  leaf (major (b:=1) prime_280001 rfl test_2574_280001)
theorem ord_17_311_310 : Order 17 311 310 := by
  have h0 := Residue.one 17 311
  have h1 : Residue 17 311 1 17 := h0.bit (t:=0) rfl
  have h2 : Residue 17 311 2 289 := h1.sq (t:=0) rfl
  have h4 : Residue 17 311 4 173 := h2.sq (t:=268) rfl
  have h9 : Residue 17 311 9 308 := h4.bit (t:=1635) rfl
  have h19 : Residue 17 311 19 153 := h9.bit (t:=5185) rfl
  have h38 : Residue 17 311 38 84 := h19.sq (t:=75) rfl
  have h77 : Residue 17 311 77 217 := h38.bit (t:=385) rfl
  have h155 : Residue 17 311 155 310 := h77.bit (t:=2573) rfl
  have h310 : Residue 17 311 310 1 := h155.sq (t:=309) rfl
  have f2 : Tests 17 311 310 2 := Tests.leaf primeTwo.arith (t:=155) rfl
    (h155.miss (by decide) (by decide) (by decide))
  have h3 : Residue 17 311 3 248 := h1.bit (t:=15) rfl
  have h7 : Residue 17 311 7 297 := h3.bit (t:=3361) rfl
  have h15 : Residue 17 311 15 222 := h7.bit (t:=4821) rfl
  have h31 : Residue 17 311 31 305 := h15.bit (t:=2693) rfl
  have h62 : Residue 17 311 62 36 := h31.sq (t:=299) rfl
  have f5 : Tests 17 311 310 5 := Tests.leaf five_prime.arith (t:=62) rfl
    (h62.miss (by decide) (by decide) (by decide))
  have h5 : Residue 17 311 5 142 := h2.bit (t:=4565) rfl
  have h10 : Residue 17 311 10 260 := h5.sq (t:=64) rfl
  have f31 : Tests 17 311 310 31 := Tests.leaf prime_31.arith (t:=10) rfl
    (h10.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h310 (f2.pair (f5.pair f31))

theorem prime_311 : Prime 311 := lucas (a:=17) (k:=310) (by decide) rfl ord_17_311_310

theorem ord_2_95789_95788 : Order 2 95789 95788 := by
  have h0 := Residue.one 2 95789
  have h1 : Residue 2 95789 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 95789 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 95789 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 95789 11 2048 := h5.bit (t:=0) rfl
  have h23 : Residue 2 95789 23 54965 := h11.bit (t:=87) rfl
  have h46 : Residue 2 95789 46 61954 := h23.sq (t:=31539) rfl
  have h93 : Residue 2 95789 93 65772 := h46.bit (t:=80140) rfl
  have h187 : Residue 2 95789 187 57910 := h93.bit (t:=90322) rfl
  have h374 : Residue 2 95789 374 90999 := h187.sq (t:=35009) rfl
  have h748 : Residue 2 95789 748 50529 := h374.sq (t:=86448) rfl
  have h1496 : Residue 2 95789 1496 19835 := h748.sq (t:=26654) rfl
  have h2993 : Residue 2 95789 2993 43604 := h1496.bit (t:=8214) rfl
  have h5986 : Residue 2 95789 5986 88744 := h2993.sq (t:=19848) rfl
  have h11973 : Residue 2 95789 11973 26646 := h5986.bit (t:=164434) rfl
  have h23947 : Residue 2 95789 23947 42496 := h11973.bit (t:=14824) rfl
  have h47894 : Residue 2 95789 47894 95788 := h23947.sq (t:=18852) rfl
  have h95788 : Residue 2 95789 95788 1 := h47894.sq (t:=95787) rfl
  have f2 : Tests 2 95789 95788 2 := Tests.leaf primeTwo.arith (t:=47894) rfl
    (h47894.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 95789 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 95789 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 95789 13 8192 := h6.bit (t:=0) rfl
  have h26 : Residue 2 95789 26 56564 := h13.sq (t:=700) rfl
  have h53 : Residue 2 95789 53 75414 := h26.bit (t:=66802) rfl
  have h106 : Residue 2 95789 106 86888 := h53.sq (t:=59372) rfl
  have h213 : Residue 2 95789 213 20596 := h106.bit (t:=157628) rfl
  have h427 : Residue 2 95789 427 83048 := h213.bit (t:=8856) rfl
  have h855 : Residue 2 95789 855 37241 := h427.bit (t:=144003) rfl
  have h1710 : Residue 2 95789 1710 58939 := h855.sq (t:=14478) rfl
  have h3421 : Residue 2 95789 3421 35272 := h1710.bit (t:=72530) rfl
  have h6842 : Residue 2 95789 6842 6452 := h3421.sq (t:=12988) rfl
  have h13684 : Residue 2 95789 13684 55878 := h6842.sq (t:=434) rfl
  have f7 : Tests 2 95789 95788 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=13684) rfl
    (h13684.miss (by decide) (by decide) (by decide))
  have h4 : Residue 2 95789 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 95789 8 256 := h4.sq (t:=0) rfl
  have h17 : Residue 2 95789 17 35283 := h8.bit (t:=1) rfl
  have h34 : Residue 2 95789 34 16245 := h17.sq (t:=12996) rfl
  have h68 : Residue 2 95789 68 1330 := h34.sq (t:=2755) rfl
  have h136 : Residue 2 95789 136 44698 := h68.sq (t:=18) rfl
  have h272 : Residue 2 95789 272 40031 := h136.sq (t:=20857) rfl
  have h544 : Residue 2 95789 544 26780 := h272.sq (t:=16729) rfl
  have h1088 : Residue 2 95789 1088 91946 := h544.sq (t:=7486) rfl
  have h2177 : Residue 2 95789 2177 34286 := h1088.bit (t:=176514) rfl
  have h4354 : Residue 2 95789 4354 7188 := h2177.sq (t:=12272) rfl
  have h8708 : Residue 2 95789 8708 37073 := h4354.sq (t:=539) rfl
  have f11 : Tests 2 95789 95788 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=8708) rfl
    (h8708.miss (by decide) (by decide) (by decide))
  have h9 : Residue 2 95789 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 95789 19 45343 := h9.bit (t:=5) rfl
  have h38 : Residue 2 95789 38 68342 := h19.sq (t:=21463) rfl
  have h77 : Residue 2 95789 77 10437 := h38.bit (t:=97519) rfl
  have h154 : Residue 2 95789 154 18876 := h77.sq (t:=1137) rfl
  have h308 : Residue 2 95789 308 64085 := h154.sq (t:=3719) rfl
  have f311 : Tests 2 95789 95788 311 := Tests.leaf prime_311.arith (t:=308) rfl
    (h308.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h95788 ((f2.pair f2).pair (f7.pair (f11.pair f311)))

theorem prime_95789 : Prime 95789 := lucas (a:=2) (k:=95788) (by decide) rfl ord_2_95789_95788

theorem ord_2_191579_191578 : Order 2 191579 191578 := by
  have h0 := Residue.one 2 191579
  have h1 : Residue 2 191579 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 191579 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 191579 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 191579 11 2048 := h5.bit (t:=0) rfl
  have h23 : Residue 2 191579 23 150711 := h11.bit (t:=43) rfl
  have h46 : Residue 2 191579 46 7702 := h23.sq (t:=118561) rfl
  have h93 : Residue 2 191579 93 54207 := h46.bit (t:=619) rfl
  have h187 : Residue 2 191579 187 111873 := h93.bit (t:=30675) rfl
  have h374 : Residue 2 191579 374 95217 := h187.sq (t:=65328) rfl
  have h748 : Residue 2 191579 748 184072 := h374.sq (t:=47323) rfl
  have h1496 : Residue 2 191579 1496 30823 := h748.sq (t:=176859) rfl
  have h2993 : Residue 2 191579 2993 34136 := h1496.bit (t:=9918) rfl
  have h5986 : Residue 2 191579 5986 83018 := h2993.sq (t:=6082) rfl
  have h11973 : Residue 2 191579 11973 59177 := h5986.bit (t:=71949) rfl
  have h23947 : Residue 2 191579 23947 89576 := h11973.bit (t:=36558) rfl
  have h47894 : Residue 2 191579 47894 148098 := h23947.sq (t:=41882) rfl
  have h95789 : Residue 2 191579 95789 191578 := h47894.bit (t:=228970) rfl
  have h191578 : Residue 2 191579 191578 1 := h95789.sq (t:=191577) rfl
  have f2 : Tests 2 191579 191578 2 := Tests.leaf primeTwo.arith (t:=95789) rfl
    (h95789.miss (by decide) (by decide) (by decide))
  have f95789 : Tests 2 191579 191578 95789 := Tests.leaf prime_95789.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h191578 (f2.pair f95789)

theorem prime_191579 : Prime 191579 := lucas (a:=2) (k:=191578) (by decide) rfl ord_2_191579_191578

theorem test_198_191579 : Case 720719999 Allowed 191579 198 19 := by
  exact composite_q (nonprime (a:=53) (b:=71) (by decide) (by decide) rfl)

theorem node_198_3640000_1 : Node 720719999 26847 Allowed 198 3640000 1 :=
  leaf (split_factor (a:=191579) (b:=19) (major (b:=19) prime_191579 rfl test_198_191579) (tiny (r:=19) (by decide) (by decide)))
theorem node_198_280000_13 : Node 720719999 26847 Allowed 198 280000 13 :=
  fork (r:=13) (m:=1) (a:=198) (b:=280000) Spectrum.Records.prime_13 node_2574_280000_1 node_198_3640000_1
theorem ord_5_57037_57036 : Order 5 57037 57036 := by
  have h0 := Residue.one 5 57037
  have h1 : Residue 5 57037 1 5 := h0.bit (t:=0) rfl
  have h3 : Residue 5 57037 3 125 := h1.bit (t:=0) rfl
  have h6 : Residue 5 57037 6 15625 := h3.sq (t:=0) rfl
  have h13 : Residue 5 57037 13 54288 := h6.bit (t:=21401) rfl
  have h27 : Residue 5 57037 27 26511 := h13.bit (t:=258357) rfl
  have h55 : Residue 5 57037 55 1961 := h27.bit (t:=61612) rfl
  have h111 : Residue 5 57037 111 6136 := h55.bit (t:=337) rfl
  have h222 : Residue 5 57037 222 6076 := h111.sq (t:=660) rfl
  have h445 : Residue 5 57037 445 17148 := h222.bit (t:=3236) rfl
  have h891 : Residue 5 57037 891 26771 := h445.bit (t:=25777) rfl
  have h1782 : Residue 5 57037 1782 16536 := h891.sq (t:=12565) rfl
  have h3564 : Residue 5 57037 3564 3918 := h1782.sq (t:=4794) rfl
  have h7129 : Residue 5 57037 7129 38855 := h3564.bit (t:=1345) rfl
  have h14259 : Residue 5 57037 14259 50397 := h7129.bit (t:=132344) rfl
  have h28518 : Residue 5 57037 28518 57036 := h14259.sq (t:=44529) rfl
  have h57036 : Residue 5 57037 57036 1 := h28518.sq (t:=57035) rfl
  have f2 : Tests 5 57037 57036 2 := Tests.leaf primeTwo.arith (t:=28518) rfl
    (h28518.miss (by decide) (by decide) (by decide))
  have h2 : Residue 5 57037 2 25 := h1.sq (t:=0) rfl
  have h4 : Residue 5 57037 4 625 := h2.sq (t:=0) rfl
  have h9 : Residue 5 57037 9 13867 := h4.bit (t:=34) rfl
  have h18 : Residue 5 57037 18 21962 := h9.sq (t:=3371) rfl
  have h37 : Residue 5 57037 37 8786 := h18.bit (t:=42282) rfl
  have h74 : Residue 5 57037 74 22735 := h37.sq (t:=1353) rfl
  have h148 : Residue 5 57037 148 10931 := h74.sq (t:=9062) rfl
  have h297 : Residue 5 57037 297 28267 := h148.bit (t:=10474) rfl
  have h594 : Residue 5 57037 594 48993 := h297.sq (t:=14008) rfl
  have h1188 : Residue 5 57037 1188 25978 := h594.sq (t:=42083) rfl
  have h2376 : Residue 5 57037 2376 51737 := h1188.sq (t:=11831) rfl
  have h4753 : Residue 5 57037 4753 24906 := h2376.bit (t:=234647) rfl
  have h9506 : Residue 5 57037 9506 31461 := h4753.sq (t:=10875) rfl
  have h19012 : Residue 5 57037 19012 31460 := h9506.sq (t:=17353) rfl
  have f3 : Tests 5 57037 57036 3 := Tests.leaf primeThree.arith (t:=19012) rfl
    (h19012.miss (by decide) (by decide) (by decide))
  have h7 : Residue 5 57037 7 21088 := h3.bit (t:=1) rfl
  have h15 : Residue 5 57037 15 45349 := h7.bit (t:=38983) rfl
  have h31 : Residue 5 57037 31 28645 := h15.bit (t:=180280) rfl
  have h63 : Residue 5 57037 63 8715 := h31.bit (t:=71930) rfl
  have h127 : Residue 5 57037 127 3779 := h63.bit (t:=6658) rfl
  have h254 : Residue 5 57037 254 21591 := h127.sq (t:=250) rfl
  have h509 : Residue 5 57037 509 39400 := h254.bit (t:=40865) rfl
  have h1018 : Residue 5 57037 1018 41008 := h509.sq (t:=27216) rfl
  have h2037 : Residue 5 57037 2037 56891 := h1018.bit (t:=147417) rfl
  have h4074 : Residue 5 57037 4074 21316 := h2037.sq (t:=56745) rfl
  have h8148 : Residue 5 57037 8148 15114 := h4074.sq (t:=7966) rfl
  have f7 : Tests 5 57037 57036 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=8148) rfl
    (h8148.miss (by decide) (by decide) (by decide))
  have h36 : Residue 5 57037 36 24572 := h18.sq (t:=8456) rfl
  have h73 : Residue 5 57037 73 4547 := h36.bit (t:=52929) rfl
  have h147 : Residue 5 57037 147 25001 := h73.bit (t:=1812) rfl
  have h294 : Residue 5 57037 294 38555 := h147.sq (t:=10958) rfl
  have h588 : Residue 5 57037 588 46768 := h294.sq (t:=26061) rfl
  have f97 : Tests 5 57037 57036 97 := Tests.leaf prime_97.arith (t:=588) rfl
    (h588.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h57036 ((f2.pair (f2.pair f3)).pair (f7.pair (f7.pair f97)))


end Spectrum.Records.Large
