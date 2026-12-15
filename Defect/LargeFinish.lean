module

public import Defect.LargeMiddle

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace Spectrum.Records.Large
open Arithmetic (Order Tests Residue certifyOrder)
theorem prime_57037 : Prime 57037 := lucas (a:=5) (k:=57036) (by decide) rfl ord_5_57037_57036

theorem ord_2_1026667_1026666 : Order 2 1026667 1026666 := by
  have h0 := Residue.one 2 1026667
  have h1 : Residue 2 1026667 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 1026667 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 1026667 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 1026667 15 32768 := h7.bit (t:=0) rfl
  have h31 : Residue 2 1026667 31 722951 := h15.bit (t:=2091) rfl
  have h62 : Residue 2 1026667 62 458707 := h31.sq (t:=509082) rfl
  have h125 : Residue 2 1026667 125 607067 := h62.bit (t:=409893) rfl
  have h250 : Residue 2 1026667 250 9503 := h125.sq (t:=358958) rfl
  have h501 : Residue 2 1026667 501 947293 := h250.bit (t:=175) rfl
  have h1002 : Residue 2 1026667 1002 603164 := h501.sq (t:=874055) rfl
  have h2005 : Residue 2 1026667 2005 345554 := h1002.bit (t:=708714) rfl
  have h4010 : Residue 2 1026667 4010 34814 := h2005.sq (t:=116306) rfl
  have h8020 : Residue 2 1026667 8020 547536 := h4010.sq (t:=1180) rfl
  have h16041 : Residue 2 1026667 16041 361253 := h8020.bit (t:=584017) rfl
  have h32083 : Residue 2 1026667 32083 988609 := h16041.bit (t:=254227) rfl
  have h64166 : Residue 2 1026667 64166 810894 := h32083.sq (t:=951961) rfl
  have h128333 : Residue 2 1026667 128333 358159 := h64166.bit (t:=1280939) rfl
  have h256666 : Residue 2 1026667 256666 960966 := h128333.sq (t:=124945) rfl
  have h513333 : Residue 2 1026667 513333 1026666 := h256666.bit (t:=1798938) rfl
  have h1026666 : Residue 2 1026667 1026666 1 := h513333.sq (t:=1026665) rfl
  have f2 : Tests 2 1026667 1026666 2 := Tests.leaf primeTwo.arith (t:=513333) rfl
    (h513333.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 1026667 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 1026667 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 1026667 10 1024 := h5.sq (t:=0) rfl
  have h20 : Residue 2 1026667 20 21909 := h10.sq (t:=1) rfl
  have h41 : Residue 2 1026667 41 74917 := h20.bit (t:=935) rfl
  have h83 : Residue 2 1026667 83 563467 := h41.bit (t:=10933) rfl
  have h167 : Residue 2 1026667 167 687346 := h83.bit (t:=618496) rfl
  have h334 : Residue 2 1026667 334 90325 := h167.sq (t:=460173) rfl
  have h668 : Residue 2 1026667 668 709643 := h334.sq (t:=7946) rfl
  have h1336 : Residue 2 1026667 1336 703945 := h668.sq (t:=490512) rfl
  have h2673 : Residue 2 1026667 2673 564272 := h1336.bit (t:=965334) rfl
  have h5347 : Residue 2 1026667 5347 173213 := h2673.bit (t:=620265) rfl
  have h10694 : Residue 2 1026667 10694 453628 := h5347.sq (t:=29223) rfl
  have h21388 : Residue 2 1026667 21388 415573 := h10694.sq (t:=200433) rfl
  have h42777 : Residue 2 1026667 42777 257848 := h21388.bit (t:=336430) rfl
  have h85555 : Residue 2 1026667 85555 352369 := h42777.bit (t:=129517) rfl
  have h171111 : Residue 2 1026667 171111 690363 := h85555.bit (t:=241877) rfl
  have h342222 : Residue 2 1026667 342222 690362 := h171111.sq (t:=464221) rfl
  have f3 : Tests 2 1026667 1026666 3 := Tests.leaf primeThree.arith (t:=342222) rfl
    (h342222.miss (by decide) (by decide) (by decide))
  have h4 : Residue 2 1026667 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 1026667 9 512 := h4.bit (t:=0) rfl
  have h18 : Residue 2 1026667 18 262144 := h9.sq (t:=0) rfl
  have f57037 : Tests 2 1026667 1026666 57037 := Tests.leaf prime_57037.arith (t:=18) rfl
    (h18.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1026666 ((f2.pair f3).pair (f3.pair f57037))

theorem prime_1026667 : Prime 1026667 := lucas (a:=2) (k:=1026666) (by decide) rfl ord_2_1026667_1026666

theorem test_234_1026667 : Case 720719999 Allowed 1026667 234 3 := by
  exact composite_q (nonprime (a:=19) (b:=37) (by decide) (by decide) rfl)

theorem node_234_3080000_1 : Node 720719999 26847 Allowed 234 3080000 1 :=
  leaf (split_factor (a:=1026667) (b:=3) (major (b:=3) prime_1026667 rfl test_234_1026667) (tiny (r:=3) (by decide) (by decide)))
theorem node_18_40040000_1 : Node 720719999 26847 Allowed 18 40040000 1 :=
  leaf (split_factor (a:=52893) (b:=757) (split_factor (a:=81) (b:=653) (tiny (r:=81) (by decide) (by decide)) (tiny (r:=653) (by decide) (by decide))) (tiny (r:=757) (by decide) (by decide)))
theorem node_18_3080000_13 : Node 720719999 26847 Allowed 18 3080000 13 :=
  fork (r:=13) (m:=1) (a:=18) (b:=3080000) Spectrum.Records.prime_13 node_234_3080000_1 node_18_40040000_1
theorem node_18_280000_143 : Node 720719999 26847 Allowed 18 280000 143 :=
  fork (r:=11) (m:=13) (a:=18) (b:=280000) Spectrum.Records.prime_11 node_198_280000_13 node_18_3080000_13
theorem node_18_40000_1001 : Node 720719999 26847 Allowed 18 40000 1001 :=
  fork (r:=7) (m:=143) (a:=18) (b:=40000) Spectrum.Records.prime_7 node_126_40000_143 node_18_280000_143
theorem node_18_8000_5005 : Node 720719999 26847 Allowed 18 8000 5005 :=
  fork (r:=5) (m:=1001) (a:=18) (b:=8000) five_prime node_90_8000_1001 node_18_40000_1001
theorem node_18_1600_25025 : Node 720719999 26847 Allowed 18 1600 25025 :=
  fork (r:=5) (m:=5005) (a:=18) (b:=1600) five_prime node_90_1600_5005 node_18_8000_5005
theorem node_18_320_125125 : Node 720719999 26847 Allowed 18 320 125125 :=
  fork (r:=5) (m:=25025) (a:=18) (b:=320) five_prime node_90_320_25025 node_18_1600_25025
theorem node_18_64_625625 : Node 720719999 26847 Allowed 18 64 625625 :=
  fork (r:=5) (m:=125125) (a:=18) (b:=64) five_prime node_90_64_125125 node_18_320_125125
theorem node_288750_192_13 : Node 720719999 26847 Allowed 288750 192 13 :=
  prune (by decide) (by decide)
theorem node_341250_2112_1 : Node 720719999 26847 Allowed 341250 2112 1 :=
  prune (by decide) (by decide)
theorem ord_7_27457_27456 : Order 7 27457 27456 := by
  have h0 := Residue.one 7 27457
  have h1 : Residue 7 27457 1 7 := h0.bit (t:=0) rfl
  have h3 : Residue 7 27457 3 343 := h1.bit (t:=0) rfl
  have h6 : Residue 7 27457 6 7821 := h3.sq (t:=4) rfl
  have h13 : Residue 7 27457 13 11829 := h6.bit (t:=15594) rfl
  have h26 : Residue 7 27457 26 4369 := h13.sq (t:=5096) rfl
  have h53 : Residue 7 27457 53 11365 := h26.bit (t:=4866) rfl
  have h107 : Residue 7 27457 107 11022 := h53.bit (t:=32929) rfl
  have h214 : Residue 7 27457 214 14716 := h107.sq (t:=4424) rfl
  have h429 : Residue 7 27457 429 23622 := h214.bit (t:=55210) rfl
  have h858 : Residue 7 27457 858 17730 := h429.sq (t:=20322) rfl
  have h1716 : Residue 7 27457 1716 25164 := h858.sq (t:=11448) rfl
  have h3432 : Residue 7 27457 3432 13562 := h1716.sq (t:=23062) rfl
  have h6864 : Residue 7 27457 6864 20858 := h3432.sq (t:=6698) rfl
  have h13728 : Residue 7 27457 13728 27456 := h6864.sq (t:=15844) rfl
  have h27456 : Residue 7 27457 27456 1 := h13728.sq (t:=27455) rfl
  have f2 : Tests 7 27457 27456 2 := Tests.leaf primeTwo.arith (t:=13728) rfl
    (h13728.miss (by decide) (by decide) (by decide))
  have h2 : Residue 7 27457 2 49 := h1.sq (t:=0) rfl
  have h4 : Residue 7 27457 4 2401 := h2.sq (t:=0) rfl
  have h8 : Residue 7 27457 8 26288 := h4.sq (t:=209) rfl
  have h17 : Residue 7 27457 17 10891 := h8.bit (t:=176181) rfl
  have h35 : Residue 7 27457 35 24944 := h17.bit (t:=30239) rfl
  have h71 : Residue 7 27457 71 413 := h35.bit (t:=158627) rfl
  have h143 : Residue 7 27457 143 13332 := h71.bit (t:=43) rfl
  have h286 : Residue 7 27457 286 13063 := h143.sq (t:=6473) rfl
  have h572 : Residue 7 27457 572 24171 := h286.sq (t:=6214) rfl
  have h1144 : Residue 7 27457 1144 7195 := h572.sq (t:=21278) rfl
  have h2288 : Residue 7 27457 2288 11580 := h1144.sq (t:=1885) rfl
  have h4576 : Residue 7 27457 4576 23869 := h2288.sq (t:=4883) rfl
  have h9152 : Residue 7 27457 9152 23868 := h4576.sq (t:=20749) rfl
  have f3 : Tests 7 27457 27456 3 := Tests.leaf primeThree.arith (t:=9152) rfl
    (h9152.miss (by decide) (by decide) (by decide))
  have h9 : Residue 7 27457 9 19274 := h4.bit (t:=1469) rfl
  have h19 : Residue 7 27457 19 11976 := h9.bit (t:=94708) rfl
  have h39 : Residue 7 27457 39 6827 := h19.bit (t:=36565) rfl
  have h78 : Residue 7 27457 78 13400 := h39.sq (t:=1697) rfl
  have h156 : Residue 7 27457 156 18677 := h78.sq (t:=6539) rfl
  have h312 : Residue 7 27457 312 16601 := h156.sq (t:=12704) rfl
  have h624 : Residue 7 27457 624 7292 := h312.sq (t:=10037) rfl
  have h1248 : Residue 7 27457 1248 16512 := h624.sq (t:=1936) rfl
  have h2496 : Residue 7 27457 2496 25591 := h1248.sq (t:=9929) rfl
  have f11 : Tests 7 27457 27456 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=2496) rfl
    (h2496.miss (by decide) (by decide) (by decide))
  have h16 : Residue 7 27457 16 21168 := h8.sq (t:=25168) rfl
  have h33 : Residue 7 27457 33 11716 := h16.bit (t:=114236) rfl
  have h66 : Residue 7 27457 66 7113 := h33.sq (t:=4999) rfl
  have h132 : Residue 7 27457 132 18975 := h66.sq (t:=1842) rfl
  have h264 : Residue 7 27457 264 6984 := h132.sq (t:=13113) rfl
  have h528 : Residue 7 27457 528 12624 := h264.sq (t:=1776) rfl
  have h1056 : Residue 7 27457 1056 4948 := h528.sq (t:=5804) rfl
  have h2112 : Residue 7 27457 2112 18517 := h1056.sq (t:=891) rfl
  have f13 : Tests 7 27457 27456 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=2112) rfl
    (h2112.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h27456 (((f2.pair f2).pair (f2.pair f2)).pair ((f2.pair f2).pair (f3.pair (f11.pair f13))))

theorem prime_27457 : Prime 27457 := lucas (a:=7) (k:=27456) (by decide) rfl ord_7_27457_27456

theorem test_26250_27457 : Case 720719999 Allowed 27457 26250 1 := by
  exact lower_tail (by decide)

theorem node_26250_27456_1 : Node 720719999 26847 Allowed 26250 27456 1 :=
  leaf (major (b:=1) prime_27457 rfl test_26250_27457)
theorem node_26250_2112_13 : Node 720719999 26847 Allowed 26250 2112 13 :=
  fork (r:=13) (m:=1) (a:=26250) (b:=2112) Spectrum.Records.prime_13 node_341250_2112_1 node_26250_27456_1
theorem node_26250_192_143 : Node 720719999 26847 Allowed 26250 192 143 :=
  fork (r:=11) (m:=13) (a:=26250) (b:=192) Spectrum.Records.prime_11 node_288750_192_13 node_26250_2112_13
theorem node_41250_1344_13 : Node 720719999 26847 Allowed 41250 1344 13 :=
  prune (by decide) (by decide)
theorem node_48750_14784_1 : Node 720719999 26847 Allowed 48750 14784 1 :=
  prune (by decide) (by decide)
theorem ord_5_192193_192192 : Order 5 192193 192192 := by
  have h0 := Residue.one 5 192193
  have h1 : Residue 5 192193 1 5 := h0.bit (t:=0) rfl
  have h2 : Residue 5 192193 2 25 := h1.sq (t:=0) rfl
  have h5 : Residue 5 192193 5 3125 := h2.bit (t:=0) rfl
  have h11 : Residue 5 192193 11 11103 := h5.bit (t:=254) rfl
  have h23 : Residue 5 192193 23 20094 := h11.bit (t:=3207) rfl
  have h46 : Residue 5 192193 46 163536 := h23.sq (t:=2100) rfl
  have h93 : Residue 5 192193 93 106993 := h46.bit (t:=695759) rfl
  have h187 : Residue 5 192193 187 128529 := h93.bit (t:=297812) rfl
  have h375 : Residue 5 192193 375 117981 := h187.bit (t:=429768) rfl
  have h750 : Residue 5 192193 750 130529 := h375.sq (t:=72424) rfl
  have h1501 : Residue 5 192193 1501 128534 := h750.bit (t:=443247) rfl
  have h3003 : Residue 5 192193 3003 9994 := h1501.bit (t:=429802) rfl
  have h6006 : Residue 5 192193 6006 131869 := h3003.sq (t:=519) rfl
  have h12012 : Residue 5 192193 12012 2714 := h6006.sq (t:=90479) rfl
  have h24024 : Residue 5 192193 24024 62462 := h12012.sq (t:=38) rfl
  have h48048 : Residue 5 192193 48048 175737 := h24024.sq (t:=20299) rfl
  have h96096 : Residue 5 192193 96096 192192 := h48048.sq (t:=160689) rfl
  have h192192 : Residue 5 192193 192192 1 := h96096.sq (t:=192191) rfl
  have f2 : Tests 5 192193 192192 2 := Tests.leaf primeTwo.arith (t:=96096) rfl
    (h96096.miss (by decide) (by decide) (by decide))
  have h3 : Residue 5 192193 3 125 := h1.bit (t:=0) rfl
  have h7 : Residue 5 192193 7 78125 := h3.bit (t:=0) rfl
  have h15 : Residue 5 192193 15 20427 := h7.bit (t:=158786) rfl
  have h31 : Residue 5 192193 31 56630 := h15.bit (t:=10855) rfl
  have h62 : Residue 5 192193 62 24502 := h31.sq (t:=16686) rfl
  have h125 : Residue 5 192193 125 69746 := h62.bit (t:=15618) rfl
  have h250 : Residue 5 192193 250 99686 := h125.sq (t:=25310) rfl
  have h500 : Residue 5 192193 500 151724 := h250.sq (t:=51704) rfl
  have h1001 : Residue 5 192193 1001 124847 := h500.bit (t:=598881) rfl
  have h2002 : Residue 5 192193 2002 113302 := h1001.sq (t:=81099) rfl
  have h4004 : Residue 5 192193 4004 3962 := h2002.sq (t:=66794) rfl
  have h8008 : Residue 5 192193 8008 129811 := h4004.sq (t:=81) rfl
  have h16016 : Residue 5 192193 16016 182253 := h8008.sq (t:=87676) rfl
  have h32032 : Residue 5 192193 32032 16398 := h16016.sq (t:=172827) rfl
  have h64064 : Residue 5 192193 64064 16397 := h32032.sq (t:=1399) rfl
  have f3 : Tests 5 192193 192192 3 := Tests.leaf primeThree.arith (t:=64064) rfl
    (h64064.miss (by decide) (by decide) (by decide))
  have h6 : Residue 5 192193 6 15625 := h3.sq (t:=0) rfl
  have h13 : Residue 5 192193 13 85382 := h6.bit (t:=6351) rfl
  have h26 : Residue 5 192193 26 13241 := h13.sq (t:=37931) rfl
  have h53 : Residue 5 192193 53 28132 := h26.bit (t:=4561) rfl
  have h107 : Residue 5 192193 107 177636 := h53.bit (t:=20588) rfl
  have h214 : Residue 5 192193 214 109563 := h107.sq (t:=164181) rfl
  have h429 : Residue 5 192193 429 110682 := h214.bit (t:=312291) rfl
  have h858 : Residue 5 192193 858 123304 := h429.sq (t:=63740) rfl
  have h1716 : Residue 5 192193 1716 64765 := h858.sq (t:=79107) rfl
  have h3432 : Residue 5 192193 3432 85193 := h1716.sq (t:=21824) rfl
  have h6864 : Residue 5 192193 6864 62990 := h3432.sq (t:=37763) rfl
  have h13728 : Residue 5 192193 13728 107808 := h6864.sq (t:=20644) rfl
  have h27456 : Residue 5 192193 27456 77575 := h13728.sq (t:=60473) rfl
  have f7 : Tests 5 192193 192192 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=27456) rfl
    (h27456.miss (by decide) (by decide) (by decide))
  have h4 : Residue 5 192193 4 625 := h2.sq (t:=0) rfl
  have h8 : Residue 5 192193 8 6239 := h4.sq (t:=2) rfl
  have h17 : Residue 5 192193 17 126289 := h8.bit (t:=1012) rfl
  have h34 : Residue 5 192193 34 159802 := h17.sq (t:=82983) rfl
  have h68 : Residue 5 192193 68 187487 := h34.sq (t:=132869) rfl
  have h136 : Residue 5 192193 136 44241 := h68.sq (t:=182896) rfl
  have h273 : Residue 5 192193 273 55038 := h136.bit (t:=50919) rfl
  have h546 : Residue 5 192193 546 27571 := h273.sq (t:=15761) rfl
  have h1092 : Residue 5 192193 1092 36726 := h546.sq (t:=3955) rfl
  have h2184 : Residue 5 192193 2184 180795 := h1092.sq (t:=7017) rfl
  have h4368 : Residue 5 192193 4368 184129 := h2184.sq (t:=170072) rfl
  have h8736 : Residue 5 192193 8736 66862 := h4368.sq (t:=176403) rfl
  have h17472 : Residue 5 192193 17472 117864 := h8736.sq (t:=23260) rfl
  have f11 : Tests 5 192193 192192 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=17472) rfl
    (h17472.miss (by decide) (by decide) (by decide))
  have h14 : Residue 5 192193 14 42524 := h7.sq (t:=31757) rfl
  have h28 : Residue 5 192193 28 138832 := h14.sq (t:=9408) rfl
  have h57 : Residue 5 192193 57 92937 := h28.bit (t:=501431) rfl
  have h115 : Residue 5 192193 115 86166 := h57.bit (t:=224703) rfl
  have h231 : Residue 5 192193 231 51058 := h115.bit (t:=193154) rfl
  have h462 : Residue 5 192193 462 13512 := h231.sq (t:=13564) rfl
  have h924 : Residue 5 192193 924 182987 := h462.sq (t:=949) rfl
  have h1848 : Residue 5 192193 1848 185516 := h924.sq (t:=174221) rfl
  have h3696 : Residue 5 192193 3696 185746 := h1848.sq (t:=179070) rfl
  have h7392 : Residue 5 192193 7392 50121 := h3696.sq (t:=179515) rfl
  have h14784 : Residue 5 192193 14784 152131 := h7392.sq (t:=13070) rfl
  have f13 : Tests 5 192193 192192 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=14784) rfl
    (h14784.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h192192 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair f3).pair (f7.pair (f11.pair f13))))

theorem prime_192193 : Prime 192193 := lucas (a:=5) (k:=192192) (by decide) rfl ord_5_192193_192192

theorem test_3750_192193 : Case 720719999 Allowed 192193 3750 1 := by
  exact composite_q (nonprime (a:=11) (b:=341) (by decide) (by decide) rfl)

theorem node_3750_192192_1 : Node 720719999 26847 Allowed 3750 192192 1 :=
  leaf (major (b:=1) prime_192193 rfl test_3750_192193)
theorem node_3750_14784_13 : Node 720719999 26847 Allowed 3750 14784 13 :=
  fork (r:=13) (m:=1) (a:=3750) (b:=14784) Spectrum.Records.prime_13 node_48750_14784_1 node_3750_192192_1
theorem node_3750_1344_143 : Node 720719999 26847 Allowed 3750 1344 143 :=
  fork (r:=11) (m:=13) (a:=3750) (b:=1344) Spectrum.Records.prime_11 node_41250_1344_13 node_3750_14784_13
theorem node_3750_192_1001 : Node 720719999 26847 Allowed 3750 192 1001 :=
  fork (r:=7) (m:=143) (a:=3750) (b:=192) Spectrum.Records.prime_7 node_26250_192_143 node_3750_1344_143
theorem node_57750_960_13 : Node 720719999 26847 Allowed 57750 960 13 :=
  prune (by decide) (by decide)
theorem node_68250_10560_1 : Node 720719999 26847 Allowed 68250 10560 1 :=
  prune (by decide) (by decide)
theorem node_5250_137280_1 : Node 720719999 26847 Allowed 5250 137280 1 :=
  leaf (split_factor (a:=107) (b:=1283) (tiny (r:=107) (by decide) (by decide)) (tiny (r:=1283) (by decide) (by decide)))
theorem node_5250_10560_13 : Node 720719999 26847 Allowed 5250 10560 13 :=
  fork (r:=13) (m:=1) (a:=5250) (b:=10560) Spectrum.Records.prime_13 node_68250_10560_1 node_5250_137280_1
theorem node_5250_960_143 : Node 720719999 26847 Allowed 5250 960 143 :=
  fork (r:=11) (m:=13) (a:=5250) (b:=960) Spectrum.Records.prime_11 node_57750_960_13 node_5250_10560_13
theorem node_107250_6720_1 : Node 720719999 26847 Allowed 107250 6720 1 :=
  prune (by decide) (by decide)
theorem node_8250_87360_1 : Node 720719999 26847 Allowed 8250 87360 1 :=
  leaf (split_factor (a:=199) (b:=439) (tiny (r:=199) (by decide) (by decide)) (tiny (r:=439) (by decide) (by decide)))
theorem node_8250_6720_13 : Node 720719999 26847 Allowed 8250 6720 13 :=
  fork (r:=13) (m:=1) (a:=8250) (b:=6720) Spectrum.Records.prime_13 node_107250_6720_1 node_8250_87360_1
theorem node_9750_73920_1 : Node 720719999 26847 Allowed 9750 73920 1 :=
  leaf (split_factor (a:=29) (b:=2549) (tiny (r:=29) (by decide) (by decide)) (tiny (r:=2549) (by decide) (by decide)))
theorem test_750_960961 : Case 720719999 Allowed 960961 750 1 := by
  exact fun _ => ⟨8,by decide,rfl⟩

theorem node_750_960960_1 : Node 720719999 26847 Allowed 750 960960 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_960961 rfl test_750_960961)
theorem node_750_73920_13 : Node 720719999 26847 Allowed 750 73920 13 :=
  fork (r:=13) (m:=1) (a:=750) (b:=73920) Spectrum.Records.prime_13 node_9750_73920_1 node_750_960960_1
theorem node_750_6720_143 : Node 720719999 26847 Allowed 750 6720 143 :=
  fork (r:=11) (m:=13) (a:=750) (b:=6720) Spectrum.Records.prime_11 node_8250_6720_13 node_750_73920_13
theorem node_750_960_1001 : Node 720719999 26847 Allowed 750 960 1001 :=
  fork (r:=7) (m:=143) (a:=750) (b:=960) Spectrum.Records.prime_7 node_5250_960_143 node_750_6720_143
theorem node_750_192_5005 : Node 720719999 26847 Allowed 750 192 5005 :=
  fork (r:=5) (m:=1001) (a:=750) (b:=192) five_prime node_3750_192_1001 node_750_960_1001
theorem node_150150_4800_1 : Node 720719999 26847 Allowed 150150 4800 1 :=
  prune (by decide) (by decide)
theorem ord_17_62401_62400 : Order 17 62401 62400 := by
  have h0 := Residue.one 17 62401
  have h1 : Residue 17 62401 1 17 := h0.bit (t:=0) rfl
  have h3 : Residue 17 62401 3 4913 := h1.bit (t:=0) rfl
  have h7 : Residue 17 62401 7 52098 := h3.bit (t:=6575) rfl
  have h15 : Residue 17 62401 15 6234 := h7.bit (t:=739434) rfl
  have h30 : Residue 17 62401 30 49334 := h15.sq (t:=622) rfl
  have h60 : Residue 17 62401 60 17353 := h30.sq (t:=39003) rfl
  have h121 : Residue 17 62401 121 23917 := h60.bit (t:=82036) rfl
  have h243 : Residue 17 62401 243 4476 := h121.bit (t:=155837) rfl
  have h487 : Residue 17 62401 487 3134 := h243.bit (t:=5458) rfl
  have h975 : Residue 17 62401 975 50577 := h487.bit (t:=2675) rfl
  have h1950 : Residue 17 62401 1950 28736 := h975.sq (t:=40993) rfl
  have h3900 : Residue 17 62401 3900 5263 := h1950.sq (t:=13233) rfl
  have h7800 : Residue 17 62401 7800 55526 := h3900.sq (t:=443) rfl
  have h15600 : Residue 17 62401 15600 28068 := h7800.sq (t:=49408) rfl
  have h31200 : Residue 17 62401 31200 62400 := h15600.sq (t:=12624) rfl
  have h62400 : Residue 17 62401 62400 1 := h31200.sq (t:=62399) rfl
  have f2 : Tests 17 62401 62400 2 := Tests.leaf primeTwo.arith (t:=31200) rfl
    (h31200.miss (by decide) (by decide) (by decide))
  have h2 : Residue 17 62401 2 289 := h1.sq (t:=0) rfl
  have h5 : Residue 17 62401 5 47035 := h2.bit (t:=22) rfl
  have h10 : Residue 17 62401 10 50973 := h5.sq (t:=35452) rfl
  have h20 : Residue 17 62401 20 56292 := h10.sq (t:=41637) rfl
  have h40 : Residue 17 62401 40 4083 := h20.sq (t:=50781) rfl
  have h81 : Residue 17 62401 81 42172 := h40.bit (t:=4541) rfl
  have h162 : Residue 17 62401 162 49084 := h81.sq (t:=28500) rfl
  have h325 : Residue 17 62401 325 42800 := h162.bit (t:=656352) rfl
  have h650 : Residue 17 62401 650 58645 := h325.sq (t:=29355) rfl
  have h1300 : Residue 17 62401 1300 4910 := h650.sq (t:=55115) rfl
  have h2600 : Residue 17 62401 2600 21314 := h1300.sq (t:=386) rfl
  have h5200 : Residue 17 62401 5200 7316 := h2600.sq (t:=7280) rfl
  have h10400 : Residue 17 62401 10400 46199 := h5200.sq (t:=857) rfl
  have h20800 : Residue 17 62401 20800 46198 := h10400.sq (t:=34203) rfl
  have f3 : Tests 17 62401 62400 3 := Tests.leaf primeThree.arith (t:=20800) rfl
    (h20800.miss (by decide) (by decide) (by decide))
  have h6 : Residue 17 62401 6 50783 := h3.sq (t:=386) rfl
  have h12 : Residue 17 62401 12 4561 := h6.sq (t:=41328) rfl
  have h24 : Residue 17 62401 24 23188 := h12.sq (t:=333) rfl
  have h48 : Residue 17 62401 48 36328 := h24.sq (t:=8616) rfl
  have h97 : Residue 17 62401 97 19794 := h48.bit (t:=359534) rfl
  have h195 : Residue 17 62401 195 21073 := h97.bit (t:=106739) rfl
  have h390 : Residue 17 62401 390 25813 := h195.sq (t:=7116) rfl
  have h780 : Residue 17 62401 780 55492 := h390.sq (t:=10677) rfl
  have h1560 : Residue 17 62401 1560 59917 := h780.sq (t:=49347) rfl
  have h3120 : Residue 17 62401 3120 54958 := h1560.sq (t:=57531) rfl
  have h6240 : Residue 17 62401 6240 48562 := h3120.sq (t:=48402) rfl
  have h12480 : Residue 17 62401 12480 9252 := h6240.sq (t:=37792) rfl
  have f5 : Tests 17 62401 62400 5 := Tests.leaf five_prime.arith (t:=12480) rfl
    (h12480.miss (by decide) (by decide) (by decide))
  have h4 : Residue 17 62401 4 21120 := h2.sq (t:=1) rfl
  have h9 : Residue 17 62401 9 17681 := h4.bit (t:=121519) rfl
  have h18 : Residue 17 62401 18 51152 := h9.sq (t:=5009) rfl
  have h37 : Residue 17 62401 37 30344 := h18.bit (t:=712824) rfl
  have h75 : Residue 17 62401 75 37669 := h37.bit (t:=250843) rfl
  have h150 : Residue 17 62401 150 17222 := h75.sq (t:=22739) rfl
  have h300 : Residue 17 62401 300 5331 := h150.sq (t:=4753) rfl
  have h600 : Residue 17 62401 600 27106 := h300.sq (t:=455) rfl
  have h1200 : Residue 17 62401 1200 25862 := h600.sq (t:=11774) rfl
  have h2400 : Residue 17 62401 2400 29126 := h1200.sq (t:=10718) rfl
  have h4800 : Residue 17 62401 4800 44682 := h2400.sq (t:=13594) rfl
  have f13 : Tests 17 62401 62400 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=4800) rfl
    (h4800.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h62400 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair f3).pair (f5.pair (f5.pair f13))))

theorem prime_62401 : Prime 62401 := lucas (a:=17) (k:=62400) (by decide) rfl ord_17_62401_62400

theorem test_11550_62401 : Case 720719999 Allowed 62401 11550 1 := by
  have h0 := Residue.one 62401 11551
  have h1 : Residue 62401 11551 1 4646 := h0.bit (t:=5) rfl
  have h2 : Residue 62401 11551 2 8048 := h1.sq (t:=1868) rfl
  have h5 : Residue 62401 11551 5 3765 := h2.bit (t:=349903189) rfl
  have h11 : Residue 62401 11551 11 11095 := h5.bit (t:=76577630) rfl
  have h22 : Residue 62401 11551 22 18 := h11.sq (t:=10657) rfl
  have h45 : Residue 62401 11551 45 3674 := h22.bit (t:=1750) rfl
  have h90 : Residue 62401 11551 90 6708 := h45.sq (t:=1168) rfl
  have h180 : Residue 62401 11551 180 6119 := h90.sq (t:=3895) rfl
  have h360 : Residue 62401 11551 360 5370 := h180.sq (t:=3241) rfl
  have h721 : Residue 62401 11551 721 230 := h360.bit (t:=155783170) rfl
  have h1443 : Residue 62401 11551 1443 2773 := h721.bit (t:=285777) rfl
  have h2887 : Residue 62401 11551 2887 6731 := h1443.bit (t:=41540498) rfl
  have h5775 : Residue 62401 11551 5775 1 := h2887.bit (t:=244754760) rfl
  exact early (i:=5775) (by decide) (by decide) h5775

theorem node_11550_62400_1 : Node 720719999 26847 Allowed 11550 62400 1 :=
  leaf (major (b:=1) prime_62401 rfl test_11550_62401)
theorem node_11550_4800_13 : Node 720719999 26847 Allowed 11550 4800 13 :=
  fork (r:=13) (m:=1) (a:=11550) (b:=4800) Spectrum.Records.prime_13 node_150150_4800_1 node_11550_62400_1
theorem node_13650_52800_1 : Node 720719999 26847 Allowed 13650 52800 1 :=
  leaf (split_factor (a:=133) (b:=397) (tiny (r:=133) (by decide) (by decide)) (tiny (r:=397) (by decide) (by decide)))
theorem node_1050_686400_1 : Node 720719999 26847 Allowed 1050 686400 1 :=
  leaf (split_factor (a:=29) (b:=23669) (tiny (r:=29) (by decide) (by decide)) (tiny (r:=23669) (by decide) (by decide)))
theorem node_1050_52800_13 : Node 720719999 26847 Allowed 1050 52800 13 :=
  fork (r:=13) (m:=1) (a:=1050) (b:=52800) Spectrum.Records.prime_13 node_13650_52800_1 node_1050_686400_1
theorem node_1050_4800_143 : Node 720719999 26847 Allowed 1050 4800 143 :=
  fork (r:=11) (m:=13) (a:=1050) (b:=4800) Spectrum.Records.prime_11 node_11550_4800_13 node_1050_52800_13
theorem ord_29_33601_33600 : Order 29 33601 33600 := by
  have h0 := Residue.one 29 33601
  have h1 : Residue 29 33601 1 29 := h0.bit (t:=0) rfl
  have h2 : Residue 29 33601 2 841 := h1.sq (t:=0) rfl
  have h4 : Residue 29 33601 4 1660 := h2.sq (t:=21) rfl
  have h8 : Residue 29 33601 8 318 := h4.sq (t:=82) rfl
  have h16 : Residue 29 33601 16 321 := h8.sq (t:=3) rfl
  have h32 : Residue 29 33601 32 2238 := h16.sq (t:=3) rfl
  have h65 : Residue 29 33601 65 27154 := h32.bit (t:=4322) rfl
  have h131 : Residue 29 33601 131 15389 := h65.bit (t:=636375) rfl
  have h262 : Residue 29 33601 262 1473 := h131.sq (t:=7048) rfl
  have h525 : Residue 29 33601 525 21069 := h262.bit (t:=1872) rfl
  have h1050 : Residue 29 33601 1050 33551 := h525.sq (t:=13210) rfl
  have h2100 : Residue 29 33601 2100 2500 := h1050.sq (t:=33501) rfl
  have h4200 : Residue 29 33601 4200 214 := h2100.sq (t:=186) rfl
  have h8400 : Residue 29 33601 8400 12195 := h4200.sq (t:=1) rfl
  have h16800 : Residue 29 33601 16800 33600 := h8400.sq (t:=4425) rfl
  have h33600 : Residue 29 33601 33600 1 := h16800.sq (t:=33599) rfl
  have f2 : Tests 29 33601 33600 2 := Tests.leaf primeTwo.arith (t:=16800) rfl
    (h16800.miss (by decide) (by decide) (by decide))
  have h5 : Residue 29 33601 5 14539 := h2.bit (t:=610) rfl
  have h10 : Residue 29 33601 10 32231 := h5.sq (t:=6290) rfl
  have h21 : Residue 29 33601 21 30081 := h10.bit (t:=896588) rfl
  have h43 : Residue 29 33601 43 26107 := h21.bit (t:=780962) rfl
  have h87 : Residue 29 33601 87 574 := h43.bit (t:=588247) rfl
  have h175 : Residue 29 33601 175 12120 := h87.bit (t:=284) rfl
  have h350 : Residue 29 33601 350 24429 := h175.sq (t:=4371) rfl
  have h700 : Residue 29 33601 700 22281 := h350.sq (t:=17760) rfl
  have h1400 : Residue 29 33601 1400 21787 := h700.sq (t:=14774) rfl
  have h2800 : Residue 29 33601 2800 25643 := h1400.sq (t:=14126) rfl
  have h5600 : Residue 29 33601 5600 25480 := h2800.sq (t:=19569) rfl
  have h11200 : Residue 29 33601 11200 25479 := h5600.sq (t:=19321) rfl
  have f3 : Tests 29 33601 33600 3 := Tests.leaf primeThree.arith (t:=11200) rfl
    (h11200.miss (by decide) (by decide) (by decide))
  have h3 : Residue 29 33601 3 24389 := h1.bit (t:=0) rfl
  have h6 : Residue 29 33601 6 18419 := h3.sq (t:=17702) rfl
  have h13 : Residue 29 33601 13 20065 := h6.bit (t:=292804) rfl
  have h26 : Residue 29 33601 26 30644 := h13.sq (t:=11981) rfl
  have h52 : Residue 29 33601 52 7589 := h26.sq (t:=27947) rfl
  have h105 : Residue 29 33601 105 23403 := h52.bit (t:=49706) rfl
  have h210 : Residue 29 33601 210 4109 := h105.sq (t:=16300) rfl
  have h420 : Residue 29 33601 420 16179 := h210.sq (t:=502) rfl
  have h840 : Residue 29 33601 840 8251 := h420.sq (t:=7790) rfl
  have h1680 : Residue 29 33601 1680 3375 := h840.sq (t:=2026) rfl
  have h3360 : Residue 29 33601 3360 33487 := h1680.sq (t:=338) rfl
  have h6720 : Residue 29 33601 6720 12996 := h3360.sq (t:=33373) rfl
  have f5 : Tests 29 33601 33600 5 := Tests.leaf five_prime.arith (t:=6720) rfl
    (h6720.miss (by decide) (by decide) (by decide))
  have h9 : Residue 29 33601 9 9222 := h4.bit (t:=2378) rfl
  have h18 : Residue 29 33601 18 1153 := h9.sq (t:=2531) rfl
  have h37 : Residue 29 33601 37 12514 := h18.bit (t:=1147) rfl
  have h75 : Residue 29 33601 75 28928 := h37.bit (t:=135156) rfl
  have h150 : Residue 29 33601 150 29880 := h75.sq (t:=24904) rfl
  have h300 : Residue 29 33601 300 2229 := h150.sq (t:=26571) rfl
  have h600 : Residue 29 33601 600 29094 := h300.sq (t:=147) rfl
  have h1200 : Residue 29 33601 1200 18045 := h600.sq (t:=25191) rfl
  have h2400 : Residue 29 33601 2400 28335 := h1200.sq (t:=9690) rfl
  have h4800 : Residue 29 33601 4800 9931 := h2400.sq (t:=23894) rfl
  have f7 : Tests 29 33601 33600 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=4800) rfl
    (h4800.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h33600 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair f3).pair (f5.pair (f5.pair f7))))

theorem prime_33601 : Prime 33601 := lucas (a:=29) (k:=33600) (by decide) rfl ord_29_33601_33600

theorem test_21450_33601 : Case 720719999 Allowed 33601 21450 1 := by
  exact lower_tail (by decide)

theorem node_21450_33600_1 : Node 720719999 26847 Allowed 21450 33600 1 :=
  leaf (major (b:=1) prime_33601 rfl test_21450_33601)
theorem ord_11_436801_436800 : Order 11 436801 436800 := by
  have h0 := Residue.one 11 436801
  have h1 : Residue 11 436801 1 11 := h0.bit (t:=0) rfl
  have h3 : Residue 11 436801 3 1331 := h1.bit (t:=0) rfl
  have h6 : Residue 11 436801 6 24357 := h3.sq (t:=4) rfl
  have h13 : Residue 11 436801 13 90999 := h6.bit (t:=14940) rfl
  have h26 : Residue 11 436801 26 381444 := h13.sq (t:=18957) rfl
  have h53 : Residue 11 436801 53 1968 := h26.bit (t:=3664128) rfl
  have h106 : Residue 11 436801 106 378616 := h53.sq (t:=8) rfl
  have h213 : Residue 11 436801 213 93618 := h106.bit (t:=3609998) rfl
  have h426 : Residue 11 436801 426 354660 := h213.sq (t:=20064) rfl
  have h853 : Residue 11 436801 853 414378 := h426.bit (t:=3167622) rfl
  have h1706 : Residue 11 436801 1706 32978 := h853.sq (t:=393106) rfl
  have h3412 : Residue 11 436801 3412 350795 := h1706.sq (t:=2489) rfl
  have h6825 : Residue 11 436801 6825 62116 := h3412.bit (t:=3098959) rfl
  have h13650 : Residue 11 436801 13650 134223 := h6825.sq (t:=8833) rfl
  have h27300 : Residue 11 436801 27300 393285 := h13650.sq (t:=41244) rfl
  have h54600 : Residue 11 436801 54600 109921 := h27300.sq (t:=354104) rfl
  have h109200 : Residue 11 436801 109200 273780 := h54600.sq (t:=27661) rfl
  have h218400 : Residue 11 436801 218400 436800 := h109200.sq (t:=171600) rfl
  have h436800 : Residue 11 436801 436800 1 := h218400.sq (t:=436799) rfl
  have f2 : Tests 11 436801 436800 2 := Tests.leaf primeTwo.arith (t:=218400) rfl
    (h218400.miss (by decide) (by decide) (by decide))
  have h2 : Residue 11 436801 2 121 := h1.sq (t:=0) rfl
  have h4 : Residue 11 436801 4 14641 := h2.sq (t:=0) rfl
  have h8 : Residue 11 436801 8 326391 := h4.sq (t:=490) rfl
  have h17 : Residue 11 436801 17 73309 := h8.bit (t:=2682782) rfl
  have h35 : Residue 11 436801 35 93752 := h17.bit (t:=135339) rfl
  have h71 : Residue 11 436801 71 95199 := h35.bit (t:=221345) rfl
  have h142 : Residue 11 436801 142 102453 := h71.sq (t:=20748) rfl
  have h284 : Residue 11 436801 284 289179 := h142.sq (t:=24030) rfl
  have h568 : Residue 11 436801 568 252994 := h284.sq (t:=191447) rfl
  have h1137 : Residue 11 436801 1137 50128 := h568.bit (t:=1611868) rfl
  have h2275 : Residue 11 436801 2275 212944 := h1137.bit (t:=63280) rfl
  have h4550 : Residue 11 436801 4550 398525 := h2275.sq (t:=103811) rfl
  have h9100 : Residue 11 436801 9100 21622 := h4550.sq (t:=363603) rfl
  have h18200 : Residue 11 436801 18200 133814 := h9100.sq (t:=1070) rfl
  have h36400 : Residue 11 436801 36400 403203 := h18200.sq (t:=40993) rfl
  have h72800 : Residue 11 436801 72800 131820 := h36400.sq (t:=372189) rfl
  have h145600 : Residue 11 436801 145600 131819 := h72800.sq (t:=39781) rfl
  have f3 : Tests 11 436801 436800 3 := Tests.leaf primeThree.arith (t:=145600) rfl
    (h145600.miss (by decide) (by decide) (by decide))
  have h5 : Residue 11 436801 5 161051 := h2.bit (t:=0) rfl
  have h10 : Residue 11 436801 10 181221 := h5.sq (t:=59380) rfl
  have h21 : Residue 11 436801 21 97012 := h10.bit (t:=827039) rfl
  have h42 : Residue 11 436801 42 13798 := h21.sq (t:=21546) rfl
  have h85 : Residue 11 436801 85 208850 := h42.bit (t:=4794) rfl
  have h170 : Residue 11 436801 170 248242 := h85.sq (t:=99858) rfl
  have h341 : Residue 11 436801 341 76319 := h170.bit (t:=1551885) rfl
  have h682 : Residue 11 436801 682 285227 := h341.sq (t:=13334) rfl
  have h1365 : Residue 11 436801 1365 187263 := h682.bit (t:=2048756) rfl
  have h2730 : Residue 11 436801 2730 173287 := h1365.sq (t:=80282) rfl
  have h5460 : Residue 11 436801 5460 62823 := h2730.sq (t:=68746) rfl
  have h10920 : Residue 11 436801 10920 232294 := h5460.sq (t:=9035) rfl
  have h21840 : Residue 11 436801 21840 290901 := h10920.sq (t:=123535) rfl
  have h43680 : Residue 11 436801 43680 186867 := h21840.sq (t:=193734) rfl
  have h87360 : Residue 11 436801 87360 93346 := h43680.sq (t:=79943) rfl
  have f5 : Tests 11 436801 436800 5 := Tests.leaf five_prime.arith (t:=87360) rfl
    (h87360.miss (by decide) (by decide) (by decide))
  have h7 : Residue 11 436801 7 267927 := h3.bit (t:=44) rfl
  have h15 : Residue 11 436801 15 90854 := h7.bit (t:=1807765) rfl
  have h30 : Residue 11 436801 30 220819 := h15.sq (t:=18897) rfl
  have h60 : Residue 11 436801 60 61529 := h30.sq (t:=111632) rfl
  have h121 : Residue 11 436801 121 262513 := h60.bit (t:=95338) rfl
  have h243 : Residue 11 436801 243 152215 := h121.bit (t:=1735444) rfl
  have h487 : Residue 11 436801 487 131398 := h243.bit (t:=583477) rfl
  have h975 : Residue 11 436801 975 14047 := h487.bit (t:=434797) rfl
  have h1950 : Residue 11 436801 1950 320958 := h975.sq (t:=451) rfl
  have h3900 : Residue 11 436801 3900 200327 := h1950.sq (t:=235837) rfl
  have h7800 : Residue 11 436801 7800 251855 := h3900.sq (t:=91874) rfl
  have h15600 : Residue 11 436801 15600 10208 := h7800.sq (t:=145217) rfl
  have h31200 : Residue 11 436801 31200 244626 := h15600.sq (t:=238) rfl
  have h62400 : Residue 11 436801 62400 142876 := h31200.sq (t:=137000) rfl
  have f7 : Tests 11 436801 436800 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=62400) rfl
    (h62400.miss (by decide) (by decide) (by decide))
  have h16 : Residue 11 436801 16 125792 := h8.sq (t:=243889) rfl
  have h32 : Residue 11 436801 32 74238 := h16.sq (t:=36226) rfl
  have h65 : Residue 11 436801 65 39493 := h32.bit (t:=138791) rfl
  have h131 : Residue 11 436801 131 434662 := h65.bit (t:=39277) rfl
  have h262 : Residue 11 436801 262 207311 := h131.sq (t:=432533) rfl
  have h525 : Residue 11 436801 525 83616 := h262.bit (t:=1082315) rfl
  have h1050 : Residue 11 436801 1050 198650 := h525.sq (t:=16006) rfl
  have h2100 : Residue 11 436801 2100 346558 := h1050.sq (t:=90342) rfl
  have h4200 : Residue 11 436801 4200 81205 := h2100.sq (t:=274959) rfl
  have h8400 : Residue 11 436801 8400 304129 := h4200.sq (t:=15096) rfl
  have h16800 : Residue 11 436801 16800 89687 := h8400.sq (t:=211754) rfl
  have h33600 : Residue 11 436801 33600 67554 := h16800.sq (t:=18415) rfl
  have f13 : Tests 11 436801 436800 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=33600) rfl
    (h33600.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h436800 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f3.pair f5)).pair (f5.pair (f7.pair f13))))

theorem prime_436801 : Prime 436801 := lucas (a:=11) (k:=436800) (by decide) rfl ord_11_436801_436800

theorem test_1650_436801 : Case 720719999 Allowed 436801 1650 1 := by
  exact composite_q (nonprime (a:=13) (b:=127) (by decide) (by decide) rfl)

theorem node_1650_436800_1 : Node 720719999 26847 Allowed 1650 436800 1 :=
  leaf (major (b:=1) prime_436801 rfl test_1650_436801)
theorem node_1650_33600_13 : Node 720719999 26847 Allowed 1650 33600 13 :=
  fork (r:=13) (m:=1) (a:=1650) (b:=33600) Spectrum.Records.prime_13 node_21450_33600_1 node_1650_436800_1
theorem node_1950_369600_1 : Node 720719999 26847 Allowed 1950 369600 1 :=
  leaf (split_factor (a:=139) (b:=2659) (tiny (r:=139) (by decide) (by decide)) (tiny (r:=2659) (by decide) (by decide)))
theorem node_150_4804800_1 : Node 720719999 26847 Allowed 150 4804800 1 :=
  leaf (split_factor (a:=523) (b:=9187) (tiny (r:=523) (by decide) (by decide)) (tiny (r:=9187) (by decide) (by decide)))
theorem node_150_369600_13 : Node 720719999 26847 Allowed 150 369600 13 :=
  fork (r:=13) (m:=1) (a:=150) (b:=369600) Spectrum.Records.prime_13 node_1950_369600_1 node_150_4804800_1
theorem node_150_33600_143 : Node 720719999 26847 Allowed 150 33600 143 :=
  fork (r:=11) (m:=13) (a:=150) (b:=33600) Spectrum.Records.prime_11 node_1650_33600_13 node_150_369600_13
theorem node_150_4800_1001 : Node 720719999 26847 Allowed 150 4800 1001 :=
  fork (r:=7) (m:=143) (a:=150) (b:=4800) Spectrum.Records.prime_7 node_1050_4800_143 node_150_33600_143
theorem node_150_960_5005 : Node 720719999 26847 Allowed 150 960 5005 :=
  fork (r:=5) (m:=1001) (a:=150) (b:=960) five_prime node_750_960_1001 node_150_4800_1001
theorem node_150_192_25025 : Node 720719999 26847 Allowed 150 192 25025 :=
  fork (r:=5) (m:=5005) (a:=150) (b:=192) five_prime node_750_192_5005 node_150_960_5005
theorem node_30030_24000_1 : Node 720719999 26847 Allowed 30030 24000 1 :=
  prune (by decide) (by decide)
theorem node_2310_312000_1 : Node 720719999 26847 Allowed 2310 312000 1 :=
  leaf (split_factor (a:=17) (b:=18353) (tiny (r:=17) (by decide) (by decide)) (tiny (r:=18353) (by decide) (by decide)))
theorem node_2310_24000_13 : Node 720719999 26847 Allowed 2310 24000 13 :=
  fork (r:=13) (m:=1) (a:=2310) (b:=24000) Spectrum.Records.prime_13 node_30030_24000_1 node_2310_312000_1
theorem node_2730_264000_1 : Node 720719999 26847 Allowed 2730 264000 1 :=
  leaf (split_factor (a:=227) (b:=1163) (tiny (r:=227) (by decide) (by decide)) (tiny (r:=1163) (by decide) (by decide)))
theorem ord_19_3432001_3432000 : Order 19 3432001 3432000 := by
  have h0 := Residue.one 19 3432001
  have h1 : Residue 19 3432001 1 19 := h0.bit (t:=0) rfl
  have h3 : Residue 19 3432001 3 6859 := h1.bit (t:=0) rfl
  have h6 : Residue 19 3432001 6 2429868 := h3.sq (t:=13) rfl
  have h13 : Residue 19 3432001 13 812320 := h6.bit (t:=32686736) rfl
  have h26 : Residue 19 3432001 26 3246133 := h13.sq (t:=192267) rfl
  have h52 : Residue 19 3432001 52 391358 := h26.sq (t:=3070331) rfl
  have h104 : Residue 19 3432001 104 1175537 := h52.sq (t:=44627) rfl
  have h209 : Residue 19 3432001 209 3118706 := h104.bit (t:=7650305) rfl
  have h418 : Residue 19 3432001 418 1960426 := h209.sq (t:=2834010) rfl
  have h837 : Residue 19 3432001 837 2635206 := h418.bit (t:=21276838) rfl
  have h1675 : Residue 19 3432001 1675 373685 := h837.bit (t:=38444599) rfl
  have h3351 : Residue 19 3432001 3351 2388208 := h1675.bit (t:=773067) rfl
  have h6703 : Residue 19 3432001 6703 2222498 := h3351.bit (t:=31575518) rfl
  have h13406 : Residue 19 3432001 13406 216757 := h6703.sq (t:=1439247) rfl
  have h26812 : Residue 19 3432001 26812 2935360 := h13406.sq (t:=13689) rfl
  have h53625 : Residue 19 3432001 53625 2873241 := h26812.bit (t:=47701159) rfl
  have h107250 : Residue 19 3432001 107250 174629 := h53625.sq (t:=2405452) rfl
  have h214500 : Residue 19 3432001 214500 1958756 := h107250.sq (t:=8885) rfl
  have h429000 : Residue 19 3432001 429000 1917610 := h214500.sq (t:=1117926) rfl
  have h858000 : Residue 19 3432001 858000 344647 := h429000.sq (t:=1071453) rfl
  have h1716000 : Residue 19 3432001 1716000 3432000 := h858000.sq (t:=34609) rfl
  have h3432000 : Residue 19 3432001 3432000 1 := h1716000.sq (t:=3431999) rfl
  have f2 : Tests 19 3432001 3432000 2 := Tests.leaf primeTwo.arith (t:=1716000) rfl
    (h1716000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 19 3432001 2 361 := h1.sq (t:=0) rfl
  have h4 : Residue 19 3432001 4 130321 := h2.sq (t:=0) rfl
  have h8 : Residue 19 3432001 8 2022093 := h4.sq (t:=4948) rfl
  have h17 : Residue 19 3432001 17 2283875 := h8.bit (t:=22636456) rfl
  have h34 : Residue 19 3432001 34 2911788 := h17.sq (t:=1519837) rfl
  have h69 : Residue 19 3432001 69 3003816 := h34.bit (t:=46938120) rfl
  have h139 : Residue 19 3432001 139 451268 := h69.bit (t:=49951996) rfl
  have h279 : Residue 19 3432001 279 2877264 := h139.bit (t:=1127392) rfl
  have h558 : Residue 19 3432001 558 2769504 := h279.sq (t:=2412192) rfl
  have h1117 : Residue 19 3432001 1117 1987352 := h558.bit (t:=42462952) rfl
  have h2234 : Residue 19 3432001 2234 629098 := h1117.sq (t:=1150806) rfl
  have h4468 : Residue 19 3432001 4468 3098289 := h2234.sq (t:=115315) rfl
  have h8937 : Residue 19 3432001 8937 2727413 := h4468.bit (t:=53143486) rfl
  have h17875 : Residue 19 3432001 17875 1268757 := h8937.bit (t:=41182054) rfl
  have h35750 : Residue 19 3432001 35750 2008010 := h17875.sq (t:=469039) rfl
  have h71500 : Residue 19 3432001 71500 625245 := h35750.sq (t:=1174855) rfl
  have h143000 : Residue 19 3432001 143000 2372118 := h71500.sq (t:=113907) rfl
  have h286000 : Residue 19 3432001 286000 3134373 := h143000.sq (t:=1639551) rfl
  have h572000 : Residue 19 3432001 572000 2480574 := h286000.sq (t:=2862555) rfl
  have h1144000 : Residue 19 3432001 1144000 2480573 := h572000.sq (t:=1792903) rfl
  have f3 : Tests 19 3432001 3432000 3 := Tests.leaf primeThree.arith (t:=1144000) rfl
    (h1144000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 19 3432001 5 2476099 := h2.bit (t:=0) rfl
  have h10 : Residue 19 3432001 10 2391361 := h5.sq (t:=1786440) rfl
  have h20 : Residue 19 3432001 20 1446061 := h10.sq (t:=1666260) rfl
  have h41 : Residue 19 3432001 41 698142 := h20.bit (t:=11576557) rfl
  have h83 : Residue 19 3432001 83 2420795 := h41.bit (t:=2698321) rfl
  have h167 : Residue 19 3432001 167 2885385 := h83.bit (t:=32443090) rfl
  have h335 : Residue 19 3432001 335 2435530 := h167.bit (t:=46090745) rfl
  have h670 : Residue 19 3432001 670 1060519 := h335.sq (t:=1728381) rfl
  have h1340 : Residue 19 3432001 1340 2933652 := h670.sq (t:=327709) rfl
  have h2681 : Residue 19 3432001 2681 591312 := h1340.bit (t:=47645664) rfl
  have h5362 : Residue 19 3432001 5362 1051465 := h2681.sq (t:=101879) rfl
  have h10725 : Residue 19 3432001 10725 3157650 := h5362.bit (t:=6120625) rfl
  have h21450 : Residue 19 3432001 21450 1257270 := h10725.sq (t:=2905230) rfl
  have h42900 : Residue 19 3432001 42900 3104316 := h21450.sq (t:=460584) rfl
  have h85800 : Residue 19 3432001 85800 443938 := h42900.sq (t:=2807918) rfl
  have h171600 : Residue 19 3432001 171600 1722420 := h85800.sq (t:=57424) rfl
  have h343200 : Residue 19 3432001 343200 2599969 := h171600.sq (t:=864431) rfl
  have h686400 : Residue 19 3432001 686400 1463312 := h343200.sq (t:=1969649) rfl
  have f5 : Tests 19 3432001 3432000 5 := Tests.leaf five_prime.arith (t:=686400) rfl
    (h686400.miss (by decide) (by decide) (by decide))
  have h9 : Residue 19 3432001 9 667756 := h4.bit (t:=94023) rfl
  have h19 : Residue 19 3432001 19 798635 := h9.bit (t:=2468549) rfl
  have h38 : Residue 19 3432001 38 1069381 := h19.sq (t:=185844) rfl
  have h76 : Residue 19 3432001 76 2101952 := h38.sq (t:=333209) rfl
  have h152 : Residue 19 3432001 152 1994950 := h76.sq (t:=1287354) rfl
  have h304 : Residue 19 3432001 304 1638878 := h152.sq (t:=1159622) rfl
  have h609 : Residue 19 3432001 609 1649191 := h304.bit (t:=14869605) rfl
  have h1218 : Residue 19 3432001 1218 1049990 := h609.sq (t:=792491) rfl
  have h2437 : Residue 19 3432001 2437 3018435 := h1218.bit (t:=6103465) rfl
  have h4875 : Residue 19 3432001 4875 3351883 := h2437.bit (t:=50439392) rfl
  have h9750 : Residue 19 3432001 9750 1052054 := h4875.sq (t:=3273635) rfl
  have h19500 : Residue 19 3432001 19500 728417 := h9750.sq (t:=322499) rfl
  have h39000 : Residue 19 3432001 39000 539288 := h19500.sq (t:=154601) rfl
  have h78000 : Residue 19 3432001 78000 350203 := h39000.sq (t:=84741) rfl
  have h156000 : Residue 19 3432001 156000 3017475 := h78000.sq (t:=35734) rfl
  have h312000 : Residue 19 3432001 312000 1810609 := h156000.sq (t:=2653016) rfl
  have f11 : Tests 19 3432001 3432000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=312000) rfl
    (h312000.miss (by decide) (by decide) (by decide))
  have h16 : Residue 19 3432001 16 1565257 := h8.sq (t:=1191392) rfl
  have h32 : Residue 19 3432001 32 2898172 := h16.sq (t:=713877) rfl
  have h64 : Residue 19 3432001 64 630207 := h32.sq (t:=2447377) rfl
  have h128 : Residue 19 3432001 128 2843127 := h64.sq (t:=115722) rfl
  have h257 : Residue 19 3432001 257 2585867 := h128.bit (t:=44750584) rfl
  have h515 : Residue 19 3432001 515 1177613 := h257.bit (t:=37018478) rfl
  have h1031 : Residue 19 3432001 1031 2300261 := h515.bit (t:=7677350) rfl
  have h2062 : Residue 19 3432001 2062 2358397 := h1031.sq (t:=1541724) rfl
  have h4125 : Residue 19 3432001 4125 2190421 := h2062.bit (t:=30792150) rfl
  have h8250 : Residue 19 3432001 8250 3327240 := h4125.sq (t:=1398001) rfl
  have h16500 : Residue 19 3432001 16500 2759924 := h8250.sq (t:=3225676) rfl
  have h33000 : Residue 19 3432001 33000 1842319 := h16500.sq (t:=2219457) rfl
  have h66000 : Residue 19 3432001 66000 132793 := h33000.sq (t:=988968) rfl
  have h132000 : Residue 19 3432001 132000 359711 := h66000.sq (t:=5138) rfl
  have h264000 : Residue 19 3432001 264000 2133820 := h132000.sq (t:=37701) rfl
  have f13 : Tests 19 3432001 3432000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=264000) rfl
    (h264000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h3432000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f5.pair f5)).pair (f5.pair (f11.pair f13))))

theorem prime_3432001 : Prime 3432001 := lucas (a:=19) (k:=3432000) (by decide) rfl ord_19_3432001_3432000

theorem test_210_3432001 : Case 720719999 Allowed 3432001 210 1 := by
  have h0 := Residue.one 3432001 211
  have h1 : Residue 3432001 211 1 86 := h0.bit (t:=16265) rfl
  have h2 : Residue 3432001 211 2 11 := h1.sq (t:=35) rfl
  have h4 : Residue 3432001 211 4 121 := h2.sq (t:=0) rfl
  have h8 : Residue 3432001 211 8 82 := h4.sq (t:=69) rfl
  have h17 : Residue 3432001 211 17 124 := h8.bit (t:=109368600) rfl
  have h35 : Residue 3432001 211 35 210 := h17.bit (t:=250096906) rfl
  have h70 : Residue 3432001 211 70 1 := h35.sq (t:=209) rfl
  exact early (i:=70) (by decide) (by decide) h70

theorem node_210_3432000_1 : Node 720719999 26847 Allowed 210 3432000 1 :=
  leaf (major (b:=1) prime_3432001 rfl test_210_3432001)
theorem node_210_264000_13 : Node 720719999 26847 Allowed 210 264000 13 :=
  fork (r:=13) (m:=1) (a:=210) (b:=264000) Spectrum.Records.prime_13 node_2730_264000_1 node_210_3432000_1
theorem node_210_24000_143 : Node 720719999 26847 Allowed 210 24000 143 :=
  fork (r:=11) (m:=13) (a:=210) (b:=24000) Spectrum.Records.prime_11 node_2310_24000_13 node_210_264000_13
theorem node_4290_168000_1 : Node 720719999 26847 Allowed 4290 168000 1 :=
  leaf (split_factor (a:=43) (b:=3907) (tiny (r:=43) (by decide) (by decide)) (tiny (r:=3907) (by decide) (by decide)))
theorem test_330_2184001 : Case 720719999 Allowed 2184001 330 1 := by
  exact fun _ => ⟨9,by decide,rfl⟩

theorem node_330_2184000_1 : Node 720719999 26847 Allowed 330 2184000 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_2184001 rfl test_330_2184001)
theorem node_330_168000_13 : Node 720719999 26847 Allowed 330 168000 13 :=
  fork (r:=13) (m:=1) (a:=330) (b:=168000) Spectrum.Records.prime_13 node_4290_168000_1 node_330_2184000_1
theorem node_390_1848000_1 : Node 720719999 26847 Allowed 390 1848000 1 :=
  leaf (split_factor (a:=223) (b:=8287) (tiny (r:=223) (by decide) (by decide)) (tiny (r:=8287) (by decide) (by decide)))
theorem ord_62_24024001_24024000 : Order 62 24024001 24024000 := by
  have h0 := Residue.one 62 24024001
  have h1 : Residue 62 24024001 1 62 := h0.bit (t:=0) rfl
  have h2 : Residue 62 24024001 2 3844 := h1.sq (t:=0) rfl
  have h5 : Residue 62 24024001 5 3220794 := h2.bit (t:=38) rfl
  have h11 : Residue 62 24024001 11 21331561 := h5.bit (t:=26771471) rfl
  have h22 : Residue 62 24024001 22 14875851 := h11.sq (t:=18940870) rfl
  have h45 : Residue 62 24024001 45 9751314 := h22.bit (t:=571097148) rfl
  have h91 : Residue 62 24024001 91 1738039 := h45.bit (t:=245398913) rfl
  have h183 : Residue 62 24024001 183 8050418 := h91.bit (t:=7795884) rfl
  have h366 : Residue 62 24024001 366 18813038 := h183.sq (t:=2697686) rfl
  have h733 : Residue 62 24024001 733 1490776 := h366.bit (t:=913406752) rfl
  have h1466 : Residue 62 24024001 1466 797668 := h733.sq (t:=92508) rfl
  have h2932 : Residue 62 24024001 2932 22595740 := h1466.sq (t:=26484) rfl
  have h5865 : Residue 62 24024001 5865 1478949 := h2932.bit (t:=1317648251) rfl
  have h11730 : Residue 62 24024001 11730 949555 := h5865.sq (t:=91046) rfl
  have h23460 : Residue 62 24024001 23460 9916494 := h11730.sq (t:=37531) rfl
  have h46921 : Residue 62 24024001 46921 5995155 := h23460.bit (t:=253783077) rfl
  have h93843 : Residue 62 24024001 93843 16136446 := h46921.bit (t:=92757104) rfl
  have h187687 : Residue 62 24024001 187687 14959845 := h93843.bit (t:=671988947) rfl
  have h375375 : Residue 62 24024001 375375 7188986 := h187687.bit (t:=577564564) rfl
  have h750750 : Residue 62 24024001 750750 7676951 := h375375.sq (t:=2151245) rfl
  have h1501500 : Residue 62 24024001 1501500 17523206 := h750750.sq (t:=2453195) rfl
  have h3003000 : Residue 62 24024001 3003000 3760937 := h1501500.sq (t:=12781499) rfl
  have h6006000 : Residue 62 24024001 6006000 12025198 := h3003000.sq (t:=588771) rfl
  have h12012000 : Residue 62 24024001 12012000 24024000 := h6006000.sq (t:=6019204) rfl
  have h24024000 : Residue 62 24024001 24024000 1 := h12012000.sq (t:=24023999) rfl
  have f2 : Tests 62 24024001 24024000 2 := Tests.leaf primeTwo.arith (t:=12012000) rfl
    (h12012000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 62 24024001 3 238328 := h1.bit (t:=0) rfl
  have h7 : Residue 62 24024001 7 8371621 := h3.bit (t:=146587) rfl
  have h15 : Residue 62 24024001 15 20228188 := h7.bit (t:=180869554) rfl
  have h30 : Residue 62 24024001 30 17947228 := h15.sq (t:=17032116) rfl
  have h61 : Residue 62 24024001 61 13258913 := h30.bit (t:=831268095) rfl
  have h122 : Residue 62 24024001 122 23503939 := h61.sq (t:=7317630) rfl
  have h244 : Residue 62 24024001 244 2280586 := h122.sq (t:=22995135) rfl
  have h488 : Residue 62 24024001 488 20430902 := h244.sq (t:=216494) rfl
  have h977 : Residue 62 24024001 977 14301218 := h488.bit (t:=1077262230) rfl
  have h1955 : Residue 62 24024001 1955 2302511 := h977.bit (t:=527827977) rfl
  have h3910 : Residue 62 24024001 3910 12436444 := h1955.sq (t:=220677) rfl
  have h7820 : Residue 62 24024001 7820 14319194 := h3910.sq (t:=6437942) rfl
  have h15640 : Residue 62 24024001 15640 17818867 := h7820.sq (t:=8534769) rfl
  have h31281 : Residue 62 24024001 31281 22336785 := h15640.bit (t:=819419933) rfl
  have h62562 : Residue 62 24024001 62562 21880163 := h31281.sq (t:=20768062) rfl
  have h125125 : Residue 62 24024001 125125 3213883 := h62562.bit (t:=1235513395) rfl
  have h250250 : Residue 62 24024001 250250 20803743 := h125125.sq (t:=429946) rfl
  have h500500 : Residue 62 24024001 500500 5458910 := h250250.sq (t:=18015139) rfl
  have h1001000 : Residue 62 24024001 1001000 15235687 := h500500.sq (t:=1240413) rfl
  have h2002000 : Residue 62 24024001 2002000 14459709 := h1001000.sq (t:=9662260) rfl
  have h4004000 : Residue 62 24024001 4004000 21381586 := h2002000.sq (t:=8703095) rfl
  have h8008000 : Residue 62 24024001 8008000 21381585 := h4004000.sq (t:=19029811) rfl
  have f3 : Tests 62 24024001 24024000 3 := Tests.leaf primeThree.arith (t:=8008000) rfl
    (h8008000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 62 24024001 4 14776336 := h2.sq (t:=0) rfl
  have h9 : Residue 62 24024001 9 12373785 := h4.bit (t:=563481767) rfl
  have h18 : Residue 62 24024001 18 23284993 := h9.sq (t:=6373232) rfl
  have h36 : Residue 62 24024001 36 19233332 := h18.sq (t:=22568717) rfl
  have h73 : Residue 62 24024001 73 1743198 := h36.bit (t:=954674690) rfl
  have h146 : Residue 62 24024001 146 15452717 := h73.sq (t:=126487) rfl
  have h293 : Residue 62 24024001 293 3944764 := h146.bit (t:=616248754) rfl
  have h586 : Residue 62 24024001 586 751962 := h293.sq (t:=647734) rfl
  have h1173 : Residue 62 24024001 1173 8534250 := h586.bit (t:=1459278) rfl
  have h2346 : Residue 62 24024001 2346 3374806 := h1173.sq (t:=3031694) rfl
  have h4692 : Residue 62 24024001 4692 17143556 := h2346.sq (t:=474080) rfl
  have h9384 : Residue 62 24024001 9384 4203474 := h4692.sq (t:=12233662) rfl
  have h18768 : Residue 62 24024001 18768 21413196 := h9384.sq (t:=735480) rfl
  have h37537 : Residue 62 24024001 37537 4226360 := h18768.bit (t:=1183339432) rfl
  have h75075 : Residue 62 24024001 75075 9609493 := h37537.bit (t:=46097707) rfl
  have h150150 : Residue 62 24024001 150150 5777295 := h75075.sq (t:=3843754) rfl
  have h300300 : Residue 62 24024001 300300 16351701 := h150150.sq (t:=1389324) rfl
  have h600600 : Residue 62 24024001 600600 3463776 := h300300.sq (t:=11129625) rfl
  have h1201200 : Residue 62 24024001 1201200 13934770 := h600600.sq (t:=499406) rfl
  have h2402400 : Residue 62 24024001 2402400 7054241 := h1201200.sq (t:=8082659) rfl
  have h4804800 : Residue 62 24024001 4804800 9422723 := h2402400.sq (t:=2071358) rfl
  have f5 : Tests 62 24024001 24024000 5 := Tests.leaf five_prime.arith (t:=4804800) rfl
    (h4804800.miss (by decide) (by decide) (by decide))
  have h6 : Residue 62 24024001 6 7497220 := h3.sq (t:=2364) rfl
  have h13 : Residue 62 24024001 13 4605071 := h6.bit (t:=145059729) rfl
  have h26 : Residue 62 24024001 26 20560313 := h13.sq (t:=882728) rfl
  have h52 : Residue 62 24024001 52 4917963 := h26.sq (t:=17596006) rfl
  have h104 : Residue 62 24024001 104 4870611 := h52.sq (t:=1006758) rfl
  have h209 : Residue 62 24024001 209 17235095 := h104.bit (t:=61222807) rfl
  have h418 : Residue 62 24024001 418 15574370 := h209.sq (t:=12364655) rfl
  have h837 : Residue 62 24024001 837 23969898 := h418.bit (t:=625989902) rfl
  have h1675 : Residue 62 24024001 1675 5042204 := h837.bit (t:=1482786844) rfl
  have h3351 : Residue 62 24024001 3351 9263603 := h1675.bit (t:=65612589) rfl
  have h6703 : Residue 62 24024001 6703 14410187 := h3351.bit (t:=221465571) rfl
  have h13406 : Residue 62 24024001 13406 18715385 := h6703.sq (t:=8643584) rfl
  have h26812 : Residue 62 24024001 26812 1414404 := h13406.sq (t:=14579821) rfl
  have h53625 : Residue 62 24024001 53625 3220497 := h26812.bit (t:=5162895) rfl
  have h107250 : Residue 62 24024001 107250 7263291 := h53625.sq (t:=431718) rfl
  have h214500 : Residue 62 24024001 214500 11274736 := h107250.sq (t:=2195945) rfl
  have h429000 : Residue 62 24024001 429000 9914335 := h214500.sq (t:=5291361) rfl
  have h858000 : Residue 62 24024001 858000 6568732 := h429000.sq (t:=4091493) rfl
  have h1716000 : Residue 62 24024001 1716000 5163777 := h858000.sq (t:=1796047) rfl
  have h3432000 : Residue 62 24024001 3432000 17859815 := h1716000.sq (t:=1109914) rfl
  have f7 : Tests 62 24024001 24024000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=3432000) rfl
    (h3432000.miss (by decide) (by decide) (by decide))
  have h8 : Residue 62 24024001 8 14536481 := h4.sq (t:=9088415) rfl
  have h16 : Residue 62 24024001 16 4899604 := h8.sq (t:=8795757) rfl
  have h33 : Residue 62 24024001 33 21744741 := h16.bit (t:=61953851) rfl
  have h66 : Residue 62 24024001 66 4099357 := h33.sq (t:=19681724) rfl
  have h133 : Residue 62 24024001 133 20856996 := h66.bit (t:=43368842) rfl
  have h266 : Residue 62 24024001 266 20372530 := h133.sq (t:=18107486) rfl
  have h533 : Residue 62 24024001 533 7316349 := h266.bit (t:=1071115451) rfl
  have h1066 : Residue 62 24024001 1066 4981656 := h533.sq (t:=2228145) rfl
  have h2132 : Residue 62 24024001 2132 7373332 := h1066.sq (t:=1033004) rfl
  have h4265 : Residue 62 24024001 4265 22144636 := h2132.bit (t:=140305252) rfl
  have h8531 : Residue 62 24024001 8531 18684700 := h4265.bit (t:=1265562052) rfl
  have h17062 : Residue 62 24024001 17062 6333949 := h8531.sq (t:=14532051) rfl
  have h34125 : Residue 62 24024001 34125 984286 := h17062.bit (t:=103536976) rfl
  have h68250 : Residue 62 24024001 68250 3041469 := h34125.sq (t:=40327) rfl
  have h136500 : Residue 62 24024001 136500 20020908 := h68250.sq (t:=385053) rfl
  have h273000 : Residue 62 24024001 273000 155618 := h136500.sq (t:=16684846) rfl
  have h546000 : Residue 62 24024001 546000 768916 := h273000.sq (t:=1008) rfl
  have h1092000 : Residue 62 24024001 1092000 1150446 := h546000.sq (t:=24610) rfl
  have h2184000 : Residue 62 24024001 2184000 19759825 := h1092000.sq (t:=55091) rfl
  have f11 : Tests 62 24024001 24024000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=2184000) rfl
    (h2184000.miss (by decide) (by decide) (by decide))
  have h14 : Residue 62 24024001 14 21250391 := h7.sq (t:=2917250) rfl
  have h28 : Residue 62 24024001 28 18903883 := h14.sq (t:=18796998) rfl
  have h56 : Residue 62 24024001 56 17842699 := h28.sq (t:=14874990) rfl
  have h112 : Residue 62 24024001 112 2504774 := h56.sq (t:=13251827) rfl
  have h225 : Residue 62 24024001 225 8119348 := h112.bit (t:=16191364) rfl
  have h451 : Residue 62 24024001 451 17503408 := h225.bit (t:=170133040) rfl
  have h902 : Residue 62 24024001 902 23669831 := h451.sq (t:=12752633) rfl
  have h1804 : Residue 62 24024001 1804 7079679 := h902.sq (t:=23320882) rfl
  have h3609 : Residue 62 24024001 3609 14316442 := h1804.bit (t:=129352100) rfl
  have h7218 : Residue 62 24024001 7218 11271875 := h3609.sq (t:=8531489) rfl
  have h14437 : Residue 62 24024001 14437 22678817 := h7218.bit (t:=327897933) rfl
  have h28875 : Residue 62 24024001 28875 4797149 := h14437.bit (t:=1327355169) rfl
  have h57750 : Residue 62 24024001 57750 23946300 := h28875.sq (t:=957901) rfl
  have h115500 : Residue 62 24024001 115500 7421150 := h57750.sq (t:=23868850) rfl
  have h231000 : Residue 62 24024001 231000 6590065 := h115500.sq (t:=2292435) rfl
  have h462000 : Residue 62 24024001 462000 1328493 := h231000.sq (t:=1807732) rfl
  have h924000 : Residue 62 24024001 924000 18465586 := h462000.sq (t:=73463) rfl
  have h1848000 : Residue 62 24024001 1848000 6922179 := h924000.sq (t:=14193217) rfl
  have f13 : Tests 62 24024001 24024000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=1848000) rfl
    (h1848000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h24024000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f5.pair f5)).pair ((f5.pair f7).pair (f11.pair f13))))

theorem prime_24024001 : Prime 24024001 := lucas (a:=62) (k:=24024000) (by decide) rfl ord_62_24024001_24024000

theorem test_30_24024001 : Case 720719999 Allowed 24024001 30 1 := by
  have h0 := Residue.one 31 577152624048001
  have h1 : Residue 31 577152624048001 1 31 := h0.bit (t:=0) rfl
  have h2 : Residue 31 577152624048001 2 961 := h1.sq (t:=0) rfl
  have h4 : Residue 31 577152624048001 4 923521 := h2.sq (t:=0) rfl
  have h9 : Residue 31 577152624048001 9 26439622160671 := h4.bit (t:=0) rfl
  have h18 : Residue 31 577152624048001 18 157612016899590 := h9.sq (t:=1211211022651) rfl
  have h37 : Residue 31 577152624048001 37 560472616426363 := h18.bit (t:=1334288283408737) rfl
  have h74 : Residue 31 577152624048001 74 92792574509492 := h37.sq (t:=544274669602277) rfl
  have h149 : Residue 31 577152624048001 149 296078102460104 := h74.bit (t:=462484804339880) rfl
  have h299 : Residue 31 577152624048001 299 239910372673436 := h149.bit (t:=4708511080461860) rfl
  have h599 : Residue 31 577152624048001 599 82343514328264 := h299.bit (t:=3091498712924712) rfl
  have h1199 : Residue 31 577152624048001 1199 19045294567418 := h599.bit (t:=364191508713158) rfl
  have h2399 : Residue 31 577152624048001 2399 415989204357170 := h1199.bit (t:=19482577279274) rfl
  have h4799 : Residue 31 577152624048001 4799 38883317483277 := h2399.bit (t:=9294694919288623) rfl
  have h9598 : Residue 31 577152624048001 9598 434585189709164 := h4799.sq (t:=2619605829565) rfl
  have h19196 : Residue 31 577152624048001 19196 500732715550014 := h9598.sq (t:=327234563692882) rfl
  have h38393 : Residue 31 577152624048001 38393 24558608935656 := h19196.bit (t:=13467375008310420) rfl
  have h76787 : Residue 31 577152624048001 76787 204513067446181 := h38393.bit (t:=32395041934235) rfl
  have h153575 : Residue 31 577152624048001 153575 514615593136903 := h76787.bit (t:=2246534769866688) rfl
  have h307151 : Residue 31 577152624048001 307151 233607152371176 := h153575.bit (t:=14224496480858503) rfl
  have h614303 : Residue 31 577152624048001 614303 573964660754885 := h307151.bit (t:=2931185409749371) rfl
  have h1228606 : Residue 31 577152624048001 1228606 84787470722514 := h614303.sq (t:=570794306512711) rfl
  have h2457212 : Residue 31 577152624048001 2457212 394115826014986 := h1228606.sq (t:=12455830385210) rfl
  have h4914425 : Residue 31 577152624048001 4914425 471777275927024 := h2457212.bit (t:=8342933243563052) rfl
  have h9828850 : Residue 31 577152624048001 9828850 290744939671367 := h4914425.sq (t:=385641143793209) rfl
  have h19657700 : Residue 31 577152624048001 19657700 23141216482627 := h9828850.sq (t:=146464932190062) rfl
  have h39315400 : Residue 31 577152624048001 39315400 385769598902472 := h19657700.sq (t:=927858382657) rfl
  have h78630801 : Residue 31 577152624048001 78630801 80411549548740 := h39315400.bit (t:=7993316662413564) rfl
  have h157261603 : Residue 31 577152624048001 157261603 314159481193426 := h78630801.bit (t:=347302477670174) rfl
  have h314523206 : Residue 31 577152624048001 314523206 429975806710793 := h157261603.sq (t:=171005338122683) rfl
  have h629046412 : Residue 31 577152624048001 629046412 183109626973456 := h314523206.sq (t:=320329816851393) rfl
  have h1258092825 : Residue 31 577152624048001 1258092825 136900041391133 := h629046412.bit (t:=1800915662326883) rfl
  have h2516185651 : Residue 31 577152624048001 2516185651 189062853580418 := h1258092825.bit (t:=1006649258985941) rfl
  have h5032371303 : Residue 31 577152624048001 5032371303 555176296951749 := h2516185651.bit (t:=1919921342384695) rfl
  have h10064742606 : Residue 31 577152624048001 10064742606 477689669454023 := h5032371303.sq (t:=534036765760978) rfl
  have h20129485212 : Residue 31 577152624048001 20129485212 509913719397047 := h10064742606.sq (t:=395367552351482) rfl
  have h40258970425 : Residue 31 577152624048001 40258970425 327845859204645 := h20129485212.bit (t:=13965754814689834) rfl
  have h80517940851 : Residue 31 577152624048001 80517940851 11487957496642 := h40258970425.bit (t:=5773117872976133) rfl
  have h161035881703 : Residue 31 577152624048001 161035881703 490874845379076 := h80517940851.bit (t:=7088537798008) rfl
  have h322071763406 : Residue 31 577152624048001 322071763406 325788564307169 := h161035881703.sq (t:=417494617170607) rfl
  have h644143526812 : Residue 31 577152624048001 644143526812 227098851166985 := h322071763406.sq (t:=183899689979576) rfl
  have h1288287053625 : Residue 31 577152624048001 1288287053625 243875183550100 := h644143526812.bit (t:=2770134740146875) rfl
  have h2576574107250 : Residue 31 577152624048001 2576574107250 15128578424777 := h1288287053625.sq (t:=103049180881223) rfl
  have h5153148214500 : Residue 31 577152624048001 5153148214500 384215937588209 := h2576574107250.sq (t:=396556951520) rfl
  have h10306296429000 : Residue 31 577152624048001 10306296429000 6774988258946 := h5153148214500.sq (t:=255776168288735) rfl
  have h20612592858000 : Residue 31 577152624048001 20612592858000 325797681770539 := h10306296429000.sq (t:=79529164377) rfl
  have h41225185716000 : Residue 31 577152624048001 41225185716000 577152624048000 := h20612592858000.sq (t:=183909983294521) rfl
  have h82450371432000 : Residue 31 577152624048001 82450371432000 1 := h41225185716000.sq (t:=577152624047999) rfl
  exact early_square (a:=24024000) (i:=82450371432000) (q:=31) (m:=577152624048001) (by decide) rfl (by decide) rfl rfl h82450371432000

theorem node_30_24024000_1 : Node 720719999 26847 Allowed 30 24024000 1 :=
  leaf (major (b:=1) prime_24024001 rfl test_30_24024001)
theorem node_30_1848000_13 : Node 720719999 26847 Allowed 30 1848000 13 :=
  fork (r:=13) (m:=1) (a:=30) (b:=1848000) Spectrum.Records.prime_13 node_390_1848000_1 node_30_24024000_1
theorem node_30_168000_143 : Node 720719999 26847 Allowed 30 168000 143 :=
  fork (r:=11) (m:=13) (a:=30) (b:=168000) Spectrum.Records.prime_11 node_330_168000_13 node_30_1848000_13
theorem node_30_24000_1001 : Node 720719999 26847 Allowed 30 24000 1001 :=
  fork (r:=7) (m:=143) (a:=30) (b:=24000) Spectrum.Records.prime_7 node_210_24000_143 node_30_168000_143
theorem node_30_4800_5005 : Node 720719999 26847 Allowed 30 4800 5005 :=
  fork (r:=5) (m:=1001) (a:=30) (b:=4800) five_prime node_150_4800_1001 node_30_24000_1001
theorem node_30_960_25025 : Node 720719999 26847 Allowed 30 960 25025 :=
  fork (r:=5) (m:=5005) (a:=30) (b:=960) five_prime node_150_960_5005 node_30_4800_5005
theorem node_30_192_125125 : Node 720719999 26847 Allowed 30 192 125125 :=
  fork (r:=5) (m:=25025) (a:=30) (b:=192) five_prime node_150_192_25025 node_30_960_25025
theorem node_6006_120000_1 : Node 720719999 26847 Allowed 6006 120000 1 :=
  leaf (split_factor (a:=1519) (b:=79) (tiny (r:=1519) (by decide) (by decide)) (tiny (r:=79) (by decide) (by decide)))
theorem node_462_1560000_1 : Node 720719999 26847 Allowed 462 1560000 1 :=
  leaf (split_factor (a:=1249) (b:=1249) (tiny (r:=1249) (by decide) (by decide)) (tiny (r:=1249) (by decide) (by decide)))
theorem node_462_120000_13 : Node 720719999 26847 Allowed 462 120000 13 :=
  fork (r:=13) (m:=1) (a:=462) (b:=120000) Spectrum.Records.prime_13 node_6006_120000_1 node_462_1560000_1
theorem node_546_1320000_1 : Node 720719999 26847 Allowed 546 1320000 1 :=
  leaf (split_factor (a:=191) (b:=6911) (tiny (r:=191) (by decide) (by decide)) (tiny (r:=6911) (by decide) (by decide)))
theorem node_42_17160000_1 : Node 720719999 26847 Allowed 42 17160000 1 :=
  leaf (split_factor (a:=1909) (b:=8989) (tiny (r:=1909) (by decide) (by decide)) (tiny (r:=8989) (by decide) (by decide)))
theorem node_42_1320000_13 : Node 720719999 26847 Allowed 42 1320000 13 :=
  fork (r:=13) (m:=1) (a:=42) (b:=1320000) Spectrum.Records.prime_13 node_546_1320000_1 node_42_17160000_1
theorem node_42_120000_143 : Node 720719999 26847 Allowed 42 120000 143 :=
  fork (r:=11) (m:=13) (a:=42) (b:=120000) Spectrum.Records.prime_11 node_462_120000_13 node_42_1320000_13
theorem node_858_840000_1 : Node 720719999 26847 Allowed 858 840000 1 :=
  leaf (split_factor (a:=71) (b:=11831) (tiny (r:=71) (by decide) (by decide)) (tiny (r:=11831) (by decide) (by decide)))
theorem node_66_10920000_1 : Node 720719999 26847 Allowed 66 10920000 1 :=
  leaf (split_factor (a:=8279) (b:=1319) (tiny (r:=8279) (by decide) (by decide)) (tiny (r:=1319) (by decide) (by decide)))
theorem node_66_840000_13 : Node 720719999 26847 Allowed 66 840000 13 :=
  fork (r:=13) (m:=1) (a:=66) (b:=840000) Spectrum.Records.prime_13 node_858_840000_1 node_66_10920000_1
theorem test_78_9240001 : Case 720719999 Allowed 9240001 78 1 := by
  exact fun _ => ⟨12,by decide,rfl⟩

theorem node_78_9240000_1 : Node 720719999 26847 Allowed 78 9240000 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_9240001 rfl test_78_9240001)
theorem node_6_120120000_1 : Node 720719999 26847 Allowed 6 120120000 1 :=
  leaf (split_factor (a:=467393) (b:=257) (split_factor (a:=2059) (b:=227) (tiny (r:=2059) (by decide) (by decide)) (tiny (r:=227) (by decide) (by decide))) (tiny (r:=257) (by decide) (by decide)))
theorem node_6_9240000_13 : Node 720719999 26847 Allowed 6 9240000 13 :=
  fork (r:=13) (m:=1) (a:=6) (b:=9240000) Spectrum.Records.prime_13 node_78_9240000_1 node_6_120120000_1
theorem node_6_840000_143 : Node 720719999 26847 Allowed 6 840000 143 :=
  fork (r:=11) (m:=13) (a:=6) (b:=840000) Spectrum.Records.prime_11 node_66_840000_13 node_6_9240000_13
theorem node_6_120000_1001 : Node 720719999 26847 Allowed 6 120000 1001 :=
  fork (r:=7) (m:=143) (a:=6) (b:=120000) Spectrum.Records.prime_7 node_42_120000_143 node_6_840000_143
theorem node_6_24000_5005 : Node 720719999 26847 Allowed 6 24000 5005 :=
  fork (r:=5) (m:=1001) (a:=6) (b:=24000) five_prime node_30_24000_1001 node_6_120000_1001
theorem node_6_4800_25025 : Node 720719999 26847 Allowed 6 4800 25025 :=
  fork (r:=5) (m:=5005) (a:=6) (b:=4800) five_prime node_30_4800_5005 node_6_24000_5005
theorem node_6_960_125125 : Node 720719999 26847 Allowed 6 960 125125 :=
  fork (r:=5) (m:=25025) (a:=6) (b:=960) five_prime node_30_960_25025 node_6_4800_25025
theorem node_6_192_625625 : Node 720719999 26847 Allowed 6 192 625625 :=
  fork (r:=5) (m:=125125) (a:=6) (b:=192) five_prime node_30_192_125125 node_6_960_125125
theorem node_6_64_1876875 : Node 720719999 26847 Allowed 6 64 1876875 :=
  fork (r:=3) (m:=625625) (a:=6) (b:=64) primeThree node_18_64_625625 node_6_192_625625
theorem node_96250_576_13 : Node 720719999 26847 Allowed 96250 576 13 :=
  prune (by decide) (by decide)
theorem node_113750_6336_1 : Node 720719999 26847 Allowed 113750 6336 1 :=
  prune (by decide) (by decide)
theorem node_8750_82368_1 : Node 720719999 26847 Allowed 8750 82368 1 :=
  leaf (split_factor (a:=2009) (b:=41) (tiny (r:=2009) (by decide) (by decide)) (tiny (r:=41) (by decide) (by decide)))
theorem node_8750_6336_13 : Node 720719999 26847 Allowed 8750 6336 13 :=
  fork (r:=13) (m:=1) (a:=8750) (b:=6336) Spectrum.Records.prime_13 node_113750_6336_1 node_8750_82368_1
theorem node_8750_576_143 : Node 720719999 26847 Allowed 8750 576 143 :=
  fork (r:=11) (m:=13) (a:=8750) (b:=576) Spectrum.Records.prime_11 node_96250_576_13 node_8750_6336_13
theorem node_178750_4032_1 : Node 720719999 26847 Allowed 178750 4032 1 :=
  prune (by decide) (by decide)
theorem node_13750_52416_1 : Node 720719999 26847 Allowed 13750 52416 1 :=
  leaf (split_factor (a:=989) (b:=53) (tiny (r:=989) (by decide) (by decide)) (tiny (r:=53) (by decide) (by decide)))
theorem node_13750_4032_13 : Node 720719999 26847 Allowed 13750 4032 13 :=
  fork (r:=13) (m:=1) (a:=13750) (b:=4032) Spectrum.Records.prime_13 node_178750_4032_1 node_13750_52416_1
theorem node_16250_44352_1 : Node 720719999 26847 Allowed 16250 44352 1 :=
  leaf (split_factor (a:=17) (b:=2609) (tiny (r:=17) (by decide) (by decide)) (tiny (r:=2609) (by decide) (by decide)))
theorem ord_10_576577_576576 : Order 10 576577 576576 := by
  have h0 := Residue.one 10 576577
  have h1 : Residue 10 576577 1 10 := h0.bit (t:=0) rfl
  have h2 : Residue 10 576577 2 100 := h1.sq (t:=0) rfl
  have h4 : Residue 10 576577 4 10000 := h2.sq (t:=0) rfl
  have h8 : Residue 10 576577 8 252179 := h4.sq (t:=173) rfl
  have h17 : Residue 10 576577 17 535913 := h8.bit (t:=1102961) rfl
  have h35 : Residue 10 576577 35 533754 := h17.bit (t:=4981168) rfl
  have h70 : Residue 10 576577 70 294469 := h35.sq (t:=494111) rfl
  have h140 : Residue 10 576577 140 354 := h70.sq (t:=150391) rfl
  have h281 : Residue 10 576577 281 100006 := h140.bit (t:=2) rfl
  have h563 : Residue 10 576577 563 107094 := h281.bit (t:=173458) rfl
  have h1126 : Residue 10 576577 1126 431729 := h563.sq (t:=19891) rfl
  have h2252 : Residue 10 576577 2252 459228 := h1126.sq (t:=323269) rfl
  have h4504 : Residue 10 576577 4504 399310 := h2252.sq (t:=365762) rfl
  have h9009 : Residue 10 576577 9009 274736 := h4504.bit (t:=2765432) rfl
  have h18018 : Residue 10 576577 18018 174626 := h9009.sq (t:=130910) rfl
  have h36036 : Residue 10 576577 36036 235500 := h18018.sq (t:=52888) rfl
  have h72072 : Residue 10 576577 72072 461524 := h36036.sq (t:=96188) rfl
  have h144144 : Residue 10 576577 144144 138043 := h72072.sq (t:=369429) rfl
  have h288288 : Residue 10 576577 288288 576576 := h144144.sq (t:=33049) rfl
  have h576576 : Residue 10 576577 576576 1 := h288288.sq (t:=576575) rfl
  have f2 : Tests 10 576577 576576 2 := Tests.leaf primeTwo.arith (t:=288288) rfl
    (h288288.miss (by decide) (by decide) (by decide))
  have h5 : Residue 10 576577 5 100000 := h2.bit (t:=0) rfl
  have h11 : Residue 10 576577 11 214851 := h5.bit (t:=173437) rfl
  have h23 : Residue 10 576577 23 246079 := h11.bit (t:=800603) rfl
  have h46 : Residue 10 576577 46 451393 := h23.sq (t:=105024) rfl
  have h93 : Residue 10 576577 93 169422 := h46.bit (t:=3533884) rfl
  have h187 : Residue 10 576577 187 236353 := h93.bit (t:=497831) rfl
  have h375 : Residue 10 576577 375 401254 := h187.bit (t:=968868) rfl
  have h750 : Residue 10 576577 750 257882 := h375.sq (t:=279242) rfl
  have h1501 : Residue 10 576577 1501 428516 := h750.bit (t:=1153412) rfl
  have h3003 : Residue 10 576577 3003 256040 := h1501.bit (t:=3184760) rfl
  have h6006 : Residue 10 576577 6006 253277 := h3003.sq (t:=113699) rfl
  have h12012 : Residue 10 576577 12012 434863 := h6006.sq (t:=111258) rfl
  have h24024 : Residue 10 576577 24024 104309 := h12012.sq (t:=327980) rfl
  have h48048 : Residue 10 576577 48048 359491 := h24024.sq (t:=18870) rfl
  have h96096 : Residue 10 576577 96096 386878 := h48048.sq (t:=224139) rfl
  have h192192 : Residue 10 576577 192192 386877 := h96096.sq (t:=259591) rfl
  have f3 : Tests 10 576577 576576 3 := Tests.leaf primeThree.arith (t:=192192) rfl
    (h192192.miss (by decide) (by decide) (by decide))
  have h10 : Residue 10 576577 10 425089 := h5.sq (t:=17343) rfl
  have h20 : Residue 10 576577 20 272967 := h10.sq (t:=313402) rfl
  have h40 : Residue 10 576577 40 513956 := h20.sq (t:=129229) rfl
  have h80 : Residue 10 576577 80 89464 := h40.sq (t:=458136) rfl
  have h160 : Residue 10 576577 160 341959 := h80.sq (t:=13881) rfl
  have h321 : Residue 10 576577 321 303648 := h160.bit (t:=2028106) rfl
  have h643 : Residue 10 576577 643 77607 := h321.bit (t:=1599129) rfl
  have h1287 : Residue 10 576577 1287 384224 := h643.bit (t:=104458) rfl
  have h2574 : Residue 10 576577 2574 153942 := h1287.sq (t:=256042) rfl
  have h5148 : Residue 10 576577 5148 248087 := h2574.sq (t:=41101) rfl
  have h10296 : Residue 10 576577 10296 447704 := h5148.sq (t:=106745) rfl
  have h20592 : Residue 10 576577 20592 526221 := h10296.sq (t:=347635) rfl
  have h41184 : Residue 10 576577 41184 517667 := h20592.sq (t:=480262) rfl
  have h82368 : Residue 10 576577 82368 547714 := h41184.sq (t:=464775) rfl
  have f7 : Tests 10 576577 576576 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=82368) rfl
    (h82368.miss (by decide) (by decide) (by decide))
  have h3 : Residue 10 576577 3 1000 := h1.bit (t:=0) rfl
  have h6 : Residue 10 576577 6 423423 := h3.sq (t:=1) rfl
  have h12 : Residue 10 576577 12 418779 := h6.sq (t:=310950) rfl
  have h25 : Residue 10 576577 25 391666 := h12.bit (t:=3041672) rfl
  have h51 : Residue 10 576577 51 239824 := h25.bit (t:=2660568) rfl
  have h102 : Residue 10 576577 102 265495 := h51.sq (t:=99753) rfl
  have h204 : Residue 10 576577 204 480198 := h102.sq (t:=122251) rfl
  have h409 : Residue 10 576577 409 255402 := h204.bit (t:=3999294) rfl
  have h819 : Residue 10 576577 819 75745 := h409.bit (t:=1131335) rfl
  have h1638 : Residue 10 576577 1638 363875 := h819.sq (t:=9950) rfl
  have h3276 : Residue 10 576577 3276 449922 := h1638.sq (t:=229639) rfl
  have h6552 : Residue 10 576577 6552 540308 := h3276.sq (t:=351088) rfl
  have h13104 : Residue 10 576577 13104 268224 := h6552.sq (t:=506320) rfl
  have h26208 : Residue 10 576577 26208 565847 := h13104.sq (t:=124777) rfl
  have h52416 : Residue 10 576577 52416 394077 := h26208.sq (t:=555316) rfl
  have f11 : Tests 10 576577 576576 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=52416) rfl
    (h52416.miss (by decide) (by decide) (by decide))
  have h21 : Residue 10 576577 21 423362 := h10.bit (t:=3134024) rfl
  have h43 : Residue 10 576577 43 225893 := h21.bit (t:=3108611) rfl
  have h86 : Residue 10 576577 86 6372 := h43.sq (t:=88501) rfl
  have h173 : Residue 10 576577 173 113632 := h86.bit (t:=704) rfl
  have h346 : Residue 10 576577 346 366086 := h173.sq (t:=22394) rfl
  have h693 : Residue 10 576577 693 357507 := h346.bit (t:=2324389) rfl
  have h1386 : Residue 10 576577 1386 278305 := h693.sq (t:=221672) rfl
  have h2772 : Residue 10 576577 2772 354884 := h1386.sq (t:=134333) rfl
  have h5544 : Residue 10 576577 5544 362769 := h2772.sq (t:=218431) rfl
  have h11088 : Residue 10 576577 11088 529996 := h5544.sq (t:=228245) rfl
  have h22176 : Residue 10 576577 22176 130310 := h11088.sq (t:=487178) rfl
  have h44352 : Residue 10 576577 44352 503450 := h22176.sq (t:=29450) rfl
  have f13 : Tests 10 576577 576576 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=44352) rfl
    (h44352.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h576576 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f3.pair f3)).pair (f7.pair (f11.pair f13))))

theorem prime_576577 : Prime 576577 := lucas (a:=10) (k:=576576) (by decide) rfl ord_10_576577_576576

theorem test_1250_576577 : Case 720719999 Allowed 576577 1250 1 := by
  exact composite_q (nonprime (a:=3) (b:=417) (by decide) (by decide) rfl)

theorem node_1250_576576_1 : Node 720719999 26847 Allowed 1250 576576 1 :=
  leaf (major (b:=1) prime_576577 rfl test_1250_576577)
theorem node_1250_44352_13 : Node 720719999 26847 Allowed 1250 44352 13 :=
  fork (r:=13) (m:=1) (a:=1250) (b:=44352) Spectrum.Records.prime_13 node_16250_44352_1 node_1250_576576_1
theorem node_1250_4032_143 : Node 720719999 26847 Allowed 1250 4032 143 :=
  fork (r:=11) (m:=13) (a:=1250) (b:=4032) Spectrum.Records.prime_11 node_13750_4032_13 node_1250_44352_13
theorem node_1250_576_1001 : Node 720719999 26847 Allowed 1250 576 1001 :=
  fork (r:=7) (m:=143) (a:=1250) (b:=576) Spectrum.Records.prime_7 node_8750_576_143 node_1250_4032_143
theorem node_250250_2880_1 : Node 720719999 26847 Allowed 250250 2880 1 :=
  prune (by decide) (by decide)
theorem ord_17_37441_37440 : Order 17 37441 37440 := by
  have h0 := Residue.one 17 37441
  have h1 : Residue 17 37441 1 17 := h0.bit (t:=0) rfl
  have h2 : Residue 17 37441 2 289 := h1.sq (t:=0) rfl
  have h4 : Residue 17 37441 4 8639 := h2.sq (t:=2) rfl
  have h9 : Residue 17 37441 9 23731 := h4.bit (t:=33886) rfl
  have h18 : Residue 17 37441 18 10280 := h9.sq (t:=15041) rfl
  have h36 : Residue 17 37441 36 19898 := h18.sq (t:=2822) rfl
  have h73 : Residue 17 37441 73 10857 := h36.bit (t:=179771) rfl
  have h146 : Residue 17 37441 146 10181 := h73.sq (t:=3148) rfl
  have h292 : Residue 17 37441 292 16073 := h146.sq (t:=2768) rfl
  have h585 : Residue 17 37441 585 10734 := h292.bit (t:=117299) rfl
  have h1170 : Residue 17 37441 1170 12799 := h585.sq (t:=3077) rfl
  have h2340 : Residue 17 37441 2340 10026 := h1170.sq (t:=4375) rfl
  have h4680 : Residue 17 37441 4680 29032 := h2340.sq (t:=2684) rfl
  have h9360 : Residue 17 37441 9360 22673 := h4680.sq (t:=22511) rfl
  have h18720 : Residue 17 37441 18720 37440 := h9360.sq (t:=13729) rfl
  have h37440 : Residue 17 37441 37440 1 := h18720.sq (t:=37439) rfl
  have f2 : Tests 17 37441 37440 2 := Tests.leaf primeTwo.arith (t:=18720) rfl
    (h18720.miss (by decide) (by decide) (by decide))
  have h3 : Residue 17 37441 3 4913 := h1.bit (t:=0) rfl
  have h6 : Residue 17 37441 6 25565 := h3.sq (t:=644) rfl
  have h12 : Residue 17 37441 12 36570 := h6.sq (t:=17455) rfl
  have h24 : Residue 17 37441 24 9821 := h12.sq (t:=35719) rfl
  have h48 : Residue 17 37441 48 4025 := h24.sq (t:=2576) rfl
  have h97 : Residue 17 37441 97 32070 := h48.bit (t:=7355) rfl
  have h195 : Residue 17 37441 195 7679 := h97.bit (t:=466981) rfl
  have h390 : Residue 17 37441 390 34907 := h195.sq (t:=1574) rfl
  have h780 : Residue 17 37441 780 18745 := h390.sq (t:=32544) rfl
  have h1560 : Residue 17 37441 1560 28681 := h780.sq (t:=9384) rfl
  have h3120 : Residue 17 37441 3120 20991 := h1560.sq (t:=21970) rfl
  have h6240 : Residue 17 37441 6240 16393 := h3120.sq (t:=11768) rfl
  have h12480 : Residue 17 37441 12480 16392 := h6240.sq (t:=7177) rfl
  have f3 : Tests 17 37441 37440 3 := Tests.leaf primeThree.arith (t:=12480) rfl
    (h12480.miss (by decide) (by decide) (by decide))
  have h7 : Residue 17 37441 7 22754 := h3.bit (t:=10959) rfl
  have h14 : Residue 17 37441 14 10368 := h7.sq (t:=13828) rfl
  have h29 : Residue 17 37441 29 1880 := h14.bit (t:=48808) rfl
  have h58 : Residue 17 37441 58 14946 := h29.sq (t:=94) rfl
  have h117 : Residue 17 37441 117 18706 := h58.bit (t:=101426) rfl
  have h234 : Residue 17 37441 234 28291 := h117.sq (t:=9345) rfl
  have h468 : Residue 17 37441 468 4424 := h234.sq (t:=21377) rfl
  have h936 : Residue 17 37441 936 27574 := h468.sq (t:=522) rfl
  have h1872 : Residue 17 37441 1872 11089 := h936.sq (t:=20307) rfl
  have h3744 : Residue 17 37441 3744 9677 := h1872.sq (t:=3284) rfl
  have h7488 : Residue 17 37441 7488 4388 := h3744.sq (t:=2501) rfl
  have f5 : Tests 17 37441 37440 5 := Tests.leaf five_prime.arith (t:=7488) rfl
    (h7488.miss (by decide) (by decide) (by decide))
  have h5 : Residue 17 37441 5 34540 := h2.bit (t:=37) rfl
  have h11 : Residue 17 37441 11 6556 := h5.bit (t:=541684) rfl
  have h22 : Residue 17 37441 22 36309 := h11.sq (t:=1147) rfl
  have h45 : Residue 17 37441 45 30987 := h22.bit (t:=598590) rfl
  have h90 : Residue 17 37441 90 19724 := h45.sq (t:=25645) rfl
  have h180 : Residue 17 37441 180 24186 := h90.sq (t:=10390) rfl
  have h360 : Residue 17 37441 360 21853 := h180.sq (t:=15623) rfl
  have h720 : Residue 17 37441 720 31095 := h360.sq (t:=12754) rfl
  have h1440 : Residue 17 37441 1440 22641 := h720.sq (t:=25824) rfl
  have h2880 : Residue 17 37441 2880 10150 := h1440.sq (t:=13691) rfl
  have f13 : Tests 17 37441 37440 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=2880) rfl
    (h2880.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h37440 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair f3).pair (f3.pair (f5.pair f13))))

theorem prime_37441 : Prime 37441 := lucas (a:=17) (k:=37440) (by decide) rfl ord_17_37441_37440

theorem test_19250_37441 : Case 720719999 Allowed 37441 19250 1 := by
  exact lower_tail (by decide)

theorem node_19250_37440_1 : Node 720719999 26847 Allowed 19250 37440 1 :=
  leaf (major (b:=1) prime_37441 rfl test_19250_37441)
theorem node_19250_2880_13 : Node 720719999 26847 Allowed 19250 2880 13 :=
  fork (r:=13) (m:=1) (a:=19250) (b:=2880) Spectrum.Records.prime_13 node_250250_2880_1 node_19250_37440_1
theorem node_22750_31680_1 : Node 720719999 26847 Allowed 22750 31680 1 :=
  leaf (split_factor (a:=13) (b:=2437) (tiny (r:=13) (by decide) (by decide)) (tiny (r:=2437) (by decide) (by decide)))
theorem ord_7_411841_411840 : Order 7 411841 411840 := by
  have h0 := Residue.one 7 411841
  have h1 : Residue 7 411841 1 7 := h0.bit (t:=0) rfl
  have h3 : Residue 7 411841 3 343 := h1.bit (t:=0) rfl
  have h6 : Residue 7 411841 6 117649 := h3.sq (t:=0) rfl
  have h12 : Residue 7 411841 12 134873 := h6.sq (t:=33608) rfl
  have h25 : Residue 7 411841 25 23318 := h12.bit (t:=309185) rfl
  have h50 : Residue 7 411841 50 99004 := h25.sq (t:=1320) rfl
  have h100 : Residue 7 411841 100 388057 := h50.sq (t:=23799) rfl
  have h201 : Residue 7 411841 201 311218 := h100.bit (t:=2559525) rfl
  have h402 : Residue 7 411841 402 288985 := h201.sq (t:=235179) rfl
  have h804 : Residue 7 411841 804 35927 := h402.sq (t:=202778) rfl
  have h1608 : Residue 7 411841 1608 39635 := h804.sq (t:=3134) rfl
  have h3217 : Residue 7 411841 3217 377875 := h1608.bit (t:=26700) rfl
  have h6435 : Residue 7 411841 6435 33923 := h3217.bit (t:=2426972) rfl
  have h12870 : Residue 7 411841 12870 86175 := h6435.sq (t:=2794) rfl
  have h25740 : Residue 7 411841 25740 225554 := h12870.sq (t:=18031) rfl
  have h51480 : Residue 7 411841 51480 300027 := h25740.sq (t:=123529) rfl
  have h102960 : Residue 7 411841 102960 113359 := h51480.sq (t:=218570) rfl
  have h205920 : Residue 7 411841 205920 411840 := h102960.sq (t:=31201) rfl
  have h411840 : Residue 7 411841 411840 1 := h205920.sq (t:=411839) rfl
  have f2 : Tests 7 411841 411840 2 := Tests.leaf primeTwo.arith (t:=205920) rfl
    (h205920.miss (by decide) (by decide) (by decide))
  have h2 : Residue 7 411841 2 49 := h1.sq (t:=0) rfl
  have h4 : Residue 7 411841 4 2401 := h2.sq (t:=0) rfl
  have h8 : Residue 7 411841 8 410868 := h4.sq (t:=13) rfl
  have h16 : Residue 7 411841 16 123047 := h8.sq (t:=409897) rfl
  have h33 : Residue 7 411841 33 374682 := h16.bit (t:=257341) rfl
  have h67 : Residue 7 411841 67 42538 := h33.bit (t:=2386130) rfl
  have h134 : Residue 7 411841 134 263931 := h67.sq (t:=4393) rfl
  have h268 : Residue 7 411841 268 374180 := h134.sq (t:=169141) rfl
  have h536 : Residue 7 411841 536 382358 := h268.sq (t:=339962) rfl
  have h1072 : Residue 7 411841 1072 262779 := h536.sq (t:=354985) rfl
  have h2145 : Residue 7 411841 2145 75007 := h1072.bit (t:=1173680) rfl
  have h4290 : Residue 7 411841 4290 301989 := h2145.sq (t:=13660) rfl
  have h8580 : Residue 7 411841 8580 108763 := h4290.sq (t:=221438) rfl
  have h17160 : Residue 7 411841 17160 81126 := h8580.sq (t:=28723) rfl
  have h34320 : Residue 7 411841 34320 208696 := h17160.sq (t:=15980) rfl
  have h68640 : Residue 7 411841 68640 187302 := h34320.sq (t:=105754) rfl
  have h137280 : Residue 7 411841 137280 187301 := h68640.sq (t:=85183) rfl
  have f3 : Tests 7 411841 411840 3 := Tests.leaf primeThree.arith (t:=137280) rfl
    (h137280.miss (by decide) (by decide) (by decide))
  have h5 : Residue 7 411841 5 16807 := h2.bit (t:=0) rfl
  have h10 : Residue 7 411841 10 364164 := h5.sq (t:=685) rfl
  have h20 : Residue 7 411841 20 145850 := h10.sq (t:=322006) rfl
  have h40 : Residue 7 411841 40 223009 := h20.sq (t:=51651) rfl
  have h80 : Residue 7 411841 80 330444 := h40.sq (t:=120757) rfl
  have h160 : Residue 7 411841 160 185442 := h80.sq (t:=265134) rfl
  have h321 : Residue 7 411841 321 83048 := h160.bit (t:=584500) rfl
  have h643 : Residue 7 411841 643 319062 := h321.bit (t:=117226) rfl
  have h1287 : Residue 7 411841 1287 378700 := h643.bit (t:=1730288) rfl
  have h2574 : Residue 7 411841 2574 357775 := h1287.sq (t:=348225) rfl
  have h5148 : Residue 7 411841 5148 296779 := h2574.sq (t:=310806) rfl
  have h10296 : Residue 7 411841 10296 223058 := h5148.sq (t:=213863) rfl
  have h20592 : Residue 7 411841 20592 360154 := h10296.sq (t:=120810) rfl
  have h41184 : Residue 7 411841 41184 345243 := h20592.sq (t:=314953) rfl
  have h82368 : Residue 7 411841 82368 177875 := h41184.sq (t:=289414) rfl
  have f5 : Tests 7 411841 411840 5 := Tests.leaf five_prime.arith (t:=82368) rfl
    (h82368.miss (by decide) (by decide) (by decide))
  have h9 : Residue 7 411841 9 405030 := h4.bit (t:=97) rfl
  have h18 : Residue 7 411841 18 263529 := h9.sq (t:=398331) rfl
  have h36 : Residue 7 411841 36 21534 := h18.sq (t:=168627) rfl
  have h73 : Residue 7 411841 73 273171 := h36.bit (t:=7881) rfl
  have h146 : Residue 7 411841 146 100769 := h73.sq (t:=181192) rfl
  have h292 : Residue 7 411841 292 39665 := h146.sq (t:=24656) rfl
  have h585 : Residue 7 411841 585 145394 := h292.bit (t:=26741) rfl
  have h1170 : Residue 7 411841 1170 28547 := h585.sq (t:=51329) rfl
  have h2340 : Residue 7 411841 2340 309711 := h1170.sq (t:=1978) rfl
  have h4680 : Residue 7 411841 4680 251734 := h2340.sq (t:=232907) rfl
  have h9360 : Residue 7 411841 9360 32086 := h4680.sq (t:=153870) rfl
  have h18720 : Residue 7 411841 18720 320737 := h9360.sq (t:=2499) rfl
  have h37440 : Residue 7 411841 37440 107143 := h18720.sq (t:=249786) rfl
  have f11 : Tests 7 411841 411840 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=37440) rfl
    (h37440.miss (by decide) (by decide) (by decide))
  have h7 : Residue 7 411841 7 411702 := h3.bit (t:=1) rfl
  have h15 : Residue 7 411841 15 135247 := h7.bit (t:=2880941) rfl
  have h30 : Residue 7 411841 30 244835 := h15.sq (t:=44414) rfl
  have h61 : Residue 7 411841 61 95633 := h30.bit (t:=1018862) rfl
  have h123 : Residue 7 411841 123 246896 := h61.bit (t:=155447) rfl
  have h247 : Residue 7 411841 247 337545 := h123.bit (t:=1036087) rfl
  have h495 : Residue 7 411841 495 346692 := h247.bit (t:=1936563) rfl
  have h990 : Residue 7 411841 990 370696 := h495.sq (t:=291848) rfl
  have h1980 : Residue 7 411841 1980 244515 := h990.sq (t:=333661) rfl
  have h3960 : Residue 7 411841 3960 215414 := h1980.sq (t:=145171) rfl
  have h7920 : Residue 7 411841 7920 242244 := h3960.sq (t:=112672) rfl
  have h15840 : Residue 7 411841 15840 166969 := h7920.sq (t:=142487) rfl
  have h31680 : Residue 7 411841 31680 305989 := h15840.sq (t:=67692) rfl
  have f13 : Tests 7 411841 411840 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=31680) rfl
    (h31680.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h411840 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f3.pair f3)).pair (f5.pair (f11.pair f13))))

theorem prime_411841 : Prime 411841 := lucas (a:=7) (k:=411840) (by decide) rfl ord_7_411841_411840

theorem test_1750_411841 : Case 720719999 Allowed 411841 1750 1 := by
  exact composite_q (nonprime (a:=17) (b:=103) (by decide) (by decide) rfl)

theorem node_1750_411840_1 : Node 720719999 26847 Allowed 1750 411840 1 :=
  leaf (major (b:=1) prime_411841 rfl test_1750_411841)
theorem node_1750_31680_13 : Node 720719999 26847 Allowed 1750 31680 13 :=
  fork (r:=13) (m:=1) (a:=1750) (b:=31680) Spectrum.Records.prime_13 node_22750_31680_1 node_1750_411840_1
theorem node_1750_2880_143 : Node 720719999 26847 Allowed 1750 2880 143 :=
  fork (r:=11) (m:=13) (a:=1750) (b:=2880) Spectrum.Records.prime_11 node_19250_2880_13 node_1750_31680_13
theorem node_35750_20160_1 : Node 720719999 26847 Allowed 35750 20160 1 :=
  prune (by decide) (by decide)
theorem node_2750_262080_1 : Node 720719999 26847 Allowed 2750 262080 1 :=
  leaf (split_factor (a:=137) (b:=1913) (tiny (r:=137) (by decide) (by decide)) (tiny (r:=1913) (by decide) (by decide)))
theorem node_2750_20160_13 : Node 720719999 26847 Allowed 2750 20160 13 :=
  fork (r:=13) (m:=1) (a:=2750) (b:=20160) Spectrum.Records.prime_13 node_35750_20160_1 node_2750_262080_1
theorem node_3250_221760_1 : Node 720719999 26847 Allowed 3250 221760 1 :=
  leaf (split_factor (a:=211) (b:=1051) (tiny (r:=211) (by decide) (by decide)) (tiny (r:=1051) (by decide) (by decide)))
theorem node_250_2882880_1 : Node 720719999 26847 Allowed 250 2882880 1 :=
  leaf (split_factor (a:=229) (b:=12589) (tiny (r:=229) (by decide) (by decide)) (tiny (r:=12589) (by decide) (by decide)))
theorem node_250_221760_13 : Node 720719999 26847 Allowed 250 221760 13 :=
  fork (r:=13) (m:=1) (a:=250) (b:=221760) Spectrum.Records.prime_13 node_3250_221760_1 node_250_2882880_1
theorem node_250_20160_143 : Node 720719999 26847 Allowed 250 20160 143 :=
  fork (r:=11) (m:=13) (a:=250) (b:=20160) Spectrum.Records.prime_11 node_2750_20160_13 node_250_221760_13
theorem node_250_2880_1001 : Node 720719999 26847 Allowed 250 2880 1001 :=
  fork (r:=7) (m:=143) (a:=250) (b:=2880) Spectrum.Records.prime_7 node_1750_2880_143 node_250_20160_143
theorem node_250_576_5005 : Node 720719999 26847 Allowed 250 576 5005 :=
  fork (r:=5) (m:=1001) (a:=250) (b:=576) five_prime node_1250_576_1001 node_250_2880_1001
theorem node_50050_14400_1 : Node 720719999 26847 Allowed 50050 14400 1 :=
  prune (by decide) (by decide)
theorem node_3850_187200_1 : Node 720719999 26847 Allowed 3850 187200 1 :=
  leaf (split_factor (a:=329) (b:=569) (tiny (r:=329) (by decide) (by decide)) (tiny (r:=569) (by decide) (by decide)))
theorem node_3850_14400_13 : Node 720719999 26847 Allowed 3850 14400 13 :=
  fork (r:=13) (m:=1) (a:=3850) (b:=14400) Spectrum.Records.prime_13 node_50050_14400_1 node_3850_187200_1
theorem node_4550_158400_1 : Node 720719999 26847 Allowed 4550 158400 1 :=
  leaf (split_factor (a:=1633) (b:=97) (tiny (r:=1633) (by decide) (by decide)) (tiny (r:=97) (by decide) (by decide)))
theorem ord_3_223_222 : Order 3 223 222 := by
  have h0 := Residue.one 3 223
  have h1 : Residue 3 223 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 223 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 223 6 60 := h3.sq (t:=3) rfl
  have h13 : Residue 3 223 13 96 := h6.bit (t:=48) rfl
  have h27 : Residue 3 223 27 219 := h13.bit (t:=123) rfl
  have h55 : Residue 3 223 55 48 := h27.bit (t:=645) rfl
  have h111 : Residue 3 223 111 222 := h55.bit (t:=30) rfl
  have h222 : Residue 3 223 222 1 := h111.sq (t:=221) rfl
  have f2 : Tests 3 223 222 2 := Tests.leaf primeTwo.arith (t:=111) rfl
    (h111.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 223 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 223 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 223 9 59 := h4.bit (t:=88) rfl
  have h18 : Residue 3 223 18 136 := h9.sq (t:=15) rfl
  have h37 : Residue 3 223 37 184 := h18.bit (t:=248) rfl
  have h74 : Residue 3 223 74 183 := h37.sq (t:=151) rfl
  have f3 : Tests 3 223 222 3 := Tests.leaf primeThree.arith (t:=74) rfl
    (h74.miss (by decide) (by decide) (by decide))
  have f37 : Tests 3 223 222 37 := Tests.leaf Spectrum.Records.prime_37.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h222 (f2.pair (f3.pair f37))

theorem prime_223 : Prime 223 := lucas (a:=3) (k:=222) (by decide) rfl ord_3_223_222

theorem ord_2_108379_108378 : Order 2 108379 108378 := by
  have h0 := Residue.one 2 108379
  have h1 : Residue 2 108379 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 108379 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 108379 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 108379 13 8192 := h6.bit (t:=0) rfl
  have h26 : Residue 2 108379 26 22263 := h13.sq (t:=619) rfl
  have h52 : Residue 2 108379 52 24002 := h26.sq (t:=4573) rfl
  have h105 : Residue 2 108379 105 14859 := h52.bit (t:=10631) rfl
  have h211 : Residue 2 108379 211 43716 := h105.bit (t:=4074) rfl
  have h423 : Residue 2 108379 423 83498 := h211.bit (t:=35266) rfl
  have h846 : Residue 2 108379 846 3313 := h423.sq (t:=64329) rfl
  have h1693 : Residue 2 108379 1693 59380 := h846.bit (t:=202) rfl
  have h3386 : Residue 2 108379 3386 90393 := h1693.sq (t:=32533) rfl
  have h6773 : Residue 2 108379 6773 78141 := h3386.bit (t:=150783) rfl
  have h13547 : Residue 2 108379 13547 102800 := h6773.bit (t:=112678) rfl
  have h27094 : Residue 2 108379 27094 20468 := h13547.sq (t:=97508) rfl
  have h54189 : Residue 2 108379 54189 108378 := h27094.bit (t:=7730) rfl
  have h108378 : Residue 2 108379 108378 1 := h54189.sq (t:=108377) rfl
  have f2 : Tests 2 108379 108378 2 := Tests.leaf primeTwo.arith (t:=54189) rfl
    (h54189.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 108379 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 108379 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 108379 8 256 := h4.sq (t:=0) rfl
  have h17 : Residue 2 108379 17 22693 := h8.bit (t:=1) rfl
  have h35 : Residue 2 108379 35 18861 := h17.bit (t:=9503) rfl
  have h70 : Residue 2 108379 70 37443 := h35.sq (t:=3282) rfl
  have h141 : Residue 2 108379 141 83389 := h70.bit (t:=25871) rfl
  have h282 : Residue 2 108379 282 20302 := h141.sq (t:=64161) rfl
  have h564 : Residue 2 108379 564 5867 := h282.sq (t:=3803) rfl
  have h1128 : Residue 2 108379 1128 65546 := h564.sq (t:=317) rfl
  have h2257 : Residue 2 108379 2257 52354 := h1128.bit (t:=79282) rfl
  have h4515 : Residue 2 108379 4515 72812 := h2257.bit (t:=50580) rfl
  have h9031 : Residue 2 108379 9031 23602 := h4515.bit (t:=97834) rfl
  have h18063 : Residue 2 108379 18063 81067 := h9031.bit (t:=10279) rfl
  have h36126 : Residue 2 108379 36126 81066 := h18063.sq (t:=60637) rfl
  have f3 : Tests 2 108379 108378 3 := Tests.leaf primeThree.arith (t:=36126) rfl
    (h36126.miss (by decide) (by decide) (by decide))
  have h7 : Residue 2 108379 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 108379 15 32768 := h7.bit (t:=0) rfl
  have h30 : Residue 2 108379 30 31071 := h15.sq (t:=9907) rfl
  have h60 : Residue 2 108379 60 75288 := h30.sq (t:=8907) rfl
  have h121 : Residue 2 108379 121 14109 := h60.bit (t:=104601) rfl
  have h243 : Residue 2 108379 243 51695 := h121.bit (t:=3673) rfl
  have h486 : Residue 2 108379 486 72022 := h243.sq (t:=24657) rfl
  have f223 : Tests 2 108379 108378 223 := Tests.leaf prime_223.arith (t:=486) rfl
    (h486.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h108378 ((f2.pair (f3.pair f3)).pair ((f3.pair f3).pair (f3.pair f223)))

theorem prime_108379 : Prime 108379 := lucas (a:=2) (k:=108378) (by decide) rfl ord_2_108379_108378

theorem test_350_108379 : Case 720719999 Allowed 108379 350 19 := by
  exact composite_q (nonprime (a:=3) (b:=2217) (by decide) (by decide) rfl)

theorem node_350_2059200_1 : Node 720719999 26847 Allowed 350 2059200 1 :=
  leaf (split_factor (a:=108379) (b:=19) (major (b:=19) prime_108379 rfl test_350_108379) (tiny (r:=19) (by decide) (by decide)))
theorem node_350_158400_13 : Node 720719999 26847 Allowed 350 158400 13 :=
  fork (r:=13) (m:=1) (a:=350) (b:=158400) Spectrum.Records.prime_13 node_4550_158400_1 node_350_2059200_1
theorem node_350_14400_143 : Node 720719999 26847 Allowed 350 14400 143 :=
  fork (r:=11) (m:=13) (a:=350) (b:=14400) Spectrum.Records.prime_11 node_3850_14400_13 node_350_158400_13
theorem test_7150_100801 : Case 720719999 Allowed 100801 7150 1 := by
  exact fun _ => ⟨1,by decide,rfl⟩

theorem node_7150_100800_1 : Node 720719999 26847 Allowed 7150 100800 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_100801 rfl test_7150_100801)
theorem node_550_1310400_1 : Node 720719999 26847 Allowed 550 1310400 1 :=
  leaf (split_factor (a:=1271) (b:=1031) (tiny (r:=1271) (by decide) (by decide)) (tiny (r:=1031) (by decide) (by decide)))
theorem node_550_100800_13 : Node 720719999 26847 Allowed 550 100800 13 :=
  fork (r:=13) (m:=1) (a:=550) (b:=100800) Spectrum.Records.prime_13 node_7150_100800_1 node_550_1310400_1
theorem ord_19_1108801_1108800 : Order 19 1108801 1108800 := by
  have h0 := Residue.one 19 1108801
  have h1 : Residue 19 1108801 1 19 := h0.bit (t:=0) rfl
  have h2 : Residue 19 1108801 2 361 := h1.sq (t:=0) rfl
  have h4 : Residue 19 1108801 4 130321 := h2.sq (t:=0) rfl
  have h8 : Residue 19 1108801 8 58124 := h4.sq (t:=15317) rfl
  have h16 : Residue 19 1108801 16 991530 := h8.sq (t:=3046) rfl
  have h33 : Residue 19 1108801 33 544122 := h16.bit (t:=16846578) rfl
  have h67 : Residue 19 1108801 67 651073 := h33.bit (t:=5073323) rfl
  have h135 : Residue 19 1108801 135 540327 := h67.bit (t:=7263724) rfl
  have h270 : Residue 19 1108801 270 419624 := h135.sq (t:=263305) rfl
  have h541 : Residue 19 1108801 541 945630 := h270.bit (t:=3017314) rfl
  have h1082 : Residue 19 1108801 1082 245629 := h541.sq (t:=806471) rfl
  have h2165 : Residue 19 1108801 2165 158125 := h1082.bit (t:=1033854) rfl
  have h4331 : Residue 19 1108801 4331 1008425 := h2165.bit (t:=428450) rfl
  have h8662 : Residue 19 1108801 8662 775490 := h4331.sq (t:=917135) rfl
  have h17325 : Residue 19 1108801 17325 441596 := h8662.bit (t:=10305104) rfl
  have h34650 : Residue 19 1108801 34650 1086545 := h17325.sq (t:=175871) rfl
  have h69300 : Residue 19 1108801 69300 804290 := h34650.sq (t:=1064735) rfl
  have h138600 : Residue 19 1108801 138600 139093 := h69300.sq (t:=583407) rfl
  have h277200 : Residue 19 1108801 277200 502801 := h138600.sq (t:=17448) rfl
  have h554400 : Residue 19 1108801 554400 1108800 := h277200.sq (t:=228001) rfl
  have h1108800 : Residue 19 1108801 1108800 1 := h554400.sq (t:=1108799) rfl
  have f2 : Tests 19 1108801 1108800 2 := Tests.leaf primeTwo.arith (t:=554400) rfl
    (h554400.miss (by decide) (by decide) (by decide))
  have h5 : Residue 19 1108801 5 258497 := h2.bit (t:=2) rfl
  have h11 : Residue 19 1108801 11 612957 := h5.bit (t:=1145014) rfl
  have h22 : Residue 19 1108801 22 173800 := h11.sq (t:=338849) rfl
  have h45 : Residue 19 1108801 45 309594 := h22.bit (t:=517606) rfl
  have h90 : Residue 19 1108801 90 359993 := h45.sq (t:=86443) rfl
  have h180 : Residue 19 1108801 180 516771 := h90.sq (t:=116878) rfl
  have h360 : Residue 19 1108801 360 871994 := h180.sq (t:=240847) rfl
  have h721 : Residue 19 1108801 721 57607 := h360.bit (t:=13029477) rfl
  have h1443 : Residue 19 1108801 1443 793666 := h721.bit (t:=56865) rfl
  have h2887 : Residue 19 1108801 2887 282535 := h1443.bit (t:=10793829) rfl
  have h5775 : Residue 19 1108801 5775 1092007 := h2887.bit (t:=1367868) rfl
  have h11550 : Residue 19 1108801 11550 402982 := h5775.sq (t:=1075467) rfl
  have h23100 : Residue 19 1108801 23100 606665 := h11550.sq (t:=146459) rfl
  have h46200 : Residue 19 1108801 46200 323897 := h23100.sq (t:=331928) rfl
  have h92400 : Residue 19 1108801 92400 59994 := h46200.sq (t:=94615) rfl
  have h184800 : Residue 19 1108801 184800 111990 := h92400.sq (t:=3246) rfl
  have h369600 : Residue 19 1108801 369600 111989 := h184800.sq (t:=11311) rfl
  have f3 : Tests 19 1108801 1108800 3 := Tests.leaf primeThree.arith (t:=369600) rfl
    (h369600.miss (by decide) (by decide) (by decide))
  have h3 : Residue 19 1108801 3 6859 := h1.bit (t:=0) rfl
  have h6 : Residue 19 1108801 6 476239 := h3.sq (t:=42) rfl
  have h13 : Residue 19 1108801 13 626078 := h6.bit (t:=3886421) rfl
  have h27 : Residue 19 1108801 27 379682 := h13.bit (t:=6716714) rfl
  have h54 : Residue 19 1108801 54 985512 := h27.sq (t:=130012) rfl
  have h108 : Residue 19 1108801 108 733413 := h54.sq (t:=875931) rfl
  have h216 : Residue 19 1108801 216 849056 := h108.sq (t:=485113) rfl
  have h433 : Residue 19 1108801 433 325778 := h216.bit (t:=12353006) rfl
  have h866 : Residue 19 1108801 866 199967 := h433.sq (t:=95717) rfl
  have h1732 : Residue 19 1108801 1732 110626 := h866.sq (t:=36063) rfl
  have h3465 : Residue 19 1108801 3465 794337 := h1732.bit (t:=209707) rfl
  have h6930 : Residue 19 1108801 6930 298912 := h3465.sq (t:=569057) rfl
  have h13860 : Residue 19 1108801 13860 90363 := h6930.sq (t:=80581) rfl
  have h27720 : Residue 19 1108801 27720 261205 := h13860.sq (t:=7364) rfl
  have h55440 : Residue 19 1108801 55440 200092 := h27720.sq (t:=61533) rfl
  have h110880 : Residue 19 1108801 110880 221956 := h55440.sq (t:=36108) rfl
  have h221760 : Residue 19 1108801 221760 437506 := h110880.sq (t:=44430) rfl
  have f5 : Tests 19 1108801 1108800 5 := Tests.leaf five_prime.arith (t:=221760) rfl
    (h221760.miss (by decide) (by decide) (by decide))
  have h9 : Residue 19 1108801 9 1104356 := h4.bit (t:=291023) rfl
  have h19 : Residue 19 1108801 19 627737 := h9.bit (t:=20898647) rfl
  have h38 : Residue 19 1108801 38 280182 := h19.sq (t:=355387) rfl
  have h77 : Residue 19 1108801 77 180176 := h38.bit (t:=1345180) rfl
  have h154 : Residue 19 1108801 154 1024099 := h77.sq (t:=29277) rfl
  have h309 : Residue 19 1108801 309 369938 := h154.bit (t:=17971481) rfl
  have h618 : Residue 19 1108801 618 360419 := h309.sq (t:=123425) rfl
  have h1237 : Residue 19 1108801 1237 778510 := h618.bit (t:=2225949) rfl
  have h2475 : Residue 19 1108801 2475 293977 := h1237.bit (t:=10385523) rfl
  have h4950 : Residue 19 1108801 4950 308987 := h2475.sq (t:=77942) rfl
  have h9900 : Residue 19 1108801 9900 764865 := h4950.sq (t:=86104) rfl
  have h19800 : Residue 19 1108801 19800 646212 := h9900.sq (t:=527613) rfl
  have h39600 : Residue 19 1108801 39600 1077931 := h19800.sq (t:=376613) rfl
  have h79200 : Residue 19 1108801 79200 496841 := h39600.sq (t:=1047920) rfl
  have h158400 : Residue 19 1108801 158400 830253 := h79200.sq (t:=222628) rfl
  have f7 : Tests 19 1108801 1108800 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=158400) rfl
    (h158400.miss (by decide) (by decide) (by decide))
  have h12 : Residue 19 1108801 12 558173 := h6.sq (t:=204548) rfl
  have h24 : Residue 19 1108801 24 648944 := h12.sq (t:=280985) rfl
  have h49 : Residue 19 1108801 49 657687 := h24.bit (t:=7216297) rfl
  have h98 : Residue 19 1108801 98 49461 := h49.sq (t:=390108) rfl
  have h196 : Residue 19 1108801 196 375515 := h98.sq (t:=2206) rfl
  have h393 : Residue 19 1108801 393 756955 := h196.bit (t:=2416320) rfl
  have h787 : Residue 19 1108801 787 353289 := h393.bit (t:=9818386) rfl
  have h1575 : Residue 19 1108801 1575 1094149 := h787.bit (t:=2138750) rfl
  have h3150 : Residue 19 1108801 3150 682511 := h1575.sq (t:=1079690) rfl
  have h6300 : Residue 19 1108801 6300 659409 := h3150.sq (t:=420112) rfl
  have h12600 : Residue 19 1108801 12600 590728 := h6300.sq (t:=392153) rfl
  have h25200 : Residue 19 1108801 25200 1045667 := h12600.sq (t:=314717) rfl
  have h50400 : Residue 19 1108801 50400 871162 := h25200.sq (t:=986127) rfl
  have h100800 : Residue 19 1108801 100800 1059391 := h50400.sq (t:=684453) rfl
  have f11 : Tests 19 1108801 1108800 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=100800) rfl
    (h100800.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1108800 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f3.pair f5)).pair (f5.pair (f7.pair f11))))

theorem prime_1108801 : Prime 1108801 := lucas (a:=19) (k:=1108800) (by decide) rfl ord_19_1108801_1108800

theorem test_650_1108801 : Case 720719999 Allowed 1108801 650 1 := by
  exact composite_q (nonprime (a:=3) (b:=217) (by decide) (by decide) rfl)

theorem node_650_1108800_1 : Node 720719999 26847 Allowed 650 1108800 1 :=
  leaf (major (b:=1) prime_1108801 rfl test_650_1108801)
theorem ord_31_14414401_14414400 : Order 31 14414401 14414400 := by
  have h0 := Residue.one 31 14414401
  have h1 : Residue 31 14414401 1 31 := h0.bit (t:=0) rfl
  have h3 : Residue 31 14414401 3 29791 := h1.bit (t:=0) rfl
  have h6 : Residue 31 14414401 6 8225220 := h3.sq (t:=61) rfl
  have h13 : Residue 31 14414401 13 167756 := h6.bit (t:=145499044) rfl
  have h27 : Residue 31 14414401 27 1549893 := h13.bit (t:=60523) rfl
  have h54 : Residue 31 14414401 54 8384799 := h27.sq (t:=166650) rfl
  have h109 : Residue 31 14414401 109 13338114 := h54.bit (t:=151199517) rfl
  have h219 : Residue 31 14414401 219 11289367 := h109.bit (t:=382607909) rfl
  have h439 : Residue 31 14414401 439 11841963 := h219.bit (t:=274096996) rfl
  have h879 : Residue 31 14414401 879 3745925 := h439.bit (t:=301586914) rfl
  have h1759 : Residue 31 14414401 1759 5511276 := h879.bit (t:=30177499) rfl
  have h3519 : Residue 31 14414401 3519 5941961 := h1759.bit (t:=65323495) rfl
  have h7038 : Residue 31 14414401 7038 7256903 := h3519.sq (t:=2449418) rfl
  have h14076 : Residue 31 14414401 14076 1872335 := h7038.sq (t:=3653474) rfl
  have h28153 : Residue 31 14414401 28153 7171655 := h14076.bit (t:=7539320) rfl
  have h56306 : Residue 31 14414401 56306 5826083 := h28153.sq (t:=3568142) rfl
  have h112612 : Residue 31 14414401 112612 9846475 := h56306.sq (t:=2354814) rfl
  have h225225 : Residue 31 14414401 225225 768485 := h112612.bit (t:=208509890) rfl
  have h450450 : Residue 31 14414401 450450 11186255 := h225225.sq (t:=40970) rfl
  have h900900 : Residue 31 14414401 900900 6565564 := h450450.sq (t:=8681061) rfl
  have h1801800 : Residue 31 14414401 1801800 4087571 := h900900.sq (t:=2990525) rfl
  have h3603600 : Residue 31 14414401 3603600 14391307 := h1801800.sq (t:=1159134) rfl
  have h7207200 : Residue 31 14414401 7207200 14414400 := h3603600.sq (t:=14368249) rfl
  have h14414400 : Residue 31 14414401 14414400 1 := h7207200.sq (t:=14414399) rfl
  have f2 : Tests 31 14414401 14414400 2 := Tests.leaf primeTwo.arith (t:=7207200) rfl
    (h7207200.miss (by decide) (by decide) (by decide))
  have h2 : Residue 31 14414401 2 961 := h1.sq (t:=0) rfl
  have h4 : Residue 31 14414401 4 923521 := h2.sq (t:=0) rfl
  have h9 : Residue 31 14414401 9 7126421 := h4.bit (t:=1834250) rfl
  have h18 : Residue 31 14414401 18 6414768 := h9.sq (t:=3523273) rfl
  have h36 : Residue 31 14414401 36 11112693 := h18.sq (t:=2854731) rfl
  have h73 : Residue 31 14414401 73 13081807 := h36.bit (t:=265585112) rfl
  have h146 : Residue 31 14414401 146 10223240 := h73.sq (t:=11872409) rfl
  have h293 : Residue 31 14414401 293 6282402 := h146.bit (t:=224771998) rfl
  have h586 : Residue 31 14414401 586 13421870 := h293.sq (t:=2738134) rfl
  have h1173 : Residue 31 14414401 1173 13118171 := h586.bit (t:=387428129) rfl
  have h2346 : Residue 31 14414401 2346 11974736 := h1173.sq (t:=11938505) rfl
  have h4692 : Residue 31 14414401 4692 14094508 := h2346.sq (t:=9947988) rfl
  have h9384 : Residue 31 14414401 9384 3698750 := h4692.sq (t:=13781714) rfl
  have h18768 : Residue 31 14414401 18768 330197 := h9384.sq (t:=949103) rfl
  have h37537 : Residue 31 14414401 37537 14247797 := h18768.bit (t:=234482) rfl
  have h75075 : Residue 31 14414401 75075 10424002 := h37537.bit (t:=436576677) rfl
  have h150150 : Residue 31 14414401 150150 12511323 := h75075.sq (t:=7538281) rfl
  have h300300 : Residue 31 14414401 300300 1136428 := h150150.sq (t:=10859501) rfl
  have h600600 : Residue 31 14414401 600600 10341589 := h300300.sq (t:=89595) rfl
  have h1201200 : Residue 31 14414401 1201200 7618965 := h600600.sq (t:=7419556) rfl
  have h2402400 : Residue 31 14414401 2402400 4215298 := h1201200.sq (t:=4027127) rfl
  have h4804800 : Residue 31 14414401 4804800 4215297 := h2402400.sq (t:=1232707) rfl
  have f3 : Tests 31 14414401 14414400 3 := Tests.leaf primeThree.arith (t:=4804800) rfl
    (h4804800.miss (by decide) (by decide) (by decide))
  have h5 : Residue 31 14414401 5 14214750 := h2.bit (t:=1) rfl
  have h10 : Residue 31 14414401 10 4703036 := h5.sq (t:=14017864) rfl
  have h21 : Residue 31 14414401 21 10639431 := h10.bit (t:=47568745) rfl
  have h43 : Residue 31 14414401 43 11490209 := h21.bit (t:=243445582) rfl
  have h87 : Residue 31 14414401 87 13829791 := h43.bit (t:=283936320) rfl
  have h175 : Residue 31 14414401 175 4635283 := h87.bit (t:=411335628) rfl
  have h351 : Residue 31 14414401 351 13136714 := h175.bit (t:=46208045) rfl
  have h703 : Residue 31 14414401 703 4616575 := h351.bit (t:=371140701) rfl
  have h1407 : Residue 31 14414401 1407 4392768 := h703.bit (t:=45835807) rfl
  have h2815 : Residue 31 14414401 2815 12770763 := h1407.bit (t:=41499381) rfl
  have h5630 : Residue 31 14414401 5630 13254025 := h2815.sq (t:=11314544) rfl
  have h11261 : Residue 31 14414401 11261 462896 := h5630.bit (t:=377798879) rfl
  have h22522 : Residue 31 14414401 22522 2635951 := h11261.sq (t:=14865) rfl
  have h45045 : Residue 31 14414401 45045 7998564 := h22522.bit (t:=14943067) rfl
  have h90090 : Residue 31 14414401 90090 4519686 := h45045.sq (t:=4438410) rfl
  have h180180 : Residue 31 14414401 180180 5774233 := h90090.sq (t:=1417163) rfl
  have h360360 : Residue 31 14414401 360360 3172402 := h180180.sq (t:=2313087) rfl
  have h720720 : Residue 31 14414401 720720 14085805 := h360360.sq (t:=698199) rfl
  have h1441440 : Residue 31 14414401 1441440 11467726 := h720720.sq (t:=13764699) rfl
  have h2882880 : Residue 31 14414401 2882880 4338849 := h1441440.sq (t:=9123427) rfl
  have f5 : Tests 31 14414401 14414400 5 := Tests.leaf five_prime.arith (t:=2882880) rfl
    (h2882880.miss (by decide) (by decide) (by decide))
  have h7 : Residue 31 14414401 7 9937003 := h3.bit (t:=1908) rfl
  have h15 : Residue 31 14414401 15 2655105 := h7.bit (t:=212361574) rfl
  have h31 : Residue 31 14414401 31 8713953 := h15.bit (t:=15161022) rfl
  have h62 : Residue 31 14414401 62 2506354 := h31.sq (t:=5267855) rfl
  have h125 : Residue 31 14414401 125 96565 := h62.bit (t:=13509831) rfl
  have h251 : Residue 31 14414401 251 2378321 := h125.bit (t:=20054) rfl
  have h502 : Residue 31 14414401 502 12439428 := h251.sq (t:=392413) rfl
  have h1005 : Residue 31 14414401 1005 1220039 := h502.bit (t:=332786665) rfl
  have h2010 : Residue 31 14414401 2010 6456657 := h1005.sq (t:=103264) rfl
  have h4021 : Residue 31 14414401 4021 12572879 := h2010.bit (t:=89656240) rfl
  have h8043 : Residue 31 14414401 8043 4810591 := h4021.bit (t:=339965280) rfl
  have h16087 : Residue 31 14414401 16087 4852762 := h8043.bit (t:=49769349) rfl
  have h32175 : Residue 31 14414401 32175 5127006 := h16087.bit (t:=50645758) rfl
  have h64350 : Residue 31 14414401 64350 2374030 := h32175.sq (t:=1823606) rfl
  have h128700 : Residue 31 14414401 128700 2064301 := h64350.sq (t:=390999) rfl
  have h257400 : Residue 31 14414401 257400 9250971 := h128700.sq (t:=295630) rfl
  have h514800 : Residue 31 14414401 514800 3545691 := h257400.sq (t:=5937150) rfl
  have h1029600 : Residue 31 14414401 1029600 1232103 := h514800.sq (t:=872178) rfl
  have h2059200 : Residue 31 14414401 2059200 10746893 := h1029600.sq (t:=105316) rfl
  have f7 : Tests 31 14414401 14414400 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=2059200) rfl
    (h2059200.miss (by decide) (by decide) (by decide))
  have h19 : Residue 31 14414401 19 11470595 := h9.bit (t:=109221476) rfl
  have h39 : Residue 31 14414401 39 2689396 := h19.bit (t:=282967779) rfl
  have h79 : Residue 31 14414401 79 4672532 := h39.bit (t:=15555164) rfl
  have h159 : Residue 31 14414401 159 13247262 := h79.bit (t:=46953682) rfl
  have h319 : Residue 31 14414401 319 248138 := h159.bit (t:=377413426) rfl
  have h639 : Residue 31 14414401 639 5912345 := h319.bit (t:=132419) rfl
  have h1279 : Residue 31 14414401 1279 9500038 := h639.bit (t:=75176937) rfl
  have h2559 : Residue 31 14414401 2559 9147525 := h1279.bit (t:=194095639) rfl
  have h5118 : Residue 31 14414401 5118 1407713 := h2559.sq (t:=5805112) rfl
  have h10237 : Residue 31 14414401 10237 9590837 := h5118.bit (t:=4261802) rfl
  have h20475 : Residue 31 14414401 20475 1027633 := h10237.bit (t:=197823606) rfl
  have h40950 : Residue 31 14414401 40950 1736627 := h20475.sq (t:=73262) rfl
  have h81900 : Residue 31 14414401 81900 5873503 := h40950.sq (t:=209226) rfl
  have h163800 : Residue 31 14414401 163800 8334506 := h81900.sq (t:=2393303) rfl
  have h327600 : Residue 31 14414401 327600 11665768 := h163800.sq (t:=4819068) rfl
  have h655200 : Residue 31 14414401 655200 6615762 := h327600.sq (t:=9441262) rfl
  have h1310400 : Residue 31 14414401 1310400 1626615 := h655200.sq (t:=3036429) rfl
  have f11 : Tests 31 14414401 14414400 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=1310400) rfl
    (h1310400.miss (by decide) (by decide) (by decide))
  have h8 : Residue 31 14414401 8 5344672 := h4.sq (t:=59169) rfl
  have h16 : Residue 31 14414401 16 10236250 := h8.sq (t:=1981734) rfl
  have h33 : Residue 31 14414401 33 13756253 := h16.bit (t:=225344447) rfl
  have h67 : Residue 31 14414401 67 14262662 := h33.bit (t:=406972817) rfl
  have h135 : Residue 31 14414401 135 8553434 := h67.bit (t:=437488130) rfl
  have h270 : Residue 31 14414401 270 3980791 := h135.sq (t:=5075565) rfl
  have h541 : Residue 31 14414401 541 6066177 := h270.bit (t:=34080334) rfl
  have h1082 : Residue 31 14414401 1082 7911231 := h541.sq (t:=2552898) rfl
  have h2165 : Residue 31 14414401 2165 10961661 := h1082.bit (t:=134602530) rfl
  have h4331 : Residue 31 14414401 4331 11309887 := h2165.bit (t:=258415064) rfl
  have h8662 : Residue 31 14414401 8662 5334759 := h4331.sq (t:=8874010) rfl
  have h17325 : Residue 31 14414401 17325 6598812 := h8662.bit (t:=61206099) rfl
  have h34650 : Residue 31 14414401 34650 14388855 := h17325.sq (t:=3020889) rfl
  have h69300 : Residue 31 14414401 69300 3950071 := h34650.sq (t:=14363354) rfl
  have h138600 : Residue 31 14414401 138600 5155378 := h69300.sq (t:=1082463) rfl
  have h277200 : Residue 31 14414401 277200 1111039 := h138600.sq (t:=1843845) rfl
  have h554400 : Residue 31 14414401 554400 1601084 := h277200.sq (t:=85637) rfl
  have h1108800 : Residue 31 14414401 1108800 12901216 := h554400.sq (t:=177840) rfl
  have f13 : Tests 31 14414401 14414400 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=1108800) rfl
    (h1108800.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h14414400 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f3.pair f5)).pair ((f5.pair f7).pair (f11.pair f13))))

theorem prime_14414401 : Prime 14414401 := lucas (a:=31) (k:=14414400) (by decide) rfl ord_31_14414401_14414400

theorem test_50_14414401 : Case 720719999 Allowed 14414401 50 1 := by
  exact composite_q (nonprime (a:=3) (b:=17) (by decide) (by decide) rfl)

theorem node_50_14414400_1 : Node 720719999 26847 Allowed 50 14414400 1 :=
  leaf (major (b:=1) prime_14414401 rfl test_50_14414401)
theorem node_50_1108800_13 : Node 720719999 26847 Allowed 50 1108800 13 :=
  fork (r:=13) (m:=1) (a:=50) (b:=1108800) Spectrum.Records.prime_13 node_650_1108800_1 node_50_14414400_1
theorem node_50_100800_143 : Node 720719999 26847 Allowed 50 100800 143 :=
  fork (r:=11) (m:=13) (a:=50) (b:=100800) Spectrum.Records.prime_11 node_550_100800_13 node_50_1108800_13
theorem node_50_14400_1001 : Node 720719999 26847 Allowed 50 14400 1001 :=
  fork (r:=7) (m:=143) (a:=50) (b:=14400) Spectrum.Records.prime_7 node_350_14400_143 node_50_100800_143
theorem node_50_2880_5005 : Node 720719999 26847 Allowed 50 2880 5005 :=
  fork (r:=5) (m:=1001) (a:=50) (b:=2880) five_prime node_250_2880_1001 node_50_14400_1001
theorem node_50_576_25025 : Node 720719999 26847 Allowed 50 576 25025 :=
  fork (r:=5) (m:=5005) (a:=50) (b:=576) five_prime node_250_576_5005 node_50_2880_5005
theorem node_10010_72000_1 : Node 720719999 26847 Allowed 10010 72000 1 :=
  leaf (split_factor (a:=89) (b:=809) (tiny (r:=89) (by decide) (by decide)) (tiny (r:=809) (by decide) (by decide)))
theorem ord_2_67_66 : Order 2 67 66 := by
  have h0 := Residue.one 2 67
  have h1 : Residue 2 67 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 67 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 67 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 67 8 55 := h4.sq (t:=3) rfl
  have h16 : Residue 2 67 16 10 := h8.sq (t:=45) rfl
  have h33 : Residue 2 67 33 66 := h16.bit (t:=2) rfl
  have h66 : Residue 2 67 66 1 := h33.sq (t:=65) rfl
  have f2 : Tests 2 67 66 2 := Tests.leaf primeTwo.arith (t:=33) rfl
    (h33.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 67 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 67 11 38 := h5.bit (t:=30) rfl
  have h22 : Residue 2 67 22 37 := h11.sq (t:=21) rfl
  have f3 : Tests 2 67 66 3 := Tests.leaf primeThree.arith (t:=22) rfl
    (h22.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 67 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 67 6 64 := h3.sq (t:=0) rfl
  have f11 : Tests 2 67 66 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h66 (f2.pair (f3.pair f11))

theorem prime_67 : Prime 67 := lucas (a:=2) (k:=66) (by decide) rfl ord_2_67_66

theorem ord_3_127_126 : Order 3 127 126 := by
  have h0 := Residue.one 3 127
  have h1 : Residue 3 127 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 127 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 127 7 28 := h3.bit (t:=17) rfl
  have h15 : Residue 3 127 15 66 := h7.bit (t:=18) rfl
  have h31 : Residue 3 127 31 114 := h15.bit (t:=102) rfl
  have h63 : Residue 3 127 63 126 := h31.bit (t:=306) rfl
  have h126 : Residue 3 127 126 1 := h63.sq (t:=125) rfl
  have f2 : Tests 3 127 126 2 := Tests.leaf primeTwo.arith (t:=63) rfl
    (h63.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 127 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 127 5 116 := h2.bit (t:=1) rfl
  have h10 : Residue 3 127 10 121 := h5.sq (t:=105) rfl
  have h21 : Residue 3 127 21 108 := h10.bit (t:=345) rfl
  have h42 : Residue 3 127 42 107 := h21.sq (t:=91) rfl
  have f3 : Tests 3 127 126 3 := Tests.leaf primeThree.arith (t:=42) rfl
    (h42.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 127 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 127 9 125 := h4.bit (t:=154) rfl
  have h18 : Residue 3 127 18 4 := h9.sq (t:=123) rfl
  have f7 : Tests 3 127 126 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=18) rfl
    (h18.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h126 ((f2.pair f3).pair (f3.pair f7))

theorem prime_127 : Prime 127 := lucas (a:=3) (k:=126) (by decide) rfl ord_3_127_126

theorem ord_6_85091_85090 : Order 6 85091 85090 := by
  have h0 := Residue.one 6 85091
  have h1 : Residue 6 85091 1 6 := h0.bit (t:=0) rfl
  have h2 : Residue 6 85091 2 36 := h1.sq (t:=0) rfl
  have h5 : Residue 6 85091 5 7776 := h2.bit (t:=0) rfl
  have h10 : Residue 6 85091 10 51566 := h5.sq (t:=710) rfl
  have h20 : Residue 6 85091 20 43697 := h10.sq (t:=31249) rfl
  have h41 : Residue 6 85091 41 84796 := h20.bit (t:=134638) rfl
  have h83 : Residue 6 85091 83 11604 := h41.bit (t:=507012) rfl
  have h166 : Residue 6 85091 166 38854 := h83.sq (t:=1582) rfl
  have h332 : Residue 6 85091 332 33885 := h166.sq (t:=17741) rfl
  have h664 : Residue 6 85091 664 60362 := h332.sq (t:=13493) rfl
  have h1329 : Residue 6 85091 1329 16726 := h664.bit (t:=256918) rfl
  have h2659 : Residue 6 85091 2659 49390 := h1329.bit (t:=19726) rfl
  have h5318 : Residue 6 85091 5318 68403 := h2659.sq (t:=28667) rfl
  have h10636 : Residue 6 85091 10636 71592 := h5318.sq (t:=54987) rfl
  have h21272 : Residue 6 85091 21272 43170 := h10636.sq (t:=60234) rfl
  have h42545 : Residue 6 85091 42545 85090 := h21272.bit (t:=131410) rfl
  have h85090 : Residue 6 85091 85090 1 := h42545.sq (t:=85089) rfl
  have f2 : Tests 6 85091 85090 2 := Tests.leaf primeTwo.arith (t:=42545) rfl
    (h42545.miss (by decide) (by decide) (by decide))
  have h4 : Residue 6 85091 4 1296 := h2.sq (t:=0) rfl
  have h8 : Residue 6 85091 8 62887 := h4.sq (t:=19) rfl
  have h16 : Residue 6 85091 16 362 := h8.sq (t:=46477) rfl
  have h33 : Residue 6 85091 33 20445 := h16.bit (t:=9) rfl
  have h66 : Residue 6 85091 66 31033 := h33.sq (t:=4912) rfl
  have h132 : Residue 6 85091 132 72242 := h66.sq (t:=11317) rfl
  have h265 : Residue 6 85091 265 36475 := h132.bit (t:=367999) rfl
  have h531 : Residue 6 85091 531 81949 := h265.bit (t:=93811) rfl
  have h1063 : Residue 6 85091 1063 9648 := h531.bit (t:=473538) rfl
  have h2127 : Residue 6 85091 2127 51191 := h1063.bit (t:=6563) rfl
  have h4254 : Residue 6 85091 4254 56045 := h2127.sq (t:=30796) rfl
  have h8509 : Residue 6 85091 8509 42197 := h4254.bit (t:=221483) rfl
  have h17018 : Residue 6 85091 17018 57634 := h8509.sq (t:=20925) rfl
  have f5 : Tests 6 85091 85090 5 := Tests.leaf five_prime.arith (t:=17018) rfl
    (h17018.miss (by decide) (by decide) (by decide))
  have h9 : Residue 6 85091 9 36958 := h4.bit (t:=118) rfl
  have h19 : Residue 6 85091 19 78192 := h9.bit (t:=96312) rfl
  have h39 : Residue 6 85091 39 11810 := h19.bit (t:=431114) rfl
  have h79 : Residue 6 85091 79 71706 := h39.bit (t:=9834) rfl
  have h158 : Residue 6 85091 158 41670 := h79.sq (t:=60426) rfl
  have h317 : Residue 6 85091 317 46633 := h158.bit (t:=122437) rfl
  have h635 : Residue 6 85091 635 51285 := h317.bit (t:=153339) rfl
  have h1270 : Residue 6 85091 1270 73506 := h635.sq (t:=30909) rfl
  have f67 : Tests 6 85091 85090 67 := Tests.leaf prime_67.arith (t:=1270) rfl
    (h1270.miss (by decide) (by decide) (by decide))
  have h167 : Residue 6 85091 167 62942 := h83.bit (t:=9494) rfl
  have h335 : Residue 6 85091 335 1334 := h167.bit (t:=279350) rfl
  have h670 : Residue 6 85091 670 77736 := h335.sq (t:=20) rfl
  have f127 : Tests 6 85091 85090 127 := Tests.leaf prime_127.arith (t:=670) rfl
    (h670.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h85090 ((f2.pair f5).pair (f67.pair f127))

theorem prime_85091 : Prime 85091 := lucas (a:=6) (k:=85090) (by decide) rfl ord_6_85091_85090

theorem test_770_85091 : Case 720719999 Allowed 85091 770 11 := by
  exact composite_q (nonprime (a:=43) (b:=197) (by decide) (by decide) rfl)

theorem node_770_936000_1 : Node 720719999 26847 Allowed 770 936000 1 :=
  leaf (split_factor (a:=85091) (b:=11) (major (b:=11) prime_85091 rfl test_770_85091) (tiny (r:=11) (by decide) (by decide)))
theorem node_770_72000_13 : Node 720719999 26847 Allowed 770 72000 13 :=
  fork (r:=13) (m:=1) (a:=770) (b:=72000) Spectrum.Records.prime_13 node_10010_72000_1 node_770_936000_1
theorem ord_6_109_108 : Order 6 109 108 := by
  have h0 := Residue.one 6 109
  have h1 : Residue 6 109 1 6 := h0.bit (t:=0) rfl
  have h3 : Residue 6 109 3 107 := h1.bit (t:=1) rfl
  have h6 : Residue 6 109 6 4 := h3.sq (t:=105) rfl
  have h13 : Residue 6 109 13 96 := h6.bit (t:=0) rfl
  have h27 : Residue 6 109 27 33 := h13.bit (t:=507) rfl
  have h54 : Residue 6 109 54 108 := h27.sq (t:=9) rfl
  have h108 : Residue 6 109 108 1 := h54.sq (t:=107) rfl
  have f2 : Tests 6 109 108 2 := Tests.leaf primeTwo.arith (t:=54) rfl
    (h54.miss (by decide) (by decide) (by decide))
  have h2 : Residue 6 109 2 36 := h1.sq (t:=0) rfl
  have h4 : Residue 6 109 4 97 := h2.sq (t:=11) rfl
  have h9 : Residue 6 109 9 101 := h4.bit (t:=517) rfl
  have h18 : Residue 6 109 18 64 := h9.sq (t:=93) rfl
  have h36 : Residue 6 109 36 63 := h18.sq (t:=37) rfl
  have f3 : Tests 6 109 108 3 := Tests.leaf primeThree.arith (t:=36) rfl
    (h36.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h108 ((f2.pair f2).pair (f3.pair (f3.pair f3)))

theorem prime_109 : Prime 109 := lucas (a:=6) (k:=108) (by decide) rfl ord_6_109_108

theorem ord_3_113143_113142 : Order 3 113143 113142 := by
  have h0 := Residue.one 3 113143
  have h1 : Residue 3 113143 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 113143 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 113143 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 113143 13 10321 := h6.bit (t:=14) rfl
  have h27 : Residue 3 113143 27 53291 := h13.bit (t:=2824) rfl
  have h55 : Residue 3 113143 55 11000 := h27.bit (t:=75301) rfl
  have h110 : Residue 3 113143 110 50133 := h55.sq (t:=1069) rfl
  have h220 : Residue 3 113143 220 72230 := h110.sq (t:=22213) rfl
  have h441 : Residue 3 113143 441 108081 := h220.bit (t:=138333) rfl
  have h883 : Residue 3 113143 883 47435 := h441.bit (t:=309736) rfl
  have h1767 : Residue 3 113143 1767 13152 := h883.bit (t:=59661) rfl
  have h3535 : Residue 3 113143 3535 51514 := h1767.bit (t:=4586) rfl
  have h7071 : Residue 3 113143 7071 108822 := h3535.bit (t:=70362) rfl
  have h14142 : Residue 3 113143 14142 2446 := h7071.sq (t:=104666) rfl
  have h28285 : Residue 3 113143 28285 72154 := h14142.bit (t:=158) rfl
  have h56571 : Residue 3 113143 56571 113142 := h28285.bit (t:=138042) rfl
  have h113142 : Residue 3 113143 113142 1 := h56571.sq (t:=113141) rfl
  have f2 : Tests 3 113143 113142 2 := Tests.leaf primeTwo.arith (t:=56571) rfl
    (h56571.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 113143 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 113143 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 113143 9 19683 := h4.bit (t:=0) rfl
  have h18 : Residue 3 113143 18 18857 := h9.sq (t:=3424) rfl
  have h36 : Residue 3 113143 36 91143 := h18.sq (t:=3142) rfl
  have h73 : Residue 3 113143 73 35881 := h36.bit (t:=220262) rfl
  have h147 : Residue 3 113143 147 89035 := h73.bit (t:=34136) rfl
  have h294 : Residue 3 113143 294 93216 := h147.sq (t:=70063) rfl
  have h589 : Residue 3 113143 589 86483 := h294.bit (t:=230395) rfl
  have h1178 : Residue 3 113143 1178 104417 := h589.sq (t:=66104) rfl
  have h2357 : Residue 3 113143 2357 106654 := h1178.bit (t:=289091) rfl
  have h4714 : Residue 3 113143 4714 17925 := h2357.sq (t:=100537) rfl
  have h9428 : Residue 3 113143 9428 92648 := h4714.sq (t:=2839) rfl
  have h18857 : Residue 3 113143 18857 61484 := h9428.bit (t:=227596) rfl
  have h37714 : Residue 3 113143 37714 61483 := h18857.sq (t:=33411) rfl
  have f3 : Tests 3 113143 113142 3 := Tests.leaf primeThree.arith (t:=37714) rfl
    (h37714.miss (by decide) (by decide) (by decide))
  have h8 : Residue 3 113143 8 6561 := h4.sq (t:=0) rfl
  have h16 : Residue 3 113143 16 52381 := h8.sq (t:=380) rfl
  have h32 : Residue 3 113143 32 51411 := h16.sq (t:=24250) rfl
  have h64 : Residue 3 113143 64 70441 := h32.sq (t:=23360) rfl
  have h129 : Residue 3 113143 129 31505 := h64.bit (t:=131566) rfl
  have h259 : Residue 3 113143 259 110744 := h129.bit (t:=26317) rfl
  have h519 : Residue 3 113143 519 67867 := h259.bit (t:=325187) rfl
  have h1038 : Residue 3 113143 1038 104445 := h519.sq (t:=40708) rfl
  have f109 : Tests 3 113143 113142 109 := Tests.leaf prime_109.arith (t:=1038) rfl
    (h1038.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 113143 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 113143 10 59049 := h5.sq (t:=0) rfl
  have h20 : Residue 3 113143 20 56570 := h10.sq (t:=30817) rfl
  have h40 : Residue 3 113143 40 28288 := h20.sq (t:=28284) rfl
  have h81 : Residue 3 113143 81 77801 := h40.bit (t:=21217) rfl
  have h163 : Residue 3 113143 163 101018 := h81.bit (t:=160495) rfl
  have h327 : Residue 3 113143 327 15461 := h163.bit (t:=270577) rfl
  have h654 : Residue 3 113143 654 84505 := h327.sq (t:=2112) rfl
  have f173 : Tests 3 113143 113142 173 := Tests.leaf prime_173.arith (t:=654) rfl
    (h654.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h113142 ((f2.pair f3).pair (f109.pair f173))

theorem prime_113143 : Prime 113143 := lucas (a:=3) (k:=113142) (by decide) rfl ord_3_113143_113142

theorem test_910_113143 : Case 720719999 Allowed 113143 910 7 := by
  exact composite_q (nonprime (a:=23) (b:=277) (by decide) (by decide) rfl)

theorem node_910_792000_1 : Node 720719999 26847 Allowed 910 792000 1 :=
  leaf (split_factor (a:=113143) (b:=7) (major (b:=7) prime_113143 rfl test_910_113143) (tiny (r:=7) (by decide) (by decide)))
theorem test_70_10296001 : Case 720719999 Allowed 10296001 70 1 := by
  exact fun _ => ⟨13,by decide,rfl⟩

theorem node_70_10296000_1 : Node 720719999 26847 Allowed 70 10296000 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_10296001 rfl test_70_10296001)
theorem node_70_792000_13 : Node 720719999 26847 Allowed 70 792000 13 :=
  fork (r:=13) (m:=1) (a:=70) (b:=792000) Spectrum.Records.prime_13 node_910_792000_1 node_70_10296000_1
theorem node_70_72000_143 : Node 720719999 26847 Allowed 70 72000 143 :=
  fork (r:=11) (m:=13) (a:=70) (b:=72000) Spectrum.Records.prime_11 node_770_72000_13 node_70_792000_13
theorem ord_41_504001_504000 : Order 41 504001 504000 := by
  have h0 := Residue.one 41 504001
  have h1 : Residue 41 504001 1 41 := h0.bit (t:=0) rfl
  have h3 : Residue 41 504001 3 68921 := h1.bit (t:=0) rfl
  have h7 : Residue 41 504001 7 223465 := h3.bit (t:=386416) rfl
  have h15 : Residue 41 504001 15 112930 := h7.bit (t:=4062295) rfl
  have h30 : Residue 41 504001 30 447597 := h15.sq (t:=25303) rfl
  have h61 : Residue 41 504001 61 385052 := h30.bit (t:=16297717) rfl
  have h123 : Residue 41 504001 123 313645 := h61.bit (t:=12061219) rfl
  have h246 : Residue 41 504001 246 254841 := h123.sq (t:=195184) rfl
  have h492 : Residue 41 504001 492 382425 := h246.sq (t:=128856) rfl
  have h984 : Residue 41 504001 984 390450 := h492.sq (t:=290175) rfl
  have h1968 : Residue 41 504001 1968 476019 := h984.sq (t:=302481) rfl
  have h3937 : Residue 41 504001 3937 341589 := h1968.bit (t:=18433212) rfl
  have h7875 : Residue 41 504001 7875 133707 := h3937.bit (t:=9492054) rfl
  have h15750 : Residue 41 504001 15750 142378 := h7875.sq (t:=35471) rfl
  have h31500 : Residue 41 504001 31500 70663 := h15750.sq (t:=40221) rfl
  have h63000 : Residue 41 504001 63000 121662 := h31500.sq (t:=9907) rfl
  have h126000 : Residue 41 504001 126000 140876 := h63000.sq (t:=29368) rfl
  have h252000 : Residue 41 504001 252000 504000 := h126000.sq (t:=39376) rfl
  have h504000 : Residue 41 504001 504000 1 := h252000.sq (t:=503999) rfl
  have f2 : Tests 41 504001 504000 2 := Tests.leaf primeTwo.arith (t:=252000) rfl
    (h252000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 41 504001 2 1681 := h1.sq (t:=0) rfl
  have h5 : Residue 41 504001 5 439972 := h2.bit (t:=229) rfl
  have h10 : Residue 41 504001 10 168707 := h5.sq (t:=384077) rfl
  have h20 : Residue 41 504001 20 107377 := h10.sq (t:=56472) rfl
  have h41 : Residue 41 504001 41 431350 := h20.bit (t:=937939) rfl
  have h82 : Residue 41 504001 82 269329 := h41.sq (t:=369171) rfl
  have h164 : Residue 41 504001 164 270317 := h82.sq (t:=143924) rfl
  have h328 : Residue 41 504001 328 207507 := h164.sq (t:=144982) rfl
  have h656 : Residue 41 504001 656 333615 := h328.sq (t:=85434) rfl
  have h1312 : Residue 41 504001 1312 427395 := h656.sq (t:=220830) rfl
  have h2625 : Residue 41 504001 2625 91281 := h1312.bit (t:=14859744) rfl
  have h5250 : Residue 41 504001 5250 76429 := h2625.sq (t:=16532) rfl
  have h10500 : Residue 41 504001 10500 20451 := h5250.sq (t:=11590) rfl
  have h21000 : Residue 41 504001 21000 426572 := h10500.sq (t:=829) rfl
  have h42000 : Residue 41 504001 42000 158146 := h21000.sq (t:=361038) rfl
  have h84000 : Residue 41 504001 84000 115693 := h42000.sq (t:=49623) rfl
  have h168000 : Residue 41 504001 168000 115692 := h84000.sq (t:=26557) rfl
  have f3 : Tests 41 504001 504000 3 := Tests.leaf primeThree.arith (t:=168000) rfl
    (h168000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 41 504001 6 398817 := h3.sq (t:=9424) rfl
  have h12 : Residue 41 504001 12 347905 := h6.sq (t:=315584) rfl
  have h24 : Residue 41 504001 24 32871 := h12.sq (t:=240154) rfl
  have h49 : Residue 41 504001 49 432384 := h24.bit (t:=87897) rfl
  have h98 : Residue 41 504001 98 280513 := h49.sq (t:=370943) rfl
  have h196 : Residue 41 504001 196 387044 := h98.sq (t:=156125) rfl
  have h393 : Residue 41 504001 393 349041 := h196.bit (t:=12186335) rfl
  have h787 : Residue 41 504001 787 104198 := h393.bit (t:=9910723) rfl
  have h1575 : Residue 41 504001 1575 372140 := h787.bit (t:=883224) rfl
  have h3150 : Residue 41 504001 3150 296823 := h1575.sq (t:=274777) rfl
  have h6300 : Residue 41 504001 6300 486521 := h3150.sq (t:=174808) rfl
  have h12600 : Residue 41 504001 12600 125794 := h6300.sq (t:=469647) rfl
  have h25200 : Residue 41 504001 25200 11039 := h12600.sq (t:=31397) rfl
  have h50400 : Residue 41 504001 50400 395280 := h25200.sq (t:=241) rfl
  have h100800 : Residue 41 504001 100800 424389 := h50400.sq (t:=310011) rfl
  have f5 : Tests 41 504001 504000 5 := Tests.leaf five_prime.arith (t:=100800) rfl
    (h100800.miss (by decide) (by decide) (by decide))
  have h4 : Residue 41 504001 4 305756 := h2.sq (t:=5) rfl
  have h8 : Residue 41 504001 8 90047 := h4.sq (t:=185489) rfl
  have h17 : Residue 41 504001 17 330954 := h8.bit (t:=659615) rfl
  have h35 : Residue 41 504001 35 324551 := h17.bit (t:=8910205) rfl
  have h70 : Residue 41 504001 70 166607 := h35.sq (t:=208994) rfl
  have h140 : Residue 41 504001 140 37374 := h70.sq (t:=55075) rfl
  have h281 : Residue 41 504001 281 321287 := h140.bit (t:=113629) rfl
  have h562 : Residue 41 504001 562 387558 := h281.sq (t:=204811) rfl
  have h1125 : Residue 41 504001 1125 223200 := h562.bit (t:=12218724) rfl
  have h2250 : Residue 41 504001 2250 261155 := h1125.sq (t:=98845) rfl
  have h4500 : Residue 41 504001 4500 14704 := h2250.sq (t:=135321) rfl
  have h9000 : Residue 41 504001 9000 495188 := h4500.sq (t:=428) rfl
  have h18000 : Residue 41 504001 18000 52815 := h9000.sq (t:=486529) rfl
  have h36000 : Residue 41 504001 36000 282691 := h18000.sq (t:=5534) rfl
  have h72000 : Residue 41 504001 72000 306922 := h36000.sq (t:=158559) rfl
  have f7 : Tests 41 504001 504000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=72000) rfl
    (h72000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h504000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f3.pair f5)).pair (f5.pair (f5.pair f7))))

theorem prime_504001 : Prime 504001 := lucas (a:=41) (k:=504000) (by decide) rfl ord_41_504001_504000

theorem test_1430_504001 : Case 720719999 Allowed 504001 1430 1 := by
  exact composite_q (nonprime (a:=3) (b:=477) (by decide) (by decide) rfl)

theorem node_1430_504000_1 : Node 720719999 26847 Allowed 1430 504000 1 :=
  leaf (major (b:=1) prime_504001 rfl test_1430_504001)
theorem ord_29_6552001_6552000 : Order 29 6552001 6552000 := by
  have h0 := Residue.one 29 6552001
  have h1 : Residue 29 6552001 1 29 := h0.bit (t:=0) rfl
  have h3 : Residue 29 6552001 3 24389 := h1.bit (t:=0) rfl
  have h6 : Residue 29 6552001 6 5143231 := h3.sq (t:=90) rfl
  have h12 : Residue 29 6552001 12 5601996 := h6.sq (t:=4037365) rfl
  have h24 : Residue 29 6552001 24 4122280 := h12.sq (t:=4789736) rfl
  have h49 : Residue 29 6552001 49 2875543 := h24.bit (t:=75214057) rfl
  have h99 : Residue 29 6552001 99 1570080 := h49.bit (t:=36598541) rfl
  have h199 : Residue 29 6552001 199 4122524 := h99.bit (t:=10911076) rfl
  have h399 : Residue 29 6552001 399 4091743 := h199.bit (t:=75222961) rfl
  have h799 : Residue 29 6552001 799 2571577 := h399.bit (t:=74103844) rfl
  have h1599 : Residue 29 6552001 1599 118915 := h799.bit (t:=29270026) rfl
  have h3199 : Residue 29 6552001 3199 5900937 := h1599.bit (t:=62588) rfl
  have h6398 : Residue 29 6552001 6398 2627401 := h3199.sq (t:=5314568) rfl
  have h12796 : Residue 29 6552001 12796 1897194 := h6398.sq (t:=1053607) rfl
  have h25593 : Residue 29 6552001 25593 4676280 := h12796.bit (t:=15931164) rfl
  have h51187 : Residue 29 6552001 51187 2196811 := h25593.bit (t:=96788789) rfl
  have h102375 : Residue 29 6552001 102375 3257507 := h51187.bit (t:=21360402) rfl
  have h204750 : Residue 29 6552001 204750 6219491 := h102375.sq (t:=1619558) rfl
  have h409500 : Residue 29 6552001 409500 4435226 := h204750.sq (t:=5903855) rfl
  have h819000 : Residue 29 6552001 819000 6372753 := h409500.sq (t:=3002323) rfl
  have h1638000 : Residue 29 6552001 1638000 5384601 := h819000.sq (t:=6198408) rfl
  have h3276000 : Residue 29 6552001 3276000 6552000 := h1638000.sq (t:=4425201) rfl
  have h6552000 : Residue 29 6552001 6552000 1 := h3276000.sq (t:=6551999) rfl
  have f2 : Tests 29 6552001 6552000 2 := Tests.leaf primeTwo.arith (t:=3276000) rfl
    (h3276000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 29 6552001 2 841 := h1.sq (t:=0) rfl
  have h4 : Residue 29 6552001 4 707281 := h2.sq (t:=0) rfl
  have h8 : Residue 29 6552001 8 1136611 := h4.sq (t:=76350) rfl
  have h16 : Residue 29 6552001 16 320147 := h8.sq (t:=197174) rfl
  have h33 : Residue 29 6552001 33 589009 := h16.bit (t:=453652) rfl
  have h66 : Residue 29 6552001 66 3149131 := h33.sq (t:=52950) rfl
  have h133 : Residue 29 6552001 133 937635 := h66.bit (t:=43894034) rfl
  have h266 : Residue 29 6552001 266 5347044 := h133.sq (t:=134181) rfl
  have h533 : Residue 29 6552001 533 6077231 := h266.bit (t:=126546913) rfl
  have h1066 : Residue 29 6552001 1066 4614498 := h533.sq (t:=5636863) rfl
  have h2132 : Residue 29 6552001 2132 1318067 := h1066.sq (t:=3249937) rfl
  have h4265 : Residue 29 6552001 4265 1356665 := h2132.bit (t:=7689516) rfl
  have h8531 : Residue 29 6552001 8531 4366059 := h4265.bit (t:=8146466) rfl
  have h17062 : Residue 29 6552001 17062 858069 := h8531.sq (t:=2909412) rfl
  have h34125 : Residue 29 6552001 34125 4835189 := h17062.bit (t:=3258880) rfl
  have h68250 : Residue 29 6552001 68250 6137491 := h34125.sq (t:=3568230) rfl
  have h136500 : Residue 29 6552001 136500 5417877 := h68250.sq (t:=5749204) rfl
  have h273000 : Residue 29 6552001 273000 827064 := h136500.sq (t:=4480065) rfl
  have h546000 : Residue 29 6552001 546000 5955696 := h273000.sq (t:=104400) rfl
  have h1092000 : Residue 29 6552001 1092000 2558755 := h546000.sq (t:=5413661) rfl
  have h2184000 : Residue 29 6552001 2184000 2558754 := h1092000.sq (t:=999271) rfl
  have f3 : Tests 29 6552001 6552000 3 := Tests.leaf primeThree.arith (t:=2184000) rfl
    (h2184000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 29 6552001 9 201714 := h4.bit (t:=2214155) rfl
  have h19 : Residue 29 6552001 19 4631992 := h9.bit (t:=180092) rfl
  have h39 : Residue 29 6552001 39 6509716 := h19.bit (t:=94964140) rfl
  have h79 : Residue 29 6552001 79 79611 := h39.bit (t:=187563413) rfl
  have h159 : Residue 29 6552001 159 2696257 := h79.bit (t:=28052) rfl
  have h319 : Residue 29 6552001 319 5258343 := h159.bit (t:=32177078) rfl
  have h639 : Residue 29 6552001 639 1896604 := h319.bit (t:=122383217) rfl
  have h1279 : Residue 29 6552001 1279 3466407 := h639.bit (t:=15921257) rfl
  have h2559 : Residue 29 6552001 2559 2839558 := h1279.bit (t:=53184263) rfl
  have h5118 : Residue 29 6552001 5118 644734 := h2559.sq (t:=1230630) rfl
  have h10237 : Residue 29 6552001 10237 4880063 := h5118.bit (t:=1839861) rfl
  have h20475 : Residue 29 6552001 20475 482779 := h10237.bit (t:=105408322) rfl
  have h40950 : Residue 29 6552001 40950 1231268 := h20475.sq (t:=35573) rfl
  have h81900 : Residue 29 6552001 81900 5792442 := h40950.sq (t:=231382) rfl
  have h163800 : Residue 29 6552001 163800 6530428 := h81900.sq (t:=5120936) rfl
  have h327600 : Residue 29 6552001 327600 202258 := h163800.sq (t:=6508926) rfl
  have h655200 : Residue 29 6552001 655200 4156321 := h327600.sq (t:=6243) rfl
  have h1310400 : Residue 29 6552001 1310400 4970442 := h655200.sq (t:=2636599) rfl
  have f5 : Tests 29 6552001 6552000 5 := Tests.leaf five_prime.arith (t:=1310400) rfl
    (h1310400.miss (by decide) (by decide) (by decide))
  have h7 : Residue 29 6552001 7 5009677 := h3.bit (t:=2632) rfl
  have h14 : Residue 29 6552001 14 389917 := h7.sq (t:=3830412) rfl
  have h28 : Residue 29 6552001 28 2635685 := h14.sq (t:=23204) rfl
  have h57 : Residue 29 6552001 57 6385938 := h28.bit (t:=30747587) rfl
  have h114 : Residue 29 6552001 114 6099761 := h57.sq (t:=6224083) rfl
  have h228 : Residue 29 6552001 228 306385 := h114.sq (t:=5678736) rfl
  have h457 : Residue 29 6552001 457 3487037 := h228.bit (t:=415488) rfl
  have h914 : Residue 29 6552001 914 815535 := h457.sq (t:=1855834) rfl
  have h1828 : Residue 29 6552001 1828 3714715 := h914.sq (t:=101510) rfl
  have h3656 : Residue 29 6552001 3656 3745135 := h1828.sq (t:=2106090) rfl
  have h7312 : Residue 29 6552001 7312 3827500 := h3656.sq (t:=2140725) rfl
  have h14625 : Residue 29 6552001 14625 2144293 := h7312.bit (t:=64841707) rfl
  have h29250 : Residue 29 6552001 29250 1280080 := h14625.sq (t:=701769) rfl
  have h58500 : Residue 29 6552001 58500 1772308 := h29250.sq (t:=250092) rfl
  have h117000 : Residue 29 6552001 117000 503457 := h58500.sq (t:=479407) rfl
  have h234000 : Residue 29 6552001 234000 4792164 := h117000.sq (t:=38685) rfl
  have h468000 : Residue 29 6552001 468000 225885 := h234000.sq (t:=3505011) rfl
  have h936000 : Residue 29 6552001 936000 3601438 := h468000.sq (t:=7787) rfl
  have f7 : Tests 29 6552001 6552000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=936000) rfl
    (h936000.miss (by decide) (by decide) (by decide))
  have h15 : Residue 29 6552001 15 4755592 := h7.bit (t:=111081949) rfl
  have h30 : Residue 29 6552001 30 2034747 := h15.sq (t:=3451717) rfl
  have h61 : Residue 29 6552001 61 4517224 := h30.bit (t:=18325037) rfl
  have h123 : Residue 29 6552001 123 370563 := h61.bit (t:=90316541) rfl
  have h246 : Residue 29 6552001 246 100011 := h123.sq (t:=20958) rfl
  have h492 : Residue 29 6552001 492 3846595 := h246.sq (t:=1526) rfl
  have h984 : Residue 29 6552001 984 963739 := h492.sq (t:=2258286) rfl
  have h1968 : Residue 29 6552001 1968 854364 := h984.sq (t:=141757) rfl
  have h3937 : Residue 29 6552001 3937 5763586 := h1968.bit (t:=3230798) rfl
  have h7875 : Residue 29 6552001 7875 4707252 := h3937.bit (t:=147031232) rfl
  have h15750 : Residue 29 6552001 15750 2657603 := h7875.sq (t:=3381901) rfl
  have h31500 : Residue 29 6552001 31500 6291641 := h15750.sq (t:=1077968) rfl
  have h63000 : Residue 29 6552001 63000 327254 := h31500.sq (t:=6041627) rfl
  have h126000 : Residue 29 6552001 126000 2724171 := h63000.sq (t:=16345) rfl
  have h252000 : Residue 29 6552001 252000 3360594 := h126000.sq (t:=1132647) rfl
  have h504000 : Residue 29 6552001 504000 6189151 := h252000.sq (t:=1723685) rfl
  have f13 : Tests 29 6552001 6552000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=504000) rfl
    (h504000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h6552000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f3.pair f5)).pair ((f5.pair f5).pair (f7.pair f13))))

theorem prime_6552001 : Prime 6552001 := lucas (a:=29) (k:=6552000) (by decide) rfl ord_29_6552001_6552000

theorem test_110_6552001 : Case 720719999 Allowed 6552001 110 1 := by
  exact composite_q (nonprime (a:=3) (b:=37) (by decide) (by decide) rfl)

theorem node_110_6552000_1 : Node 720719999 26847 Allowed 110 6552000 1 :=
  leaf (major (b:=1) prime_6552001 rfl test_110_6552001)
theorem node_110_504000_13 : Node 720719999 26847 Allowed 110 504000 13 :=
  fork (r:=13) (m:=1) (a:=110) (b:=504000) Spectrum.Records.prime_13 node_1430_504000_1 node_110_6552000_1
theorem ord_13_5544001_5544000 : Order 13 5544001 5544000 := by
  have h0 := Residue.one 13 5544001
  have h1 : Residue 13 5544001 1 13 := h0.bit (t:=0) rfl
  have h2 : Residue 13 5544001 2 169 := h1.sq (t:=0) rfl
  have h5 : Residue 13 5544001 5 371293 := h2.bit (t:=0) rfl
  have h10 : Residue 13 5544001 10 1362983 := h5.sq (t:=24866) rfl
  have h21 : Residue 13 5544001 21 5481627 := h10.bit (t:=4356130) rfl
  have h42 : Residue 13 5544001 42 4171175 := h21.sq (t:=5419954) rfl
  have h84 : Residue 13 5544001 84 1350332 := h42.sq (t:=3138293) rfl
  have h169 : Residue 13 5544001 169 2197272 := h84.bit (t:=4275640) rfl
  have h338 : Residue 13 5544001 338 5427133 := h169.sq (t:=870851) rfl
  have h676 : Residue 13 5544001 676 3254961 := h338.sq (t:=5312728) rfl
  have h1353 : Residue 13 5544001 1353 1510339 := h676.bit (t:=24843434) rfl
  have h2707 : Residue 13 5544001 2707 4309019 := h1353.bit (t:=5348954) rfl
  have h5414 : Residue 13 5544001 5414 3689220 := h2707.sq (t:=3349141) rfl
  have h10828 : Residue 13 5544001 10828 4705433 := h5414.sq (t:=2454967) rfl
  have h21656 : Residue 13 5544001 21656 747785 := h10828.sq (t:=3993704) rfl
  have h43312 : Residue 13 5544001 43312 3377363 := h21656.sq (t:=100862) rfl
  have h86625 : Residue 13 5544001 86625 859969 := h43312.bit (t:=26747028) rfl
  have h173250 : Residue 13 5544001 173250 4667566 := h86625.sq (t:=133395) rfl
  have h346500 : Residue 13 5544001 346500 338672 := h173250.sq (t:=3929684) rfl
  have h693000 : Residue 13 5544001 693000 4430896 := h346500.sq (t:=20688) rfl
  have h1386000 : Residue 13 5544001 1386000 1677540 := h693000.sq (t:=3541276) rfl
  have h2772000 : Residue 13 5544001 2772000 5544000 := h1386000.sq (t:=507600) rfl
  have h5544000 : Residue 13 5544001 5544000 1 := h2772000.sq (t:=5543999) rfl
  have f2 : Tests 13 5544001 5544000 2 := Tests.leaf primeTwo.arith (t:=2772000) rfl
    (h2772000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 13 5544001 3 2197 := h1.bit (t:=0) rfl
  have h7 : Residue 13 5544001 7 1764506 := h3.bit (t:=11) rfl
  have h14 : Residue 13 5544001 14 3726442 := h7.sq (t:=561594) rfl
  have h28 : Residue 13 5544001 28 210608 := h14.sq (t:=2504756) rfl
  have h56 : Residue 13 5544001 56 3721664 := h28.sq (t:=8000) rfl
  have h112 : Residue 13 5544001 112 102559 := h56.sq (t:=2498337) rfl
  have h225 : Residue 13 5544001 225 1289589 := h112.bit (t:=24664) rfl
  have h451 : Residue 13 5544001 451 3444350 := h225.bit (t:=3899623) rfl
  have h902 : Residue 13 5544001 902 166611 := h451.sq (t:=2139889) rfl
  have h1804 : Residue 13 5544001 1804 412314 := h902.sq (t:=5007) rfl
  have h3609 : Residue 13 5544001 3609 4011113 := h1804.bit (t:=398635) rfl
  have h7218 : Residue 13 5544001 7218 3956709 := h3609.sq (t:=2902060) rfl
  have h14437 : Residue 13 5544001 14437 4296525 := h7218.bit (t:=36710328) rfl
  have h28875 : Residue 13 5544001 28875 5296400 := h14437.bit (t:=43286725) rfl
  have h57750 : Residue 13 5544001 57750 692143 := h28875.sq (t:=5059857) rfl
  have h115500 : Residue 13 5544001 115500 4806039 := h57750.sq (t:=86410) rfl
  have h231000 : Residue 13 5544001 231000 695214 := h115500.sq (t:=4166307) rfl
  have h462000 : Residue 13 5544001 462000 2042617 := h231000.sq (t:=87179) rfl
  have h924000 : Residue 13 5544001 924000 2112113 := h462000.sq (t:=752576) rfl
  have h1848000 : Residue 13 5544001 1848000 2112112 := h924000.sq (t:=804657) rfl
  have f3 : Tests 13 5544001 5544000 3 := Tests.leaf primeThree.arith (t:=1848000) rfl
    (h1848000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 13 5544001 4 28561 := h2.sq (t:=0) rfl
  have h8 : Residue 13 5544001 8 762574 := h4.sq (t:=147) rfl
  have h16 : Residue 13 5544001 16 3296585 := h8.sq (t:=104891) rfl
  have h33 : Residue 13 5544001 33 4686040 := h16.bit (t:=25482885) rfl
  have h67 : Residue 13 5544001 67 273716 := h33.bit (t:=51491084) rfl
  have h135 : Residue 13 5544001 135 1280849 := h67.bit (t:=175679) rfl
  have h270 : Residue 13 5544001 270 4472883 := h135.sq (t:=295918) rfl
  have h541 : Residue 13 5544001 541 3790750 := h270.bit (t:=46913207) rfl
  have h1082 : Residue 13 5544001 1082 1082548 := h541.sq (t:=2591952) rfl
  have h2165 : Residue 13 5544001 2165 651967 := h1082.bit (t:=2747985) rfl
  have h4331 : Residue 13 5544001 4331 3641442 := h2165.bit (t:=996715) rfl
  have h8662 : Residue 13 5544001 8662 2599572 := h4331.sq (t:=2391792) rfl
  have h17325 : Residue 13 5544001 17325 3679243 := h8662.bit (t:=15846149) rfl
  have h34650 : Residue 13 5544001 34650 3003342 := h17325.sq (t:=2441707) rfl
  have h69300 : Residue 13 5544001 69300 1261969 := h34650.sq (t:=1626995) rfl
  have h138600 : Residue 13 5544001 138600 1573702 := h69300.sq (t:=287259) rfl
  have h277200 : Residue 13 5544001 277200 5018099 := h138600.sq (t:=446705) rfl
  have h554400 : Residue 13 5544001 554400 4879718 := h277200.sq (t:=4542083) rfl
  have h1108800 : Residue 13 5544001 1108800 2688495 := h554400.sq (t:=4295029) rfl
  have f5 : Tests 13 5544001 5544000 5 := Tests.leaf five_prime.arith (t:=1108800) rfl
    (h1108800.miss (by decide) (by decide) (by decide))
  have h6 : Residue 13 5544001 6 4826809 := h3.sq (t:=0) rfl
  have h12 : Residue 13 5544001 12 3040086 := h6.sq (t:=4202395) rfl
  have h24 : Residue 13 5544001 24 1564347 := h12.sq (t:=1667049) rfl
  have h48 : Residue 13 5544001 48 4054999 := h24.sq (t:=441410) rfl
  have h96 : Residue 13 5544001 96 3340090 := h48.sq (t:=2965911) rfl
  have h193 : Residue 13 5544001 193 4153382 := h96.bit (t:=26159918) rfl
  have h386 : Residue 13 5544001 386 1582348 := h193.sq (t:=3111576) rfl
  have h773 : Residue 13 5544001 773 5055191 := h386.bit (t:=5871161) rfl
  have h1546 : Residue 13 5544001 1546 5405003 := h773.sq (t:=4609478) rfl
  have h3093 : Residue 13 5544001 3093 350748 := h1546.bit (t:=68503369) rfl
  have h6187 : Residue 13 5544001 6187 2841076 := h3093.bit (t:=288476) rfl
  have h12375 : Residue 13 5544001 12375 851915 := h6187.bit (t:=18927173) rfl
  have h24750 : Residue 13 5544001 24750 5084317 := h12375.sq (t:=130908) rfl
  have h49500 : Residue 13 5544001 49500 5325742 := h24750.sq (t:=4662747) rfl
  have h99000 : Residue 13 5544001 99000 2934489 := h49500.sq (t:=5116075) rfl
  have h198000 : Residue 13 5544001 198000 593870 := h99000.sq (t:=1553251) rfl
  have h396000 : Residue 13 5544001 396000 5497286 := h198000.sq (t:=63614) rfl
  have h792000 : Residue 13 5544001 792000 3498832 := h396000.sq (t:=5450964) rfl
  have f7 : Tests 13 5544001 5544000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=792000) rfl
    (h792000.miss (by decide) (by decide) (by decide))
  have h15 : Residue 13 5544001 15 4091738 := h7.bit (t:=7300730) rfl
  have h30 : Residue 13 5544001 30 2328746 := h15.sq (t:=3019898) rfl
  have h61 : Residue 13 5544001 61 2174305 := h30.bit (t:=12716403) rfl
  have h123 : Residue 13 5544001 123 2063680 := h61.bit (t:=11085645) rfl
  have h246 : Residue 13 5544001 246 1086223 := h123.sq (t:=768177) rfl
  have h492 : Residue 13 5544001 492 568908 := h246.sq (t:=212821) rfl
  have h984 : Residue 13 5544001 984 3078085 := h492.sq (t:=58379) rfl
  have h1968 : Residue 13 5544001 1968 3806242 := h984.sq (t:=1708983) rfl
  have h3937 : Residue 13 5544001 3937 1109979 := h1968.bit (t:=33971353) rfl
  have h7875 : Residue 13 5544001 7875 2984720 := h3937.bit (t:=2889013) rfl
  have h15750 : Residue 13 5544001 15750 3607519 := h7875.sq (t:=1606881) rfl
  have h31500 : Residue 13 5544001 31500 259924 := h15750.sq (t:=2347437) rfl
  have h63000 : Residue 13 5544001 63000 1289590 := h31500.sq (t:=12186) rfl
  have h126000 : Residue 13 5544001 126000 2844129 := h63000.sq (t:=299971) rfl
  have h252000 : Residue 13 5544001 252000 861574 := h126000.sq (t:=1459067) rfl
  have h504000 : Residue 13 5544001 504000 1287582 := h252000.sq (t:=133894) rfl
  have f11 : Tests 13 5544001 5544000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=504000) rfl
    (h504000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h5544000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f3.pair f5)).pair ((f5.pair f5).pair (f7.pair f11))))

theorem prime_5544001 : Prime 5544001 := lucas (a:=13) (k:=5544000) (by decide) rfl ord_13_5544001_5544000

theorem test_130_5544001 : Case 720719999 Allowed 5544001 130 1 := by
  have h0 := Residue.one 5544001 131
  have h1 : Residue 5544001 131 1 81 := h0.bit (t:=42320) rfl
  have h2 : Residue 5544001 131 2 11 := h1.sq (t:=50) rfl
  have h4 : Residue 5544001 131 4 121 := h2.sq (t:=0) rfl
  have h8 : Residue 5544001 131 8 100 := h4.sq (t:=111) rfl
  have h16 : Residue 5544001 131 16 44 := h8.sq (t:=76) rfl
  have h32 : Residue 5544001 131 32 102 := h16.sq (t:=14) rfl
  have h65 : Residue 5544001 131 65 1 := h32.bit (t:=440303713) rfl
  exact early (i:=65) (by decide) (by decide) h65

theorem node_130_5544000_1 : Node 720719999 26847 Allowed 130 5544000 1 :=
  leaf (major (b:=1) prime_5544001 rfl test_130_5544001)
theorem ord_2_3461_3460 : Order 2 3461 3460 := by
  have h0 := Residue.one 2 3461
  have h1 : Residue 2 3461 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 3461 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 3461 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 3461 13 1270 := h6.bit (t:=2) rfl
  have h27 : Residue 2 3461 27 148 := h13.bit (t:=932) rfl
  have h54 : Residue 2 3461 54 1138 := h27.sq (t:=6) rfl
  have h108 : Residue 2 3461 108 630 := h54.sq (t:=374) rfl
  have h216 : Residue 2 3461 216 2346 := h108.sq (t:=114) rfl
  have h432 : Residue 2 3461 432 726 := h216.sq (t:=1590) rfl
  have h865 : Residue 2 3461 865 2008 := h432.bit (t:=304) rfl
  have h1730 : Residue 2 3461 1730 3460 := h865.sq (t:=1164) rfl
  have h3460 : Residue 2 3461 3460 1 := h1730.sq (t:=3459) rfl
  have f2 : Tests 2 3461 3460 2 := Tests.leaf primeTwo.arith (t:=1730) rfl
    (h1730.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 3461 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 3461 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 3461 10 1024 := h5.sq (t:=0) rfl
  have h21 : Residue 2 3461 21 3247 := h10.bit (t:=605) rfl
  have h43 : Residue 2 3461 43 1606 := h21.bit (t:=6092) rfl
  have h86 : Residue 2 3461 86 791 := h43.sq (t:=745) rfl
  have h173 : Residue 2 3461 173 1941 := h86.bit (t:=361) rfl
  have h346 : Residue 2 3461 346 1913 := h173.sq (t:=1088) rfl
  have h692 : Residue 2 3461 692 1292 := h346.sq (t:=1057) rfl
  have f5 : Tests 2 3461 3460 5 := Tests.leaf five_prime.arith (t:=692) rfl
    (h692.miss (by decide) (by decide) (by decide))
  have h20 : Residue 2 3461 20 3354 := h10.sq (t:=302) rfl
  have f173 : Tests 2 3461 3460 173 := Tests.leaf prime_173.arith (t:=20) rfl
    (h20.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h3460 ((f2.pair f2).pair (f5.pair f173))

theorem prime_3461 : Prime 3461 := lucas (a:=2) (k:=3460) (by decide) rfl ord_2_3461_3460

theorem ord_3_526073_526072 : Order 3 526073 526072 := by
  have h0 := Residue.one 3 526073
  have h1 : Residue 3 526073 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 526073 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 526073 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 526073 8 6561 := h4.sq (t:=0) rfl
  have h16 : Residue 3 526073 16 434808 := h8.sq (t:=81) rfl
  have h32 : Residue 3 526073 32 512489 := h16.sq (t:=359375) rfl
  have h64 : Residue 3 526073 64 399506 := h32.sq (t:=499255) rfl
  have h128 : Residue 3 526073 128 282639 := h64.sq (t:=303389) rfl
  have h256 : Residue 3 526073 256 93198 := h128.sq (t:=151851) rfl
  have h513 : Residue 3 526073 513 153776 := h256.bit (t:=49532) rfl
  have h1027 : Residue 3 526073 1027 230478 := h513.bit (t:=134850) rfl
  have h2054 : Residue 3 526073 2054 413382 := h1027.sq (t:=100974) rfl
  have h4109 : Residue 3 526073 4109 103856 := h2054.bit (t:=974492) rfl
  have h8219 : Residue 3 526073 8219 508124 := h4109.bit (t:=61508) rfl
  have h16439 : Residue 3 526073 16439 103702 := h8219.bit (t:=1472362) rfl
  have h32879 : Residue 3 526073 32879 361614 := h16439.bit (t:=61326) rfl
  have h65759 : Residue 3 526073 65759 366742 := h32879.bit (t:=745702) rfl
  have h131518 : Residue 3 526073 131518 188873 := h65759.sq (t:=255667) rfl
  have h263036 : Residue 3 526073 263036 526072 := h131518.sq (t:=67809) rfl
  have h526072 : Residue 3 526073 526072 1 := h263036.sq (t:=526071) rfl
  have f2 : Tests 3 526073 526072 2 := Tests.leaf primeTwo.arith (t:=263036) rfl
    (h263036.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 526073 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 526073 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 526073 13 16104 := h6.bit (t:=3) rfl
  have h27 : Residue 3 526073 27 480554 := h13.bit (t:=1478) rfl
  have h54 : Residue 3 526073 54 303887 := h27.sq (t:=438973) rfl
  have h108 : Residue 3 526073 108 454349 := h54.sq (t:=175540) rfl
  have h216 : Residue 3 526073 216 390382 := h108.sq (t:=392403) rfl
  have h432 : Residue 3 526073 432 18554 := h216.sq (t:=289690) rfl
  have h865 : Residue 3 526073 865 71449 := h432.bit (t:=1963) rfl
  have h1730 : Residue 3 526073 1730 473282 := h865.sq (t:=9703) rfl
  have h3461 : Residue 3 526073 3461 316927 := h1730.bit (t:=1277365) rfl
  have h6922 : Residue 3 526073 6922 131512 := h3461.sq (t:=190929) rfl
  have h13844 : Residue 3 526073 13844 230196 := h6922.sq (t:=32876) rfl
  have h27688 : Residue 3 526073 27688 443345 := h13844.sq (t:=100727) rfl
  have f19 : Tests 3 526073 526072 19 := Tests.leaf prime_19.arith (t:=27688) rfl
    (h27688.miss (by decide) (by decide) (by decide))
  have h9 : Residue 3 526073 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 526073 19 166210 := h9.bit (t:=2209) rfl
  have h38 : Residue 3 526073 38 92651 := h19.sq (t:=52513) rfl
  have h76 : Residue 3 526073 76 274660 := h38.sq (t:=16317) rfl
  have h152 : Residue 3 526073 152 299546 := h76.sq (t:=143398) rfl
  have f3461 : Tests 3 526073 526072 3461 := Tests.leaf prime_3461.arith (t:=152) rfl
    (h152.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h526072 ((f2.pair f2).pair (f2.pair (f19.pair f3461)))

theorem prime_526073 : Prime 526073 := lucas (a:=3) (k:=526072) (by decide) rfl ord_3_526073_526072

theorem test_10_526073 : Case 720719999 Allowed 526073 10 137 := by
  exact composite_q (nonprime (a:=3) (b:=457) (by decide) (by decide) rfl)

theorem node_10_72072000_1 : Node 720719999 26847 Allowed 10 72072000 1 :=
  leaf (split_factor (a:=526073) (b:=137) (major (b:=137) prime_526073 rfl test_10_526073) (tiny (r:=137) (by decide) (by decide)))
theorem node_10_5544000_13 : Node 720719999 26847 Allowed 10 5544000 13 :=
  fork (r:=13) (m:=1) (a:=10) (b:=5544000) Spectrum.Records.prime_13 node_130_5544000_1 node_10_72072000_1
theorem node_10_504000_143 : Node 720719999 26847 Allowed 10 504000 143 :=
  fork (r:=11) (m:=13) (a:=10) (b:=504000) Spectrum.Records.prime_11 node_110_504000_13 node_10_5544000_13
theorem node_10_72000_1001 : Node 720719999 26847 Allowed 10 72000 1001 :=
  fork (r:=7) (m:=143) (a:=10) (b:=72000) Spectrum.Records.prime_7 node_70_72000_143 node_10_504000_143
theorem node_10_14400_5005 : Node 720719999 26847 Allowed 10 14400 5005 :=
  fork (r:=5) (m:=1001) (a:=10) (b:=14400) five_prime node_50_14400_1001 node_10_72000_1001
theorem node_10_2880_25025 : Node 720719999 26847 Allowed 10 2880 25025 :=
  fork (r:=5) (m:=5005) (a:=10) (b:=2880) five_prime node_50_2880_5005 node_10_14400_5005
theorem node_10_576_125125 : Node 720719999 26847 Allowed 10 576 125125 :=
  fork (r:=5) (m:=25025) (a:=10) (b:=576) five_prime node_50_576_25025 node_10_2880_25025
theorem node_2002_360000_1 : Node 720719999 26847 Allowed 2002 360000 1 :=
  leaf (split_factor (a:=157) (b:=2293) (tiny (r:=157) (by decide) (by decide)) (tiny (r:=2293) (by decide) (by decide)))
theorem ord_11_4680001_4680000 : Order 11 4680001 4680000 := by
  have h0 := Residue.one 11 4680001
  have h1 : Residue 11 4680001 1 11 := h0.bit (t:=0) rfl
  have h2 : Residue 11 4680001 2 121 := h1.sq (t:=0) rfl
  have h4 : Residue 11 4680001 4 14641 := h2.sq (t:=0) rfl
  have h8 : Residue 11 4680001 8 3758836 := h4.sq (t:=45) rfl
  have h17 : Residue 11 4680001 17 3975033 := h8.bit (t:=33208823) rfl
  have h35 : Residue 11 4680001 35 4003150 := h17.bit (t:=37138829) rfl
  have h71 : Residue 11 4680001 71 3041417 := h35.bit (t:=37666083) rfl
  have h142 : Residue 11 4680001 142 3511348 := h71.sq (t:=1976541) rfl
  have h285 : Residue 11 4680001 285 368404 := h142.bit (t:=28979740) rfl
  have h571 : Residue 11 4680001 571 2220373 := h285.bit (t:=319003) rfl
  have h1142 : Residue 11 4680001 1142 2805699 := h571.sq (t:=1053430) rfl
  have h2285 : Residue 11 4680001 2285 1362176 := h1142.bit (t:=18502435) rfl
  have h4570 : Residue 11 4680001 4570 1338497 := h2285.sq (t:=396479) rfl
  have h9140 : Residue 11 4680001 9140 4316195 := h4570.sq (t:=382814) rfl
  have h18281 : Residue 11 4680001 18281 1350906 := h9140.bit (t:=43787369) rfl
  have h36562 : Residue 11 4680001 36562 4030891 := h18281.sq (t:=389945) rfl
  have h73125 : Residue 11 4680001 73125 3562763 := h36562.bit (t:=38189928) rfl
  have h146250 : Residue 11 4680001 146250 3641931 := h73125.sq (t:=2712238) rfl
  have h292500 : Residue 11 4680001 292500 374646 := h146250.sq (t:=2834115) rfl
  have h585000 : Residue 11 4680001 585000 1715325 := h292500.sq (t:=29991) rfl
  have h1170000 : Residue 11 4680001 1170000 4506921 := h585000.sq (t:=628704) rfl
  have h2340000 : Residue 11 4680001 2340000 4680000 := h1170000.sq (t:=4340241) rfl
  have h4680000 : Residue 11 4680001 4680000 1 := h2340000.sq (t:=4679999) rfl
  have f2 : Tests 11 4680001 4680000 2 := Tests.leaf primeTwo.arith (t:=2340000) rfl
    (h2340000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 11 4680001 5 161051 := h2.bit (t:=0) rfl
  have h11 : Residue 11 4680001 11 89647 := h5.bit (t:=60964) rfl
  have h23 : Residue 11 4680001 23 1891810 := h11.bit (t:=18889) rfl
  have h47 : Residue 11 4680001 47 2785052 := h23.bit (t:=8412048) rfl
  have h95 : Residue 11 4680001 95 1238624 := h47.bit (t:=18231120) rfl
  have h190 : Residue 11 4680001 190 845558 := h95.sq (t:=327818) rfl
  have h380 : Residue 11 4680001 380 4578594 := h190.sq (t:=152770) rfl
  have h761 : Residue 11 4680001 761 1551969 := h380.bit (t:=49273227) rfl
  have h1523 : Residue 11 4680001 1523 1805315 := h761.bit (t:=5661256) rfl
  have h3046 : Residue 11 4680001 3046 192823 := h1523.sq (t:=696402) rfl
  have h6093 : Residue 11 4680001 6093 2515229 := h3046.bit (t:=87390) rfl
  have h12187 : Residue 11 4680001 12187 797165 := h6093.bit (t:=14869686) rfl
  have h24375 : Residue 11 4680001 24375 2515845 := h12187.bit (t:=1493630) rfl
  have h48750 : Residue 11 4680001 48750 4031574 := h24375.sq (t:=1352451) rfl
  have h97500 : Residue 11 4680001 97500 1604488 := h48750.sq (t:=3472988) rfl
  have h195000 : Residue 11 4680001 195000 2112063 := h97500.sq (t:=550081) rfl
  have h390000 : Residue 11 4680001 390000 1642805 := h195000.sq (t:=953164) rfl
  have h780000 : Residue 11 4680001 780000 1451357 := h390000.sq (t:=576668) rfl
  have h1560000 : Residue 11 4680001 1560000 1451356 := h780000.sq (t:=450093) rfl
  have f3 : Tests 11 4680001 4680000 3 := Tests.leaf primeThree.arith (t:=1560000) rfl
    (h1560000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 11 4680001 3 1331 := h1.bit (t:=0) rfl
  have h7 : Residue 11 4680001 7 767167 := h3.bit (t:=4) rfl
  have h14 : Residue 11 4680001 14 2320132 := h7.sq (t:=125757) rfl
  have h28 : Residue 11 4680001 28 467208 := h14.sq (t:=1150216) rfl
  have h57 : Residue 11 4680001 57 4514846 := h28.bit (t:=513058) rfl
  have h114 : Residue 11 4680001 114 1128197 := h57.sq (t:=4355519) rfl
  have h228 : Residue 11 4680001 228 3918838 := h114.sq (t:=271971) rfl
  have h457 : Residue 11 4680001 457 3356495 := h228.bit (t:=36096189) rfl
  have h914 : Residue 11 4680001 914 4597749 := h457.sq (t:=2407276) rfl
  have h1828 : Residue 11 4680001 1828 2790059 := h914.sq (t:=4516942) rfl
  have h3656 : Residue 11 4680001 3656 1040142 := h1828.sq (t:=1663339) rfl
  have h7312 : Residue 11 4680001 7312 828990 := h3656.sq (t:=231174) rfl
  have h14625 : Residue 11 4680001 14625 3405830 := h7312.bit (t:=1615270) rfl
  have h29250 : Residue 11 4680001 29250 670337 := h14625.sq (t:=2478563) rfl
  have h58500 : Residue 11 4680001 58500 1397554 := h29250.sq (t:=96015) rfl
  have h117000 : Residue 11 4680001 117000 885575 := h58500.sq (t:=417341) rfl
  have h234000 : Residue 11 4680001 234000 1273052 := h117000.sq (t:=167573) rfl
  have h468000 : Residue 11 4680001 468000 448409 := h234000.sq (t:=346295) rfl
  have h936000 : Residue 11 4680001 936000 3748318 := h468000.sq (t:=42963) rfl
  have f5 : Tests 11 4680001 4680000 5 := Tests.leaf five_prime.arith (t:=936000) rfl
    (h936000.miss (by decide) (by decide) (by decide))
  have h10 : Residue 11 4680001 10 859059 := h5.sq (t:=5542) rfl
  have h21 : Residue 11 4680001 21 2645718 := h10.bit (t:=1734573) rfl
  have h43 : Residue 11 4680001 43 2998191 := h21.bit (t:=16452573) rfl
  have h87 : Residue 11 4680001 87 3708954 := h43.bit (t:=21128337) rfl
  have h175 : Residue 11 4680001 175 1582006 := h87.bit (t:=32333270) rfl
  have h351 : Residue 11 4680001 351 1421882 := h175.bit (t:=5882514) rfl
  have h703 : Residue 11 4680001 703 3609193 := h351.bit (t:=4751971) rfl
  have h1406 : Residue 11 4680001 1406 1447858 := h703.sq (t:=2783391) rfl
  have h2812 : Residue 11 4680001 2812 3340239 := h1406.sq (t:=447925) rfl
  have h5625 : Residue 11 4680001 5625 1804157 := h2812.bit (t:=26224174) rfl
  have h11250 : Residue 11 4680001 11250 4345141 := h5625.sq (t:=695508) rfl
  have h22500 : Residue 11 4680001 22500 3075641 := h11250.sq (t:=4034240) rfl
  have h45000 : Residue 11 4680001 45000 3219607 := h22500.sq (t:=2021274) rfl
  have h90000 : Residue 11 4680001 90000 3979521 := h45000.sq (t:=2214928) rfl
  have h180000 : Residue 11 4680001 180000 2205556 := h90000.sq (t:=3383885) rfl
  have h360000 : Residue 11 4680001 360000 4669719 := h180000.sq (t:=1039417) rfl
  have f13 : Tests 11 4680001 4680000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=360000) rfl
    (h360000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h4680000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f3.pair f5)).pair ((f5.pair f5).pair (f5.pair f13))))

theorem prime_4680001 : Prime 4680001 := lucas (a:=11) (k:=4680000) (by decide) rfl ord_11_4680001_4680000

theorem test_154_4680001 : Case 720719999 Allowed 4680001 154 1 := by
  exact composite_q (nonprime (a:=5) (b:=31) (by decide) (by decide) rfl)

theorem node_154_4680000_1 : Node 720719999 26847 Allowed 154 4680000 1 :=
  leaf (major (b:=1) prime_4680001 rfl test_154_4680001)
theorem node_154_360000_13 : Node 720719999 26847 Allowed 154 360000 13 :=
  fork (r:=13) (m:=1) (a:=154) (b:=360000) Spectrum.Records.prime_13 node_2002_360000_1 node_154_4680000_1
theorem ord_5_47_46 : Order 5 47 46 := by
  have h0 := Residue.one 5 47
  have h1 : Residue 5 47 1 5 := h0.bit (t:=0) rfl
  have h2 : Residue 5 47 2 25 := h1.sq (t:=0) rfl
  have h5 : Residue 5 47 5 23 := h2.bit (t:=66) rfl
  have h11 : Residue 5 47 11 13 := h5.bit (t:=56) rfl
  have h23 : Residue 5 47 23 46 := h11.bit (t:=17) rfl
  have h46 : Residue 5 47 46 1 := h23.sq (t:=45) rfl
  have f2 : Tests 5 47 46 2 := Tests.leaf primeTwo.arith (t:=23) rfl
    (h23.miss (by decide) (by decide) (by decide))
  have f23 : Tests 5 47 46 23 := Tests.leaf Spectrum.Records.prime_23.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h46 (f2.pair f23)

theorem prime_47 : Prime 47 := lucas (a:=5) (k:=46) (by decide) rfl ord_5_47_46

theorem ord_3_283_282 : Order 3 283 282 := by
  have h0 := Residue.one 3 283
  have h1 : Residue 3 283 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 283 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 283 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 283 8 52 := h4.sq (t:=23) rfl
  have h17 : Residue 3 283 17 188 := h8.bit (t:=28) rfl
  have h35 : Residue 3 283 35 190 := h17.bit (t:=374) rfl
  have h70 : Residue 3 283 70 159 := h35.sq (t:=127) rfl
  have h141 : Residue 3 283 141 282 := h70.bit (t:=267) rfl
  have h282 : Residue 3 283 282 1 := h141.sq (t:=281) rfl
  have f2 : Tests 3 283 282 2 := Tests.leaf primeTwo.arith (t:=141) rfl
    (h141.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 283 5 243 := h2.bit (t:=0) rfl
  have h11 : Residue 3 283 11 272 := h5.bit (t:=625) rfl
  have h23 : Residue 3 283 23 80 := h11.bit (t:=784) rfl
  have h47 : Residue 3 283 47 239 := h23.bit (t:=67) rfl
  have h94 : Residue 3 283 94 238 := h47.sq (t:=201) rfl
  have f3 : Tests 3 283 282 3 := Tests.leaf primeThree.arith (t:=94) rfl
    (h94.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 283 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 283 6 163 := h3.sq (t:=2) rfl
  have f47 : Tests 3 283 282 47 := Tests.leaf prime_47.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h282 (f2.pair (f3.pair f47))

theorem prime_283 : Prime 283 := lucas (a:=3) (k:=282) (by decide) rfl ord_3_283_282

theorem ord_6_18679_18678 : Order 6 18679 18678 := by
  have h0 := Residue.one 6 18679
  have h1 : Residue 6 18679 1 6 := h0.bit (t:=0) rfl
  have h2 : Residue 6 18679 2 36 := h1.sq (t:=0) rfl
  have h4 : Residue 6 18679 4 1296 := h2.sq (t:=0) rfl
  have h9 : Residue 6 18679 9 9715 := h4.bit (t:=539) rfl
  have h18 : Residue 6 18679 18 14917 := h9.sq (t:=5052) rfl
  have h36 : Residue 6 18679 36 12641 := h18.sq (t:=11912) rfl
  have h72 : Residue 6 18679 72 14715 := h36.sq (t:=8554) rfl
  have h145 : Residue 6 18679 145 6863 := h72.bit (t:=69553) rfl
  have h291 : Residue 6 18679 291 10023 := h145.bit (t:=15129) rfl
  have h583 : Residue 6 18679 583 10523 := h291.bit (t:=32269) rfl
  have h1167 : Residue 6 18679 1167 7823 := h583.bit (t:=35569) rfl
  have h2334 : Residue 6 18679 2334 6925 := h1167.sq (t:=3276) rfl
  have h4669 : Residue 6 18679 4669 2434 := h2334.bit (t:=15404) rfl
  have h9339 : Residue 6 18679 9339 18678 := h4669.bit (t:=1902) rfl
  have h18678 : Residue 6 18679 18678 1 := h9339.sq (t:=18677) rfl
  have f2 : Tests 6 18679 18678 2 := Tests.leaf primeTwo.arith (t:=9339) rfl
    (h9339.miss (by decide) (by decide) (by decide))
  have h3 : Residue 6 18679 3 216 := h1.bit (t:=0) rfl
  have h6 : Residue 6 18679 6 9298 := h3.sq (t:=2) rfl
  have h12 : Residue 6 18679 12 6392 := h6.sq (t:=4628) rfl
  have h24 : Residue 6 18679 24 6691 := h12.sq (t:=2187) rfl
  have h48 : Residue 6 18679 48 14597 := h24.sq (t:=2396) rfl
  have h97 : Residue 6 18679 97 6336 := h48.bit (t:=68442) rfl
  have h194 : Residue 6 18679 194 3725 := h97.sq (t:=2149) rfl
  have h389 : Residue 6 18679 389 1447 := h194.bit (t:=4457) rfl
  have h778 : Residue 6 18679 778 1761 := h389.sq (t:=112) rfl
  have h1556 : Residue 6 18679 1556 407 := h778.sq (t:=166) rfl
  have h3113 : Residue 6 18679 3113 3907 := h1556.bit (t:=53) rfl
  have h6226 : Residue 6 18679 6226 3906 := h3113.sq (t:=817) rfl
  have f3 : Tests 6 18679 18678 3 := Tests.leaf primeThree.arith (t:=6226) rfl
    (h6226.miss (by decide) (by decide) (by decide))
  have h13 : Residue 6 18679 13 994 := h6.bit (t:=27770) rfl
  have h26 : Residue 6 18679 26 16728 := h13.sq (t:=52) rfl
  have h53 : Residue 6 18679 53 12668 := h26.bit (t:=89884) rfl
  have h106 : Residue 6 18679 106 6935 := h53.sq (t:=8591) rfl
  have h212 : Residue 6 18679 212 14479 := h106.sq (t:=2574) rfl
  have h424 : Residue 6 18679 424 7024 := h212.sq (t:=11223) rfl
  have h849 : Residue 6 18679 849 13343 := h424.bit (t:=15847) rfl
  have h1698 : Residue 6 18679 1698 6100 := h849.sq (t:=9531) rfl
  have f11 : Tests 6 18679 18678 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=1698) rfl
    (h1698.miss (by decide) (by decide) (by decide))
  have h8 : Residue 6 18679 8 17185 := h4.sq (t:=89) rfl
  have h16 : Residue 6 18679 16 9235 := h8.sq (t:=15810) rfl
  have h33 : Residue 6 18679 33 145 := h16.bit (t:=27395) rfl
  have h66 : Residue 6 18679 66 2346 := h33.sq (t:=1) rfl
  have f283 : Tests 6 18679 18678 283 := Tests.leaf prime_283.arith (t:=66) rfl
    (h66.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h18678 ((f2.pair f3).pair (f11.pair f283))

theorem prime_18679 : Prime 18679 := lucas (a:=6) (k:=18678) (by decide) rfl ord_6_18679_18678

theorem ord_2_74717_74716 : Order 2 74717 74716 := by
  have h0 := Residue.one 2 74717
  have h1 : Residue 2 74717 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 74717 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 74717 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 74717 9 512 := h4.bit (t:=0) rfl
  have h18 : Residue 2 74717 18 37993 := h9.sq (t:=3) rfl
  have h36 : Residue 2 74717 36 10326 := h18.sq (t:=19319) rfl
  have h72 : Residue 2 74717 72 5117 := h36.sq (t:=1427) rfl
  have h145 : Residue 2 74717 145 65478 := h72.bit (t:=700) rfl
  have h291 : Residue 2 74717 291 64614 := h145.bit (t:=114762) rfl
  have h583 : Residue 2 74717 583 14374 := h291.bit (t:=111754) rfl
  have h1167 : Residue 2 74717 1167 38742 := h583.bit (t:=5530) rfl
  have h2334 : Residue 2 74717 2334 27468 := h1167.sq (t:=20088) rfl
  have h4669 : Residue 2 74717 4669 72233 := h2334.bit (t:=20195) rfl
  have h9339 : Residue 2 74717 9339 12207 := h4669.bit (t:=139663) rfl
  have h18679 : Residue 2 74717 18679 50302 := h9339.bit (t:=3988) rfl
  have h37358 : Residue 2 74717 37358 74716 := h18679.sq (t:=33864) rfl
  have h74716 : Residue 2 74717 74716 1 := h37358.sq (t:=74715) rfl
  have f2 : Tests 2 74717 74716 2 := Tests.leaf primeTwo.arith (t:=37358) rfl
    (h37358.miss (by decide) (by decide) (by decide))
  have f18679 : Tests 2 74717 74716 18679 := Tests.leaf prime_18679.arith (t:=4) rfl
    (h4.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h74716 (f2.pair (f2.pair f18679))

theorem prime_74717 : Prime 74717 := lucas (a:=2) (k:=74716) (by decide) rfl ord_2_74717_74716

theorem test_182_74717 : Case 720719999 Allowed 74717 182 53 := by
  exact composite_q (nonprime (a:=11) (b:=877) (by decide) (by decide) rfl)

theorem node_182_3960000_1 : Node 720719999 26847 Allowed 182 3960000 1 :=
  leaf (split_factor (a:=74717) (b:=53) (major (b:=53) prime_74717 rfl test_182_74717) (tiny (r:=53) (by decide) (by decide)))
theorem ord_7_51480001_51480000 : Order 7 51480001 51480000 := by
  have h0 := Residue.one 7 51480001
  have h1 : Residue 7 51480001 1 7 := h0.bit (t:=0) rfl
  have h3 : Residue 7 51480001 3 343 := h1.bit (t:=0) rfl
  have h6 : Residue 7 51480001 6 117649 := h3.sq (t:=0) rfl
  have h12 : Residue 7 51480001 12 44646933 := h6.sq (t:=268) rfl
  have h24 : Residue 7 51480001 24 1785654 := h12.sq (t:=38720835) rfl
  have h49 : Residue 7 51480001 49 46300448 := h24.bit (t:=433564) rfl
  have h98 : Residue 7 51480001 98 47838680 := h49.sq (t:=41642024) rfl
  have h196 : Residue 7 51480001 196 29567481 := h98.sq (t:=44454919) rfl
  have h392 : Residue 7 51480001 392 33183312 := h196.sq (t:=16982049) rfl
  have h785 : Residue 7 51480001 785 3738811 := h392.bit (t:=149726597) rfl
  have h1571 : Residue 7 51480001 1571 33075291 := h785.bit (t:=1900756) rfl
  have h3142 : Residue 7 51480001 3142 40124199 := h1571.sq (t:=21250482) rfl
  have h6284 : Residue 7 51480001 6284 28318266 := h3142.sq (t:=31273335) rfl
  have h12568 : Residue 7 51480001 12568 33509364 := h6284.sq (t:=15577392) rfl
  have h25136 : Residue 7 51480001 25136 18192580 := h12568.sq (t:=21811916) rfl
  have h50273 : Residue 7 51480001 50273 20591115 := h25136.bit (t:=45003685) rfl
  have h100546 : Residue 7 51480001 100546 44027134 := h50273.sq (t:=8236091) rfl
  have h201093 : Residue 7 51480001 201093 29965054 := h100546.bit (t:=263572638) rfl
  have h402187 : Residue 7 51480001 402187 43027734 := h201093.bit (t:=122092678) rfl
  have h804375 : Residue 7 51480001 804375 34840849 := h402187.bit (t:=251742443) rfl
  have h1608750 : Residue 7 51480001 1608750 29141067 := h804375.sq (t:=23579734) rfl
  have h3217500 : Residue 7 51480001 3217500 44602729 := h1608750.sq (t:=16495760) rfl
  have h6435000 : Residue 7 51480001 6435000 31083242 := h3217500.sq (t:=38644199) rfl
  have h12870000 : Residue 7 51480001 12870000 26062734 := h6435000.sq (t:=18767830) rfl
  have h25740000 : Residue 7 51480001 25740000 51480000 := h12870000.sq (t:=13194756) rfl
  have h51480000 : Residue 7 51480001 51480000 1 := h25740000.sq (t:=51479999) rfl
  have f2 : Tests 7 51480001 51480000 2 := Tests.leaf primeTwo.arith (t:=25740000) rfl
    (h25740000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 7 51480001 2 49 := h1.sq (t:=0) rfl
  have h4 : Residue 7 51480001 4 2401 := h2.sq (t:=0) rfl
  have h8 : Residue 7 51480001 8 5764801 := h4.sq (t:=0) rfl
  have h16 : Residue 7 51480001 16 15924051 := h8.sq (t:=645550) rfl
  have h32 : Residue 7 51480001 32 50444895 := h16.sq (t:=4925706) rfl
  have h65 : Residue 7 51480001 65 41152963 := h32.bit (t:=346014212) rfl
  have h130 : Residue 7 51480001 130 44941811 := h65.sq (t:=32897558) rfl
  have h261 : Residue 7 51480001 261 14120045 := h130.bit (t:=274638002) rfl
  have h523 : Residue 7 51480001 523 21664042 := h261.bit (t:=27110133) rfl
  have h1047 : Residue 7 51480001 1047 33747042 := h523.bit (t:=63817306) rfl
  have h2094 : Residue 7 51480001 2094 22267332 := h1047.sq (t:=22122432) rfl
  have h4189 : Residue 7 51480001 4189 19446464 := h2094.bit (t:=67421104) rfl
  have h8378 : Residue 7 51480001 8378 30477435 := h4189.sq (t:=7345861) rfl
  have h16757 : Residue 7 51480001 16757 390803 := h8378.bit (t:=126303772) rfl
  have h33515 : Residue 7 51480001 33515 3712896 := h16757.bit (t:=20767) rfl
  have h67031 : Residue 7 51480001 67031 18033214 := h33515.bit (t:=1874498) rfl
  have h134062 : Residue 7 51480001 134062 8932842 := h67031.sq (t:=6316954) rfl
  have h268125 : Residue 7 51480001 268125 18048522 := h134062.bit (t:=10850226) rfl
  have h536250 : Residue 7 51480001 536250 19216801 := h268125.sq (t:=6327683) rfl
  have h1072500 : Residue 7 51480001 1072500 37020225 := h536250.sq (t:=7173376) rfl
  have h2145000 : Residue 7 51480001 2145000 24548694 := h1072500.sq (t:=26621931) rfl
  have h4290000 : Residue 7 51480001 4290000 49119375 := h2145000.sq (t:=11706261) rfl
  have h8580000 : Residue 7 51480001 8580000 50923630 := h4290000.sq (t:=46866995) rfl
  have h17160000 : Residue 7 51480001 17160000 50923629 := h8580000.sq (t:=50373271) rfl
  have f3 : Tests 7 51480001 51480000 3 := Tests.leaf primeThree.arith (t:=17160000) rfl
    (h17160000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 7 51480001 9 40353607 := h4.bit (t:=0) rfl
  have h19 : Residue 7 51480001 19 5069387 := h9.bit (t:=221423756) rfl
  have h39 : Residue 7 51480001 39 3036001 := h19.bit (t:=3494382) rfl
  have h78 : Residue 7 51480001 78 13812955 := h39.sq (t:=179046) rfl
  have h157 : Residue 7 51480001 157 10800429 := h78.bit (t:=25943746) rfl
  have h314 : Residue 7 51480001 314 11598127 := h157.sq (t:=2265914) rfl
  have h628 : Residue 7 51480001 628 28015143 := h314.sq (t:=2612986) rfl
  have h1256 : Residue 7 51480001 1256 49384758 := h628.sq (t:=15245691) rfl
  have h2513 : Residue 7 51480001 2513 36726407 := h1256.bit (t:=331623541) rfl
  have h5027 : Residue 7 51480001 5027 9980344 := h2513.bit (t:=183407199) rfl
  have h10054 : Residue 7 51480001 10054 2383463 := h5027.sq (t:=1934873) rfl
  have h20109 : Residue 7 51480001 20109 29534123 := h10054.bit (t:=772460) rfl
  have h40218 : Residue 7 51480001 40218 51475377 := h20109.sq (t:=16943752) rfl
  have h80437 : Residue 7 51480001 80437 46709630 := h40218.bit (t:=360295273) rfl
  have h160875 : Residue 7 51480001 160875 45929178 := h80437.bit (t:=296669122) rfl
  have h321750 : Residue 7 51480001 321750 31698813 := h160875.sq (t:=40976871) rfl
  have h643500 : Residue 7 51480001 643500 29490424 := h321750.sq (t:=19518545) rfl
  have h1287000 : Residue 7 51480001 1287000 40286127 := h643500.sq (t:=16893649) rfl
  have h2574000 : Residue 7 51480001 2574000 29373867 := h1287000.sq (t:=31526262) rfl
  have h5148000 : Residue 7 51480001 5148000 43733316 := h2574000.sq (t:=16760373) rfl
  have h10296000 : Residue 7 51480001 10296000 16163508 := h5148000.sq (t:=37152348) rfl
  have f5 : Tests 7 51480001 51480000 5 := Tests.leaf five_prime.arith (t:=10296000) rfl
    (h10296000.miss (by decide) (by decide) (by decide))
  have h17 : Residue 7 51480001 17 8508355 := h8.bit (t:=4518852) rfl
  have h35 : Residue 7 51480001 35 5318649 := h17.bit (t:=9843526) rfl
  have h71 : Residue 7 51480001 71 13809939 := h35.bit (t:=3846468) rfl
  have h142 : Residue 7 51480001 142 7599090 := h71.sq (t:=3704631) rfl
  have h285 : Residue 7 51480001 285 304657 := h142.bit (t:=7852043) rfl
  have h571 : Residue 7 51480001 571 33600923 := h285.bit (t:=12620) rfl
  have h1142 : Residue 7 51480001 1142 19000655 := h571.sq (t:=21931274) rfl
  have h2285 : Residue 7 51480001 2285 31552768 := h1142.bit (t:=49090407) rfl
  have h4570 : Residue 7 51480001 4570 23722719 := h2285.sq (t:=19339105) rfl
  have h9140 : Residue 7 51480001 9140 20661194 := h4570.sq (t:=10931767) rfl
  have h18281 : Residue 7 51480001 18281 15213716 := h9140.bit (t:=58045736) rfl
  have h36562 : Residue 7 51480001 36562 32712597 := h18281.sq (t:=4496059) rfl
  have h73125 : Residue 7 51480001 73125 8761969 := h36562.bit (t:=145508894) rfl
  have h146250 : Residue 7 51480001 146250 26745662 := h73125.sq (t:=1491299) rfl
  have h292500 : Residue 7 51480001 292500 17562937 := h146250.sq (t:=13895307) rfl
  have h585000 : Residue 7 51480001 585000 18634191 := h292500.sq (t:=5991778) rfl
  have h1170000 : Residue 7 51480001 1170000 4159472 := h585000.sq (t:=6745009) rfl
  have h2340000 : Residue 7 51480001 2340000 14502708 := h1170000.sq (t:=336076) rfl
  have h4680000 : Residue 7 51480001 4680000 45447629 := h2340000.sq (t:=4085635) rfl
  have f11 : Tests 7 51480001 51480000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=4680000) rfl
    (h4680000.miss (by decide) (by decide) (by decide))
  have h7 : Residue 7 51480001 7 823543 := h3.bit (t:=0) rfl
  have h15 : Residue 7 51480001 15 24337722 := h7.bit (t:=92221) rfl
  have h30 : Residue 7 51480001 30 42003366 := h15.sq (t:=11505918) rfl
  have h60 : Residue 7 51480001 60 6578730 := h30.sq (t:=34271226) rfl
  have h120 : Residue 7 51480001 120 39732192 := h60.sq (t:=840708) rfl
  have h241 : Residue 7 51480001 241 17657301 := h120.bit (t:=214656747) rfl
  have h483 : Residue 7 51480001 483 49117843 := h241.bit (t:=42394364) rfl
  have h966 : Residue 7 51480001 966 27548577 := h483.sq (t:=46864072) rfl
  have h1933 : Residue 7 51480001 1933 49959699 := h966.bit (t:=103194804) rfl
  have h3867 : Residue 7 51480001 3867 41004147 := h1933.bit (t:=339390060) rfl
  have h7734 : Residue 7 51480001 7734 46777547 := h3867.sq (t:=32660062) rfl
  have h15468 : Residue 7 51480001 15468 45112570 := h7734.sq (t:=42504639) rfl
  have h30937 : Residue 7 51480001 30937 48745328 := h15468.bit (t:=276728972) rfl
  have h61875 : Residue 7 51480001 61875 20021622 := h30937.bit (t:=323091466) rfl
  have h123750 : Residue 7 51480001 123750 564067 := h61875.sq (t:=7786817) rfl
  have h247500 : Residue 7 51480001 247500 25174309 := h123750.sq (t:=6180) rfl
  have h495000 : Residue 7 51480001 495000 45796957 := h247500.sq (t:=12310524) rfl
  have h990000 : Residue 7 51480001 990000 32358567 := h495000.sq (t:=40741282) rfl
  have h1980000 : Residue 7 51480001 1980000 47194002 := h990000.sq (t:=20339487) rfl
  have h3960000 : Residue 7 51480001 3960000 24231168 := h1980000.sq (t:=43264836) rfl
  have f13 : Tests 7 51480001 51480000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=3960000) rfl
    (h3960000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h51480000 (((f2.pair (f2.pair f2)).pair ((f2.pair f2).pair (f2.pair f3))).pair ((f3.pair (f5.pair f5)).pair ((f5.pair f5).pair (f11.pair f13))))

theorem prime_51480001 : Prime 51480001 := lucas (a:=7) (k:=51480000) (by decide) rfl ord_7_51480001_51480000

theorem test_14_51480001 : Case 720719999 Allowed 51480001 14 1 := by
  exact composite_q (nonprime (a:=3) (b:=5) (by decide) (by decide) rfl)

theorem node_14_51480000_1 : Node 720719999 26847 Allowed 14 51480000 1 :=
  leaf (major (b:=1) prime_51480001 rfl test_14_51480001)
theorem node_14_3960000_13 : Node 720719999 26847 Allowed 14 3960000 13 :=
  fork (r:=13) (m:=1) (a:=14) (b:=3960000) Spectrum.Records.prime_13 node_182_3960000_1 node_14_51480000_1
theorem node_14_360000_143 : Node 720719999 26847 Allowed 14 360000 143 :=
  fork (r:=11) (m:=13) (a:=14) (b:=360000) Spectrum.Records.prime_11 node_154_360000_13 node_14_3960000_13
theorem node_286_2520000_1 : Node 720719999 26847 Allowed 286 2520000 1 :=
  leaf (split_factor (a:=2123) (b:=1187) (tiny (r:=2123) (by decide) (by decide)) (tiny (r:=1187) (by decide) (by decide)))
theorem ord_22_32760001_32760000 : Order 22 32760001 32760000 := by
  have h0 := Residue.one 22 32760001
  have h1 : Residue 22 32760001 1 22 := h0.bit (t:=0) rfl
  have h3 : Residue 22 32760001 3 10648 := h1.bit (t:=0) rfl
  have h7 : Residue 22 32760001 7 4597812 := h3.bit (t:=76) rfl
  have h15 : Residue 22 32760001 15 30965072 := h7.bit (t:=14196496) rfl
  have h31 : Residue 22 32760001 31 26807321 := h15.bit (t:=643906727) rfl
  have h62 : Residue 22 32760001 62 2740764 := h31.sq (t:=21936277) rfl
  have h124 : Residue 22 32760001 124 17354399 := h62.sq (t:=229297) rfl
  have h249 : Residue 22 32760001 249 29552045 := h124.bit (t:=202254377) rfl
  have h499 : Residue 22 32760001 499 15043677 := h249.bit (t:=586480873) rfl
  have h999 : Residue 22 32760001 999 4067121 := h499.bit (t:=151980117) rfl
  have h1999 : Residue 22 32760001 1999 3801665 := h999.bit (t:=11108437) rfl
  have h3999 : Residue 22 32760001 3999 2123259 := h1999.bit (t:=9705691) rfl
  have h7998 : Residue 22 32760001 7998 26763468 := h3999.sq (t:=137613) rfl
  have h15996 : Residue 22 32760001 15996 15362458 := h7998.sq (t:=21864566) rfl
  have h31992 : Residue 22 32760001 31992 4717701 := h15996.sq (t:=7204063) rfl
  have h63984 : Residue 22 32760001 63984 16686015 := h31992.sq (t:=679386) rfl
  have h127968 : Residue 22 32760001 127968 8601352 := h63984.sq (t:=8498873) rfl
  have h255937 : Residue 22 32760001 255937 29050385 := h127968.bit (t:=49683503) rfl
  have h511875 : Residue 22 32760001 511875 32082656 := h255937.bit (t:=566738294) rfl
  have h1023750 : Residue 22 32760001 1023750 25195021 := h511875.sq (t:=31419315) rfl
  have h2047500 : Residue 22 32760001 2047500 18013486 := h1023750.sq (t:=19376955) rfl
  have h4095000 : Residue 22 32760001 4095000 30127262 := h2047500.sq (t:=9904934) rfl
  have h8190000 : Residue 22 32760001 8190000 19150543 := h4095000.sq (t:=27706101) rfl
  have h16380000 : Residue 22 32760001 16380000 32760000 := h8190000.sq (t:=11194849) rfl
  have h32760000 : Residue 22 32760001 32760000 1 := h16380000.sq (t:=32759999) rfl
  have f2 : Tests 22 32760001 32760000 2 := Tests.leaf primeTwo.arith (t:=16380000) rfl
    (h16380000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 22 32760001 2 484 := h1.sq (t:=0) rfl
  have h5 : Residue 22 32760001 5 5153632 := h2.bit (t:=0) rfl
  have h10 : Residue 22 32760001 10 14060682 := h5.sq (t:=810742) rfl
  have h20 : Residue 22 32760001 20 5190241 := h10.sq (t:=6034883) rfl
  have h41 : Residue 22 32760001 41 15347147 := h20.bit (t:=18090635) rfl
  have h83 : Residue 22 32760001 83 18657769 := h41.bit (t:=158173629) rfl
  have h166 : Residue 22 32760001 166 19791222 := h83.sq (t:=10626139) rfl
  have h333 : Residue 22 32760001 333 2210916 := h166.bit (t:=263041332) rfl
  have h666 : Residue 22 32760001 666 29809846 := h333.sq (t:=149210) rfl
  have h1333 : Residue 22 32760001 1333 22603767 := h666.bit (t:=596757985) rfl
  have h2666 : Residue 22 32760001 2666 32634128 := h1333.sq (t:=15596161) rfl
  have h5332 : Residue 22 32760001 5332 20931646 := h2666.sq (t:=32508738) rfl
  have h10664 : Residue 22 32760001 10664 11175269 := h5332.sq (t:=13374047) rfl
  have h21328 : Residue 22 32760001 21328 9730193 := h10664.sq (t:=3812168) rfl
  have h42656 : Residue 22 32760001 42656 23607242 := h21328.sq (t:=2890007) rfl
  have h85312 : Residue 22 32760001 85312 7274908 := h42656.sq (t:=17011656) rfl
  have h170625 : Residue 22 32760001 170625 32564870 := h85312.bit (t:=35541338) rfl
  have h341250 : Residue 22 32760001 341250 8985999 := h170625.sq (t:=32370901) rfl
  have h682500 : Residue 22 32760001 682500 17163161 := h341250.sq (t:=2464840) rfl
  have h1365000 : Residue 22 32760001 1365000 32200039 := h682500.sq (t:=8991882) rfl
  have h2730000 : Residue 22 32760001 2730000 11471873 := h1365000.sq (t:=31649648) rfl
  have h5460000 : Residue 22 32760001 5460000 990917 := h2730000.sq (t:=4017212) rfl
  have h10920000 : Residue 22 32760001 10920000 990916 := h5460000.sq (t:=29973) rfl
  have f3 : Tests 22 32760001 32760000 3 := Tests.leaf primeThree.arith (t:=10920000) rfl
    (h10920000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 22 32760001 6 15099901 := h3.sq (t:=3) rfl
  have h12 : Residue 22 32760001 12 24049881 := h6.sq (t:=6959920) rfl
  have h24 : Residue 22 32760001 24 23178583 := h12.sq (t:=17655578) rfl
  have h49 : Residue 22 32760001 49 26225181 := h24.bit (t:=360788377) rfl
  have h99 : Residue 22 32760001 99 10954987 := h49.bit (t:=461865755) rfl
  have h199 : Residue 22 32760001 199 8029756 := h99.bit (t:=80593962) rfl
  have h399 : Residue 22 32760001 399 27850234 := h199.bit (t:=43299558) rfl
  have h799 : Residue 22 32760001 799 24206085 := h399.bit (t:=520878547) rfl
  have h1599 : Residue 22 32760001 1599 7074221 := h799.bit (t:=393484729) rfl
  have h3199 : Residue 22 32760001 3199 18443017 := h1599.bit (t:=33607485) rfl
  have h6398 : Residue 22 32760001 6398 13359357 := h3199.sq (t:=10382932) rfl
  have h12796 : Residue 22 32760001 12796 29005574 := h6398.sq (t:=5447875) rfl
  have h25593 : Residue 22 32760001 25593 11537247 := h12796.bit (t:=564991225) rfl
  have h51187 : Residue 22 32760001 51187 31229389 := h25593.bit (t:=89388809) rfl
  have h102375 : Residue 22 32760001 102375 26106678 := h51187.bit (t:=654946384) rfl
  have h204750 : Residue 22 32760001 204750 17671087 := h102375.sq (t:=20804597) rfl
  have h409500 : Residue 22 32760001 409500 1789600 := h204750.sq (t:=9531969) rfl
  have h819000 : Residue 22 32760001 819000 17702239 := h409500.sq (t:=97761) rfl
  have h1638000 : Residue 22 32760001 1638000 3487515 := h819000.sq (t:=9565606) rfl
  have h3276000 : Residue 22 32760001 3276000 20823957 := h1638000.sq (t:=371268) rfl
  have h6552000 : Residue 22 32760001 6552000 29781062 := h3276000.sq (t:=13236787) rfl
  have f5 : Tests 22 32760001 32760000 5 := Tests.leaf five_prime.arith (t:=6552000) rfl
    (h6552000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 22 32760001 4 234256 := h2.sq (t:=0) rfl
  have h8 : Residue 22 32760001 8 2871861 := h4.sq (t:=1675) rfl
  have h17 : Residue 22 32760001 17 15774391 := h8.bit (t:=5538671) rfl
  have h35 : Residue 22 32760001 35 11196486 := h17.bit (t:=167102896) rfl
  have h71 : Residue 22 32760001 71 25913851 := h35.bit (t:=84186461) rfl
  have h142 : Residue 22 32760001 142 3631799 := h71.sq (t:=20498402) rfl
  have h285 : Residue 22 32760001 285 29343094 := h142.bit (t:=8857728) rfl
  have h571 : Residue 22 32760001 571 1745754 := h285.bit (t:=578216638) rfl
  have h1142 : Residue 22 32760001 1142 26895487 := h571.sq (t:=93029) rfl
  have h2285 : Residue 22 32760001 2285 6219990 := h1142.bit (t:=485777728) rfl
  have h4570 : Residue 22 32760001 4570 24819140 := h2285.sq (t:=1180960) rfl
  have h9140 : Residue 22 32760001 9140 4496496 := h4570.sq (t:=18803104) rfl
  have h18281 : Residue 22 32760001 18281 29738622 := h9140.bit (t:=13577730) rfl
  have h36562 : Residue 22 32760001 36562 25742987 := h18281.sq (t:=26995897) rfl
  have h73125 : Residue 22 32760001 73125 32050176 := h36562.bit (t:=445037542) rfl
  have h146250 : Residue 22 32760001 146250 2715245 := h73125.sq (t:=31355731) rfl
  have h292500 : Residue 22 32760001 292500 15464978 := h146250.sq (t:=225047) rfl
  have h585000 : Residue 22 32760001 585000 10639949 := h292500.sq (t:=7300535) rfl
  have h1170000 : Residue 22 32760001 1170000 8586908 := h585000.sq (t:=3455693) rfl
  have h2340000 : Residue 22 32760001 2340000 23629702 := h1170000.sq (t:=2250762) rfl
  have h4680000 : Residue 22 32760001 4680000 16404763 := h2340000.sq (t:=17044041) rfl
  have f7 : Tests 22 32760001 32760000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=4680000) rfl
    (h4680000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 22 32760001 9 30420941 := h4.bit (t:=36851) rfl
  have h19 : Residue 22 32760001 19 1725011 := h9.bit (t:=621475571) rfl
  have h38 : Residue 22 32760001 38 6539289 := h19.sq (t:=90832) rfl
  have h76 : Residue 22 32760001 76 16120201 := h38.sq (t:=1305320) rfl
  have h153 : Residue 22 32760001 153 10979079 := h76.bit (t:=174509743) rfl
  have h307 : Residue 22 32760001 307 15112469 := h153.bit (t:=80948833) rfl
  have h615 : Residue 22 32760001 615 697892 := h307.bit (t:=153373250) rfl
  have h1230 : Residue 22 32760001 1230 10308797 := h615.sq (t:=14867) rfl
  have h2460 : Residue 22 32760001 2460 14503275 := h1230.sq (t:=3243934) rfl
  have h4921 : Residue 22 32760001 4921 3586438 := h2460.bit (t:=141257312) rfl
  have h9843 : Residue 22 32760001 9843 14774723 := h4921.bit (t:=8637845) rfl
  have h19687 : Residue 22 32760001 19687 593608 := h9843.bit (t:=146594430) rfl
  have h39375 : Residue 22 32760001 39375 19991974 := h19687.bit (t:=236634) rfl
  have h78750 : Residue 22 32760001 78750 1576462 := h39375.sq (t:=12200214) rfl
  have h157500 : Residue 22 32760001 157500 26001583 := h78750.sq (t:=75861) rfl
  have h315000 : Residue 22 32760001 315000 25548457 := h157500.sq (t:=20637432) rfl
  have h630000 : Residue 22 32760001 630000 29076441 := h315000.sq (t:=19924408) rfl
  have h1260000 : Residue 22 32760001 1260000 11539418 := h630000.sq (t:=25807063) rfl
  have h2520000 : Residue 22 32760001 2520000 394067 := h1260000.sq (t:=4064657) rfl
  have f13 : Tests 22 32760001 32760000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=2520000) rfl
    (h2520000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h32760000 (((f2.pair (f2.pair f2)).pair ((f2.pair f2).pair (f2.pair f3))).pair ((f3.pair (f5.pair f5)).pair ((f5.pair f5).pair (f7.pair f13))))

theorem prime_32760001 : Prime 32760001 := lucas (a:=22) (k:=32760000) (by decide) rfl ord_22_32760001_32760000

theorem test_22_32760001 : Case 720719999 Allowed 32760001 22 1 := by
  have h0 := Residue.one 23 1073217665520001
  have h1 : Residue 23 1073217665520001 1 23 := h0.bit (t:=0) rfl
  have h3 : Residue 23 1073217665520001 3 12167 := h1.bit (t:=0) rfl
  have h6 : Residue 23 1073217665520001 6 148035889 := h3.sq (t:=0) rfl
  have h12 : Residue 23 1073217665520001 12 450271121620301 := h6.sq (t:=20) rfl
  have h24 : Residue 23 1073217665520001 24 371389991939202 := h12.sq (t:=188912360911399) rfl
  have h48 : Residue 23 1073217665520001 48 494354454546855 := h24.sq (t:=128520551369949) rfl
  have h97 : Residue 23 1073217665520001 97 1062795777350377 := h48.bit (t:=5237414268683198) rfl
  have h195 : Residue 23 1073217665520001 195 896904359741727 := h97.bit (t:=24206927182427240) rfl
  have h390 : Residue 23 1073217665520001 390 70658541910750 := h195.sq (t:=749556642951779) rfl
  have h780 : Residue 23 1073217665520001 780 162287702107829 := h390.sq (t:=4652019534671) rfl
  have h1561 : Residue 23 1073217665520001 1561 532797242816821 := h780.bit (t:=564431502887722) rfl
  have h3123 : Residue 23 1073217665520001 3123 552053570804258 := h1561.bit (t:=6083646360554685) rfl
  have h6246 : Residue 23 1073217665520001 6246 287141904539947 := h3123.sq (t:=283971420550617) rfl
  have h12493 : Residue 23 1073217665520001 12493 414635391405360 := h6246.bit (t:=1766986276699247) rfl
  have h24987 : Residue 23 1073217665520001 24987 598506041243483 := h12493.bit (t:=3684450793697317) rfl
  have h49975 : Residue 23 1073217665520001 49975 223947078491200 := h24987.bit (t:=7676744743408447) rfl
  have h99951 : Residue 23 1073217665520001 99951 708941761276145 := h49975.bit (t:=1074807840243855) rfl
  have h199902 : Residue 23 1073217665520001 199902 497133981171344 := h99951.sq (t:=468309865769681) rfl
  have h399804 : Residue 23 1073217665520001 399804 601000343792984 := h199902.sq (t:=230281519933352) rfl
  have h799609 : Residue 23 1073217665520001 799609 157610452181869 := h399804.bit (t:=7740864478296019) rfl
  have h1599218 : Residue 23 1073217665520001 1599218 636795378003574 := h799609.sq (t:=23146334089587) rfl
  have h3198437 : Residue 23 1073217665520001 3198437 134140129447365 := h1599218.bit (t:=8690401238182583) rfl
  have h6396875 : Residue 23 1073217665520001 6396875 752646061731397 := h3198437.bit (t:=385618148902778) rfl
  have h12793751 : Residue 23 1073217665520001 12793751 212593516676830 := h6396875.bit (t:=12140081724430177) rfl
  have h25587502 : Residue 23 1073217665520001 25587502 335692798541555 := h12793751.sq (t:=42112615907345) rfl
  have h51175004 : Residue 23 1073217665520001 51175004 668785468033301 := h25587502.sq (t:=105001677304724) rfl
  have h102350009 : Residue 23 1073217665520001 102350009 208830555205190 := h51175004.bit (t:=9585475884636633) rfl
  have h204700018 : Residue 23 1073217665520001 204700018 97115845731934 := h102350009.sq (t:=40635000884166) rfl
  have h409400036 : Residue 23 1073217665520001 409400036 21139675148029 := h204700018.sq (t:=8788047192327) rfl
  have h818800073 : Residue 23 1073217665520001 818800073 1065130628722145 := h409400036.bit (t:=9577157769198) rfl
  have h1637600147 : Residue 23 1073217665520001 1637600147 600287063473907 := h818800073.bit (t:=24313404197389668) rfl
  have h3275200295 : Residue 23 1073217665520001 3275200295 740586549952853 := h1637600147.bit (t:=7722501327994074) rfl
  have h6550400590 : Residue 23 1073217665520001 6550400590 1064927533315432 := h3275200295.sq (t:=511050512484177) rfl
  have h13100801181 : Residue 23 1073217665520001 13100801181 142994170122661 := h6550400590.bit (t:=24304133090529691) rfl
  have h26201602362 : Residue 23 1073217665520001 26201602362 370748757063420 := h13100801181.sq (t:=19052363137501) rfl
  have h52403204724 : Residue 23 1073217665520001 52403204724 321839586261095 := h26201602362.sq (t:=128077132235305) rfl
  have h104806409449 : Residue 23 1073217665520001 104806409449 666431186310275 := h52403204724.bit (t:=2219826061467300) rfl
  have h209612818898 : Residue 23 1073217665520001 209612818898 667185212932564 := h104806409449.sq (t:=413830800923061) rfl
  have h419225637796 : Residue 23 1073217665520001 419225637796 1062139740227141 := h209612818898.sq (t:=414767779786955) rfl
  have h838451275593 : Residue 23 1073217665520001 838451275593 809529490273832 := h419225637796.bit (t:=24177051750385431) rfl
  have h1676902551187 : Residue 23 1073217665520001 1676902551187 699730664892990 := h838451275593.bit (t:=14044470552044162) rfl
  have h3353805102375 : Residue 23 1073217665520001 3353805102375 725657203778277 := h1676902551187.bit (t:=10493052285484023) rfl
  have h6707610204750 : Residue 23 1073217665520001 6707610204750 396738544706913 := h3353805102375.sq (t:=490653848061816) rfl
  have h13415220409500 : Residue 23 1073217665520001 13415220409500 1036640515870744 := h6707610204750.sq (t:=146663140118825) rfl
  have h26830440819000 : Residue 23 1073217665520001 26830440819000 876982543082657 := h13415220409500.sq (t:=1001309979950879) rfl
  have h53660881638000 : Residue 23 1073217665520001 53660881638000 777056890710227 := h26830440819000.sq (t:=716628514029422) rfl
  have h107321763276000 : Residue 23 1073217665520001 107321763276000 1073217665520000 := h53660881638000.sq (t:=562623436791529) rfl
  have h214643526552000 : Residue 23 1073217665520001 214643526552000 1 := h107321763276000.sq (t:=1073217665519999) rfl
  exact early_square (a:=32760000) (i:=214643526552000) (q:=23) (m:=1073217665520001) (by decide) rfl (by decide) rfl rfl h214643526552000

theorem node_22_32760000_1 : Node 720719999 26847 Allowed 22 32760000 1 :=
  leaf (major (b:=1) prime_32760001 rfl test_22_32760001)
theorem node_22_2520000_13 : Node 720719999 26847 Allowed 22 2520000 13 :=
  fork (r:=13) (m:=1) (a:=22) (b:=2520000) Spectrum.Records.prime_13 node_286_2520000_1 node_22_32760000_1
theorem ord_29_27720001_27720000 : Order 29 27720001 27720000 := by
  have h0 := Residue.one 29 27720001
  have h1 : Residue 29 27720001 1 29 := h0.bit (t:=0) rfl
  have h3 : Residue 29 27720001 3 24389 := h1.bit (t:=0) rfl
  have h6 : Residue 29 27720001 6 12703300 := h3.sq (t:=21) rfl
  have h13 : Residue 29 27720001 13 7384570 := h6.bit (t:=168825430) rfl
  have h26 : Residue 29 27720001 26 7037661 := h13.sq (t:=1967239) rfl
  have h52 : Residue 29 27720001 52 16004173 := h26.sq (t:=1786748) rfl
  have h105 : Residue 29 27720001 105 14883163 := h52.bit (t:=267960778) rfl
  have h211 : Residue 29 27720001 211 3795580 := h105.bit (t:=231736921) rfl
  have h422 : Residue 29 27720001 422 10376688 := h211.sq (t:=519712) rfl
  have h845 : Residue 29 27720001 845 20783291 := h422.bit (t:=112647685) rfl
  have h1691 : Residue 29 27720001 1691 7959060 := h845.bit (t:=451890689) rfl
  have h3383 : Residue 29 27720001 3383 24552670 := h1691.bit (t:=66271730) rfl
  have h6767 : Residue 29 27720001 6767 19908047 := h3383.bit (t:=630670053) rfl
  have h13535 : Residue 29 27720001 13535 7280773 := h6767.bit (t:=414631288) rfl
  have h27070 : Residue 29 27720001 27070 4565204 := h13535.sq (t:=1912325) rfl
  have h54140 : Residue 29 27720001 54140 26569774 := h27070.sq (t:=751842) rfl
  have h108281 : Residue 29 27720001 108281 930227 := h54140.bit (t:=738550977) rfl
  have h216562 : Residue 29 27720001 216562 14720313 := h108281.sq (t:=31216) rfl
  have h433125 : Residue 29 27720001 433125 26267718 := h216562.bit (t:=226693383) rfl
  have h866250 : Residue 29 27720001 866250 21916003 := h433125.sq (t:=24891521) rfl
  have h1732500 : Residue 29 27720001 1732500 21928767 := h866250.sq (t:=17327242) rfl
  have h3465000 : Residue 29 27720001 3465000 17472858 := h1732500.sq (t:=17347431) rfl
  have h6930000 : Residue 29 27720001 6930000 21474429 := h3465000.sq (t:=11013735) rfl
  have h13860000 : Residue 29 27720001 13860000 27720000 := h6930000.sq (t:=16636041) rfl
  have h27720000 : Residue 29 27720001 27720000 1 := h13860000.sq (t:=27719999) rfl
  have f2 : Tests 29 27720001 27720000 2 := Tests.leaf primeTwo.arith (t:=13860000) rfl
    (h13860000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 29 27720001 2 841 := h1.sq (t:=0) rfl
  have h4 : Residue 29 27720001 4 707281 := h2.sq (t:=0) rfl
  have h8 : Residue 29 27720001 8 11274915 := h4.sq (t:=18046) rfl
  have h17 : Residue 29 27720001 17 18905752 := h8.bit (t:=132993773) rfl
  have h35 : Residue 29 27720001 35 907584 := h17.bit (t:=373932032) rfl
  have h70 : Residue 29 27720001 70 8887341 := h35.sq (t:=29715) rfl
  have h140 : Residue 29 27720001 140 13600901 := h70.sq (t:=2849380) rfl
  have h281 : Residue 29 27720001 281 5935875 := h140.bit (t:=193526354) rfl
  have h563 : Residue 29 27720001 563 20991520 := h281.bit (t:=36861605) rfl
  have h1127 : Residue 29 27720001 1127 25050512 := h563.bit (t:=460991088) rfl
  have h2255 : Residue 29 27720001 2255 18777280 := h1127.bit (t:=656504896) rfl
  have h4511 : Residue 29 27720001 4511 16206331 := h2255.bit (t:=368867269) rfl
  have h9023 : Residue 29 27720001 9023 22512200 := h4511.bit (t:=274773069) rfl
  have h18046 : Residue 29 27720001 18046 25437204 := h9023.sq (t:=18282796) rfl
  have h36093 : Residue 29 27720001 36093 22461269 := h18046.bit (t:=676929595) rfl
  have h72187 : Residue 29 27720001 72187 19255671 := h36093.bit (t:=527804798) rfl
  have h144375 : Residue 29 27720001 144375 1124943 := h72187.bit (t:=387902046) rfl
  have h288750 : Residue 29 27720001 288750 23267597 := h144375.sq (t:=45652) rfl
  have h577500 : Residue 29 27720001 577500 25824069 := h288750.sq (t:=19530340) rfl
  have h1155000 : Residue 29 27720001 1155000 22458951 := h577500.sq (t:=24057810) rfl
  have h2310000 : Residue 29 27720001 2310000 4343992 := h1155000.sq (t:=18196409) rfl
  have h4620000 : Residue 29 27720001 4620000 14415319 := h2310000.sq (t:=680745) rfl
  have h9240000 : Residue 29 27720001 9240000 14415318 := h4620000.sq (t:=7496443) rfl
  have f3 : Tests 29 27720001 27720000 3 := Tests.leaf primeThree.arith (t:=9240000) rfl
    (h9240000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 29 27720001 5 20511149 := h2.bit (t:=0) rfl
  have h10 : Residue 29 27720001 10 1963173 := h5.sq (t:=15177028) rfl
  have h21 : Residue 29 27720001 21 21937929 := h10.bit (t:=4032012) rfl
  have h42 : Residue 29 27720001 42 11847111 := h21.sq (t:=17361930) rfl
  have h84 : Residue 29 27720001 84 23263045 := h42.sq (t:=5063276) rfl
  have h169 : Residue 29 27720001 169 3050426 := h84.bit (t:=566158299) rfl
  have h338 : Residue 29 27720001 338 21125795 := h169.sq (t:=335681) rfl
  have h676 : Residue 29 27720001 676 18801766 := h338.sq (t:=16100259) rfl
  have h1353 : Residue 29 27720001 1353 12334005 := h676.bit (t:=369829919) rfl
  have h2707 : Residue 29 27720001 2707 9548397 := h1353.bit (t:=159152328) rfl
  have h5414 : Residue 29 27720001 5414 25820581 := h2707.sq (t:=3289028) rfl
  have h10828 : Residue 29 27720001 10828 10486249 := h5414.sq (t:=24051312) rfl
  have h21656 : Residue 29 27720001 21656 27203140 := h10828.sq (t:=3966861) rfl
  have h43312 : Residue 29 27720001 43312 7643684 := h21656.sq (t:=26695916) rfl
  have h86625 : Residue 29 27720001 86625 4940044 := h43312.bit (t:=61123780) rfl
  have h173250 : Residue 29 27720001 173250 11121560 := h86625.sq (t:=880376) rfl
  have h346500 : Residue 29 27720001 346500 13011512 := h173250.sq (t:=4462088) rfl
  have h693000 : Residue 29 27720001 693000 9658661 := h346500.sq (t:=6107483) rfl
  have h1386000 : Residue 29 27720001 1386000 9347491 := h693000.sq (t:=3365430) rfl
  have h2772000 : Residue 29 27720001 2772000 10403004 := h1386000.sq (t:=3152077) rfl
  have h5544000 : Residue 29 27720001 5544000 4719886 := h2772000.sq (t:=3904130) rfl
  have f5 : Tests 29 27720001 27720000 5 := Tests.leaf five_prime.arith (t:=5544000) rfl
    (h5544000.miss (by decide) (by decide) (by decide))
  have h7 : Residue 29 27720001 7 8035687 := h3.bit (t:=622) rfl
  have h15 : Residue 29 27720001 15 1143146 := h7.bit (t:=67553955) rfl
  have h30 : Residue 29 27720001 30 6490174 := h15.sq (t:=47142) rfl
  have h60 : Residue 29 27720001 60 15230711 := h30.sq (t:=1519565) rfl
  have h120 : Residue 29 27720001 120 6397031 := h60.sq (t:=8368490) rfl
  have h241 : Residue 29 27720001 241 13622249 := h120.bit (t:=42811620) rfl
  have h483 : Residue 29 27720001 483 18307680 := h241.bit (t:=194134349) rfl
  have h966 : Residue 29 27720001 966 21691090 := h483.sq (t:=12091310) rfl
  have h1933 : Residue 29 27720001 1933 18865547 := h966.bit (t:=492229353) rfl
  have h3867 : Residue 29 27720001 3867 8243747 := h1933.bit (t:=372343314) rfl
  have h7734 : Residue 29 27720001 7734 12228373 := h3867.sq (t:=2451636) rfl
  have h15468 : Residue 29 27720001 15468 192717 := h7734.sq (t:=5394412) rfl
  have h30937 : Residue 29 27720001 30937 22501727 := h15468.bit (t:=38854) rfl
  have h61875 : Residue 29 27720001 61875 26585431 := h30937.bit (t:=529707910) rfl
  have h123750 : Residue 29 27720001 123750 15398463 := h61875.sq (t:=25497298) rfl
  have h247500 : Residue 29 27720001 247500 15368522 := h123750.sq (t:=8553847) rfl
  have h495000 : Residue 29 27720001 495000 12143869 := h247500.sq (t:=8520615) rfl
  have h990000 : Residue 29 27720001 990000 16609048 := h495000.sq (t:=5320113) rfl
  have h1980000 : Residue 29 27720001 1980000 6794628 := h990000.sq (t:=9951676) rfl
  have h3960000 : Residue 29 27720001 3960000 992909 := h1980000.sq (t:=1665475) rfl
  have f7 : Tests 29 27720001 27720000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=3960000) rfl
    (h3960000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 29 27720001 9 22052524 := h4.bit (t:=523345) rfl
  have h19 : Residue 29 27720001 19 16176859 := h9.bit (t:=508769845) rfl
  have h38 : Residue 29 27720001 38 14505378 := h19.sq (t:=9440503) rfl
  have h76 : Residue 29 27720001 76 12172481 := h38.sq (t:=7590403) rfl
  have h153 : Residue 29 27720001 153 6954309 := h76.bit (t:=155011160) rfl
  have h307 : Residue 29 27720001 307 24641353 := h153.bit (t:=50595596) rfl
  have h615 : Residue 29 27720001 615 3053483 := h307.bit (t:=635234178) rfl
  have h1230 : Residue 29 27720001 1230 25214935 := h615.sq (t:=336354) rfl
  have h2460 : Residue 29 27720001 2460 18677973 := h1230.sq (t:=22936252) rfl
  have h4921 : Residue 29 27720001 4921 25897196 := h2460.bit (t:=364975945) rfl
  have h9843 : Residue 29 27720001 9843 8536682 := h4921.bit (t:=701633382) rfl
  have h19687 : Residue 29 27720001 19687 10904583 := h9843.bit (t:=76240013) rfl
  have h39375 : Residue 29 27720001 39375 9792065 := h19687.bit (t:=124400716) rfl
  have h78750 : Residue 29 27720001 78750 145187 := h39375.sq (t:=3459038) rfl
  have h157500 : Residue 29 27720001 157500 12064209 := h78750.sq (t:=760) rfl
  have h315000 : Residue 29 27720001 315000 26145136 := h157500.sq (t:=5250545) rfl
  have h630000 : Residue 29 27720001 630000 8118752 := h315000.sq (t:=24659744) rfl
  have h1260000 : Residue 29 27720001 1260000 18779650 := h630000.sq (t:=2377854) rfl
  have h2520000 : Residue 29 27720001 2520000 1559728 := h1260000.sq (t:=12722772) rfl
  have f11 : Tests 29 27720001 27720000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=2520000) rfl
    (h2520000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h27720000 (((f2.pair (f2.pair f2)).pair ((f2.pair f2).pair (f2.pair f3))).pair ((f3.pair (f5.pair f5)).pair ((f5.pair f5).pair (f7.pair f11))))

theorem prime_27720001 : Prime 27720001 := lucas (a:=29) (k:=27720000) (by decide) rfl ord_29_27720001_27720000

theorem test_26_27720001 : Case 720719999 Allowed 27720001 26 1 := by
  exact composite_q (nonprime (a:=3) (b:=9) (by decide) (by decide) rfl)

theorem node_26_27720000_1 : Node 720719999 26847 Allowed 26 27720000 1 :=
  leaf (major (b:=1) prime_27720001 rfl test_26_27720001)
theorem ord_2_74779_74778 : Order 2 74779 74778 := by
  have h0 := Residue.one 2 74779
  have h1 : Residue 2 74779 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 74779 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 74779 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 74779 9 512 := h4.bit (t:=0) rfl
  have h18 : Residue 2 74779 18 37807 := h9.sq (t:=3) rfl
  have h36 : Residue 2 74779 36 43443 := h18.sq (t:=19114) rfl
  have h73 : Residue 2 74779 73 43694 := h36.bit (t:=50476) rfl
  have h146 : Residue 2 74779 146 57766 := h73.sq (t:=25530) rfl
  have h292 : Residue 2 74779 292 47439 := h146.sq (t:=44623) rfl
  have h584 : Residue 2 74779 584 59495 := h292.sq (t:=30094) rfl
  have h1168 : Residue 2 74779 1168 65839 := h584.sq (t:=47334) rfl
  have h2336 : Residue 2 74779 2336 59628 := h1168.sq (t:=57967) rfl
  have h4673 : Residue 2 74779 4673 37321 := h2336.bit (t:=95093) rfl
  have h9347 : Residue 2 74779 9347 46774 := h4673.bit (t:=37252) rfl
  have h18694 : Residue 2 74779 18694 72652 := h9347.sq (t:=29256) rfl
  have h37389 : Residue 2 74779 37389 74778 := h18694.bit (t:=141170) rfl
  have h74778 : Residue 2 74779 74778 1 := h37389.sq (t:=74777) rfl
  have f2 : Tests 2 74779 74778 2 := Tests.leaf primeTwo.arith (t:=37389) rfl
    (h37389.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 74779 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 74779 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 74779 12 4096 := h6.sq (t:=0) rfl
  have h24 : Residue 2 74779 24 26720 := h12.sq (t:=224) rfl
  have h48 : Residue 2 74779 48 43287 := h24.sq (t:=9547) rfl
  have h97 : Residue 2 74779 97 53932 := h48.bit (t:=50114) rfl
  have h194 : Residue 2 74779 194 56640 := h97.sq (t:=38896) rfl
  have h389 : Residue 2 74779 389 66221 := h194.bit (t:=85801) rfl
  have h778 : Residue 2 74779 778 30723 := h389.sq (t:=58642) rfl
  have h1557 : Residue 2 74779 1557 9603 := h778.bit (t:=25245) rfl
  have h3115 : Residue 2 74779 3115 30204 := h1557.bit (t:=2466) rfl
  have h6231 : Residue 2 74779 6231 30411 := h3115.bit (t:=24399) rfl
  have h12463 : Residue 2 74779 12463 74056 := h6231.bit (t:=24734) rfl
  have h24926 : Residue 2 74779 24926 74055 := h12463.sq (t:=73339) rfl
  have f3 : Tests 2 74779 74778 3 := Tests.leaf primeThree.arith (t:=24926) rfl
    (h24926.miss (by decide) (by decide) (by decide))
  have h13 : Residue 2 74779 13 8192 := h6.bit (t:=0) rfl
  have h26 : Residue 2 74779 26 32101 := h13.sq (t:=897) rfl
  have h53 : Residue 2 74779 53 39162 := h26.bit (t:=27560) rfl
  have h106 : Residue 2 74779 106 19733 := h53.sq (t:=20509) rfl
  have h212 : Residue 2 74779 212 17036 := h106.sq (t:=5207) rfl
  have h424 : Residue 2 74779 424 7997 := h212.sq (t:=3881) rfl
  have h849 : Residue 2 74779 849 31928 := h424.bit (t:=1710) rfl
  have h1699 : Residue 2 74779 1699 19712 := h849.bit (t:=27264) rfl
  have h3399 : Residue 2 74779 3399 22520 := h1699.bit (t:=10392) rfl
  have h6798 : Residue 2 74779 6798 74001 := h3399.sq (t:=6781) rfl
  have f11 : Tests 2 74779 74778 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=6798) rfl
    (h6798.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 74779 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 74779 11 2048 := h5.bit (t:=0) rfl
  have h22 : Residue 2 74779 22 6680 := h11.sq (t:=56) rfl
  have h45 : Residue 2 74779 45 33453 := h22.bit (t:=1193) rfl
  have h90 : Residue 2 74779 90 35474 := h45.sq (t:=14965) rfl
  have h181 : Residue 2 74779 181 47328 := h90.bit (t:=33656) rfl
  have h363 : Residue 2 74779 363 18836 := h181.bit (t:=59908) rfl
  have h726 : Residue 2 74779 726 43320 := h363.sq (t:=4744) rfl
  have f103 : Tests 2 74779 74778 103 := Tests.leaf prime_103.arith (t:=726) rfl
    (h726.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h74778 ((f2.pair f3).pair (f11.pair (f11.pair f103)))

theorem prime_74779 : Prime 74779 := lucas (a:=2) (k:=74778) (by decide) rfl ord_2_74779_74778

theorem test_2_74779 : Case 720719999 Allowed 74779 2 4819 := by
  exact composite_q (nonprime (a:=3) (b:=3213) (by decide) (by decide) rfl)

theorem node_2_360360000_1 : Node 720719999 26847 Allowed 2 360360000 1 :=
  leaf (split_factor (a:=74779) (b:=4819) (major (b:=4819) prime_74779 rfl test_2_74779) (tiny (r:=4819) (by decide) (by decide)))
theorem node_2_27720000_13 : Node 720719999 26847 Allowed 2 27720000 13 :=
  fork (r:=13) (m:=1) (a:=2) (b:=27720000) Spectrum.Records.prime_13 node_26_27720000_1 node_2_360360000_1
theorem node_2_2520000_143 : Node 720719999 26847 Allowed 2 2520000 143 :=
  fork (r:=11) (m:=13) (a:=2) (b:=2520000) Spectrum.Records.prime_11 node_22_2520000_13 node_2_27720000_13
theorem node_2_360000_1001 : Node 720719999 26847 Allowed 2 360000 1001 :=
  fork (r:=7) (m:=143) (a:=2) (b:=360000) Spectrum.Records.prime_7 node_14_360000_143 node_2_2520000_143
theorem node_2_72000_5005 : Node 720719999 26847 Allowed 2 72000 5005 :=
  fork (r:=5) (m:=1001) (a:=2) (b:=72000) five_prime node_10_72000_1001 node_2_360000_1001
theorem node_2_14400_25025 : Node 720719999 26847 Allowed 2 14400 25025 :=
  fork (r:=5) (m:=5005) (a:=2) (b:=14400) five_prime node_10_14400_5005 node_2_72000_5005
theorem node_2_2880_125125 : Node 720719999 26847 Allowed 2 2880 125125 :=
  fork (r:=5) (m:=25025) (a:=2) (b:=2880) five_prime node_10_2880_25025 node_2_14400_25025
theorem node_2_576_625625 : Node 720719999 26847 Allowed 2 576 625625 :=
  fork (r:=5) (m:=125125) (a:=2) (b:=576) five_prime node_10_576_125125 node_2_2880_125125
theorem node_2_192_1876875 : Node 720719999 26847 Allowed 2 192 1876875 :=
  fork (r:=3) (m:=625625) (a:=2) (b:=192) primeThree node_6_192_625625 node_2_576_625625
theorem node_2_64_5630625 : Node 720719999 26847 Allowed 2 64 5630625 :=
  fork (r:=3) (m:=1876875) (a:=2) (b:=64) primeThree node_6_64_1876875 node_2_192_1876875
theorem node_2_32_11261250 : Node 720719999 26847 Allowed 2 32 11261250 :=
  fork (r:=2) (m:=5630625) (a:=2) (b:=32) primeTwo node_4_32_5630625 node_2_64_5630625
theorem node_2_16_22522500 : Node 720719999 26847 Allowed 2 16 22522500 :=
  fork (r:=2) (m:=11261250) (a:=2) (b:=16) primeTwo node_4_16_11261250 node_2_32_11261250
theorem node_2_8_45045000 : Node 720719999 26847 Allowed 2 8 45045000 :=
  fork (r:=2) (m:=22522500) (a:=2) (b:=8) primeTwo node_4_8_22522500 node_2_16_22522500
theorem node_2_4_90090000 : Node 720719999 26847 Allowed 2 4 90090000 :=
  fork (r:=2) (m:=45045000) (a:=2) (b:=4) primeTwo node_4_4_45045000 node_2_8_45045000
theorem node_2_2_180180000 : Node 720719999 26847 Allowed 2 2 180180000 :=
  fork (r:=2) (m:=90090000) (a:=2) (b:=2) primeTwo node_4_2_90090000 node_2_4_90090000
theorem node_2_1_360360000 : Node 720719999 26847 Allowed 2 1 360360000 :=
  fork (r:=2) (m:=180180000) (a:=2) (b:=1) primeTwo node_4_1_180180000 node_2_2_180180000
theorem node_39375_128_143 : Node 720719999 26847 Allowed 39375 128 143 :=
  prune (by decide) (by decide)
theorem node_61875_896_13 : Node 720719999 26847 Allowed 61875 896 13 :=
  prune (by decide) (by decide)
theorem node_73125_9856_1 : Node 720719999 26847 Allowed 73125 9856 1 :=
  prune (by decide) (by decide)
theorem node_5625_128128_1 : Node 720719999 26847 Allowed 5625 128128 1 :=
  leaf (split_factor (a:=17) (b:=7537) (tiny (r:=17) (by decide) (by decide)) (tiny (r:=7537) (by decide) (by decide)))
theorem node_5625_9856_13 : Node 720719999 26847 Allowed 5625 9856 13 :=
  fork (r:=13) (m:=1) (a:=5625) (b:=9856) Spectrum.Records.prime_13 node_73125_9856_1 node_5625_128128_1
theorem node_5625_896_143 : Node 720719999 26847 Allowed 5625 896 143 :=
  fork (r:=11) (m:=13) (a:=5625) (b:=896) Spectrum.Records.prime_11 node_61875_896_13 node_5625_9856_13
theorem node_5625_128_1001 : Node 720719999 26847 Allowed 5625 128 1001 :=
  fork (r:=7) (m:=143) (a:=5625) (b:=128) Spectrum.Records.prime_7 node_39375_128_143 node_5625_896_143
theorem node_86625_640_13 : Node 720719999 26847 Allowed 86625 640 13 :=
  prune (by decide) (by decide)
theorem node_102375_7040_1 : Node 720719999 26847 Allowed 102375 7040 1 :=
  prune (by decide) (by decide)
theorem node_7875_91520_1 : Node 720719999 26847 Allowed 7875 91520 1 :=
  leaf (split_factor (a:=9) (b:=10169) (tiny (r:=9) (by decide) (by decide)) (tiny (r:=10169) (by decide) (by decide)))
theorem node_7875_7040_13 : Node 720719999 26847 Allowed 7875 7040 13 :=
  fork (r:=13) (m:=1) (a:=7875) (b:=7040) Spectrum.Records.prime_13 node_102375_7040_1 node_7875_91520_1
theorem node_7875_640_143 : Node 720719999 26847 Allowed 7875 640 143 :=
  fork (r:=11) (m:=13) (a:=7875) (b:=640) Spectrum.Records.prime_11 node_86625_640_13 node_7875_7040_13
theorem node_160875_4480_1 : Node 720719999 26847 Allowed 160875 4480 1 :=
  prune (by decide) (by decide)
theorem node_12375_58240_1 : Node 720719999 26847 Allowed 12375 58240 1 :=
  leaf (split_factor (a:=139) (b:=419) (tiny (r:=139) (by decide) (by decide)) (tiny (r:=419) (by decide) (by decide)))
theorem node_12375_4480_13 : Node 720719999 26847 Allowed 12375 4480 13 :=
  fork (r:=13) (m:=1) (a:=12375) (b:=4480) Spectrum.Records.prime_13 node_160875_4480_1 node_12375_58240_1
theorem node_14625_49280_1 : Node 720719999 26847 Allowed 14625 49280 1 :=
  leaf (split_factor (a:=3) (b:=16427) (tiny (r:=3) (by decide) (by decide)) (tiny (r:=16427) (by decide) (by decide)))
theorem node_1125_640640_1 : Node 720719999 26847 Allowed 1125 640640 1 :=
  leaf (split_factor (a:=537) (b:=1193) (tiny (r:=537) (by decide) (by decide)) (tiny (r:=1193) (by decide) (by decide)))
theorem node_1125_49280_13 : Node 720719999 26847 Allowed 1125 49280 13 :=
  fork (r:=13) (m:=1) (a:=1125) (b:=49280) Spectrum.Records.prime_13 node_14625_49280_1 node_1125_640640_1
theorem node_1125_4480_143 : Node 720719999 26847 Allowed 1125 4480 143 :=
  fork (r:=11) (m:=13) (a:=1125) (b:=4480) Spectrum.Records.prime_11 node_12375_4480_13 node_1125_49280_13
theorem node_1125_640_1001 : Node 720719999 26847 Allowed 1125 640 1001 :=
  fork (r:=7) (m:=143) (a:=1125) (b:=640) Spectrum.Records.prime_7 node_7875_640_143 node_1125_4480_143
theorem node_1125_128_5005 : Node 720719999 26847 Allowed 1125 128 5005 :=
  fork (r:=5) (m:=1001) (a:=1125) (b:=128) five_prime node_5625_128_1001 node_1125_640_1001
theorem node_225225_3200_1 : Node 720719999 26847 Allowed 225225 3200 1 :=
  prune (by decide) (by decide)
theorem node_17325_41600_1 : Node 720719999 26847 Allowed 17325 41600 1 :=
  leaf (split_factor (a:=147) (b:=283) (tiny (r:=147) (by decide) (by decide)) (tiny (r:=283) (by decide) (by decide)))
theorem node_17325_3200_13 : Node 720719999 26847 Allowed 17325 3200 13 :=
  fork (r:=13) (m:=1) (a:=17325) (b:=3200) Spectrum.Records.prime_13 node_225225_3200_1 node_17325_41600_1
theorem ord_3_35201_35200 : Order 3 35201 35200 := by
  have h0 := Residue.one 3 35201
  have h1 : Residue 3 35201 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 35201 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 35201 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 35201 8 6561 := h4.sq (t:=0) rfl
  have h17 : Residue 3 35201 17 22895 := h8.bit (t:=3668) rfl
  have h34 : Residue 3 35201 34 2934 := h17.sq (t:=14891) rfl
  have h68 : Residue 3 35201 68 19312 := h34.sq (t:=244) rfl
  have h137 : Residue 3 35201 137 31448 := h68.bit (t:=31784) rfl
  have h275 : Residue 3 35201 275 13827 := h137.bit (t:=84285) rfl
  have h550 : Residue 3 35201 550 9298 := h275.sq (t:=5431) rfl
  have h1100 : Residue 3 35201 1100 34349 := h550.sq (t:=2455) rfl
  have h2200 : Residue 3 35201 2200 21884 := h1100.sq (t:=33517) rfl
  have h4400 : Residue 3 35201 4400 35052 := h2200.sq (t:=13604) rfl
  have h8800 : Residue 3 35201 8800 22201 := h4400.sq (t:=34903) rfl
  have h17600 : Residue 3 35201 17600 35200 := h8800.sq (t:=14001) rfl
  have h35200 : Residue 3 35201 35200 1 := h17600.sq (t:=35199) rfl
  have f2 : Tests 3 35201 35200 2 := Tests.leaf primeTwo.arith (t:=17600) rfl
    (h17600.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 35201 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 35201 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 35201 13 10278 := h6.bit (t:=45) rfl
  have h27 : Residue 3 35201 27 32450 := h13.bit (t:=9002) rfl
  have h55 : Residue 3 35201 55 34559 := h27.bit (t:=89741) rfl
  have h110 : Residue 3 35201 110 24953 := h55.sq (t:=33928) rfl
  have h220 : Residue 3 35201 220 16921 := h110.sq (t:=17688) rfl
  have h440 : Residue 3 35201 440 30508 := h220.sq (t:=8133) rfl
  have h880 : Residue 3 35201 880 23624 := h440.sq (t:=26440) rfl
  have h1760 : Residue 3 35201 1760 16722 := h880.sq (t:=15854) rfl
  have h3520 : Residue 3 35201 3520 23741 := h1760.sq (t:=7943) rfl
  have h7040 : Residue 3 35201 7040 31870 := h3520.sq (t:=16011) rfl
  have f5 : Tests 3 35201 35200 5 := Tests.leaf five_prime.arith (t:=7040) rfl
    (h7040.miss (by decide) (by decide) (by decide))
  have h12 : Residue 3 35201 12 3426 := h6.sq (t:=15) rfl
  have h25 : Residue 3 35201 25 11428 := h12.bit (t:=1000) rfl
  have h50 : Residue 3 35201 50 3474 := h25.sq (t:=3710) rfl
  have h100 : Residue 3 35201 100 29934 := h50.sq (t:=342) rfl
  have h200 : Residue 3 35201 200 2901 := h100.sq (t:=25455) rfl
  have h400 : Residue 3 35201 400 2762 := h200.sq (t:=239) rfl
  have h800 : Residue 3 35201 800 25228 := h400.sq (t:=216) rfl
  have h1600 : Residue 3 35201 1600 17904 := h800.sq (t:=18080) rfl
  have h3200 : Residue 3 35201 3200 12910 := h1600.sq (t:=9106) rfl
  have f11 : Tests 3 35201 35200 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=3200) rfl
    (h3200.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h35200 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair f2).pair (f5.pair (f5.pair f11))))

theorem prime_35201 : Prime 35201 := lucas (a:=3) (k:=35200) (by decide) rfl ord_3_35201_35200

theorem test_20475_35201 : Case 720719999 Allowed 35201 20475 1 := by
  exact lower_tail (by decide)

theorem node_20475_35200_1 : Node 720719999 26847 Allowed 20475 35200 1 :=
  leaf (major (b:=1) prime_35201 rfl test_20475_35201)
theorem node_1575_457600_1 : Node 720719999 26847 Allowed 1575 457600 1 :=
  leaf (split_factor (a:=41) (b:=11161) (tiny (r:=41) (by decide) (by decide)) (tiny (r:=11161) (by decide) (by decide)))
theorem node_1575_35200_13 : Node 720719999 26847 Allowed 1575 35200 13 :=
  fork (r:=13) (m:=1) (a:=1575) (b:=35200) Spectrum.Records.prime_13 node_20475_35200_1 node_1575_457600_1
theorem node_1575_3200_143 : Node 720719999 26847 Allowed 1575 3200 143 :=
  fork (r:=11) (m:=13) (a:=1575) (b:=3200) Spectrum.Records.prime_11 node_17325_3200_13 node_1575_35200_13
theorem node_32175_22400_1 : Node 720719999 26847 Allowed 32175 22400 1 :=
  prune (by decide) (by decide)
theorem node_2475_291200_1 : Node 720719999 26847 Allowed 2475 291200 1 :=
  leaf (split_factor (a:=339) (b:=859) (tiny (r:=339) (by decide) (by decide)) (tiny (r:=859) (by decide) (by decide)))
theorem node_2475_22400_13 : Node 720719999 26847 Allowed 2475 22400 13 :=
  fork (r:=13) (m:=1) (a:=2475) (b:=22400) Spectrum.Records.prime_13 node_32175_22400_1 node_2475_291200_1
theorem node_2925_246400_1 : Node 720719999 26847 Allowed 2925 246400 1 :=
  leaf (split_factor (a:=79) (b:=3119) (tiny (r:=79) (by decide) (by decide)) (tiny (r:=3119) (by decide) (by decide)))
theorem ord_2_941_940 : Order 2 941 940 := by
  have h0 := Residue.one 2 941
  have h1 : Residue 2 941 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 941 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 941 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 941 14 387 := h7.sq (t:=17) rfl
  have h29 : Residue 2 941 29 300 := h14.bit (t:=318) rfl
  have h58 : Residue 2 941 58 605 := h29.sq (t:=95) rfl
  have h117 : Residue 2 941 117 893 := h58.bit (t:=777) rfl
  have h235 : Residue 2 941 235 844 := h117.bit (t:=1694) rfl
  have h470 : Residue 2 941 470 940 := h235.sq (t:=756) rfl
  have h940 : Residue 2 941 940 1 := h470.sq (t:=939) rfl
  have f2 : Tests 2 941 940 2 := Tests.leaf primeTwo.arith (t:=470) rfl
    (h470.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 941 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 941 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 941 11 166 := h5.bit (t:=2) rfl
  have h23 : Residue 2 941 23 534 := h11.bit (t:=58) rfl
  have h47 : Residue 2 941 47 66 := h23.bit (t:=606) rfl
  have h94 : Residue 2 941 94 592 := h47.sq (t:=4) rfl
  have h188 : Residue 2 941 188 412 := h94.sq (t:=372) rfl
  have f5 : Tests 2 941 940 5 := Tests.leaf five_prime.arith (t:=188) rfl
    (h188.miss (by decide) (by decide) (by decide))
  have h10 : Residue 2 941 10 83 := h5.sq (t:=1) rfl
  have h20 : Residue 2 941 20 302 := h10.sq (t:=7) rfl
  have f47 : Tests 2 941 940 47 := Tests.leaf prime_47.arith (t:=20) rfl
    (h20.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h940 ((f2.pair f2).pair (f5.pair f47))

theorem prime_941 : Prime 941 := lucas (a:=2) (k:=940) (by decide) rfl ord_2_941_940

theorem ord_2_86573_86572 : Order 2 86573 86572 := by
  have h0 := Residue.one 2 86573
  have h1 : Residue 2 86573 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 86573 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 86573 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 86573 10 1024 := h5.sq (t:=0) rfl
  have h21 : Residue 2 86573 21 19400 := h10.bit (t:=24) rfl
  have h42 : Residue 2 86573 42 27169 := h21.sq (t:=4347) rfl
  have h84 : Residue 2 86573 84 33163 := h42.sq (t:=8526) rfl
  have h169 : Residue 2 86573 169 8927 := h84.bit (t:=25407) rfl
  have h338 : Residue 2 86573 338 44169 := h169.sq (t:=920) rfl
  have h676 : Residue 2 86573 676 64579 := h338.sq (t:=22534) rfl
  have h1352 : Residue 2 86573 1352 52685 := h676.sq (t:=48172) rfl
  have h2705 : Residue 2 86573 2705 11398 := h1352.bit (t:=64124) rfl
  have h5410 : Residue 2 86573 5410 54904 := h2705.sq (t:=1500) rfl
  have h10821 : Residue 2 86573 10821 41285 := h5410.bit (t:=69639) rfl
  have h21643 : Residue 2 86573 21643 4002 := h10821.bit (t:=39376) rfl
  have h43286 : Residue 2 86573 43286 86572 := h21643.sq (t:=184) rfl
  have h86572 : Residue 2 86573 86572 1 := h43286.sq (t:=86571) rfl
  have f2 : Tests 2 86573 86572 2 := Tests.leaf primeTwo.arith (t:=43286) rfl
    (h43286.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 86573 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 86573 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 86573 14 16384 := h7.sq (t:=0) rfl
  have h29 : Residue 2 86573 29 31739 := h14.bit (t:=6201) rfl
  have h58 : Residue 2 86573 58 693 := h29.sq (t:=11636) rfl
  have h117 : Residue 2 86573 117 8195 := h58.bit (t:=11) rfl
  have h235 : Residue 2 86573 235 41327 := h117.bit (t:=1551) rfl
  have h470 : Residue 2 86573 470 8785 := h235.sq (t:=19728) rfl
  have h941 : Residue 2 86573 941 79364 := h470.bit (t:=1782) rfl
  have h1882 : Residue 2 86573 1882 25881 := h941.sq (t:=72755) rfl
  have h3764 : Residue 2 86573 3764 10860 := h1882.sq (t:=7737) rfl
  have f23 : Tests 2 86573 86572 23 := Tests.leaf Spectrum.Records.prime_23.arith (t:=3764) rfl
    (h3764.miss (by decide) (by decide) (by decide))
  have h11 : Residue 2 86573 11 2048 := h5.bit (t:=0) rfl
  have h23 : Residue 2 86573 23 77600 := h11.bit (t:=96) rfl
  have h46 : Residue 2 86573 46 1839 := h23.sq (t:=69557) rfl
  have h92 : Residue 2 86573 92 5574 := h46.sq (t:=39) rfl
  have f941 : Tests 2 86573 86572 941 := Tests.leaf prime_941.arith (t:=92) rfl
    (h92.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h86572 ((f2.pair f2).pair (f23.pair f941))

theorem prime_86573 : Prime 86573 := lucas (a:=2) (k:=86572) (by decide) rfl ord_2_86573_86572

theorem test_225_86573 : Case 720719999 Allowed 86573 225 37 := by
  exact composite_q (nonprime (a:=2) (b:=4163) (by decide) (by decide) rfl)

theorem node_225_3203200_1 : Node 720719999 26847 Allowed 225 3203200 1 :=
  leaf (split_factor (a:=86573) (b:=37) (major (b:=37) prime_86573 rfl test_225_86573) (tiny (r:=37) (by decide) (by decide)))
theorem node_225_246400_13 : Node 720719999 26847 Allowed 225 246400 13 :=
  fork (r:=13) (m:=1) (a:=225) (b:=246400) Spectrum.Records.prime_13 node_2925_246400_1 node_225_3203200_1
theorem node_225_22400_143 : Node 720719999 26847 Allowed 225 22400 143 :=
  fork (r:=11) (m:=13) (a:=225) (b:=22400) Spectrum.Records.prime_11 node_2475_22400_13 node_225_246400_13
theorem node_225_3200_1001 : Node 720719999 26847 Allowed 225 3200 1001 :=
  fork (r:=7) (m:=143) (a:=225) (b:=3200) Spectrum.Records.prime_7 node_1575_3200_143 node_225_22400_143
theorem node_225_640_5005 : Node 720719999 26847 Allowed 225 640 5005 :=
  fork (r:=5) (m:=1001) (a:=225) (b:=640) five_prime node_1125_640_1001 node_225_3200_1001
theorem node_225_128_25025 : Node 720719999 26847 Allowed 225 128 25025 :=
  fork (r:=5) (m:=5005) (a:=225) (b:=128) five_prime node_1125_128_5005 node_225_640_5005
theorem node_45045_16000_1 : Node 720719999 26847 Allowed 45045 16000 1 :=
  prune (by decide) (by decide)
theorem ord_3_208001_208000 : Order 3 208001 208000 := by
  have h0 := Residue.one 3 208001
  have h1 : Residue 3 208001 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 208001 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 208001 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 208001 12 115439 := h6.sq (t:=2) rfl
  have h25 : Residue 3 208001 25 71960 := h12.bit (t:=192203) rfl
  have h50 : Residue 3 208001 50 56705 := h25.sq (t:=24895) rfl
  have h101 : Residue 3 208001 101 116699 := h50.bit (t:=46376) rfl
  have h203 : Residue 3 208001 203 205382 := h101.bit (t:=196421) rfl
  have h406 : Residue 3 208001 406 203129 := h203.sq (t:=202795) rfl
  have h812 : Residue 3 208001 812 24270 := h406.sq (t:=198371) rfl
  have h1625 : Residue 3 208001 1625 130205 := h812.bit (t:=8495) rfl
  have h3250 : Residue 3 208001 3250 12519 := h1625.sq (t:=81506) rfl
  have h6500 : Residue 3 208001 6500 100608 := h3250.sq (t:=753) rfl
  have h13000 : Residue 3 208001 13000 17001 := h6500.sq (t:=48663) rfl
  have h26000 : Residue 3 208001 26000 120612 := h13000.sq (t:=1389) rfl
  have h52000 : Residue 3 208001 52000 80606 := h26000.sq (t:=69938) rfl
  have h104000 : Residue 3 208001 104000 208000 := h52000.sq (t:=31236) rfl
  have h208000 : Residue 3 208001 208000 1 := h104000.sq (t:=207999) rfl
  have f2 : Tests 3 208001 208000 2 := Tests.leaf primeTwo.arith (t:=104000) rfl
    (h104000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 208001 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 208001 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 208001 10 59049 := h5.sq (t:=0) rfl
  have h20 : Residue 3 208001 20 63638 := h10.sq (t:=16763) rfl
  have h40 : Residue 3 208001 40 15574 := h20.sq (t:=19470) rfl
  have h81 : Residue 3 208001 81 60930 := h40.bit (t:=3498) rfl
  have h162 : Residue 3 208001 162 63052 := h81.sq (t:=17848) rfl
  have h325 : Residue 3 208001 325 94773 := h162.bit (t:=57339) rfl
  have h650 : Residue 3 208001 650 22347 := h325.sq (t:=43182) rfl
  have h1300 : Residue 3 208001 1300 186009 := h650.sq (t:=2400) rfl
  have h2600 : Residue 3 208001 2600 45739 := h1300.sq (t:=166342) rfl
  have h5200 : Residue 3 208001 5200 190064 := h2600.sq (t:=10057) rfl
  have h10400 : Residue 3 208001 10400 166423 := h5200.sq (t:=173673) rfl
  have h20800 : Residue 3 208001 20800 33773 := h10400.sq (t:=133156) rfl
  have h41600 : Residue 3 208001 41600 146046 := h20800.sq (t:=5483) rfl
  have f5 : Tests 3 208001 208000 5 := Tests.leaf five_prime.arith (t:=41600) rfl
    (h41600.miss (by decide) (by decide) (by decide))
  have h7 : Residue 3 208001 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 208001 15 204839 := h7.bit (t:=68) rfl
  have h31 : Residue 3 208001 31 42588 := h15.bit (t:=605175) rfl
  have h62 : Residue 3 208001 62 177025 := h31.sq (t:=8719) rfl
  have h125 : Residue 3 208001 125 11889 := h62.bit (t:=451986) rfl
  have h250 : Residue 3 208001 250 115642 := h125.sq (t:=679) rfl
  have h500 : Residue 3 208001 500 63871 := h250.sq (t:=64293) rfl
  have h1000 : Residue 3 208001 1000 189029 := h500.sq (t:=19612) rfl
  have h2000 : Residue 3 208001 2000 95054 := h1000.sq (t:=171787) rfl
  have h4000 : Residue 3 208001 4000 115478 := h2000.sq (t:=43438) rfl
  have h8000 : Residue 3 208001 8000 16373 := h4000.sq (t:=64111) rfl
  have h16000 : Residue 3 208001 16000 169841 := h8000.sq (t:=1288) rfl
  have f13 : Tests 3 208001 208000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=16000) rfl
    (h16000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h208000 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f2.pair f5)).pair (f5.pair (f5.pair f13))))

theorem prime_208001 : Prime 208001 := lucas (a:=3) (k:=208000) (by decide) rfl ord_3_208001_208000

theorem test_3465_208001 : Case 720719999 Allowed 208001 3465 1 := by
  exact composite_q (nonprime (a:=2) (b:=1733) (by decide) (by decide) rfl)

theorem node_3465_208000_1 : Node 720719999 26847 Allowed 3465 208000 1 :=
  leaf (major (b:=1) prime_208001 rfl test_3465_208001)
theorem node_3465_16000_13 : Node 720719999 26847 Allowed 3465 16000 13 :=
  fork (r:=13) (m:=1) (a:=3465) (b:=16000) Spectrum.Records.prime_13 node_45045_16000_1 node_3465_208000_1
theorem node_4095_176000_1 : Node 720719999 26847 Allowed 4095 176000 1 :=
  leaf (split_factor (a:=6069) (b:=29) (tiny (r:=6069) (by decide) (by decide)) (tiny (r:=29) (by decide) (by decide)))
theorem ord_7_1609_1608 : Order 7 1609 1608 := by
  have h0 := Residue.one 7 1609
  have h1 : Residue 7 1609 1 7 := h0.bit (t:=0) rfl
  have h3 : Residue 7 1609 3 343 := h1.bit (t:=0) rfl
  have h6 : Residue 7 1609 6 192 := h3.sq (t:=73) rfl
  have h12 : Residue 7 1609 12 1466 := h6.sq (t:=22) rfl
  have h25 : Residue 7 1609 25 1551 := h12.bit (t:=9349) rfl
  have h50 : Residue 7 1609 50 146 := h25.sq (t:=1495) rfl
  have h100 : Residue 7 1609 100 399 := h50.sq (t:=13) rfl
  have h201 : Residue 7 1609 201 979 := h100.bit (t:=692) rfl
  have h402 : Residue 7 1609 402 1086 := h201.sq (t:=595) rfl
  have h804 : Residue 7 1609 804 1608 := h402.sq (t:=732) rfl
  have h1608 : Residue 7 1609 1608 1 := h804.sq (t:=1607) rfl
  have f2 : Tests 7 1609 1608 2 := Tests.leaf primeTwo.arith (t:=804) rfl
    (h804.miss (by decide) (by decide) (by decide))
  have h2 : Residue 7 1609 2 49 := h1.sq (t:=0) rfl
  have h4 : Residue 7 1609 4 792 := h2.sq (t:=1) rfl
  have h8 : Residue 7 1609 8 1363 := h4.sq (t:=389) rfl
  have h16 : Residue 7 1609 16 983 := h8.sq (t:=1154) rfl
  have h33 : Residue 7 1609 33 1396 := h16.bit (t:=4203) rfl
  have h67 : Residue 7 1609 67 610 := h33.bit (t:=8478) rfl
  have h134 : Residue 7 1609 134 421 := h67.sq (t:=231) rfl
  have h268 : Residue 7 1609 268 251 := h134.sq (t:=110) rfl
  have h536 : Residue 7 1609 536 250 := h268.sq (t:=39) rfl
  have f3 : Tests 7 1609 1608 3 := Tests.leaf primeThree.arith (t:=536) rfl
    (h536.miss (by decide) (by decide) (by decide))
  have h24 : Residue 7 1609 24 1141 := h12.sq (t:=1335) rfl
  have f67 : Tests 7 1609 1608 67 := Tests.leaf prime_67.arith (t:=24) rfl
    (h24.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1608 ((f2.pair f2).pair (f2.pair (f3.pair f67)))

theorem prime_1609 : Prime 1609 := lucas (a:=7) (k:=1608) (by decide) rfl ord_7_1609_1608

theorem ord_3_762667_762666 : Order 3 762667 762666 := by
  have h0 := Residue.one 3 762667
  have h1 : Residue 3 762667 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 762667 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 762667 5 243 := h2.bit (t:=0) rfl
  have h11 : Residue 3 762667 11 177147 := h5.bit (t:=0) rfl
  have h23 : Residue 3 762667 23 327014 := h11.bit (t:=123439) rfl
  have h46 : Residue 3 762667 46 40124 := h23.sq (t:=140216) rfl
  have h93 : Residue 3 762667 93 598684 := h46.bit (t:=6332) rfl
  have h186 : Residue 3 762667 186 311203 := h93.sq (t:=469959) rfl
  have h372 : Residue 3 762667 372 38214 := h186.sq (t:=126985) rfl
  have h744 : Residue 3 762667 744 565158 := h372.sq (t:=1914) rfl
  have h1489 : Residue 3 762667 1489 452094 := h744.bit (t:=1256394) rfl
  have h2979 : Residue 3 762667 2979 227849 := h1489.bit (t:=803977) rfl
  have h5958 : Residue 3 762667 5958 424111 := h2979.sq (t:=68070) rfl
  have h11916 : Residue 3 762667 11916 467040 := h5958.sq (t:=235843) rfl
  have h23833 : Residue 3 762667 23833 121462 := h11916.bit (t:=858014) rfl
  have h47666 : Residue 3 762667 47666 749663 := h23833.sq (t:=19343) rfl
  have h95333 : Residue 3 762667 95333 138493 := h47666.bit (t:=2210642) rfl
  have h190666 : Residue 3 762667 190666 761333 := h95333.sq (t:=25148) rfl
  have h381333 : Residue 3 762667 381333 762666 := h190666.bit (t:=2280003) rfl
  have h762666 : Residue 3 762667 762666 1 := h381333.sq (t:=762665) rfl
  have f2 : Tests 3 762667 762666 2 := Tests.leaf primeTwo.arith (t:=381333) rfl
    (h381333.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 762667 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 762667 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 762667 15 620901 := h7.bit (t:=18) rfl
  have h31 : Residue 3 762667 31 156583 := h15.bit (t:=1516460) rfl
  have h62 : Residue 3 762667 62 17173 := h31.sq (t:=32148) rfl
  have h124 : Residue 3 762667 124 522467 := h62.sq (t:=386) rfl
  have h248 : Residue 3 762667 248 281450 := h124.sq (t:=357917) rfl
  have h496 : Residue 3 762667 496 457212 := h248.sq (t:=103864) rfl
  have h993 : Residue 3 762667 993 330071 := h496.bit (t:=822283) rfl
  have h1986 : Residue 3 762667 1986 646758 := h993.sq (t:=142849) rfl
  have h3972 : Residue 3 762667 3972 517076 := h1986.sq (t:=548464) rfl
  have h7944 : Residue 3 762667 7944 182253 := h3972.sq (t:=350569) rfl
  have h15888 : Residue 3 762667 15888 482825 := h7944.sq (t:=43552) rfl
  have h31777 : Residue 3 762667 31777 404211 := h15888.bit (t:=916992) rfl
  have h63555 : Residue 3 762667 63555 380666 := h31777.bit (t:=642691) rfl
  have h127111 : Residue 3 762667 127111 383335 := h63555.bit (t:=569999) rfl
  have h254222 : Residue 3 762667 254222 383334 := h127111.sq (t:=192673) rfl
  have f3 : Tests 3 762667 762666 3 := Tests.leaf primeThree.arith (t:=254222) rfl
    (h254222.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 762667 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 762667 9 19683 := h4.bit (t:=0) rfl
  have h18 : Residue 3 762667 18 748320 := h9.sq (t:=507) rfl
  have h37 : Residue 3 762667 37 511624 := h18.bit (t:=2202728) rfl
  have h75 : Residue 3 762667 75 326246 := h37.bit (t:=1029646) rfl
  have h150 : Residue 3 762667 150 171330 := h75.sq (t:=139558) rfl
  have h301 : Residue 3 762667 301 561545 := h150.bit (t:=115465) rfl
  have h603 : Residue 3 762667 603 704948 := h301.bit (t:=1240381) rfl
  have h1206 : Residue 3 762667 1206 153505 := h603.sq (t:=651597) rfl
  have h2413 : Residue 3 762667 2413 513512 := h1206.bit (t:=92689) rfl
  have h4827 : Residue 3 762667 4827 512679 := h2413.bit (t:=1037259) rfl
  have h9654 : Residue 3 762667 9654 303497 := h4827.sq (t:=344632) rfl
  have f79 : Tests 3 762667 762666 79 := Tests.leaf Spectrum.Records.prime_79.arith (t:=9654) rfl
    (h9654.miss (by decide) (by decide) (by decide))
  have h14 : Residue 3 762667 14 206967 := h7.sq (t:=6) rfl
  have h29 : Residue 3 762667 29 441102 := h14.bit (t:=168495) rfl
  have h59 : Residue 3 762667 59 396093 := h29.bit (t:=765357) rfl
  have h118 : Residue 3 762667 118 673412 := h59.sq (t:=205711) rfl
  have h237 : Residue 3 762667 237 431963 := h118.bit (t:=1783807) rfl
  have h474 : Residue 3 762667 474 213150 := h237.sq (t:=244657) rfl
  have f1609 : Tests 3 762667 762666 1609 := Tests.leaf prime_1609.arith (t:=474) rfl
    (h474.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h762666 ((f2.pair f3).pair (f79.pair f1609))

theorem prime_762667 : Prime 762667 := lucas (a:=3) (k:=762666) (by decide) rfl ord_3_762667_762666

theorem test_315_762667 : Case 720719999 Allowed 762667 315 3 := by
  exact composite_q (nonprime (a:=2) (b:=473) (by decide) (by decide) rfl)

theorem node_315_2288000_1 : Node 720719999 26847 Allowed 315 2288000 1 :=
  leaf (split_factor (a:=762667) (b:=3) (major (b:=3) prime_762667 rfl test_315_762667) (tiny (r:=3) (by decide) (by decide)))
theorem node_315_176000_13 : Node 720719999 26847 Allowed 315 176000 13 :=
  fork (r:=13) (m:=1) (a:=315) (b:=176000) Spectrum.Records.prime_13 node_4095_176000_1 node_315_2288000_1
theorem node_315_16000_143 : Node 720719999 26847 Allowed 315 16000 143 :=
  fork (r:=11) (m:=13) (a:=315) (b:=16000) Spectrum.Records.prime_11 node_3465_16000_13 node_315_176000_13
theorem node_6435_112000_1 : Node 720719999 26847 Allowed 6435 112000 1 :=
  leaf (split_factor (a:=47) (b:=2383) (tiny (r:=47) (by decide) (by decide)) (tiny (r:=2383) (by decide) (by decide)))
theorem ord_3_1456001_1456000 : Order 3 1456001 1456000 := by
  have h0 := Residue.one 3 1456001
  have h1 : Residue 3 1456001 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 1456001 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 1456001 5 243 := h2.bit (t:=0) rfl
  have h11 : Residue 3 1456001 11 177147 := h5.bit (t:=0) rfl
  have h22 : Residue 3 1456001 22 1326057 := h11.sq (t:=21552) rfl
  have h44 : Residue 3 1456001 44 199539 := h22.sq (t:=1207710) rfl
  have h88 : Residue 3 1456001 88 9175 := h44.sq (t:=27346) rfl
  have h177 : Residue 3 1456001 177 653702 := h88.bit (t:=173) rfl
  have h355 : Residue 3 1456001 355 609933 := h177.bit (t:=880479) rfl
  have h710 : Residue 3 1456001 710 1272983 := h355.sq (t:=255506) rfl
  have h1421 : Residue 3 1456001 1421 855957 := h710.bit (t:=3338910) rfl
  have h2843 : Residue 3 1456001 2843 767942 := h1421.bit (t:=1509605) rfl
  have h5687 : Residue 3 1456001 5687 458980 := h2843.bit (t:=1215112) rfl
  have h11375 : Residue 3 1456001 11375 495143 := h5687.bit (t:=434057) rfl
  have h22750 : Residue 3 1456001 22750 774066 := h11375.sq (t:=168383) rfl
  have h45500 : Residue 3 1456001 45500 272833 := h22750.sq (t:=411523) rfl
  have h91000 : Residue 3 1456001 91000 1250765 := h45500.sq (t:=51124) rfl
  have h182000 : Residue 3 1456001 182000 1162767 := h91000.sq (t:=1074458) rfl
  have h364000 : Residue 3 1456001 364000 583700 := h182000.sq (t:=928589) rfl
  have h728000 : Residue 3 1456001 728000 1456000 := h364000.sq (t:=234000) rfl
  have h1456000 : Residue 3 1456001 1456000 1 := h728000.sq (t:=1455999) rfl
  have f2 : Tests 3 1456001 1456000 2 := Tests.leaf primeTwo.arith (t:=728000) rfl
    (h728000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 1456001 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 1456001 8 6561 := h4.sq (t:=0) rfl
  have h17 : Residue 3 1456001 17 1012075 := h8.bit (t:=88) rfl
  have h35 : Residue 3 1456001 35 218377 := h17.bit (t:=2110498) rfl
  have h71 : Residue 3 1456001 71 340128 := h35.bit (t:=98259) rfl
  have h142 : Residue 3 1456001 142 496929 := h71.sq (t:=79455) rfl
  have h284 : Residue 3 1456001 284 661441 := h142.sq (t:=169600) rfl
  have h568 : Residue 3 1456001 568 647998 := h284.sq (t:=300483) rfl
  have h1137 : Residue 3 1456001 1137 1278832 := h568.bit (t:=865180) rfl
  have h2275 : Residue 3 1456001 2275 1155009 := h1137.bit (t:=3369663) rfl
  have h4550 : Residue 3 1456001 4550 889842 := h2275.sq (t:=916239) rfl
  have h9100 : Residue 3 1456001 9100 305133 := h4550.sq (t:=543831) rfl
  have h18200 : Residue 3 1456001 18200 707743 := h9100.sq (t:=63946) rfl
  have h36400 : Residue 3 1456001 36400 866025 := h18200.sq (t:=344024) rfl
  have h72800 : Residue 3 1456001 72800 81516 := h36400.sq (t:=515109) rfl
  have h145600 : Residue 3 1456001 145600 1125693 := h72800.sq (t:=4563) rfl
  have h291200 : Residue 3 1456001 291200 851931 := h145600.sq (t:=870318) rfl
  have f5 : Tests 3 1456001 1456000 5 := Tests.leaf five_prime.arith (t:=291200) rfl
    (h291200.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 1456001 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 1456001 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 1456001 12 531441 := h6.sq (t:=0) rfl
  have h25 : Residue 3 1456001 25 859515 := h12.bit (t:=581928) rfl
  have h50 : Residue 3 1456001 50 1319832 := h25.sq (t:=507393) rfl
  have h101 : Residue 3 1456001 101 927479 := h50.bit (t:=3589193) rfl
  have h203 : Residue 3 1456001 203 769899 := h101.bit (t:=1772424) rfl
  have h406 : Residue 3 1456001 406 639097 := h203.sq (t:=407104) rfl
  have h812 : Residue 3 1456001 812 294884 := h406.sq (t:=280525) rfl
  have h1625 : Residue 3 1456001 1625 933200 := h812.bit (t:=179168) rfl
  have h3250 : Residue 3 1456001 3250 377881 := h1625.sq (t:=598119) rfl
  have h6500 : Residue 3 1456001 6500 1120089 := h3250.sq (t:=98072) rfl
  have h13000 : Residue 3 1456001 13000 1162247 := h6500.sq (t:=861674) rfl
  have h26000 : Residue 3 1456001 26000 57250 := h13000.sq (t:=927759) rfl
  have h52000 : Residue 3 1456001 52000 104249 := h26000.sq (t:=2251) rfl
  have h104000 : Residue 3 1456001 104000 262537 := h52000.sq (t:=7464) rfl
  have h208000 : Residue 3 1456001 208000 45030 := h104000.sq (t:=47339) rfl
  have f7 : Tests 3 1456001 1456000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=208000) rfl
    (h208000.miss (by decide) (by decide) (by decide))
  have h13 : Residue 3 1456001 13 138322 := h6.bit (t:=1) rfl
  have h27 : Residue 3 1456001 27 455630 := h13.bit (t:=39422) rfl
  have h54 : Residue 3 1456001 54 618319 := h27.sq (t:=142581) rfl
  have h109 : Residue 3 1456001 109 561540 := h54.bit (t:=787743) rfl
  have h218 : Residue 3 1456001 218 1035030 := h109.sq (t:=216570) rfl
  have h437 : Residue 3 1456001 437 1175380 := h218.bit (t:=2207320) rfl
  have h875 : Residue 3 1456001 875 994668 := h437.bit (t:=2846532) rfl
  have h1750 : Residue 3 1456001 1750 102716 := h875.sq (t:=679508) rfl
  have h3500 : Residue 3 1456001 3500 393410 := h1750.sq (t:=7246) rfl
  have h7000 : Residue 3 1456001 7000 1433802 := h3500.sq (t:=106298) rfl
  have h14000 : Residue 3 1456001 14000 667263 := h7000.sq (t:=1411941) rfl
  have h28000 : Residue 3 1456001 28000 629373 := h14000.sq (t:=305796) rfl
  have h56000 : Residue 3 1456001 56000 933076 := h28000.sq (t:=272053) rfl
  have h112000 : Residue 3 1456001 112000 463816 := h56000.sq (t:=597960) rfl
  have f13 : Tests 3 1456001 1456000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=112000) rfl
    (h112000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1456000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f5.pair f5)).pair (f5.pair (f7.pair f13))))

theorem prime_1456001 : Prime 1456001 := lucas (a:=3) (k:=1456000) (by decide) rfl ord_3_1456001_1456000

theorem test_495_1456001 : Case 720719999 Allowed 1456001 495 1 := by
  exact composite_q (nonprime (a:=2) (b:=248) (by decide) (by decide) rfl)

theorem node_495_1456000_1 : Node 720719999 26847 Allowed 495 1456000 1 :=
  leaf (major (b:=1) prime_1456001 rfl test_495_1456001)
theorem node_495_112000_13 : Node 720719999 26847 Allowed 495 112000 13 :=
  fork (r:=13) (m:=1) (a:=495) (b:=112000) Spectrum.Records.prime_13 node_6435_112000_1 node_495_1456000_1
theorem ord_3_136889_136888 : Order 3 136889 136888 := by
  have h0 := Residue.one 3 136889
  have h1 : Residue 3 136889 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 136889 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 136889 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 136889 8 6561 := h4.sq (t:=0) rfl
  have h16 : Residue 3 136889 16 63575 := h8.sq (t:=314) rfl
  have h33 : Residue 3 136889 33 124922 := h16.bit (t:=88577) rfl
  have h66 : Residue 3 136889 66 23195 := h33.sq (t:=114001) rfl
  have h133 : Residue 3 136889 133 102765 := h66.bit (t:=11790) rfl
  have h267 : Residue 3 136889 267 71737 := h133.bit (t:=231442) rfl
  have h534 : Residue 3 136889 534 128992 := h267.sq (t:=37593) rfl
  have h1069 : Residue 3 136889 1069 97453 := h534.bit (t:=364651) rfl
  have h2138 : Residue 3 136889 2138 2167 := h1069.sq (t:=69378) rfl
  have h4277 : Residue 3 136889 4277 124989 := h2138.bit (t:=102) rfl
  have h8555 : Residue 3 136889 8555 63433 := h4277.bit (t:=342370) rfl
  have h17111 : Residue 3 136889 17111 90669 := h8555.bit (t:=88182) rfl
  have h34222 : Residue 3 136889 34222 135555 := h17111.sq (t:=60054) rfl
  have h68444 : Residue 3 136889 68444 136888 := h34222.sq (t:=134233) rfl
  have h136888 : Residue 3 136889 136888 1 := h68444.sq (t:=136887) rfl
  have f2 : Tests 3 136889 136888 2 := Tests.leaf primeTwo.arith (t:=68444) rfl
    (h68444.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 136889 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 136889 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 136889 15 112451 := h7.bit (t:=104) rfl
  have h30 : Residue 3 136889 30 106026 := h15.sq (t:=92375) rfl
  have h60 : Residue 3 136889 60 51107 := h30.sq (t:=82121) rfl
  have h120 : Residue 3 136889 120 83329 := h60.sq (t:=19080) rfl
  have h241 : Residue 3 136889 241 83148 := h120.bit (t:=152175) rfl
  have h482 : Residue 3 136889 482 10959 := h241.sq (t:=50505) rfl
  have h964 : Residue 3 136889 964 48028 := h482.sq (t:=877) rfl
  have h1928 : Residue 3 136889 1928 109134 := h964.sq (t:=16850) rfl
  have f71 : Tests 3 136889 136888 71 := Tests.leaf Spectrum.Records.prime_71.arith (t:=1928) rfl
    (h1928.miss (by decide) (by decide) (by decide))
  have h17 : Residue 3 136889 17 53836 := h8.bit (t:=943) rfl
  have h35 : Residue 3 136889 35 29186 := h17.bit (t:=63518) rfl
  have h71 : Residue 3 136889 71 23936 := h35.bit (t:=18668) rfl
  have h142 : Residue 3 136889 142 51631 := h71.sq (t:=4185) rfl
  have h284 : Residue 3 136889 284 120664 := h142.sq (t:=19473) rfl
  have h568 : Residue 3 136889 568 13078 := h284.sq (t:=106362) rfl
  have f241 : Tests 3 136889 136888 241 := Tests.leaf prime_241.arith (t:=568) rfl
    (h568.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h136888 ((f2.pair f2).pair (f2.pair (f71.pair f241)))

theorem prime_136889 : Prime 136889 := lucas (a:=3) (k:=136888) (by decide) rfl ord_3_136889_136888

theorem test_585_136889 : Case 720719999 Allowed 136889 585 9 := by
  exact composite_q (nonprime (a:=2) (b:=2633) (by decide) (by decide) rfl)

theorem node_585_1232000_1 : Node 720719999 26847 Allowed 585 1232000 1 :=
  leaf (split_factor (a:=136889) (b:=9) (major (b:=9) prime_136889 rfl test_585_136889) (tiny (r:=9) (by decide) (by decide)))
theorem ord_3_691_690 : Order 3 691 690 := by
  have h0 := Residue.one 3 691
  have h1 : Residue 3 691 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 691 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 691 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 691 10 314 := h5.sq (t:=85) rfl
  have h21 : Residue 3 691 21 40 := h10.bit (t:=428) rfl
  have h43 : Residue 3 691 43 654 := h21.bit (t:=6) rfl
  have h86 : Residue 3 691 86 678 := h43.sq (t:=618) rfl
  have h172 : Residue 3 691 172 169 := h86.sq (t:=665) rfl
  have h345 : Residue 3 691 345 690 := h172.bit (t:=123) rfl
  have h690 : Residue 3 691 690 1 := h345.sq (t:=689) rfl
  have f2 : Tests 3 691 690 2 := Tests.leaf primeTwo.arith (t:=345) rfl
    (h345.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 691 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 691 7 114 := h3.bit (t:=3) rfl
  have h14 : Residue 3 691 14 558 := h7.sq (t:=18) rfl
  have h28 : Residue 3 691 28 414 := h14.sq (t:=450) rfl
  have h57 : Residue 3 691 57 84 := h28.bit (t:=744) rfl
  have h115 : Residue 3 691 115 438 := h57.bit (t:=30) rfl
  have h230 : Residue 3 691 230 437 := h115.sq (t:=277) rfl
  have f3 : Tests 3 691 690 3 := Tests.leaf primeThree.arith (t:=230) rfl
    (h230.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 691 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 691 8 342 := h4.sq (t:=9) rfl
  have h17 : Residue 3 691 17 555 := h8.bit (t:=507) rfl
  have h34 : Residue 3 691 34 530 := h17.sq (t:=445) rfl
  have h69 : Residue 3 691 69 371 := h34.bit (t:=1219) rfl
  have h138 : Residue 3 691 138 132 := h69.sq (t:=199) rfl
  have f5 : Tests 3 691 690 5 := Tests.leaf five_prime.arith (t:=138) rfl
    (h138.miss (by decide) (by decide) (by decide))
  have h15 : Residue 3 691 15 292 := h7.bit (t:=56) rfl
  have h30 : Residue 3 691 30 271 := h15.sq (t:=123) rfl
  have f23 : Tests 3 691 690 23 := Tests.leaf Spectrum.Records.prime_23.arith (t:=30) rfl
    (h30.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h690 ((f2.pair f3).pair (f5.pair f23))

theorem prime_691 : Prime 691 := lucas (a:=3) (k:=690) (by decide) rfl ord_3_691_690

theorem ord_5_193_192 : Order 5 193 192 := by
  have h0 := Residue.one 5 193
  have h1 : Residue 5 193 1 5 := h0.bit (t:=0) rfl
  have h3 : Residue 5 193 3 125 := h1.bit (t:=0) rfl
  have h6 : Residue 5 193 6 185 := h3.sq (t:=80) rfl
  have h12 : Residue 5 193 12 64 := h6.sq (t:=177) rfl
  have h24 : Residue 5 193 24 43 := h12.sq (t:=21) rfl
  have h48 : Residue 5 193 48 112 := h24.sq (t:=9) rfl
  have h96 : Residue 5 193 96 192 := h48.sq (t:=64) rfl
  have h192 : Residue 5 193 192 1 := h96.sq (t:=191) rfl
  have f2 : Tests 5 193 192 2 := Tests.leaf primeTwo.arith (t:=96) rfl
    (h96.miss (by decide) (by decide) (by decide))
  have h2 : Residue 5 193 2 25 := h1.sq (t:=0) rfl
  have h4 : Residue 5 193 4 46 := h2.sq (t:=3) rfl
  have h8 : Residue 5 193 8 186 := h4.sq (t:=10) rfl
  have h16 : Residue 5 193 16 49 := h8.sq (t:=179) rfl
  have h32 : Residue 5 193 32 85 := h16.sq (t:=12) rfl
  have h64 : Residue 5 193 64 84 := h32.sq (t:=37) rfl
  have f3 : Tests 5 193 192 3 := Tests.leaf primeThree.arith (t:=64) rfl
    (h64.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h192 ((f2.pair (f2.pair f2)).pair ((f2.pair f2).pair (f2.pair f3)))

theorem prime_193 : Prime 193 := lucas (a:=5) (k:=192) (by decide) rfl ord_5_193_192

theorem ord_2_1931_1930 : Order 2 1931 1930 := by
  have h0 := Residue.one 2 1931
  have h1 : Residue 2 1931 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 1931 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 1931 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 1931 15 1872 := h7.bit (t:=16) rfl
  have h30 : Residue 2 1931 30 1550 := h15.sq (t:=1814) rfl
  have h60 : Residue 2 1931 60 336 := h30.sq (t:=1244) rfl
  have h120 : Residue 2 1931 120 898 := h60.sq (t:=58) rfl
  have h241 : Residue 2 1931 241 423 := h120.bit (t:=835) rfl
  have h482 : Residue 2 1931 482 1277 := h241.sq (t:=92) rfl
  have h965 : Residue 2 1931 965 1930 := h482.bit (t:=1688) rfl
  have h1930 : Residue 2 1931 1930 1 := h965.sq (t:=1929) rfl
  have f2 : Tests 2 1931 1930 2 := Tests.leaf primeTwo.arith (t:=965) rfl
    (h965.miss (by decide) (by decide) (by decide))
  have h6 : Residue 2 1931 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 1931 12 234 := h6.sq (t:=2) rfl
  have h24 : Residue 2 1931 24 688 := h12.sq (t:=28) rfl
  have h48 : Residue 2 1931 48 249 := h24.sq (t:=245) rfl
  have h96 : Residue 2 1931 96 209 := h48.sq (t:=32) rfl
  have h193 : Residue 2 1931 193 467 := h96.bit (t:=45) rfl
  have h386 : Residue 2 1931 386 1817 := h193.sq (t:=112) rfl
  have f5 : Tests 2 1931 1930 5 := Tests.leaf five_prime.arith (t:=386) rfl
    (h386.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 1931 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 1931 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 1931 10 1024 := h5.sq (t:=0) rfl
  have f193 : Tests 2 1931 1930 193 := Tests.leaf prime_193.arith (t:=10) rfl
    (h10.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1930 (f2.pair (f5.pair f193))

theorem prime_1931 : Prime 1931 := lucas (a:=2) (k:=1930) (by decide) rfl ord_2_1931_1930

theorem ord_5_3863_3862 : Order 5 3863 3862 := by
  have h0 := Residue.one 5 3863
  have h1 : Residue 5 3863 1 5 := h0.bit (t:=0) rfl
  have h3 : Residue 5 3863 3 125 := h1.bit (t:=0) rfl
  have h7 : Residue 5 3863 7 865 := h3.bit (t:=20) rfl
  have h15 : Residue 5 3863 15 1741 := h7.bit (t:=968) rfl
  have h30 : Residue 5 3863 30 2489 := h15.sq (t:=784) rfl
  have h60 : Residue 5 3863 60 2732 := h30.sq (t:=1603) rfl
  have h120 : Residue 5 3863 120 508 := h60.sq (t:=1932) rfl
  have h241 : Residue 5 3863 241 78 := h120.bit (t:=334) rfl
  have h482 : Residue 5 3863 482 2221 := h241.sq (t:=1) rfl
  have h965 : Residue 5 3863 965 2813 := h482.bit (t:=6384) rfl
  have h1931 : Residue 5 3863 1931 3862 := h965.bit (t:=10241) rfl
  have h3862 : Residue 5 3863 3862 1 := h1931.sq (t:=3861) rfl
  have f2 : Tests 5 3863 3862 2 := Tests.leaf primeTwo.arith (t:=1931) rfl
    (h1931.miss (by decide) (by decide) (by decide))
  have h2 : Residue 5 3863 2 25 := h1.sq (t:=0) rfl
  have f1931 : Tests 5 3863 3862 1931 := Tests.leaf prime_1931.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h3862 (f2.pair f1931)

theorem prime_3863 : Prime 3863 := lucas (a:=5) (k:=3862) (by decide) rfl ord_5_3863_3862

theorem ord_2_5338667_5338666 : Order 2 5338667 5338666 := by
  have h0 := Residue.one 2 5338667
  have h1 : Residue 2 5338667 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 5338667 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 5338667 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 5338667 10 1024 := h5.sq (t:=0) rfl
  have h20 : Residue 2 5338667 20 1048576 := h10.sq (t:=0) rfl
  have h40 : Residue 2 5338667 40 2481792 := h20.sq (t:=205952) rfl
  have h81 : Residue 2 5338667 81 4021386 := h40.bit (t:=2307426) rfl
  have h162 : Residue 2 5338667 162 2297951 := h81.sq (t:=3029135) rfl
  have h325 : Residue 2 5338667 325 3668056 := h162.bit (t:=1978238) rfl
  have h651 : Residue 2 5338667 651 1574123 := h325.bit (t:=5040447) rfl
  have h1303 : Residue 2 5338667 1303 2022168 := h651.bit (t:=928270) rfl
  have h2606 : Residue 2 5338667 2606 754240 := h1303.sq (t:=765952) rfl
  have h5213 : Residue 2 5338667 5213 598828 := h2606.bit (t:=213116) rfl
  have h10427 : Residue 2 5338667 10427 4099722 := h5213.bit (t:=134338) rfl
  have h20854 : Residue 2 5338667 20854 499851 := h10427.sq (t:=3148299) rfl
  have h41708 : Residue 2 5338667 41708 1406601 := h20854.sq (t:=46800) rfl
  have h83416 : Residue 2 5338667 83416 367000 := h41708.sq (t:=370603) rfl
  have h166833 : Residue 2 5338667 166833 4879181 := h83416.bit (t:=50457) rfl
  have h333666 : Residue 2 5338667 333666 4459014 := h166833.sq (t:=4459241) rfl
  have h667333 : Residue 2 5338667 667333 672191 := h333666.bit (t:=7448603) rfl
  have h1334666 : Residue 2 5338667 1334666 2658936 := h667333.sq (t:=84635) rfl
  have h2669333 : Residue 2 5338667 2669333 5338666 := h1334666.bit (t:=2648578) rfl
  have h5338666 : Residue 2 5338667 5338666 1 := h2669333.sq (t:=5338665) rfl
  have f2 : Tests 2 5338667 5338666 2 := Tests.leaf primeTwo.arith (t:=2669333) rfl
    (h2669333.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 5338667 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 5338667 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 5338667 15 32768 := h7.bit (t:=0) rfl
  have h30 : Residue 2 5338667 30 669757 := h15.sq (t:=201) rfl
  have h60 : Residue 2 5338667 60 3621708 := h30.sq (t:=84023) rfl
  have h120 : Residue 2 5338667 120 354285 := h60.sq (t:=2456937) rfl
  have h241 : Residue 2 5338667 241 922776 := h120.bit (t:=47022) rfl
  have h482 : Residue 2 5338667 482 3498343 := h241.sq (t:=159499) rfl
  have h965 : Residue 2 5338667 965 1611026 := h482.bit (t:=4584816) rfl
  have h1931 : Residue 2 5338667 1931 2266584 := h965.bit (t:=972304) rfl
  have h3863 : Residue 2 5338667 3863 2211245 := h1931.bit (t:=1924601) rfl
  have h7726 : Residue 2 5338667 7726 4763397 := h3863.sq (t:=915884) rfl
  have f691 : Tests 2 5338667 5338666 691 := Tests.leaf prime_691.arith (t:=7726) rfl
    (h7726.miss (by decide) (by decide) (by decide))
  have h21 : Residue 2 5338667 21 2097152 := h10.bit (t:=0) rfl
  have h43 : Residue 2 5338667 43 3838335 := h21.bit (t:=1647619) rfl
  have h86 : Residue 2 5338667 86 556344 := h43.sq (t:=2759643) rfl
  have h172 : Residue 2 5338667 172 4088344 := h86.sq (t:=57976) rfl
  have h345 : Residue 2 5338667 345 3525440 := h172.bit (t:=6261696) rfl
  have h691 : Residue 2 5338667 691 1549828 := h345.bit (t:=4656116) rfl
  have h1382 : Residue 2 5338667 1382 4450278 := h691.sq (t:=449918) rfl
  have f3863 : Tests 2 5338667 5338666 3863 := Tests.leaf prime_3863.arith (t:=1382) rfl
    (h1382.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h5338666 (f2.pair (f691.pair f3863))

theorem prime_5338667 : Prime 5338667 := lucas (a:=2) (k:=5338666) (by decide) rfl ord_2_5338667_5338666

theorem test_45_5338667 : Case 720719999 Allowed 5338667 45 3 := by
  exact composite_q (nonprime (a:=2) (b:=68) (by decide) (by decide) rfl)

theorem node_45_16016000_1 : Node 720719999 26847 Allowed 45 16016000 1 :=
  leaf (split_factor (a:=5338667) (b:=3) (major (b:=3) prime_5338667 rfl test_45_5338667) (tiny (r:=3) (by decide) (by decide)))
theorem node_45_1232000_13 : Node 720719999 26847 Allowed 45 1232000 13 :=
  fork (r:=13) (m:=1) (a:=45) (b:=1232000) Spectrum.Records.prime_13 node_585_1232000_1 node_45_16016000_1
theorem node_45_112000_143 : Node 720719999 26847 Allowed 45 112000 143 :=
  fork (r:=11) (m:=13) (a:=45) (b:=112000) Spectrum.Records.prime_11 node_495_112000_13 node_45_1232000_13
theorem node_45_16000_1001 : Node 720719999 26847 Allowed 45 16000 1001 :=
  fork (r:=7) (m:=143) (a:=45) (b:=16000) Spectrum.Records.prime_7 node_315_16000_143 node_45_112000_143
theorem node_45_3200_5005 : Node 720719999 26847 Allowed 45 3200 5005 :=
  fork (r:=5) (m:=1001) (a:=45) (b:=3200) five_prime node_225_3200_1001 node_45_16000_1001
theorem node_45_640_25025 : Node 720719999 26847 Allowed 45 640 25025 :=
  fork (r:=5) (m:=5005) (a:=45) (b:=640) five_prime node_225_640_5005 node_45_3200_5005
theorem node_45_128_125125 : Node 720719999 26847 Allowed 45 128 125125 :=
  fork (r:=5) (m:=25025) (a:=45) (b:=128) five_prime node_225_128_25025 node_45_640_25025
theorem node_9009_80000_1 : Node 720719999 26847 Allowed 9009 80000 1 :=
  leaf (split_factor (a:=27) (b:=2963) (tiny (r:=27) (by decide) (by decide)) (tiny (r:=2963) (by decide) (by decide)))
theorem ord_2_139_138 : Order 2 139 138 := by
  have h0 := Residue.one 2 139
  have h1 : Residue 2 139 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 139 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 139 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 139 8 117 := h4.sq (t:=1) rfl
  have h17 : Residue 2 139 17 134 := h8.bit (t:=196) rfl
  have h34 : Residue 2 139 34 25 := h17.sq (t:=129) rfl
  have h69 : Residue 2 139 69 138 := h34.bit (t:=8) rfl
  have h138 : Residue 2 139 138 1 := h69.sq (t:=137) rfl
  have f2 : Tests 2 139 138 2 := Tests.leaf primeTwo.arith (t:=69) rfl
    (h69.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 139 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 139 11 102 := h5.bit (t:=14) rfl
  have h23 : Residue 2 139 23 97 := h11.bit (t:=149) rfl
  have h46 : Residue 2 139 46 96 := h23.sq (t:=67) rfl
  have f3 : Tests 2 139 138 3 := Tests.leaf primeThree.arith (t:=46) rfl
    (h46.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 139 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 139 6 64 := h3.sq (t:=0) rfl
  have f23 : Tests 2 139 138 23 := Tests.leaf Spectrum.Records.prime_23.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h138 (f2.pair (f3.pair f23))

theorem prime_139 : Prime 139 := lucas (a:=2) (k:=138) (by decide) rfl ord_2_139_138

theorem ord_2_346667_346666 : Order 2 346667 346666 := by
  have h0 := Residue.one 2 346667
  have h1 : Residue 2 346667 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 346667 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 346667 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 346667 10 1024 := h5.sq (t:=0) rfl
  have h21 : Residue 2 346667 21 17150 := h10.bit (t:=6) rfl
  have h42 : Residue 2 346667 42 148884 := h21.sq (t:=848) rfl
  have h84 : Residue 2 346667 84 210809 := h42.sq (t:=63941) rfl
  have h169 : Residue 2 346667 169 303500 := h84.bit (t:=256386) rfl
  have h338 : Residue 2 346667 338 54764 := h169.sq (t:=265708) rfl
  have h677 : Residue 2 346667 677 158958 := h338.bit (t:=17302) rfl
  have h1354 : Residue 2 346667 1354 128135 := h677.sq (t:=72887) rfl
  have h2708 : Residue 2 346667 2708 82438 := h1354.sq (t:=47361) rfl
  have h5416 : Residue 2 346667 5416 310643 := h2708.sq (t:=19603) rfl
  have h10833 : Residue 2 346667 10833 307990 := h5416.bit (t:=556724) rfl
  have h21666 : Residue 2 346667 21666 42224 := h10833.sq (t:=273628) rfl
  have h43333 : Residue 2 346667 43333 262257 := h21666.bit (t:=10285) rfl
  have h86666 : Residue 2 346667 86666 1249 := h43333.sq (t:=198400) rfl
  have h173333 : Residue 2 346667 173333 346666 := h86666.bit (t:=8) rfl
  have h346666 : Residue 2 346667 346666 1 := h173333.sq (t:=346665) rfl
  have f2 : Tests 2 346667 346666 2 := Tests.leaf primeTwo.arith (t:=173333) rfl
    (h173333.miss (by decide) (by decide) (by decide))
  have h11 : Residue 2 346667 11 2048 := h5.bit (t:=0) rfl
  have h23 : Residue 2 346667 23 68600 := h11.bit (t:=24) rfl
  have h46 : Residue 2 346667 46 302142 := h23.sq (t:=13574) rfl
  have h93 : Residue 2 346667 93 120771 := h46.bit (t:=526671) rfl
  have h186 : Residue 2 346667 186 313750 := h93.sq (t:=42073) rfl
  have h373 : Residue 2 346667 373 42361 := h186.bit (t:=567917) rfl
  have h747 : Residue 2 346667 747 211858 := h373.bit (t:=10352) rfl
  have h1494 : Residue 2 346667 1494 142340 := h747.sq (t:=129472) rfl
  have h2988 : Residue 2 346667 2988 69452 := h1494.sq (t:=58444) rfl
  have h5977 : Residue 2 346667 5977 111332 := h2988.bit (t:=27828) rfl
  have h11954 : Residue 2 346667 11954 82306 := h5977.sq (t:=35754) rfl
  have f29 : Tests 2 346667 346666 29 := Tests.leaf Spectrum.Records.prime_29.arith (t:=11954) rfl
    (h11954.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 346667 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 346667 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 346667 15 32768 := h7.bit (t:=0) rfl
  have h31 : Residue 2 346667 31 228250 := h15.bit (t:=6194) rfl
  have h62 : Residue 2 346667 62 252406 := h31.sq (t:=150282) rfl
  have h125 : Residue 2 346667 125 121822 := h62.bit (t:=367550) rfl
  have h251 : Residue 2 346667 251 264162 := h125.bit (t:=85618) rfl
  have h503 : Residue 2 346667 503 190293 := h251.bit (t:=402585) rfl
  have h1007 : Residue 2 346667 1007 302061 := h503.bit (t:=208911) rfl
  have h2015 : Residue 2 346667 2015 346646 := h1007.bit (t:=526388) rfl
  have h4031 : Residue 2 346667 4031 882 := h2015.bit (t:=693250) rfl
  have h8062 : Residue 2 346667 8062 84590 := h4031.sq (t:=2) rfl
  have f43 : Tests 2 346667 346666 43 := Tests.leaf prime_43.arith (t:=8062) rfl
    (h8062.miss (by decide) (by decide) (by decide))
  have h4 : Residue 2 346667 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 346667 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 346667 19 177621 := h9.bit (t:=1) rfl
  have h38 : Residue 2 346667 38 95972 := h19.sq (t:=91007) rfl
  have h77 : Residue 2 346667 77 58522 := h38.bit (t:=53138) rfl
  have h155 : Residue 2 346667 155 202382 := h77.bit (t:=19758) rfl
  have h311 : Residue 2 346667 311 229082 := h155.bit (t:=236298) rfl
  have h623 : Residue 2 346667 623 224528 := h311.bit (t:=302760) rfl
  have h1247 : Residue 2 346667 1247 321954 := h623.bit (t:=290842) rfl
  have h2494 : Residue 2 346667 2494 251782 := h1247.sq (t:=299002) rfl
  have f139 : Tests 2 346667 346666 139 := Tests.leaf prime_139.arith (t:=2494) rfl
    (h2494.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h346666 ((f2.pair f29).pair (f43.pair f139))

theorem prime_346667 : Prime 346667 := lucas (a:=2) (k:=346666) (by decide) rfl ord_2_346667_346666

theorem test_693_346667 : Case 720719999 Allowed 346667 693 3 := by
  exact composite_q (nonprime (a:=2) (b:=1040) (by decide) (by decide) rfl)

theorem node_693_1040000_1 : Node 720719999 26847 Allowed 693 1040000 1 :=
  leaf (split_factor (a:=346667) (b:=3) (major (b:=3) prime_346667 rfl test_693_346667) (tiny (r:=3) (by decide) (by decide)))
theorem node_693_80000_13 : Node 720719999 26847 Allowed 693 80000 13 :=
  fork (r:=13) (m:=1) (a:=693) (b:=80000) Spectrum.Records.prime_13 node_9009_80000_1 node_693_1040000_1
theorem ord_3_880001_880000 : Order 3 880001 880000 := by
  have h0 := Residue.one 3 880001
  have h1 : Residue 3 880001 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 880001 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 880001 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 880001 13 714322 := h6.bit (t:=1) rfl
  have h26 : Residue 3 880001 26 539849 := h13.sq (t:=579835) rfl
  have h53 : Residue 3 880001 53 794870 := h26.bit (t:=993533) rfl
  have h107 : Residue 3 880001 107 556777 := h53.bit (t:=2153923) rfl
  have h214 : Residue 3 880001 214 35456 := h107.sq (t:=352273) rfl
  have h429 : Residue 3 880001 429 579523 := h214.bit (t:=4285) rfl
  have h859 : Residue 3 880001 859 297656 := h429.bit (t:=1144931) rfl
  have h1718 : Residue 3 880001 1718 593656 := h859.sq (t:=100680) rfl
  have h3437 : Residue 3 880001 3437 737553 := h1718.bit (t:=1201455) rfl
  have h6875 : Residue 3 880001 6875 228937 := h3437.bit (t:=1854490) rfl
  have h13750 : Residue 3 880001 13750 170410 := h6875.sq (t:=59559) rfl
  have h27500 : Residue 3 880001 27500 415101 := h13750.sq (t:=32999) rfl
  have h55000 : Residue 3 880001 55000 244396 := h27500.sq (t:=195805) rfl
  have h110000 : Residue 3 880001 110000 216942 := h55000.sq (t:=67874) rfl
  have h220000 : Residue 3 880001 220000 497883 := h110000.sq (t:=53481) rfl
  have h440000 : Residue 3 880001 440000 880000 := h220000.sq (t:=281689) rfl
  have h880000 : Residue 3 880001 880000 1 := h440000.sq (t:=879999) rfl
  have f2 : Tests 3 880001 880000 2 := Tests.leaf primeTwo.arith (t:=440000) rfl
    (h440000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 880001 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 880001 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 880001 10 59049 := h5.sq (t:=0) rfl
  have h21 : Residue 3 880001 21 661317 := h10.bit (t:=11886) rfl
  have h42 : Residue 3 880001 42 797513 := h21.sq (t:=496976) rfl
  have h85 : Residue 3 880001 85 307236 := h42.bit (t:=2168271) rfl
  have h171 : Residue 3 880001 171 197291 := h85.bit (t:=321797) rfl
  have h343 : Residue 3 880001 343 363349 := h171.bit (t:=132694) rfl
  have h687 : Residue 3 880001 687 157327 := h343.bit (t:=450076) rfl
  have h1375 : Residue 3 880001 1375 870407 := h687.bit (t:=84380) rfl
  have h2750 : Residue 3 880001 2750 524732 := h1375.sq (t:=860917) rfl
  have h5500 : Residue 3 880001 5500 158934 := h2750.sq (t:=312890) rfl
  have h11000 : Residue 3 880001 11000 467652 := h5500.sq (t:=28704) rfl
  have h22000 : Residue 3 880001 22000 544584 := h11000.sq (t:=248520) rfl
  have h44000 : Residue 3 880001 44000 836044 := h22000.sq (t:=337012) rfl
  have h88000 : Residue 3 880001 88000 615654 := h44000.sq (t:=794282) rfl
  have h176000 : Residue 3 880001 176000 217001 := h88000.sq (t:=430715) rfl
  have f5 : Tests 3 880001 880000 5 := Tests.leaf five_prime.arith (t:=176000) rfl
    (h176000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 880001 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 880001 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 880001 19 660147 := h9.bit (t:=1320) rfl
  have h39 : Residue 3 880001 39 779168 := h19.bit (t:=1485659) rfl
  have h78 : Residue 3 880001 78 642336 := h39.sq (t:=689888) rfl
  have h156 : Residue 3 880001 156 28038 := h78.sq (t:=468858) rfl
  have h312 : Residue 3 880001 312 288551 := h156.sq (t:=893) rfl
  have h625 : Residue 3 880001 625 274957 := h312.bit (t:=283846) rfl
  have h1250 : Residue 3 880001 1250 465939 := h625.sq (t:=85910) rfl
  have h2500 : Residue 3 880001 2500 265018 := h1250.sq (t:=246703) rfl
  have h5000 : Residue 3 880001 5000 780513 := h2500.sq (t:=79811) rfl
  have h10000 : Residue 3 880001 10000 490897 := h5000.sq (t:=692272) rfl
  have h20000 : Residue 3 880001 20000 390769 := h10000.sq (t:=273840) rfl
  have h40000 : Residue 3 880001 40000 877839 := h20000.sq (t:=173522) rfl
  have h80000 : Residue 3 880001 80000 274239 := h40000.sq (t:=875682) rfl
  have f11 : Tests 3 880001 880000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=80000) rfl
    (h80000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h880000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f5.pair f5)).pair (f5.pair (f5.pair f11))))

theorem prime_880001 : Prime 880001 := lucas (a:=3) (k:=880000) (by decide) rfl ord_3_880001_880000

theorem test_819_880001 : Case 720719999 Allowed 880001 819 1 := by
  exact composite_q (nonprime (a:=2) (b:=410) (by decide) (by decide) rfl)

theorem node_819_880000_1 : Node 720719999 26847 Allowed 819 880000 1 :=
  leaf (major (b:=1) prime_880001 rfl test_819_880001)
theorem node_63_11440000_1 : Node 720719999 26847 Allowed 63 11440000 1 :=
  leaf (split_factor (a:=10187) (b:=1123) (tiny (r:=10187) (by decide) (by decide)) (tiny (r:=1123) (by decide) (by decide)))
theorem node_63_880000_13 : Node 720719999 26847 Allowed 63 880000 13 :=
  fork (r:=13) (m:=1) (a:=63) (b:=880000) Spectrum.Records.prime_13 node_819_880000_1 node_63_11440000_1
theorem node_63_80000_143 : Node 720719999 26847 Allowed 63 80000 143 :=
  fork (r:=11) (m:=13) (a:=63) (b:=80000) Spectrum.Records.prime_11 node_693_80000_13 node_63_880000_13
theorem node_1287_560000_1 : Node 720719999 26847 Allowed 1287 560000 1 :=
  leaf (split_factor (a:=3237) (b:=173) (tiny (r:=3237) (by decide) (by decide)) (tiny (r:=173) (by decide) (by decide)))
theorem node_99_7280000_1 : Node 720719999 26847 Allowed 99 7280000 1 :=
  leaf (split_factor (a:=369) (b:=19729) (tiny (r:=369) (by decide) (by decide)) (tiny (r:=19729) (by decide) (by decide)))
theorem node_99_560000_13 : Node 720719999 26847 Allowed 99 560000 13 :=
  fork (r:=13) (m:=1) (a:=99) (b:=560000) Spectrum.Records.prime_13 node_1287_560000_1 node_99_7280000_1
theorem ord_2_7549_7548 : Order 2 7549 7548 := by
  have h0 := Residue.one 2 7549
  have h1 : Residue 2 7549 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 7549 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 7549 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 7549 14 1286 := h7.sq (t:=2) rfl
  have h29 : Residue 2 7549 29 1130 := h14.bit (t:=438) rfl
  have h58 : Residue 2 7549 58 1119 := h29.sq (t:=169) rfl
  have h117 : Residue 2 7549 117 5603 := h58.bit (t:=331) rfl
  have h235 : Residue 2 7549 235 2185 := h117.bit (t:=8317) rfl
  have h471 : Residue 2 7549 471 6514 := h235.bit (t:=1264) rfl
  have h943 : Residue 2 7549 943 6083 := h471.bit (t:=11241) rfl
  have h1887 : Residue 2 7549 1887 2931 := h943.bit (t:=9803) rfl
  have h3774 : Residue 2 7549 3774 7548 := h1887.sq (t:=1137) rfl
  have h7548 : Residue 2 7549 7548 1 := h3774.sq (t:=7547) rfl
  have f2 : Tests 2 7549 7548 2 := Tests.leaf primeTwo.arith (t:=3774) rfl
    (h3774.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 7549 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 7549 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 7549 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 7549 19 3407 := h9.bit (t:=69) rfl
  have h39 : Residue 2 7549 39 2123 := h19.bit (t:=3075) rfl
  have h78 : Residue 2 7549 78 376 := h39.sq (t:=597) rfl
  have h157 : Residue 2 7549 157 3439 := h78.bit (t:=37) rfl
  have h314 : Residue 2 7549 314 4987 := h157.sq (t:=1566) rfl
  have h629 : Residue 2 7549 629 7526 := h314.bit (t:=6588) rfl
  have h1258 : Residue 2 7549 1258 529 := h629.sq (t:=7503) rfl
  have h2516 : Residue 2 7549 2516 528 := h1258.sq (t:=37) rfl
  have f3 : Tests 2 7549 7548 3 := Tests.leaf primeThree.arith (t:=2516) rfl
    (h2516.miss (by decide) (by decide) (by decide))
  have h6 : Residue 2 7549 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 7549 13 643 := h6.bit (t:=1) rfl
  have h27 : Residue 2 7549 27 4057 := h13.bit (t:=109) rfl
  have h55 : Residue 2 7549 55 4858 := h27.bit (t:=4360) rfl
  have h111 : Residue 2 7549 111 3980 := h55.bit (t:=6252) rfl
  have h222 : Residue 2 7549 222 2598 := h111.sq (t:=2098) rfl
  have h444 : Residue 2 7549 444 798 := h222.sq (t:=894) rfl
  have f17 : Tests 2 7549 7548 17 := Tests.leaf Spectrum.Records.prime_17.arith (t:=444) rfl
    (h444.miss (by decide) (by decide) (by decide))
  have h12 : Residue 2 7549 12 4096 := h6.sq (t:=0) rfl
  have h25 : Residue 2 7549 25 6676 := h12.bit (t:=4444) rfl
  have h51 : Residue 2 7549 51 6909 := h25.bit (t:=11807) rfl
  have h102 : Residue 2 7549 102 1954 := h51.sq (t:=6323) rfl
  have h204 : Residue 2 7549 204 5871 := h102.sq (t:=505) rfl
  have f37 : Tests 2 7549 7548 37 := Tests.leaf Spectrum.Records.prime_37.arith (t:=204) rfl
    (h204.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h7548 ((f2.pair f2).pair (f3.pair (f17.pair f37)))

theorem prime_7549 : Prime 7549 := lucas (a:=2) (k:=7548) (by decide) rfl ord_2_7549_7548

theorem ord_5_362353_362352 : Order 5 362353 362352 := by
  have h0 := Residue.one 5 362353
  have h1 : Residue 5 362353 1 5 := h0.bit (t:=0) rfl
  have h2 : Residue 5 362353 2 25 := h1.sq (t:=0) rfl
  have h5 : Residue 5 362353 5 3125 := h2.bit (t:=0) rfl
  have h11 : Residue 5 362353 11 272823 := h5.bit (t:=134) rfl
  have h22 : Residue 5 362353 22 10187 := h11.sq (t:=205414) rfl
  have h44 : Residue 5 362353 44 142011 := h22.sq (t:=286) rfl
  have h88 : Residue 5 362353 88 5553 := h44.sq (t:=55656) rfl
  have h176 : Residue 5 362353 176 35804 := h88.sq (t:=85) rfl
  have h353 : Residue 5 362353 353 332216 := h176.bit (t:=17688) rfl
  have h707 : Residue 5 362353 707 186049 := h353.bit (t:=1522927) rfl
  have h1415 : Residue 5 362353 1415 126262 := h707.bit (t:=477631) rfl
  have h2830 : Residue 5 362353 2830 10056 := h1415.sq (t:=43996) rfl
  have h5661 : Residue 5 362353 5661 133245 := h2830.bit (t:=1395) rfl
  have h11323 : Residue 5 362353 11323 100420 := h5661.bit (t:=244985) rfl
  have h22647 : Residue 5 362353 22647 186756 := h11323.bit (t:=139148) rfl
  have h45294 : Residue 5 362353 45294 240227 := h22647.sq (t:=96253) rfl
  have h90588 : Residue 5 362353 90588 310396 := h45294.sq (t:=159261) rfl
  have h181176 : Residue 5 362353 181176 362352 := h90588.sq (t:=265888) rfl
  have h362352 : Residue 5 362353 362352 1 := h181176.sq (t:=362351) rfl
  have f2 : Tests 5 362353 362352 2 := Tests.leaf primeTwo.arith (t:=181176) rfl
    (h181176.miss (by decide) (by decide) (by decide))
  have h3 : Residue 5 362353 3 125 := h1.bit (t:=0) rfl
  have h7 : Residue 5 362353 7 78125 := h3.bit (t:=0) rfl
  have h14 : Residue 5 362353 14 41693 := h7.sq (t:=16844) rfl
  have h29 : Residue 5 362353 29 132187 := h14.bit (t:=23986) rfl
  have h58 : Residue 5 362353 58 16603 := h29.sq (t:=48222) rfl
  have h117 : Residue 5 362353 117 269586 := h58.bit (t:=3803) rfl
  have h235 : Residue 5 362353 235 249754 := h117.bit (t:=1002842) rfl
  have h471 : Residue 5 362353 471 103714 := h235.bit (t:=860722) rfl
  have h943 : Residue 5 362353 943 249 := h471.bit (t:=148427) rfl
  have h1887 : Residue 5 362353 1887 310005 := h943.bit (t:=0) rfl
  have h3774 : Residue 5 362353 3774 199718 := h1887.sq (t:=265219) rfl
  have h7549 : Residue 5 362353 7549 205244 := h3774.bit (t:=550392) rfl
  have h15098 : Residue 5 362353 15098 113874 := h7549.sq (t:=116254) rfl
  have h30196 : Residue 5 362353 30196 123418 := h15098.sq (t:=35786) rfl
  have h60392 : Residue 5 362353 60392 132016 := h30196.sq (t:=42036) rfl
  have h120784 : Residue 5 362353 120784 132015 := h60392.sq (t:=48097) rfl
  have f3 : Tests 5 362353 362352 3 := Tests.leaf primeThree.arith (t:=120784) rfl
    (h120784.miss (by decide) (by decide) (by decide))
  have h6 : Residue 5 362353 6 15625 := h3.sq (t:=0) rfl
  have h12 : Residue 5 362353 12 277056 := h6.sq (t:=673) rfl
  have h24 : Residue 5 362353 24 254675 := h12.sq (t:=211837) rfl
  have h48 : Residue 5 362353 48 342743 := h24.sq (t:=178994) rfl
  have f7549 : Tests 5 362353 362352 7549 := Tests.leaf prime_7549.arith (t:=48) rfl
    (h48.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h362352 ((f2.pair (f2.pair f2)).pair (f2.pair (f3.pair f7549)))

theorem prime_362353 : Prime 362353 := lucas (a:=5) (k:=362352) (by decide) rfl ord_5_362353_362352

theorem test_117_362353 : Case 720719999 Allowed 362353 117 17 := by
  exact composite_q (nonprime (a:=2) (b:=995) (by decide) (by decide) rfl)

theorem node_117_6160000_1 : Node 720719999 26847 Allowed 117 6160000 1 :=
  leaf (split_factor (a:=362353) (b:=17) (major (b:=17) prime_362353 rfl test_117_362353) (tiny (r:=17) (by decide) (by decide)))
theorem ord_3_80080001_80080000 : Order 3 80080001 80080000 := by
  have h0 := Residue.one 3 80080001
  have h1 : Residue 3 80080001 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 80080001 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 80080001 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 80080001 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 80080001 19 41141453 := h9.bit (t:=14) rfl
  have h38 : Residue 3 80080001 38 45654607 := h19.sq (t:=21136602) rfl
  have h76 : Residue 3 80080001 76 53496189 := h38.sq (t:=26028260) rfl
  have h152 : Residue 3 80080001 152 18586431 := h76.sq (t:=35737290) rfl
  have h305 : Residue 3 80080001 305 28131647 := h152.bit (t:=12941636) rfl
  have h610 : Residue 3 80080001 610 74170123 := h305.sq (t:=9882486) rfl
  have h1221 : Residue 3 80080001 1221 17336211 := h610.bit (t:=206089176) rfl
  have h2443 : Residue 3 80080001 2443 52410415 := h1221.bit (t:=11259148) rfl
  have h4887 : Residue 3 80080001 4887 56192646 := h2443.bit (t:=102904029) rfl
  have h9775 : Residue 3 80080001 9775 18271737 := h4887.bit (t:=118292211) rfl
  have h19550 : Residue 3 80080001 19550 46028134 := h9775.sq (t:=4169035) rfl
  have h39101 : Residue 3 80080001 39101 21358145 := h19550.bit (t:=79367723) rfl
  have h78203 : Residue 3 80080001 78203 72593777 := h39101.bit (t:=17089298) rfl
  have h156406 : Residue 3 80080001 156406 41558332 := h78203.sq (t:=65807397) rfl
  have h312812 : Residue 3 80080001 312812 47535105 := h156406.sq (t:=21567119) rfl
  have h625625 : Residue 3 80080001 625625 70953244 := h312812.bit (t:=84649831) rfl
  have h1251250 : Residue 3 80080001 1251250 77896869 := h625625.sq (t:=62866667) rfl
  have h2502500 : Residue 3 80080001 2502500 23989908 := h1251250.sq (t:=75773253) rfl
  have h5005000 : Residue 3 80080001 5005000 17941705 := h2502500.sq (t:=7186759) rfl
  have h10010000 : Residue 3 80080001 10010000 71167236 := h5005000.sq (t:=4019789) rfl
  have h20020000 : Residue 3 80080001 20020000 20953250 := h10010000.sq (t:=63246446) rfl
  have h40040000 : Residue 3 80080001 40040000 80080000 := h20020000.sq (t:=5482500) rfl
  have h80080000 : Residue 3 80080001 80080000 1 := h40040000.sq (t:=80079999) rfl
  have f2 : Tests 3 80080001 80080000 2 := Tests.leaf primeTwo.arith (t:=40040000) rfl
    (h40040000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 80080001 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 80080001 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 80080001 15 14348907 := h7.bit (t:=0) rfl
  have h30 : Residue 3 80080001 30 4083581 := h15.sq (t:=2571068) rfl
  have h61 : Residue 3 80080001 61 43845972 := h30.bit (t:=624711) rfl
  have h122 : Residue 3 80080001 122 47977926 := h61.sq (t:=24006858) rfl
  have h244 : Residue 3 80080001 244 12756704 := h122.sq (t:=28744772) rfl
  have h488 : Residue 3 80080001 488 44031480 := h244.sq (t:=2032136) rfl
  have h977 : Residue 3 80080001 977 77299912 := h488.bit (t:=72631288) rfl
  have h1955 : Residue 3 80080001 1955 734219 := h977.bit (t:=223849013) rfl
  have h3910 : Residue 3 80080001 3910 59053230 := h1955.sq (t:=6731) rfl
  have h7820 : Residue 3 80080001 7820 49805399 := h3910.sq (t:=43547501) rfl
  have h15640 : Residue 3 80080001 15640 38972956 := h7820.sq (t:=30976245) rfl
  have h31281 : Residue 3 80080001 31281 39552287 := h15640.bit (t:=56901521) rfl
  have h62562 : Residue 3 80080001 62562 6835112 := h31281.sq (t:=19535257) rfl
  have h125125 : Residue 3 80080001 125125 10167429 := h62562.bit (t:=1750203) rfl
  have h250250 : Residue 3 80080001 250250 57899125 := h125125.sq (t:=1290916) rfl
  have h500500 : Residue 3 80080001 500500 74303630 := h250250.sq (t:=41861995) rfl
  have h1001000 : Residue 3 80080001 1001000 8392977 := h500500.sq (t:=68943923) rfl
  have h2002000 : Residue 3 80080001 2002000 10362883 := h1001000.sq (t:=879646) rfl
  have h4004000 : Residue 3 80080001 4004000 60730664 := h2002000.sq (t:=1341025) rfl
  have h8008000 : Residue 3 80080001 8008000 14864284 := h4004000.sq (t:=46056612) rfl
  have h16016000 : Residue 3 80080001 16016000 49913579 := h8008000.sq (t:=2759077) rfl
  have f5 : Tests 3 80080001 80080000 5 := Tests.leaf five_prime.arith (t:=16016000) rfl
    (h16016000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 80080001 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 80080001 10 59049 := h5.sq (t:=0) rfl
  have h21 : Residue 3 80080001 21 49953073 := h10.bit (t:=130) rfl
  have h43 : Residue 3 80080001 43 43029363 := h21.bit (t:=93480624) rfl
  have h87 : Residue 3 80080001 87 22074443 := h43.bit (t:=69362864) rfl
  have h174 : Residue 3 80080001 174 73515322 := h87.sq (t:=6084927) rfl
  have h349 : Residue 3 80080001 349 33664675 := h174.bit (t:=202466377) rfl
  have h698 : Residue 3 80080001 698 70623399 := h349.sq (t:=14152226) rfl
  have h1396 : Residue 3 80080001 1396 62349680 := h698.sq (t:=62283521) rfl
  have h2792 : Residue 3 80080001 2792 68677414 := h1396.sq (t:=48544986) rfl
  have h5585 : Residue 3 80080001 5585 18726866 := h2792.bit (t:=176695322) rfl
  have h11171 : Residue 3 80080001 11171 41967925 := h5585.bit (t:=13137943) rfl
  have h22343 : Residue 3 80080001 22343 38993857 := h11171.bit (t:=65983018) rfl
  have h44687 : Residue 3 80080001 44687 68726778 := h22343.bit (t:=56962569) rfl
  have h89375 : Residue 3 80080001 89375 71994429 := h44687.bit (t:=176949423) rfl
  have h178750 : Residue 3 80080001 178750 42630795 := h89375.sq (t:=64725246) rfl
  have h357500 : Residue 3 80080001 357500 50597412 := h178750.sq (t:=22694613) rfl
  have h715000 : Residue 3 80080001 715000 48648488 := h357500.sq (t:=31969256) rfl
  have h1430000 : Residue 3 80080001 1430000 4092256 := h715000.sq (t:=29553888) rfl
  have h2860000 : Residue 3 80080001 2860000 69200414 := h1430000.sq (t:=209122) rfl
  have h5720000 : Residue 3 80080001 5720000 44692480 := h2860000.sq (t:=59798916) rfl
  have h11440000 : Residue 3 80080001 11440000 1287621 := h5720000.sq (t:=24942779) rfl
  have f7 : Tests 3 80080001 80080000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=11440000) rfl
    (h11440000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 3 80080001 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 80080001 13 1594323 := h6.bit (t:=0) rfl
  have h27 : Residue 3 80080001 27 59469763 := h13.bit (t:=95224) rfl
  have h55 : Residue 3 80080001 55 2696524 := h27.bit (t:=132491983) rfl
  have h111 : Residue 3 80080001 111 12855329 := h55.bit (t:=272399) rfl
  have h222 : Residue 3 80080001 222 67314562 := h111.sq (t:=2063679) rfl
  have h444 : Residue 3 80080001 444 37227801 := h222.sq (t:=56584043) rfl
  have h888 : Residue 3 80080001 888 65429044 := h444.sq (t:=17306557) rfl
  have h1777 : Residue 3 80080001 1777 66766194 := h888.bit (t:=160375614) rfl
  have h3554 : Residue 3 80080001 3554 54299745 := h1777.sq (t:=55665891) rfl
  have h7109 : Residue 3 80080001 7109 20498197 := h3554.bit (t:=110456878) rfl
  have h14218 : Residue 3 80080001 14218 78763856 := h7109.sq (t:=5246953) rfl
  have h28437 : Residue 3 80080001 28437 1398181 := h14218.bit (t:=232408027) rfl
  have h56875 : Residue 3 80080001 56875 71453048 := h28437.bit (t:=73235) rfl
  have h113750 : Residue 3 80080001 113750 47214835 := h56875.sq (t:=63755469) rfl
  have h227500 : Residue 3 80080001 227500 2639555 := h113750.sq (t:=27837670) rfl
  have h455000 : Residue 3 80080001 455000 50271022 := h227500.sq (t:=87003) rfl
  have h910000 : Residue 3 80080001 910000 10406347 := h455000.sq (t:=31558137) rfl
  have h1820000 : Residue 3 80080001 1820000 32692111 := h910000.sq (t:=1352298) rfl
  have h3640000 : Residue 3 80080001 3640000 1889991 := h1820000.sq (t:=13346330) rfl
  have h7280000 : Residue 3 80080001 7280000 17455475 := h3640000.sq (t:=44606) rfl
  have f11 : Tests 3 80080001 80080000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=7280000) rfl
    (h7280000.miss (by decide) (by decide) (by decide))
  have h11 : Residue 3 80080001 11 177147 := h5.bit (t:=0) rfl
  have h23 : Residue 3 80080001 23 49177652 := h11.bit (t:=1175) rfl
  have h46 : Residue 3 80080001 46 40672787 := h23.sq (t:=30200317) rfl
  have h93 : Residue 3 80080001 93 76268747 := h46.bit (t:=61973360) rfl
  have h187 : Residue 3 80080001 187 77253381 := h93.bit (t:=217916646) rfl
  have h375 : Residue 3 80080001 375 36213883 := h187.bit (t:=223579600) rfl
  have h751 : Residue 3 80080001 751 71242999 := h375.bit (t:=49130068) rfl
  have h1503 : Residue 3 80080001 1503 6358465 := h751.bit (t:=190143538) rfl
  have h3007 : Residue 3 80080001 3007 20914062 := h1503.bit (t:=1514613) rfl
  have h6015 : Residue 3 80080001 6015 28593494 := h3007.bit (t:=16386038) rfl
  have h12031 : Residue 3 80080001 12031 73475192 := h6015.bit (t:=30628916) rfl
  have h24062 : Residue 3 80080001 24062 1461732 := h12031.sq (t:=67415132) rfl
  have h48125 : Residue 3 80080001 48125 57719428 := h24062.bit (t:=80044) rfl
  have h96250 : Residue 3 80080001 96250 42964633 := h48125.sq (t:=41602551) rfl
  have h192500 : Residue 3 80080001 192500 30253245 := h96250.sq (t:=23051444) rfl
  have h385000 : Residue 3 80080001 385000 77200720 := h192500.sq (t:=11429305) rfl
  have h770000 : Residue 3 80080001 770000 57053437 := h385000.sq (t:=74424963) rfl
  have h1540000 : Residue 3 80080001 1540000 70144935 := h770000.sq (t:=40648034) rfl
  have h3080000 : Residue 3 80080001 3080000 48311770 := h1540000.sq (t:=61442455) rfl
  have h6160000 : Residue 3 80080001 6160000 36026708 := h3080000.sq (t:=29146192) rfl
  have f13 : Tests 3 80080001 80080000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=6160000) rfl
    (h6160000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h80080000 (((f2.pair (f2.pair f2)).pair ((f2.pair f2).pair (f2.pair f2))).pair ((f5.pair (f5.pair f5)).pair ((f5.pair f7).pair (f11.pair f13))))

theorem prime_80080001 : Prime 80080001 := lucas (a:=3) (k:=80080000) (by decide) rfl ord_3_80080001_80080000

theorem test_9_80080001 : Case 720719999 Allowed 80080001 9 1 := by
  exact composite_q (nonprime (a:=2) (b:=5) (by decide) (by decide) rfl)

theorem node_9_80080000_1 : Node 720719999 26847 Allowed 9 80080000 1 :=
  leaf (major (b:=1) prime_80080001 rfl test_9_80080001)
theorem node_9_6160000_13 : Node 720719999 26847 Allowed 9 6160000 13 :=
  fork (r:=13) (m:=1) (a:=9) (b:=6160000) Spectrum.Records.prime_13 node_117_6160000_1 node_9_80080000_1
theorem node_9_560000_143 : Node 720719999 26847 Allowed 9 560000 143 :=
  fork (r:=11) (m:=13) (a:=9) (b:=560000) Spectrum.Records.prime_11 node_99_560000_13 node_9_6160000_13
theorem node_9_80000_1001 : Node 720719999 26847 Allowed 9 80000 1001 :=
  fork (r:=7) (m:=143) (a:=9) (b:=80000) Spectrum.Records.prime_7 node_63_80000_143 node_9_560000_143
theorem node_9_16000_5005 : Node 720719999 26847 Allowed 9 16000 5005 :=
  fork (r:=5) (m:=1001) (a:=9) (b:=16000) five_prime node_45_16000_1001 node_9_80000_1001
theorem node_9_3200_25025 : Node 720719999 26847 Allowed 9 3200 25025 :=
  fork (r:=5) (m:=5005) (a:=9) (b:=3200) five_prime node_45_3200_5005 node_9_16000_5005
theorem node_9_640_125125 : Node 720719999 26847 Allowed 9 640 125125 :=
  fork (r:=5) (m:=25025) (a:=9) (b:=640) five_prime node_45_640_25025 node_9_3200_25025
theorem node_9_128_625625 : Node 720719999 26847 Allowed 9 128 625625 :=
  fork (r:=5) (m:=125125) (a:=9) (b:=128) five_prime node_45_128_125125 node_9_640_125125
theorem node_144375_384_13 : Node 720719999 26847 Allowed 144375 384 13 :=
  prune (by decide) (by decide)
theorem node_170625_4224_1 : Node 720719999 26847 Allowed 170625 4224 1 :=
  prune (by decide) (by decide)
theorem node_13125_54912_1 : Node 720719999 26847 Allowed 13125 54912 1 :=
  leaf (split_factor (a:=89) (b:=617) (tiny (r:=89) (by decide) (by decide)) (tiny (r:=617) (by decide) (by decide)))
theorem node_13125_4224_13 : Node 720719999 26847 Allowed 13125 4224 13 :=
  fork (r:=13) (m:=1) (a:=13125) (b:=4224) Spectrum.Records.prime_13 node_170625_4224_1 node_13125_54912_1
theorem node_13125_384_143 : Node 720719999 26847 Allowed 13125 384 143 :=
  fork (r:=11) (m:=13) (a:=13125) (b:=384) Spectrum.Records.prime_11 node_144375_384_13 node_13125_4224_13
theorem node_268125_2688_1 : Node 720719999 26847 Allowed 268125 2688 1 :=
  prune (by decide) (by decide)
theorem node_20625_34944_1 : Node 720719999 26847 Allowed 20625 34944 1 :=
  leaf (split_factor (a:=145) (b:=241) (tiny (r:=145) (by decide) (by decide)) (tiny (r:=241) (by decide) (by decide)))
theorem node_20625_2688_13 : Node 720719999 26847 Allowed 20625 2688 13 :=
  fork (r:=13) (m:=1) (a:=20625) (b:=2688) Spectrum.Records.prime_13 node_268125_2688_1 node_20625_34944_1
theorem ord_17_29569_29568 : Order 17 29569 29568 := by
  have h0 := Residue.one 17 29569
  have h1 : Residue 17 29569 1 17 := h0.bit (t:=0) rfl
  have h3 : Residue 17 29569 3 4913 := h1.bit (t:=0) rfl
  have h7 : Residue 17 29569 7 9660 := h3.bit (t:=13877) rfl
  have h14 : Residue 17 29569 14 25405 := h7.sq (t:=3155) rfl
  have h28 : Residue 17 29569 28 11462 := h14.sq (t:=21827) rfl
  have h57 : Residue 17 29569 57 10840 := h28.bit (t:=75532) rfl
  have h115 : Residue 17 29569 115 2267 := h57.bit (t:=67557) rfl
  have h231 : Residue 17 29569 231 21087 := h115.bit (t:=2954) rfl
  have h462 : Residue 17 29569 462 2947 := h231.sq (t:=15038) rfl
  have h924 : Residue 17 29569 924 21092 := h462.sq (t:=293) rfl
  have h1848 : Residue 17 29569 1848 6859 := h924.sq (t:=15045) rfl
  have h3696 : Residue 17 29569 3696 1602 := h1848.sq (t:=1591) rfl
  have h7392 : Residue 17 29569 7392 23470 := h3696.sq (t:=86) rfl
  have h14784 : Residue 17 29569 14784 29568 := h7392.sq (t:=18628) rfl
  have h29568 : Residue 17 29569 29568 1 := h14784.sq (t:=29567) rfl
  have f2 : Tests 17 29569 29568 2 := Tests.leaf primeTwo.arith (t:=14784) rfl
    (h14784.miss (by decide) (by decide) (by decide))
  have h2 : Residue 17 29569 2 289 := h1.sq (t:=0) rfl
  have h4 : Residue 17 29569 4 24383 := h2.sq (t:=2) rfl
  have h9 : Residue 17 29569 9 12254 := h4.bit (t:=341811) rfl
  have h19 : Residue 17 29569 19 7433 := h9.bit (t:=86331) rfl
  have h38 : Residue 17 29569 38 14597 := h19.sq (t:=1868) rfl
  have h77 : Residue 17 29569 77 28453 := h38.bit (t:=122500) rfl
  have h154 : Residue 17 29569 154 3558 := h77.sq (t:=27379) rfl
  have h308 : Residue 17 29569 308 3832 := h154.sq (t:=428) rfl
  have h616 : Residue 17 29569 616 18000 := h308.sq (t:=496) rfl
  have h1232 : Residue 17 29569 1232 12467 := h616.sq (t:=10957) rfl
  have h2464 : Residue 17 29569 2464 11425 := h1232.sq (t:=5256) rfl
  have h4928 : Residue 17 29569 4928 13059 := h2464.sq (t:=4414) rfl
  have h9856 : Residue 17 29569 9856 13058 := h4928.sq (t:=5767) rfl
  have f3 : Tests 17 29569 29568 3 := Tests.leaf primeThree.arith (t:=9856) rfl
    (h9856.miss (by decide) (by decide) (by decide))
  have h8 : Residue 17 29569 8 16375 := h4.sq (t:=20106) rfl
  have h16 : Residue 17 29569 16 8933 := h8.sq (t:=9068) rfl
  have h33 : Residue 17 29569 33 7731 := h16.bit (t:=45878) rfl
  have h66 : Residue 17 29569 66 9412 := h33.sq (t:=2021) rfl
  have h132 : Residue 17 29569 132 26589 := h66.sq (t:=2995) rfl
  have h264 : Residue 17 29569 264 9700 := h132.sq (t:=23909) rfl
  have h528 : Residue 17 29569 528 1442 := h264.sq (t:=3182) rfl
  have h1056 : Residue 17 29569 1056 9534 := h528.sq (t:=70) rfl
  have h2112 : Residue 17 29569 2112 2050 := h1056.sq (t:=3074) rfl
  have h4224 : Residue 17 29569 4224 3702 := h2112.sq (t:=142) rfl
  have f7 : Tests 17 29569 29568 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=4224) rfl
    (h4224.miss (by decide) (by decide) (by decide))
  have h5 : Residue 17 29569 5 545 := h2.bit (t:=48) rfl
  have h10 : Residue 17 29569 10 1335 := h5.sq (t:=10) rfl
  have h21 : Residue 17 29569 21 19169 := h10.bit (t:=1024) rfl
  have h42 : Residue 17 29569 42 26167 := h21.sq (t:=12426) rfl
  have h84 : Residue 17 29569 84 12125 := h42.sq (t:=23156) rfl
  have h168 : Residue 17 29569 168 28126 := h84.sq (t:=4971) rfl
  have h336 : Residue 17 29569 336 12419 := h168.sq (t:=26753) rfl
  have h672 : Residue 17 29569 672 29226 := h336.sq (t:=5215) rfl
  have h1344 : Residue 17 29569 1344 28942 := h672.sq (t:=28886) rfl
  have h2688 : Residue 17 29569 2688 8732 := h1344.sq (t:=28328) rfl
  have f11 : Tests 17 29569 29568 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=2688) rfl
    (h2688.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h29568 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair f2).pair (f3.pair (f7.pair f11))))

theorem prime_29569 : Prime 29569 := lucas (a:=17) (k:=29568) (by decide) rfl ord_17_29569_29568

theorem test_24375_29569 : Case 720719999 Allowed 29569 24375 1 := by
  exact lower_tail (by decide)

theorem node_24375_29568_1 : Node 720719999 26847 Allowed 24375 29568 1 :=
  leaf (major (b:=1) prime_29569 rfl test_24375_29569)
theorem node_1875_384384_1 : Node 720719999 26847 Allowed 1875 384384 1 :=
  leaf (split_factor (a:=295) (b:=1303) (tiny (r:=295) (by decide) (by decide)) (tiny (r:=1303) (by decide) (by decide)))
theorem node_1875_29568_13 : Node 720719999 26847 Allowed 1875 29568 13 :=
  fork (r:=13) (m:=1) (a:=1875) (b:=29568) Spectrum.Records.prime_13 node_24375_29568_1 node_1875_384384_1
theorem node_1875_2688_143 : Node 720719999 26847 Allowed 1875 2688 143 :=
  fork (r:=11) (m:=13) (a:=1875) (b:=2688) Spectrum.Records.prime_11 node_20625_2688_13 node_1875_29568_13
theorem node_1875_384_1001 : Node 720719999 26847 Allowed 1875 384 1001 :=
  fork (r:=7) (m:=143) (a:=1875) (b:=384) Spectrum.Records.prime_7 node_13125_384_143 node_1875_2688_143
theorem node_28875_1920_13 : Node 720719999 26847 Allowed 28875 1920 13 :=
  prune (by decide) (by decide)
theorem node_34125_21120_1 : Node 720719999 26847 Allowed 34125 21120 1 :=
  prune (by decide) (by decide)
theorem node_2625_274560_1 : Node 720719999 26847 Allowed 2625 274560 1 :=
  leaf (split_factor (a:=427) (b:=643) (tiny (r:=427) (by decide) (by decide)) (tiny (r:=643) (by decide) (by decide)))
theorem node_2625_21120_13 : Node 720719999 26847 Allowed 2625 21120 13 :=
  fork (r:=13) (m:=1) (a:=2625) (b:=21120) Spectrum.Records.prime_13 node_34125_21120_1 node_2625_274560_1
theorem node_2625_1920_143 : Node 720719999 26847 Allowed 2625 1920 143 :=
  fork (r:=11) (m:=13) (a:=2625) (b:=1920) Spectrum.Records.prime_11 node_28875_1920_13 node_2625_21120_13
theorem node_53625_13440_1 : Node 720719999 26847 Allowed 53625 13440 1 :=
  prune (by decide) (by decide)
theorem ord_11_174721_174720 : Order 11 174721 174720 := by
  have h0 := Residue.one 11 174721
  have h1 : Residue 11 174721 1 11 := h0.bit (t:=0) rfl
  have h2 : Residue 11 174721 2 121 := h1.sq (t:=0) rfl
  have h5 : Residue 11 174721 5 161051 := h2.bit (t:=0) rfl
  have h10 : Residue 11 174721 10 92151 := h5.sq (t:=148450) rfl
  have h21 : Residue 11 174721 21 9628 := h10.bit (t:=534623) rfl
  have h42 : Residue 11 174721 42 96254 := h21.sq (t:=530) rfl
  have h85 : Residue 11 174721 85 145586 := h42.bit (t:=583290) rfl
  have h170 : Residue 11 174721 170 53607 := h85.sq (t:=121309) rfl
  have h341 : Residue 11 174721 341 116898 := h170.bit (t:=180921) rfl
  have h682 : Residue 11 174721 682 38273 := h341.sq (t:=78211) rfl
  have h1365 : Residue 11 174721 1365 102478 := h682.bit (t:=92221) rfl
  have h2730 : Residue 11 174721 2730 134779 := h1365.sq (t:=60105) rfl
  have h5460 : Residue 11 174721 5460 160634 := h2730.sq (t:=103967) rfl
  have h10920 : Residue 11 174721 10920 135234 := h5460.sq (t:=147682) rfl
  have h21840 : Residue 11 174721 21840 12965 := h10920.sq (t:=104671) rfl
  have h43680 : Residue 11 174721 43680 9623 := h21840.sq (t:=962) rfl
  have h87360 : Residue 11 174721 87360 174720 := h43680.sq (t:=529) rfl
  have h174720 : Residue 11 174721 174720 1 := h87360.sq (t:=174719) rfl
  have f2 : Tests 11 174721 174720 2 := Tests.leaf primeTwo.arith (t:=87360) rfl
    (h87360.miss (by decide) (by decide) (by decide))
  have h3 : Residue 11 174721 3 1331 := h1.bit (t:=0) rfl
  have h7 : Residue 11 174721 7 93140 := h3.bit (t:=111) rfl
  have h14 : Residue 11 174721 14 161950 := h7.sq (t:=49650) rfl
  have h28 : Residue 11 174721 28 83748 := h14.sq (t:=150112) rfl
  have h56 : Residue 11 174721 56 77122 := h28.sq (t:=40142) rfl
  have h113 : Residue 11 174721 113 155506 := h56.bit (t:=374458) rfl
  have h227 : Residue 11 174721 227 163551 := h113.bit (t:=1522445) rfl
  have h455 : Residue 11 174721 455 24445 := h227.bit (t:=1684046) rfl
  have h910 : Residue 11 174721 910 12205 := h455.sq (t:=3420) rfl
  have h1820 : Residue 11 174721 1820 99733 := h910.sq (t:=852) rfl
  have h3640 : Residue 11 174721 3640 154201 := h1820.sq (t:=56928) rfl
  have h7280 : Residue 11 174721 7280 167511 := h3640.sq (t:=136090) rfl
  have h14560 : Residue 11 174721 14560 91963 := h7280.sq (t:=160598) rfl
  have h29120 : Residue 11 174721 29120 172806 := h14560.sq (t:=48403) rfl
  have h58240 : Residue 11 174721 58240 172805 := h29120.sq (t:=170911) rfl
  have f3 : Tests 11 174721 174720 3 := Tests.leaf primeThree.arith (t:=58240) rfl
    (h58240.miss (by decide) (by decide) (by decide))
  have h4 : Residue 11 174721 4 14641 := h2.sq (t:=0) rfl
  have h8 : Residue 11 174721 8 150935 := h4.sq (t:=1226) rfl
  have h17 : Residue 11 174721 17 124457 := h8.bit (t:=1434258) rfl
  have h34 : Residue 11 174721 34 4036 := h17.sq (t:=88653) rfl
  have h68 : Residue 11 174721 68 40243 := h34.sq (t:=93) rfl
  have h136 : Residue 11 174721 136 10100 := h68.sq (t:=9269) rfl
  have h273 : Residue 11 174721 273 51738 := h136.bit (t:=6422) rfl
  have h546 : Residue 11 174721 546 94924 := h273.sq (t:=15320) rfl
  have h1092 : Residue 11 174721 1092 29085 := h546.sq (t:=51571) rfl
  have h2184 : Residue 11 174721 2184 112864 := h1092.sq (t:=4841) rfl
  have h4368 : Residue 11 174721 4368 73270 := h2184.sq (t:=72906) rfl
  have h8736 : Residue 11 174721 8736 15454 := h4368.sq (t:=30726) rfl
  have h17472 : Residue 11 174721 17472 157230 := h8736.sq (t:=1366) rfl
  have h34944 : Residue 11 174721 34944 173331 := h17472.sq (t:=141489) rfl
  have f5 : Tests 11 174721 174720 5 := Tests.leaf five_prime.arith (t:=34944) rfl
    (h34944.miss (by decide) (by decide) (by decide))
  have h6 : Residue 11 174721 6 24351 := h3.sq (t:=10) rfl
  have h12 : Residue 11 174721 12 142848 := h6.sq (t:=3393) rfl
  have h24 : Residue 11 174721 24 60235 := h12.sq (t:=116789) rfl
  have h48 : Residue 11 174721 48 173660 := h24.sq (t:=20765) rfl
  have h97 : Residue 11 174721 97 152461 := h48.bit (t:=1898659) rfl
  have h195 : Residue 11 174721 195 162005 := h97.bit (t:=1463406) rfl
  have h390 : Residue 11 174721 390 79731 := h195.sq (t:=150214) rfl
  have h780 : Residue 11 174721 780 158218 := h390.sq (t:=36383) rfl
  have h1560 : Residue 11 174721 1560 133691 := h780.sq (t:=143273) rfl
  have h3120 : Residue 11 174721 3120 24065 := h1560.sq (t:=102296) rfl
  have h6240 : Residue 11 174721 6240 98831 := h3120.sq (t:=3314) rfl
  have h12480 : Residue 11 174721 12480 138498 := h6240.sq (t:=55903) rfl
  have h24960 : Residue 11 174721 24960 125740 := h12480.sq (t:=109784) rfl
  have f7 : Tests 11 174721 174720 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=24960) rfl
    (h24960.miss (by decide) (by decide) (by decide))
  have h13 : Residue 11 174721 13 173560 := h6.bit (t:=37331) rfl
  have h26 : Residue 11 174721 26 124874 := h13.sq (t:=172406) rfl
  have h52 : Residue 11 174721 52 16068 := h26.sq (t:=89248) rfl
  have h105 : Residue 11 174721 105 71730 := h52.bit (t:=16254) rfl
  have h210 : Residue 11 174721 210 8892 := h105.sq (t:=29448) rfl
  have h420 : Residue 11 174721 420 93772 := h210.sq (t:=452) rfl
  have h840 : Residue 11 174721 840 4217 := h420.sq (t:=50327) rfl
  have h1680 : Residue 11 174721 1680 136268 := h840.sq (t:=101) rfl
  have h3360 : Residue 11 174721 3360 144107 := h1680.sq (t:=106277) rfl
  have h6720 : Residue 11 174721 6720 13552 := h3360.sq (t:=118857) rfl
  have h13440 : Residue 11 174721 13440 24933 := h6720.sq (t:=1051) rfl
  have f13 : Tests 11 174721 174720 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=13440) rfl
    (h13440.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h174720 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f2.pair f3)).pair (f5.pair (f7.pair f13))))

theorem prime_174721 : Prime 174721 := lucas (a:=11) (k:=174720) (by decide) rfl ord_11_174721_174720

theorem test_4125_174721 : Case 720719999 Allowed 174721 4125 1 := by
  exact composite_q (nonprime (a:=2) (b:=2063) (by decide) (by decide) rfl)

theorem node_4125_174720_1 : Node 720719999 26847 Allowed 4125 174720 1 :=
  leaf (major (b:=1) prime_174721 rfl test_4125_174721)
theorem node_4125_13440_13 : Node 720719999 26847 Allowed 4125 13440 13 :=
  fork (r:=13) (m:=1) (a:=4125) (b:=13440) Spectrum.Records.prime_13 node_53625_13440_1 node_4125_174720_1
theorem node_4875_147840_1 : Node 720719999 26847 Allowed 4875 147840 1 :=
  leaf (split_factor (a:=163) (b:=907) (tiny (r:=163) (by decide) (by decide)) (tiny (r:=907) (by decide) (by decide)))
theorem ord_17_1921921_1921920 : Order 17 1921921 1921920 := by
  have h0 := Residue.one 17 1921921
  have h1 : Residue 17 1921921 1 17 := h0.bit (t:=0) rfl
  have h3 : Residue 17 1921921 3 4913 := h1.bit (t:=0) rfl
  have h7 : Residue 17 1921921 7 969500 := h3.bit (t:=213) rfl
  have h14 : Residue 17 1921921 14 1331503 := h7.sq (t:=489057) rfl
  have h29 : Residue 17 1921921 29 322409 := h14.bit (t:=15681864) rfl
  have h58 : Residue 17 1921921 58 465996 := h29.sq (t:=54085) rfl
  have h117 : Residue 17 1921921 117 1205892 := h58.bit (t:=1920780) rfl
  have h234 : Residue 17 1921921 234 117118 := h117.sq (t:=756626) rfl
  have h469 : Residue 17 1921921 469 1731541 := h234.bit (t:=121327) rfl
  have h938 : Residue 17 1921921 938 958182 := h469.sq (t:=1560019) rfl
  have h1876 : Residue 17 1921921 1876 1473819 := h938.sq (t:=477705) rfl
  have h3753 : Residue 17 1921921 3753 1796610 := h1876.bit (t:=19213287) rfl
  have h7507 : Residue 17 1921921 7507 1255041 := h3753.bit (t:=28550979) rfl
  have h15015 : Residue 17 1921921 15015 556472 := h7507.bit (t:=13932505) rfl
  have h30030 : Residue 17 1921921 30030 1175264 := h15015.sq (t:=161120) rfl
  have h60060 : Residue 17 1921921 60060 1207337 := h30030.sq (t:=718679) rfl
  have h120120 : Residue 17 1921921 120120 868329 := h60060.sq (t:=758440) rfl
  have h240240 : Residue 17 1921921 240240 658968 := h120120.sq (t:=392313) rfl
  have h480480 : Residue 17 1921921 480480 1916205 := h240240.sq (t:=225939) rfl
  have h960960 : Residue 17 1921921 960960 1921920 := h480480.sq (t:=1910505) rfl
  have h1921920 : Residue 17 1921921 1921920 1 := h960960.sq (t:=1921919) rfl
  have f2 : Tests 17 1921921 1921920 2 := Tests.leaf primeTwo.arith (t:=960960) rfl
    (h960960.miss (by decide) (by decide) (by decide))
  have h2 : Residue 17 1921921 2 289 := h1.sq (t:=0) rfl
  have h4 : Residue 17 1921921 4 83521 := h2.sq (t:=0) rfl
  have h9 : Residue 17 1921921 9 1506955 := h4.bit (t:=61702) rfl
  have h19 : Residue 17 1921921 19 137317 := h9.bit (t:=20086948) rfl
  have h39 : Residue 17 1921921 39 1778407 := h19.bit (t:=166786) rfl
  have h78 : Residue 17 1921921 78 962760 := h39.sq (t:=1645609) rfl
  have h156 : Residue 17 1921921 156 835799 := h78.sq (t:=482281) rfl
  have h312 : Residue 17 1921921 312 1264452 := h156.sq (t:=363469) rfl
  have h625 : Residue 17 1921921 625 269812 := h312.bit (t:=14142236) rfl
  have h1251 : Residue 17 1921921 1251 1780923 := h625.bit (t:=643925) rfl
  have h2502 : Residue 17 1921921 2502 85180 := h1251.sq (t:=1650269) rfl
  have h5005 : Residue 17 1921921 5005 704862 := h2502.bit (t:=64178) rfl
  have h10010 : Residue 17 1921921 10010 407097 := h5005.sq (t:=258507) rfl
  have h20020 : Residue 17 1921921 20020 719579 := h10010.sq (t:=86230) rfl
  have h40040 : Residue 17 1921921 40040 1512947 := h20020.sq (t:=269414) rfl
  have h80080 : Residue 17 1921921 80080 713809 := h40040.sq (t:=1191000) rfl
  have h160160 : Residue 17 1921921 160160 890250 := h80080.sq (t:=265111) rfl
  have h320320 : Residue 17 1921921 320320 577809 := h160160.sq (t:=412371) rfl
  have h640640 : Residue 17 1921921 640640 577808 := h320320.sq (t:=173713) rfl
  have f3 : Tests 17 1921921 1921920 3 := Tests.leaf primeThree.arith (t:=640640) rfl
    (h640640.miss (by decide) (by decide) (by decide))
  have h5 : Residue 17 1921921 5 1419857 := h2.bit (t:=0) rfl
  have h11 : Residue 17 1921921 11 1155849 := h5.bit (t:=17832104) rfl
  have h23 : Residue 17 1921921 23 750550 := h11.bit (t:=11817227) rfl
  have h46 : Residue 17 1921921 46 647795 := h23.sq (t:=293105) rfl
  have h93 : Residue 17 1921921 93 441311 := h46.bit (t:=3711834) rfl
  have h187 : Residue 17 1921921 187 363424 := h93.bit (t:=1722673) rfl
  have h375 : Residue 17 1921921 375 1792890 := h187.bit (t:=1168262) rfl
  have h750 : Residue 17 1921921 750 1319259 := h375.sq (t:=1672521) rfl
  have h1501 : Residue 17 1921921 1501 360076 := h750.bit (t:=15394781) rfl
  have h3003 : Residue 17 1921921 3003 224315 := h1501.bit (t:=1146837) rfl
  have h6006 : Residue 17 1921921 6006 1327445 := h3003.sq (t:=26180) rfl
  have h12012 : Residue 17 1921921 12012 803017 := h6006.sq (t:=916848) rfl
  have h24024 : Residue 17 1921921 24024 1056053 := h12012.sq (t:=335516) rfl
  have h48048 : Residue 17 1921921 48048 1386692 := h24024.sq (t:=580277) rfl
  have h96096 : Residue 17 1921921 96096 69707 := h48048.sq (t:=1000517) rfl
  have h192192 : Residue 17 1921921 192192 449561 := h96096.sq (t:=2528) rfl
  have h384384 : Residue 17 1921921 384384 1646124 := h192192.sq (t:=105157) rfl
  have f5 : Tests 17 1921921 1921920 5 := Tests.leaf five_prime.arith (t:=384384) rfl
    (h384384.miss (by decide) (by decide) (by decide))
  have h8 : Residue 17 1921921 8 1106132 := h4.sq (t:=3629) rfl
  have h16 : Residue 17 1921921 16 420167 := h8.sq (t:=636617) rfl
  have h33 : Residue 17 1921921 33 1808879 := h16.bit (t:=1561554) rfl
  have h67 : Residue 17 1921921 67 1585279 := h33.bit (t:=28942258) rfl
  have h134 : Residue 17 1921921 134 1764399 := h67.sq (t:=1307602) rfl
  have h268 : Residue 17 1921921 268 1180374 := h134.sq (t:=1619787) rfl
  have h536 : Residue 17 1921921 536 1526294 := h268.sq (t:=724942) rfl
  have h1072 : Residue 17 1921921 1072 1398810 := h536.sq (t:=1212106) rfl
  have h2145 : Residue 17 1921921 2145 1435140 := h1072.bit (t:=17307360) rfl
  have h4290 : Residue 17 1921921 4290 179950 := h2145.sq (t:=1071650) rfl
  have h8580 : Residue 17 1921921 8580 1477492 := h4290.sq (t:=16848) rfl
  have h17160 : Residue 17 1921921 17160 1314871 := h8580.sq (t:=1135833) rfl
  have h34320 : Residue 17 1921921 34320 569960 := h17160.sq (t:=899561) rfl
  have h68640 : Residue 17 1921921 68640 1704575 := h34320.sq (t:=169025) rfl
  have h137280 : Residue 17 1921921 137280 387457 := h68640.sq (t:=1511808) rfl
  have h274560 : Residue 17 1921921 274560 1677539 := h137280.sq (t:=78110) rfl
  have f7 : Tests 17 1921921 1921920 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=274560) rfl
    (h274560.miss (by decide) (by decide) (by decide))
  have h10 : Residue 17 1921921 10 633262 := h5.sq (t:=1048947) rfl
  have h21 : Residue 17 1921921 21 1246193 := h10.bit (t:=3547155) rfl
  have h42 : Residue 17 1921921 42 260725 := h21.sq (t:=808044) rfl
  have h85 : Residue 17 1921921 85 1432903 := h42.bit (t:=601282) rfl
  have h170 : Residue 17 1921921 170 1661978 := h85.sq (t:=1068311) rfl
  have h341 : Residue 17 1921921 341 510032 := h170.bit (t:=24432276) rfl
  have h682 : Residue 17 1921921 682 633674 := h341.sq (t:=135350) rfl
  have h1365 : Residue 17 1921921 1365 1356680 := h682.bit (t:=3551772) rfl
  have h2730 : Residue 17 1921921 2730 1084883 := h1365.sq (t:=957677) rfl
  have h5460 : Residue 17 1921921 5460 156736 := h2730.sq (t:=612393) rfl
  have h10920 : Residue 17 1921921 10920 179474 := h5460.sq (t:=12782) rfl
  have h21840 : Residue 17 1921921 21840 1442637 := h10920.sq (t:=16759) rfl
  have h43680 : Residue 17 1921921 43680 1310894 := h21840.sq (t:=1082875) rfl
  have h87360 : Residue 17 1921921 87360 1621269 := h43680.sq (t:=894127) rfl
  have h174720 : Residue 17 1921921 174720 1758553 := h87360.sq (t:=1367648) rfl
  have f11 : Tests 17 1921921 1921920 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=174720) rfl
    (h174720.miss (by decide) (by decide) (by decide))
  have h18 : Residue 17 1921921 18 347240 := h9.sq (t:=1181585) rfl
  have h36 : Residue 17 1921921 36 59823 := h18.sq (t:=62737) rfl
  have h72 : Residue 17 1921921 72 174427 := h36.sq (t:=1862) rfl
  have h144 : Residue 17 1921921 144 768899 := h72.sq (t:=15830) rfl
  have h288 : Residue 17 1921921 288 1631470 := h144.sq (t:=307611) rfl
  have h577 : Residue 17 1921921 577 1336091 := h288.bit (t:=23543529) rfl
  have h1155 : Residue 17 1921921 1155 582336 := h577.bit (t:=15790121) rfl
  have h2310 : Residue 17 1921921 2310 1866051 := h1155.sq (t:=176445) rfl
  have h4620 : Residue 17 1921921 4620 257196 := h2310.sq (t:=1811805) rfl
  have h9240 : Residue 17 1921921 9240 1105438 := h4620.sq (t:=34418) rfl
  have h18480 : Residue 17 1921921 18480 1205466 := h9240.sq (t:=635818) rfl
  have h36960 : Residue 17 1921921 36960 1106345 := h18480.sq (t:=756091) rfl
  have h73920 : Residue 17 1921921 73920 807123 := h36960.sq (t:=636862) rfl
  have h147840 : Residue 17 1921921 147840 882653 := h73920.sq (t:=338956) rfl
  have f13 : Tests 17 1921921 1921920 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=147840) rfl
    (h147840.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1921920 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f3.pair f5)).pair (f7.pair (f11.pair f13))))

theorem prime_1921921 : Prime 1921921 := lucas (a:=17) (k:=1921920) (by decide) rfl ord_17_1921921_1921920

theorem test_375_1921921 : Case 720719999 Allowed 1921921 375 1 := by
  exact composite_q (nonprime (a:=2) (b:=188) (by decide) (by decide) rfl)

theorem node_375_1921920_1 : Node 720719999 26847 Allowed 375 1921920 1 :=
  leaf (major (b:=1) prime_1921921 rfl test_375_1921921)
theorem node_375_147840_13 : Node 720719999 26847 Allowed 375 147840 13 :=
  fork (r:=13) (m:=1) (a:=375) (b:=147840) Spectrum.Records.prime_13 node_4875_147840_1 node_375_1921920_1
theorem node_375_13440_143 : Node 720719999 26847 Allowed 375 13440 143 :=
  fork (r:=11) (m:=13) (a:=375) (b:=13440) Spectrum.Records.prime_11 node_4125_13440_13 node_375_147840_13
theorem node_375_1920_1001 : Node 720719999 26847 Allowed 375 1920 1001 :=
  fork (r:=7) (m:=143) (a:=375) (b:=1920) Spectrum.Records.prime_7 node_2625_1920_143 node_375_13440_143
theorem node_375_384_5005 : Node 720719999 26847 Allowed 375 384 5005 :=
  fork (r:=5) (m:=1001) (a:=375) (b:=384) five_prime node_1875_384_1001 node_375_1920_1001
theorem node_75075_9600_1 : Node 720719999 26847 Allowed 75075 9600 1 :=
  prune (by decide) (by decide)
theorem node_5775_124800_1 : Node 720719999 26847 Allowed 5775 124800 1 :=
  leaf (split_factor (a:=37) (b:=3373) (tiny (r:=37) (by decide) (by decide)) (tiny (r:=3373) (by decide) (by decide)))
theorem node_5775_9600_13 : Node 720719999 26847 Allowed 5775 9600 13 :=
  fork (r:=13) (m:=1) (a:=5775) (b:=9600) Spectrum.Records.prime_13 node_75075_9600_1 node_5775_124800_1
theorem ord_17_105601_105600 : Order 17 105601 105600 := by
  have h0 := Residue.one 17 105601
  have h1 : Residue 17 105601 1 17 := h0.bit (t:=0) rfl
  have h3 : Residue 17 105601 3 4913 := h1.bit (t:=0) rfl
  have h6 : Residue 17 105601 6 60541 := h3.sq (t:=228) rfl
  have h12 : Residue 17 105601 12 13173 := h6.sq (t:=34708) rfl
  have h25 : Residue 17 105601 25 10858 := h12.bit (t:=27935) rfl
  have h51 : Residue 17 105601 51 33409 := h25.bit (t:=18979) rfl
  have h103 : Residue 17 105601 103 37294 := h51.bit (t:=179683) rfl
  have h206 : Residue 17 105601 206 77266 := h103.sq (t:=13170) rfl
  have h412 : Residue 17 105601 412 93423 := h206.sq (t:=56533) rfl
  have h825 : Residue 17 105601 825 44354 := h412.bit (t:=1405039) rfl
  have h1650 : Residue 17 105601 1650 36287 := h825.sq (t:=18629) rfl
  have h3300 : Residue 17 105601 3300 7500 := h1650.sq (t:=12469) rfl
  have h6600 : Residue 17 105601 6600 70268 := h3300.sq (t:=532) rfl
  have h13200 : Residue 17 105601 13200 5867 := h6600.sq (t:=46757) rfl
  have h26400 : Residue 17 105601 26400 101364 := h13200.sq (t:=325) rfl
  have h52800 : Residue 17 105601 52800 105600 := h26400.sq (t:=97296) rfl
  have h105600 : Residue 17 105601 105600 1 := h52800.sq (t:=105599) rfl
  have f2 : Tests 17 105601 105600 2 := Tests.leaf primeTwo.arith (t:=52800) rfl
    (h52800.miss (by decide) (by decide) (by decide))
  have h2 : Residue 17 105601 2 289 := h1.sq (t:=0) rfl
  have h4 : Residue 17 105601 4 83521 := h2.sq (t:=0) rfl
  have h8 : Residue 17 105601 8 72184 := h4.sq (t:=66057) rfl
  have h17 : Residue 17 105601 17 43944 := h8.bit (t:=838808) rfl
  have h34 : Residue 17 105601 34 55250 := h17.sq (t:=18286) rfl
  have h68 : Residue 17 105601 68 59994 := h34.sq (t:=28906) rfl
  have h137 : Residue 17 105601 137 6788 := h68.bit (t:=579424) rfl
  have h275 : Residue 17 105601 275 65431 := h137.bit (t:=7417) rfl
  have h550 : Residue 17 105601 550 45620 := h275.sq (t:=40541) rfl
  have h1100 : Residue 17 105601 1100 105493 := h550.sq (t:=19707) rfl
  have h2200 : Residue 17 105601 2200 11664 := h1100.sq (t:=105385) rfl
  have h4400 : Residue 17 105601 4400 34808 := h2200.sq (t:=1288) rfl
  have h8800 : Residue 17 105601 8800 36591 := h4400.sq (t:=11473) rfl
  have h17600 : Residue 17 105601 17600 91803 := h8800.sq (t:=12678) rfl
  have h35200 : Residue 17 105601 35200 91802 := h17600.sq (t:=79807) rfl
  have f3 : Tests 17 105601 105600 3 := Tests.leaf primeThree.arith (t:=35200) rfl
    (h35200.miss (by decide) (by decide) (by decide))
  have h5 : Residue 17 105601 5 47044 := h2.bit (t:=13) rfl
  have h10 : Residue 17 105601 10 57779 := h5.sq (t:=20957) rfl
  have h20 : Residue 17 105601 20 48428 := h10.sq (t:=31613) rfl
  have h41 : Residue 17 105601 41 58179 := h20.bit (t:=377549) rfl
  have h82 : Residue 17 105601 82 72789 := h41.sq (t:=32052) rfl
  have h165 : Residue 17 105601 165 5129 := h82.bit (t:=852928) rfl
  have h330 : Residue 17 105601 330 11992 := h165.sq (t:=249) rfl
  have h660 : Residue 17 105601 660 85103 := h330.sq (t:=1361) rfl
  have h1320 : Residue 17 105601 1320 87226 := h660.sq (t:=68583) rfl
  have h2640 : Residue 17 105601 2640 34228 := h1320.sq (t:=72048) rfl
  have h5280 : Residue 17 105601 5280 18490 := h2640.sq (t:=11094) rfl
  have h10560 : Residue 17 105601 10560 49663 := h5280.sq (t:=3237) rfl
  have h21120 : Residue 17 105601 21120 102214 := h10560.sq (t:=23355) rfl
  have f5 : Tests 17 105601 105600 5 := Tests.leaf five_prime.arith (t:=21120) rfl
    (h21120.miss (by decide) (by decide) (by decide))
  have h9 : Residue 17 105601 9 65517 := h4.bit (t:=1122980) rfl
  have h18 : Residue 17 105601 18 7841 := h9.sq (t:=40648) rfl
  have h37 : Residue 17 105601 37 48680 := h18.bit (t:=9897) rfl
  have h75 : Residue 17 105601 75 911 := h37.bit (t:=381489) rfl
  have h150 : Residue 17 105601 150 90714 := h75.sq (t:=7) rfl
  have h300 : Residue 17 105601 300 71871 := h150.sq (t:=77925) rfl
  have h600 : Residue 17 105601 600 73327 := h300.sq (t:=48914) rfl
  have h1200 : Residue 17 105601 1200 68413 := h600.sq (t:=50916) rfl
  have h2400 : Residue 17 105601 2400 102249 := h1200.sq (t:=44320) rfl
  have h4800 : Residue 17 105601 4800 42198 := h2400.sq (t:=99003) rfl
  have h9600 : Residue 17 105601 9600 27142 := h4800.sq (t:=16862) rfl
  have f11 : Tests 17 105601 105600 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=9600) rfl
    (h9600.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h105600 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f2.pair f3)).pair (f5.pair (f5.pair f11))))

theorem prime_105601 : Prime 105601 := lucas (a:=17) (k:=105600) (by decide) rfl ord_17_105601_105600

theorem test_6825_105601 : Case 720719999 Allowed 105601 6825 1 := by
  exact composite_q (nonprime (a:=2) (b:=3413) (by decide) (by decide) rfl)

theorem node_6825_105600_1 : Node 720719999 26847 Allowed 6825 105600 1 :=
  leaf (major (b:=1) prime_105601 rfl test_6825_105601)
theorem node_525_1372800_1 : Node 720719999 26847 Allowed 525 1372800 1 :=
  leaf (split_factor (a:=391) (b:=3511) (tiny (r:=391) (by decide) (by decide)) (tiny (r:=3511) (by decide) (by decide)))
theorem node_525_105600_13 : Node 720719999 26847 Allowed 525 105600 13 :=
  fork (r:=13) (m:=1) (a:=525) (b:=105600) Spectrum.Records.prime_13 node_6825_105600_1 node_525_1372800_1
theorem node_525_9600_143 : Node 720719999 26847 Allowed 525 9600 143 :=
  fork (r:=11) (m:=13) (a:=525) (b:=9600) Spectrum.Records.prime_11 node_5775_9600_13 node_525_105600_13
theorem node_10725_67200_1 : Node 720719999 26847 Allowed 10725 67200 1 :=
  leaf (split_factor (a:=1003) (b:=67) (tiny (r:=1003) (by decide) (by decide)) (tiny (r:=67) (by decide) (by decide)))
theorem ord_2_45979_45978 : Order 2 45979 45978 := by
  have h0 := Residue.one 2 45979
  have h1 : Residue 2 45979 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 45979 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 45979 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 45979 11 2048 := h5.bit (t:=0) rfl
  have h22 : Residue 2 45979 22 10215 := h11.sq (t:=91) rfl
  have h44 : Residue 2 45979 44 19874 := h22.sq (t:=2269) rfl
  have h89 : Residue 2 45979 89 32532 := h44.bit (t:=17180) rfl
  have h179 : Residue 2 45979 179 18783 := h89.bit (t:=46035) rfl
  have h359 : Residue 2 45979 359 8444 := h179.bit (t:=15346) rfl
  have h718 : Residue 2 45979 718 33686 := h359.sq (t:=1550) rfl
  have h1436 : Residue 2 45979 1436 30855 := h718.sq (t:=24679) rfl
  have h2873 : Residue 2 45979 2873 25681 := h1436.bit (t:=41411) rfl
  have h5747 : Residue 2 45979 5747 27949 := h2873.bit (t:=28687) rfl
  have h11494 : Residue 2 45979 11494 9370 := h5747.sq (t:=16989) rfl
  have h22989 : Residue 2 45979 22989 45978 := h11494.bit (t:=3818) rfl
  have h45978 : Residue 2 45979 45978 1 := h22989.sq (t:=45977) rfl
  have f2 : Tests 2 45979 45978 2 := Tests.leaf primeTwo.arith (t:=22989) rfl
    (h22989.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 45979 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 45979 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 45979 14 16384 := h7.sq (t:=0) rfl
  have h29 : Residue 2 45979 29 20108 := h14.bit (t:=11676) rfl
  have h59 : Residue 2 45979 59 30655 := h29.bit (t:=17587) rfl
  have h119 : Residue 2 45979 119 20446 := h59.bit (t:=40876) rfl
  have h239 : Residue 2 45979 239 41675 := h119.bit (t:=18183) rfl
  have h478 : Residue 2 45979 478 40858 := h239.sq (t:=37773) rfl
  have h957 : Residue 2 45979 957 33222 := h478.bit (t:=72614) rfl
  have h1915 : Residue 2 45979 1915 42736 := h957.bit (t:=48008) rfl
  have h3831 : Residue 2 45979 3831 21695 := h1915.bit (t:=79443) rfl
  have h7663 : Residue 2 45979 7663 17983 := h3831.bit (t:=20473) rfl
  have h15326 : Residue 2 45979 15326 17982 := h7663.sq (t:=7033) rfl
  have f3 : Tests 2 45979 45978 3 := Tests.leaf primeThree.arith (t:=15326) rfl
    (h15326.miss (by decide) (by decide) (by decide))
  have h4 : Residue 2 45979 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 45979 9 512 := h4.bit (t:=0) rfl
  have h18 : Residue 2 45979 18 32249 := h9.sq (t:=5) rfl
  have h36 : Residue 2 45979 36 44979 := h18.sq (t:=22618) rfl
  have h72 : Residue 2 45979 72 34441 := h36.sq (t:=44000) rfl
  have h145 : Residue 2 45979 145 32478 := h72.bit (t:=51596) rfl
  have h291 : Residue 2 45979 291 32490 := h145.bit (t:=45882) rfl
  have h582 : Residue 2 45979 582 14218 := h291.sq (t:=22958) rfl
  have f79 : Tests 2 45979 45978 79 := Tests.leaf Spectrum.Records.prime_79.arith (t:=582) rfl
    (h582.miss (by decide) (by decide) (by decide))
  have h118 : Residue 2 45979 118 10223 := h59.sq (t:=20438) rfl
  have h237 : Residue 2 45979 237 44903 := h118.bit (t:=4545) rfl
  have h474 : Residue 2 45979 474 8301 := h237.sq (t:=43852) rfl
  have f97 : Tests 2 45979 45978 97 := Tests.leaf prime_97.arith (t:=474) rfl
    (h474.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h45978 ((f2.pair f3).pair (f79.pair f97))

theorem prime_45979 : Prime 45979 := lucas (a:=2) (k:=45978) (by decide) rfl ord_2_45979_45978

theorem test_825_45979 : Case 720719999 Allowed 45979 825 19 := by
  exact lower_tail (by decide)

theorem node_825_873600_1 : Node 720719999 26847 Allowed 825 873600 1 :=
  leaf (split_factor (a:=45979) (b:=19) (major (b:=19) prime_45979 rfl test_825_45979) (tiny (r:=19) (by decide) (by decide)))
theorem node_825_67200_13 : Node 720719999 26847 Allowed 825 67200 13 :=
  fork (r:=13) (m:=1) (a:=825) (b:=67200) Spectrum.Records.prime_13 node_10725_67200_1 node_825_873600_1
theorem ord_37_739201_739200 : Order 37 739201 739200 := by
  have h0 := Residue.one 37 739201
  have h1 : Residue 37 739201 1 37 := h0.bit (t:=0) rfl
  have h2 : Residue 37 739201 2 1369 := h1.sq (t:=0) rfl
  have h5 : Residue 37 739201 5 598264 := h2.bit (t:=93) rfl
  have h11 : Residue 37 739201 11 298618 := h5.bit (t:=17915334) rfl
  have h22 : Residue 37 739201 22 675691 := h11.sq (t:=120633) rfl
  have h45 : Residue 37 739201 45 736207 := h22.bit (t:=22852590) rfl
  have h90 : Residue 37 739201 90 93624 := h45.sq (t:=733225) rfl
  have h180 : Residue 37 739201 180 7918 := h90.sq (t:=11858) rfl
  have h360 : Residue 37 739201 360 601840 := h180.sq (t:=84) rfl
  have h721 : Residue 37 739201 721 692256 := h360.bit (t:=18130144) rfl
  have h1443 : Residue 37 739201 1443 559615 := h721.bit (t:=23986817) rfl
  have h2887 : Residue 37 739201 2887 426553 := h1443.bit (t:=15675372) rfl
  have h5775 : Residue 37 739201 5775 304527 := h2887.bit (t:=9107206) rfl
  have h11550 : Residue 37 739201 11550 232274 := h5775.sq (t:=125455) rfl
  have h23100 : Residue 37 739201 23100 626091 := h11550.sq (t:=72985) rfl
  have h46200 : Residue 37 739201 46200 520393 := h23100.sq (t:=530288) rfl
  have h92400 : Residue 37 739201 92400 370496 := h46200.sq (t:=366353) rfl
  have h184800 : Residue 37 739201 184800 617120 := h92400.sq (t:=185696) rfl
  have h369600 : Residue 37 739201 369600 739200 := h184800.sq (t:=515200) rfl
  have h739200 : Residue 37 739201 739200 1 := h369600.sq (t:=739199) rfl
  have f2 : Tests 37 739201 739200 2 := Tests.leaf primeTwo.arith (t:=369600) rfl
    (h369600.miss (by decide) (by decide) (by decide))
  have h3 : Residue 37 739201 3 50653 := h1.bit (t:=0) rfl
  have h7 : Residue 37 739201 7 727909 := h3.bit (t:=128424) rfl
  have h15 : Residue 37 739201 15 261986 := h7.bit (t:=26521211) rfl
  have h30 : Residue 37 739201 30 372944 := h15.sq (t:=92852) rfl
  have h60 : Residue 37 739201 60 645378 := h30.sq (t:=188158) rfl
  have h120 : Residue 37 739201 120 349821 := h60.sq (t:=563463) rfl
  have h240 : Residue 37 739201 240 6491 := h120.sq (t:=165550) rfl
  have h481 : Residue 37 739201 481 688289 := h240.bit (t:=2108) rfl
  have h962 : Residue 37 739201 962 393038 := h481.sq (t:=640883) rfl
  have h1925 : Residue 37 739201 1925 190736 := h962.bit (t:=7732292) rfl
  have h3850 : Residue 37 739201 3850 444481 := h1925.sq (t:=49215) rfl
  have h7700 : Residue 37 739201 7700 64895 := h3850.sq (t:=267266) rfl
  have h15400 : Residue 37 739201 15400 132928 := h7700.sq (t:=5697) rfl
  have h30800 : Residue 37 739201 30800 731681 := h15400.sq (t:=23903) rfl
  have h61600 : Residue 37 739201 61600 371124 := h30800.sq (t:=724237) rfl
  have h123200 : Residue 37 739201 123200 657850 := h61600.sq (t:=186326) rfl
  have h246400 : Residue 37 739201 246400 657849 := h123200.sq (t:=585451) rfl
  have f3 : Tests 37 739201 739200 3 := Tests.leaf primeThree.arith (t:=246400) rfl
    (h246400.miss (by decide) (by decide) (by decide))
  have h4 : Residue 37 739201 4 395759 := h2.sq (t:=2) rfl
  have h9 : Residue 37 739201 9 64473 := h4.bit (t:=7839724) rfl
  have h18 : Residue 37 739201 18 240506 := h9.sq (t:=5623) rfl
  have h36 : Residue 37 739201 36 657786 := h18.sq (t:=78250) rfl
  have h72 : Residue 37 739201 72 726059 := h36.sq (t:=585337) rfl
  have h144 : Residue 37 739201 144 478331 := h72.sq (t:=713150) rfl
  have h288 : Residue 37 739201 288 95237 := h144.sq (t:=309524) rfl
  have h577 : Residue 37 739201 577 369459 := h288.bit (t:=453994) rfl
  have h1155 : Residue 37 739201 1155 556023 := h577.bit (t:=6832374) rfl
  have h2310 : Residue 37 739201 2310 367892 := h1155.sq (t:=418237) rfl
  have h4620 : Residue 37 739201 4620 516569 := h2310.sq (t:=183095) rfl
  have h9240 : Residue 37 739201 9240 101972 := h4620.sq (t:=360989) rfl
  have h18480 : Residue 37 739201 18480 687518 := h9240.sq (t:=14066) rfl
  have h36960 : Residue 37 739201 36960 399276 := h18480.sq (t:=639448) rfl
  have h73920 : Residue 37 739201 73920 62109 := h36960.sq (t:=215667) rfl
  have h147840 : Residue 37 739201 147840 377063 := h73920.sq (t:=5218) rfl
  have f5 : Tests 37 739201 739200 5 := Tests.leaf five_prime.arith (t:=147840) rfl
    (h147840.miss (by decide) (by decide) (by decide))
  have h6 : Residue 37 739201 6 698939 := h3.sq (t:=3470) rfl
  have h12 : Residue 37 739201 12 700052 := h6.sq (t:=660869) rfl
  have h25 : Residue 37 739201 25 30722 := h12.bit (t:=24530126) rfl
  have h51 : Residue 37 739201 51 54665 := h25.bit (t:=47243) rfl
  have h103 : Residue 37 739201 103 451951 := h51.bit (t:=149574) rfl
  have h206 : Residue 37 739201 206 729277 := h103.sq (t:=276324) rfl
  have h412 : Residue 37 739201 412 172043 := h206.sq (t:=719486) rfl
  have h825 : Residue 37 739201 825 262074 := h412.bit (t:=1481539) rfl
  have h1650 : Residue 37 739201 1650 659762 := h825.sq (t:=92914) rfl
  have h3300 : Residue 37 739201 3300 734985 := h1650.sq (t:=588859) rfl
  have h6600 : Residue 37 739201 6600 33832 := h3300.sq (t:=730793) rfl
  have h13200 : Residue 37 739201 13200 321076 := h6600.sq (t:=1548) rfl
  have h26400 : Residue 37 739201 26400 87115 := h13200.sq (t:=139461) rfl
  have h52800 : Residue 37 739201 52800 385759 := h26400.sq (t:=10266) rfl
  have h105600 : Residue 37 739201 105600 713570 := h52800.sq (t:=201311) rfl
  have f7 : Tests 37 739201 739200 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=105600) rfl
    (h105600.miss (by decide) (by decide) (by decide))
  have h8 : Residue 37 739201 8 321397 := h4.sq (t:=211884) rfl
  have h16 : Residue 37 739201 16 83869 := h8.sq (t:=139740) rfl
  have h32 : Residue 37 739201 32 511646 := h16.sq (t:=9515) rfl
  have h65 : Residue 37 739201 65 304663 := h32.bit (t:=13103229) rfl
  have h131 : Residue 37 739201 131 440460 := h65.bit (t:=4645993) rfl
  have h262 : Residue 37 739201 262 230748 := h131.sq (t:=262452) rfl
  have h525 : Residue 37 739201 525 423739 := h262.bit (t:=2665109) rfl
  have h1050 : Residue 37 739201 1050 599618 := h525.sq (t:=242903) rfl
  have h2100 : Residue 37 739201 2100 293132 := h1050.sq (t:=486392) rfl
  have h4200 : Residue 37 739201 4200 166782 := h2100.sq (t:=116242) rfl
  have h8400 : Residue 37 739201 8400 101894 := h4200.sq (t:=37630) rfl
  have h16800 : Residue 37 739201 16800 309191 := h8400.sq (t:=14045) rfl
  have h33600 : Residue 37 739201 33600 426754 := h16800.sq (t:=129327) rfl
  have h67200 : Residue 37 739201 67200 547744 := h33600.sq (t:=246372) rfl
  have f11 : Tests 37 739201 739200 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=67200) rfl
    (h67200.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h739200 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f3.pair f5)).pair (f5.pair (f7.pair f11))))

theorem prime_739201 : Prime 739201 := lucas (a:=37) (k:=739200) (by decide) rfl ord_37_739201_739200

theorem test_975_739201 : Case 720719999 Allowed 739201 975 1 := by
  exact composite_q (nonprime (a:=2) (b:=488) (by decide) (by decide) rfl)

theorem node_975_739200_1 : Node 720719999 26847 Allowed 975 739200 1 :=
  leaf (major (b:=1) prime_739201 rfl test_975_739201)
theorem ord_34_9609601_9609600 : Order 34 9609601 9609600 := by
  have h0 := Residue.one 34 9609601
  have h1 : Residue 34 9609601 1 34 := h0.bit (t:=0) rfl
  have h2 : Residue 34 9609601 2 1156 := h1.sq (t:=0) rfl
  have h4 : Residue 34 9609601 4 1336336 := h2.sq (t:=0) rfl
  have h9 : Residue 34 9609601 9 6924897 := h4.bit (t:=6318367) rfl
  have h18 : Residue 34 9609601 18 2385571 := h9.sq (t:=4990238) rfl
  have h36 : Residue 34 9609601 36 8749427 := h18.sq (t:=592214) rfl
  have h73 : Residue 34 9609601 73 5694726 := h36.bit (t:=270852460) rfl
  have h146 : Residue 34 9609601 146 8945937 := h73.sq (t:=3374739) rfl
  have h293 : Residue 34 9609601 293 2075296 := h146.bit (t:=283155650) rfl
  have h586 : Residue 34 9609601 586 3292234 := h293.sq (t:=448182) rfl
  have h1173 : Residue 34 9609601 1173 2648624 := h586.bit (t:=38349080) rfl
  have h2346 : Residue 34 9609601 2346 8171356 := h1173.sq (t:=730020) rfl
  have h4692 : Residue 34 9609601 4692 5187967 := h2346.sq (t:=6948369) rfl
  have h9384 : Residue 34 9609601 9384 8289845 := h4692.sq (t:=2800844) rfl
  have h18768 : Residue 34 9609601 18768 6108685 := h9384.sq (t:=7151340) rfl
  have h37537 : Residue 34 9609601 37537 5076745 := h18768.bit (t:=132028905) rfl
  have h75075 : Residue 34 9609601 75075 5403071 := h37537.bit (t:=91189379) rfl
  have h150150 : Residue 34 9609601 150150 5989924 := h75075.sq (t:=3037917) rfl
  have h300300 : Residue 34 9609601 300300 4854495 := h150150.sq (t:=3733681) rfl
  have h600600 : Residue 34 9609601 600600 7083074 := h300300.sq (t:=2452351) rfl
  have h1201200 : Residue 34 9609601 1201200 7463863 := h600600.sq (t:=5220813) rfl
  have h2402400 : Residue 34 9609601 2402400 1095120 := h1201200.sq (t:=5797249) rfl
  have h4804800 : Residue 34 9609601 4804800 9609600 := h2402400.sq (t:=124800) rfl
  have h9609600 : Residue 34 9609601 9609600 1 := h4804800.sq (t:=9609599) rfl
  have f2 : Tests 34 9609601 9609600 2 := Tests.leaf primeTwo.arith (t:=4804800) rfl
    (h4804800.miss (by decide) (by decide) (by decide))
  have h3 : Residue 34 9609601 3 39304 := h1.bit (t:=0) rfl
  have h6 : Residue 34 9609601 6 7268256 := h3.sq (t:=160) rfl
  have h12 : Residue 34 9609601 12 3422565 := h6.sq (t:=5497371) rfl
  have h24 : Residue 34 9609601 24 1313841 := h12.sq (t:=1218984) rfl
  have h48 : Residue 34 9609601 48 5545651 := h24.sq (t:=179630) rfl
  have h97 : Residue 34 9609601 97 6040774 := h48.bit (t:=108812460) rfl
  have h195 : Residue 34 9609601 195 9412525 := h97.bit (t:=129109659) rfl
  have h391 : Residue 34 9609601 391 1751767 := h195.bit (t:=313462683) rfl
  have h782 : Residue 34 9609601 782 5686954 := h391.sq (t:=319335) rfl
  have h1564 : Residue 34 9609601 1564 6906182 := h782.sq (t:=3365534) rfl
  have h3128 : Residue 34 9609601 3128 7564223 := h1564.sq (t:=4963301) rfl
  have h6256 : Residue 34 9609601 6256 2538731 := h3128.sq (t:=5954198) rfl
  have h12512 : Residue 34 9609601 12512 5309262 := h6256.sq (t:=670699) rfl
  have h25025 : Residue 34 9609601 25025 3149009 := h12512.bit (t:=99733687) rfl
  have h50050 : Residue 34 9609601 50050 4704570 := h25025.sq (t:=1031911) rfl
  have h100100 : Residue 34 9609601 100100 1717685 := h50050.sq (t:=2303215) rfl
  have h200200 : Residue 34 9609601 200200 5964195 := h100100.sq (t:=307030) rfl
  have h400400 : Residue 34 9609601 400400 2216350 := h200200.sq (t:=3701675) rfl
  have h800800 : Residue 34 9609601 800800 312123 := h400400.sq (t:=511177) rfl
  have h1601600 : Residue 34 9609601 1601600 8241792 := h800800.sq (t:=10137) rfl
  have h3203200 : Residue 34 9609601 3203200 8241791 := h1601600.sq (t:=7068673) rfl
  have f3 : Tests 34 9609601 9609600 3 := Tests.leaf primeThree.arith (t:=3203200) rfl
    (h3203200.miss (by decide) (by decide) (by decide))
  have h7 : Residue 34 9609601 7 6880679 := h3.bit (t:=5465) rfl
  have h14 : Residue 34 9609601 14 6939129 := h7.sq (t:=4926712) rfl
  have h29 : Residue 34 9609601 29 4614776 := h14.bit (t:=170366218) rfl
  have h58 : Residue 34 9609601 58 3637243 := h29.sq (t:=2216133) rfl
  have h117 : Residue 34 9609601 117 2546270 := h58.bit (t:=46807796) rfl
  have h234 : Residue 34 9609601 234 8433412 := h117.sq (t:=674688) rfl
  have h469 : Residue 34 9609601 469 2569395 := h234.bit (t:=251640301) rfl
  have h938 : Residue 34 9609601 938 4388626 := h469.sq (t:=686999) rfl
  have h1876 : Residue 34 9609601 1876 4973227 := h938.sq (t:=2004249) rfl
  have h3753 : Residue 34 9609601 3753 2892309 := h1876.bit (t:=87508477) rfl
  have h7507 : Residue 34 9609601 7507 777915 := h3753.bit (t:=29598039) rfl
  have h15015 : Residue 34 9609601 15015 4266146 := h7507.bit (t:=2141104) rfl
  have h30030 : Residue 34 9609601 30030 3584977 := h15015.sq (t:=1893939) rfl
  have h60060 : Residue 34 9609601 60060 6740311 := h30030.sq (t:=1337418) rfl
  have h120120 : Residue 34 9609601 120120 1248971 := h60060.sq (t:=4727750) rfl
  have h240240 : Residue 34 9609601 240240 2028511 := h120120.sq (t:=162330) rfl
  have h480480 : Residue 34 9609601 480480 6509719 := h240240.sq (t:=428202) rfl
  have h960960 : Residue 34 9609601 960960 3749959 := h480480.sq (t:=4409802) rfl
  have h1921920 : Residue 34 9609601 1921920 2097533 := h960960.sq (t:=1463348) rfl
  have f5 : Tests 34 9609601 9609600 5 := Tests.leaf five_prime.arith (t:=1921920) rfl
    (h1921920.miss (by decide) (by decide) (by decide))
  have h5 : Residue 34 9609601 5 6997020 := h2.bit (t:=4) rfl
  have h10 : Residue 34 9609601 10 4816074 := h5.sq (t:=5094726) rfl
  have h20 : Residue 34 9609601 20 9374190 := h10.sq (t:=2413686) rfl
  have h41 : Residue 34 9609601 41 1788037 := h20.bit (t:=310914563) rfl
  have h83 : Residue 34 9609601 83 7358881 := h41.bit (t:=11311665) rfl
  have h167 : Residue 34 9609601 167 2207961 := h83.bit (t:=191600713) rfl
  have h335 : Residue 34 9609601 335 5276615 := h167.bit (t:=17248699) rfl
  have h670 : Residue 34 9609601 670 112845 := h335.sq (t:=2897380) rfl
  have h1340 : Residue 34 9609601 1340 1272700 := h670.sq (t:=1325) rfl
  have h2681 : Residue 34 9609601 2681 1933863 := h1340.bit (t:=5730937) rfl
  have h5362 : Residue 34 9609601 5362 23993 := h2681.sq (t:=389176) rfl
  have h10725 : Residue 34 9609601 10725 7430030 := h5362.bit (t:=2036) rfl
  have h21450 : Residue 34 9609601 21450 4270489 := h10725.sq (t:=5744811) rfl
  have h42900 : Residue 34 9609601 42900 4350124 := h21450.sq (t:=1897797) rfl
  have h85800 : Residue 34 9609601 85800 6580540 := h42900.sq (t:=1969236) rfl
  have h171600 : Residue 34 9609601 171600 1945325 := h85800.sq (t:=4506275) rfl
  have h343200 : Residue 34 9609601 343200 9262623 := h171600.sq (t:=393802) rfl
  have h686400 : Residue 34 9609601 686400 4651156 := h343200.sq (t:=8928173) rfl
  have h1372800 : Residue 34 9609601 1372800 3049924 := h686400.sq (t:=2251212) rfl
  have f7 : Tests 34 9609601 9609600 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=1372800) rfl
    (h1372800.miss (by decide) (by decide) (by decide))
  have h13 : Residue 34 9609601 13 1051998 := h6.bit (t:=186910626) rfl
  have h26 : Residue 34 9609601 26 483238 := h13.sq (t:=115166) rfl
  have h53 : Residue 34 9609601 53 259676 := h26.bit (t:=826220) rfl
  have h106 : Residue 34 9609601 106 1054759 := h53.sq (t:=7017) rfl
  have h213 : Residue 34 9609601 213 1328928 := h106.bit (t:=3936226) rfl
  have h426 : Residue 34 9609601 426 6767005 := h213.sq (t:=183779) rfl
  have h853 : Residue 34 9609601 853 982423 := h426.bit (t:=162019227) rfl
  have h1706 : Residue 34 9609601 1706 5064893 := h853.sq (t:=100436) rfl
  have h3412 : Residue 34 9609601 3412 3724717 := h1706.sq (t:=2669532) rfl
  have h6825 : Residue 34 9609601 6825 3448746 := h3412.bit (t:=49086280) rfl
  have h13650 : Residue 34 9609601 13650 7376412 := h6825.sq (t:=1237704) rfl
  have h27300 : Residue 34 9609601 27300 40347 := h13650.sq (t:=5662197) rfl
  have h54600 : Residue 34 9609601 54600 3857840 := h27300.sq (t:=169) rfl
  have h109200 : Residue 34 9609601 109200 2259244 := h54600.sq (t:=1548756) rfl
  have h218400 : Residue 34 9609601 218400 5441982 := h109200.sq (t:=531154) rfl
  have h436800 : Residue 34 9609601 436800 1828893 := h218400.sq (t:=3081831) rfl
  have h873600 : Residue 34 9609601 873600 6956576 := h436800.sq (t:=348073) rfl
  have f11 : Tests 34 9609601 9609600 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=873600) rfl
    (h873600.miss (by decide) (by decide) (by decide))
  have h11 : Residue 34 9609601 11 383299 := h5.bit (t:=173220701) rfl
  have h22 : Residue 34 9609601 22 6543313 := h11.sq (t:=15288) rfl
  have h45 : Residue 34 9609601 45 533383 := h22.bit (t:=151484763) rfl
  have h90 : Residue 34 9609601 90 5187084 := h45.sq (t:=29605) rfl
  have h180 : Residue 34 9609601 180 5069565 := h90.sq (t:=2799891) rfl
  have h360 : Residue 34 9609601 360 5408366 := h180.sq (t:=2674459) rfl
  have h721 : Residue 34 9609601 721 8224360 := h360.bit (t:=103491744) rfl
  have h1443 : Residue 34 9609601 1443 600666 := h721.bit (t:=239319334) rfl
  have h2887 : Residue 34 9609601 2887 3676349 := h1443.bit (t:=1276555) rfl
  have h5775 : Residue 34 9609601 5775 7451115 := h2887.bit (t:=47819719) rfl
  have h11550 : Residue 34 9609601 11550 520962 := h5775.sq (t:=5777463) rfl
  have h23100 : Residue 34 9609601 23100 7054002 := h11550.sq (t:=28242) rfl
  have h46200 : Residue 34 9609601 46200 7415560 := h23100.sq (t:=5178044) rfl
  have h92400 : Residue 34 9609601 92400 1603943 := h46200.sq (t:=5722457) rfl
  have h184800 : Residue 34 9609601 184800 8425135 := h92400.sq (t:=267714) rfl
  have h369600 : Residue 34 9609601 369600 6007161 := h184800.sq (t:=7386664) rfl
  have h739200 : Residue 34 9609601 739200 9604721 := h369600.sq (t:=3755200) rfl
  have f13 : Tests 34 9609601 9609600 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=739200) rfl
    (h739200.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h9609600 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f3.pair f5)).pair ((f5.pair f7).pair (f11.pair f13))))

theorem prime_9609601 : Prime 9609601 := lucas (a:=34) (k:=9609600) (by decide) rfl ord_34_9609601_9609600

theorem test_75_9609601 : Case 720719999 Allowed 9609601 75 1 := by
  exact composite_q (nonprime (a:=2) (b:=38) (by decide) (by decide) rfl)

theorem node_75_9609600_1 : Node 720719999 26847 Allowed 75 9609600 1 :=
  leaf (major (b:=1) prime_9609601 rfl test_75_9609601)
theorem node_75_739200_13 : Node 720719999 26847 Allowed 75 739200 13 :=
  fork (r:=13) (m:=1) (a:=75) (b:=739200) Spectrum.Records.prime_13 node_975_739200_1 node_75_9609600_1
theorem node_75_67200_143 : Node 720719999 26847 Allowed 75 67200 143 :=
  fork (r:=11) (m:=13) (a:=75) (b:=67200) Spectrum.Records.prime_11 node_825_67200_13 node_75_739200_13
theorem node_75_9600_1001 : Node 720719999 26847 Allowed 75 9600 1001 :=
  fork (r:=7) (m:=143) (a:=75) (b:=9600) Spectrum.Records.prime_7 node_525_9600_143 node_75_67200_143
theorem node_75_1920_5005 : Node 720719999 26847 Allowed 75 1920 5005 :=
  fork (r:=5) (m:=1001) (a:=75) (b:=1920) five_prime node_375_1920_1001 node_75_9600_1001
theorem node_75_384_25025 : Node 720719999 26847 Allowed 75 384 25025 :=
  fork (r:=5) (m:=5005) (a:=75) (b:=384) five_prime node_375_384_5005 node_75_1920_5005
theorem node_15015_48000_1 : Node 720719999 26847 Allowed 15015 48000 1 :=
  leaf (split_factor (a:=23) (b:=2087) (tiny (r:=23) (by decide) (by decide)) (tiny (r:=2087) (by decide) (by decide)))
theorem node_1155_624000_1 : Node 720719999 26847 Allowed 1155 624000 1 :=
  leaf (split_factor (a:=679) (b:=919) (tiny (r:=679) (by decide) (by decide)) (tiny (r:=919) (by decide) (by decide)))
theorem node_1155_48000_13 : Node 720719999 26847 Allowed 1155 48000 13 :=
  fork (r:=13) (m:=1) (a:=1155) (b:=48000) Spectrum.Records.prime_13 node_15015_48000_1 node_1155_624000_1
theorem ord_13_528001_528000 : Order 13 528001 528000 := by
  have h0 := Residue.one 13 528001
  have h1 : Residue 13 528001 1 13 := h0.bit (t:=0) rfl
  have h2 : Residue 13 528001 2 169 := h1.sq (t:=0) rfl
  have h4 : Residue 13 528001 4 28561 := h2.sq (t:=0) rfl
  have h8 : Residue 13 528001 8 497177 := h4.sq (t:=1544) rfl
  have h16 : Residue 13 528001 16 245177 := h8.sq (t:=468152) rfl
  have h32 : Residue 13 528001 32 431482 := h16.sq (t:=113847) rfl
  have h64 : Residue 13 528001 64 395718 := h32.sq (t:=352606) rfl
  have h128 : Residue 13 528001 128 310948 := h64.sq (t:=296576) rfl
  have h257 : Residue 13 528001 257 246565 := h128.bit (t:=2380587) rfl
  have h515 : Residue 13 528001 515 265099 := h257.bit (t:=1496826) rfl
  have h1031 : Residue 13 528001 1031 243100 := h515.bit (t:=1730313) rfl
  have h2062 : Residue 13 528001 2062 42073 := h1031.sq (t:=111927) rfl
  have h4125 : Residue 13 528001 4125 445695 := h2062.bit (t:=43582) rfl
  have h8250 : Residue 13 528001 8250 24806 := h4125.sq (t:=376219) rfl
  have h16500 : Residue 13 528001 16500 216471 := h8250.sq (t:=1165) rfl
  have h33000 : Residue 13 528001 33000 133092 := h16500.sq (t:=88749) rfl
  have h66000 : Residue 13 528001 66000 102916 := h33000.sq (t:=33548) rfl
  have h132000 : Residue 13 528001 132000 2996 := h66000.sq (t:=20060) rfl
  have h264000 : Residue 13 528001 264000 528000 := h132000.sq (t:=16) rfl
  have h528000 : Residue 13 528001 528000 1 := h264000.sq (t:=527999) rfl
  have f2 : Tests 13 528001 528000 2 := Tests.leaf primeTwo.arith (t:=264000) rfl
    (h264000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 13 528001 5 371293 := h2.bit (t:=0) rfl
  have h10 : Residue 13 528001 10 70754 := h5.sq (t:=261095) rfl
  have h21 : Residue 13 528001 21 379452 := h10.bit (t:=123256) rfl
  have h42 : Residue 13 528001 42 59608 := h21.sq (t:=272696) rfl
  have h85 : Residue 13 528001 85 422151 := h42.bit (t:=87481) rfl
  have h171 : Residue 13 528001 171 8639 := h85.bit (t:=4387774) rfl
  have h343 : Residue 13 528001 343 282336 := h171.bit (t:=1837) rfl
  have h687 : Residue 13 528001 687 81006 := h343.bit (t:=1962642) rfl
  have h1375 : Residue 13 528001 1375 210905 := h687.bit (t:=161563) rfl
  have h2750 : Residue 13 528001 2750 2781 := h1375.sq (t:=84244) rfl
  have h5500 : Residue 13 528001 5500 341947 := h2750.sq (t:=14) rfl
  have h11000 : Residue 13 528001 11000 345356 := h5500.sq (t:=221453) rfl
  have h22000 : Residue 13 528001 22000 92845 := h11000.sq (t:=225891) rfl
  have h44000 : Residue 13 528001 44000 49699 := h22000.sq (t:=16326) rfl
  have h88000 : Residue 13 528001 88000 1923 := h44000.sq (t:=4678) rfl
  have h176000 : Residue 13 528001 176000 1922 := h88000.sq (t:=7) rfl
  have f3 : Tests 13 528001 528000 3 := Tests.leaf primeThree.arith (t:=176000) rfl
    (h176000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 13 528001 3 2197 := h1.bit (t:=0) rfl
  have h6 : Residue 13 528001 6 74800 := h3.sq (t:=9) rfl
  have h12 : Residue 13 528001 12 341404 := h6.sq (t:=10596) rfl
  have h25 : Residue 13 528001 25 308047 := h12.bit (t:=2869761) rfl
  have h51 : Residue 13 528001 51 68342 := h25.bit (t:=2336375) rfl
  have h103 : Residue 13 528001 103 173536 := h51.bit (t:=114996) rfl
  have h206 : Residue 13 528001 206 206261 := h103.sq (t:=57035) rfl
  have h412 : Residue 13 528001 412 447547 := h206.sq (t:=80574) rfl
  have h825 : Residue 13 528001 825 8139 := h412.bit (t:=4931578) rfl
  have h1650 : Residue 13 528001 1650 243196 := h825.sq (t:=125) rfl
  have h3300 : Residue 13 528001 3300 262401 := h1650.sq (t:=112015) rfl
  have h6600 : Residue 13 528001 6600 314396 := h3300.sq (t:=130405) rfl
  have h13200 : Residue 13 528001 13200 417611 := h6600.sq (t:=187205) rfl
  have h26400 : Residue 13 528001 26400 217021 := h13200.sq (t:=330300) rfl
  have h52800 : Residue 13 528001 52800 425241 := h26400.sq (t:=89200) rfl
  have h105600 : Residue 13 528001 105600 125601 := h52800.sq (t:=342480) rfl
  have f5 : Tests 13 528001 528000 5 := Tests.leaf five_prime.arith (t:=105600) rfl
    (h105600.miss (by decide) (by decide) (by decide))
  have h11 : Residue 13 528001 11 391801 := h5.bit (t:=3394236) rfl
  have h23 : Residue 13 528001 23 239267 := h11.bit (t:=3779546) rfl
  have h46 : Residue 13 528001 46 188864 := h23.sq (t:=108425) rfl
  have h93 : Residue 13 528001 93 202221 := h46.bit (t:=878227) rfl
  have h187 : Residue 13 528001 187 272092 := h93.bit (t:=1006841) rfl
  have h375 : Residue 13 528001 375 399228 := h187.bit (t:=1822804) rfl
  have h750 : Residue 13 528001 750 86123 := h375.sq (t:=301861) rfl
  have h1500 : Residue 13 528001 1500 341082 := h750.sq (t:=14047) rfl
  have h3000 : Residue 13 528001 3000 358390 := h1500.sq (t:=220334) rfl
  have h6000 : Residue 13 528001 6000 284837 := h3000.sq (t:=243263) rfl
  have h12000 : Residue 13 528001 12000 10910 := h6000.sq (t:=153659) rfl
  have h24000 : Residue 13 528001 24000 227875 := h12000.sq (t:=225) rfl
  have h48000 : Residue 13 528001 48000 229279 := h24000.sq (t:=98346) rfl
  have f11 : Tests 13 528001 528000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=48000) rfl
    (h48000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h528000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f3.pair f5)).pair (f5.pair (f5.pair f11))))

theorem prime_528001 : Prime 528001 := lucas (a:=13) (k:=528000) (by decide) rfl ord_13_528001_528000

theorem test_1365_528001 : Case 720719999 Allowed 528001 1365 1 := by
  exact composite_q (nonprime (a:=2) (b:=683) (by decide) (by decide) rfl)

theorem node_1365_528000_1 : Node 720719999 26847 Allowed 1365 528000 1 :=
  leaf (major (b:=1) prime_528001 rfl test_1365_528001)
theorem node_105_6864000_1 : Node 720719999 26847 Allowed 105 6864000 1 :=
  leaf (split_factor (a:=18703) (b:=367) (tiny (r:=18703) (by decide) (by decide)) (tiny (r:=367) (by decide) (by decide)))
theorem node_105_528000_13 : Node 720719999 26847 Allowed 105 528000 13 :=
  fork (r:=13) (m:=1) (a:=105) (b:=528000) Spectrum.Records.prime_13 node_1365_528000_1 node_105_6864000_1
theorem node_105_48000_143 : Node 720719999 26847 Allowed 105 48000 143 :=
  fork (r:=11) (m:=13) (a:=105) (b:=48000) Spectrum.Records.prime_11 node_1155_48000_13 node_105_528000_13
theorem node_2145_336000_1 : Node 720719999 26847 Allowed 2145 336000 1 :=
  leaf (split_factor (a:=277) (b:=1213) (tiny (r:=277) (by decide) (by decide)) (tiny (r:=1213) (by decide) (by decide)))
theorem node_165_4368000_1 : Node 720719999 26847 Allowed 165 4368000 1 :=
  leaf (split_factor (a:=5269) (b:=829) (tiny (r:=5269) (by decide) (by decide)) (tiny (r:=829) (by decide) (by decide)))
theorem node_165_336000_13 : Node 720719999 26847 Allowed 165 336000 13 :=
  fork (r:=13) (m:=1) (a:=165) (b:=336000) Spectrum.Records.prime_13 node_2145_336000_1 node_165_4368000_1
theorem ord_34_3696001_3696000 : Order 34 3696001 3696000 := by
  have h0 := Residue.one 34 3696001
  have h1 : Residue 34 3696001 1 34 := h0.bit (t:=0) rfl
  have h3 : Residue 34 3696001 3 39304 := h1.bit (t:=0) rfl
  have h7 : Residue 34 3696001 7 3175934 := h3.bit (t:=14210) rfl
  have h14 : Residue 34 3696001 14 27310 := h7.sq (t:=2729046) rfl
  have h28 : Residue 34 3696001 28 2939899 := h14.sq (t:=201) rfl
  have h56 : Residue 34 3696001 56 191726 := h28.sq (t:=2338475) rfl
  have h112 : Residue 34 3696001 112 2129131 := h56.sq (t:=9945) rfl
  have h225 : Residue 34 3696001 225 3581982 := h112.bit (t:=41701492) rfl
  have h451 : Residue 34 3696001 451 2844683 := h225.bit (t:=118030333) rfl
  have h902 : Residue 34 3696001 902 893036 := h451.sq (t:=2189453) rfl
  have h1804 : Residue 34 3696001 1804 1289519 := h902.sq (t:=215777) rfl
  have h3609 : Residue 34 3696001 3609 993413 := h1804.bit (t:=15296861) rfl
  have h7218 : Residue 34 3696001 7218 161559 := h3609.sq (t:=267010) rfl
  have h14437 : Residue 34 3696001 14437 1452245 := h7218.bit (t:=240109) rfl
  have h28875 : Residue 34 3696001 28875 2703739 := h14437.bit (t:=19401111) rfl
  have h57750 : Residue 34 3696001 57750 2474253 := h28875.sq (t:=1977868) rfl
  have h115500 : Residue 34 3696001 115500 1211644 := h57750.sq (t:=1656365) rfl
  have h231000 : Residue 34 3696001 231000 17528 := h115500.sq (t:=397208) rfl
  have h462000 : Residue 34 3696001 462000 462701 := h231000.sq (t:=83) rfl
  have h924000 : Residue 34 3696001 924000 1357476 := h462000.sq (t:=57925) rfl
  have h1848000 : Residue 34 3696001 1848000 3696000 := h924000.sq (t:=498576) rfl
  have h3696000 : Residue 34 3696001 3696000 1 := h1848000.sq (t:=3695999) rfl
  have f2 : Tests 34 3696001 3696000 2 := Tests.leaf primeTwo.arith (t:=1848000) rfl
    (h1848000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 34 3696001 2 1156 := h1.sq (t:=0) rfl
  have h4 : Residue 34 3696001 4 1336336 := h2.sq (t:=0) rfl
  have h9 : Residue 34 3696001 9 1250711 := h4.bit (t:=16427753) rfl
  have h18 : Residue 34 3696001 18 1022286 := h9.sq (t:=423235) rfl
  have h37 : Residue 34 3696001 37 1119340 := h18.bit (t:=9613724) rfl
  have h75 : Residue 34 3696001 75 3060606 := h37.bit (t:=11525794) rfl
  have h150 : Residue 34 3696001 150 1528792 := h75.sq (t:=2534444) rfl
  have h300 : Residue 34 3696001 300 1786904 := h150.sq (t:=632360) rfl
  have h601 : Residue 34 3696001 601 3164279 := h300.bit (t:=29373065) rfl
  have h1203 : Residue 34 3696001 1203 2714802 := h601.bit (t:=92107792) rfl
  have h2406 : Residue 34 3696001 2406 2353117 := h1203.sq (t:=1994087) rfl
  have h4812 : Residue 34 3696001 4812 3109541 := h2406.sq (t:=1498148) rfl
  have h9625 : Residue 34 3696001 9625 1534494 := h4812.bit (t:=88948660) rfl
  have h19250 : Residue 34 3696001 19250 1342950 := h9625.sq (t:=637086) rfl
  have h38500 : Residue 34 3696001 38500 2966537 := h19250.sq (t:=487963) rfl
  have h77000 : Residue 34 3696001 77000 767325 := h38500.sq (t:=2381044) rfl
  have h154000 : Residue 34 3696001 154000 3608322 := h77000.sq (t:=159303) rfl
  have h308000 : Residue 34 3696001 308000 3620962 := h154000.sq (t:=3522722) rfl
  have h616000 : Residue 34 3696001 616000 1841998 := h308000.sq (t:=3547446) rfl
  have h1232000 : Residue 34 3696001 1232000 1841997 := h616000.sq (t:=918007) rfl
  have f3 : Tests 34 3696001 3696000 3 := Tests.leaf primeThree.arith (t:=1232000) rfl
    (h1232000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 34 3696001 5 1083412 := h2.bit (t:=12) rfl
  have h11 : Residue 34 3696001 11 685525 := h5.bit (t:=10797771) rfl
  have h22 : Residue 34 3696001 22 1694476 := h11.sq (t:=127149) rfl
  have h45 : Residue 34 3696001 45 3466588 := h22.bit (t:=26412996) rfl
  have h90 : Residue 34 3696001 90 2966330 := h45.sq (t:=3251414) rfl
  have h180 : Residue 34 3696001 180 3432189 := h90.sq (t:=2380711) rfl
  have h360 : Residue 34 3696001 360 1072514 := h180.sq (t:=3187207) rfl
  have h721 : Residue 34 3696001 721 3681030 := h360.bit (t:=10581634) rfl
  have h1443 : Residue 34 3696001 1443 2990533 := h721.bit (t:=124648067) rfl
  have h2887 : Residue 34 3696001 2887 2868546 := h1443.bit (t:=82270480) rfl
  have h5775 : Residue 34 3696001 5775 3128373 := h2887.bit (t:=75695571) rfl
  have h11550 : Residue 34 3696001 11550 2659209 := h5775.sq (t:=2647920) rfl
  have h23100 : Residue 34 3696001 23100 112426 := h11550.sq (t:=1913255) rfl
  have h46200 : Residue 34 3696001 46200 2978057 := h23100.sq (t:=3419) rfl
  have h92400 : Residue 34 3696001 92400 2983677 := h46200.sq (t:=2399572) rfl
  have h184800 : Residue 34 3696001 184800 3679692 := h92400.sq (t:=2408637) rfl
  have h369600 : Residue 34 3696001 369600 3567410 := h184800.sq (t:=3663454) rfl
  have h739200 : Residue 34 3696001 739200 3432808 := h369600.sq (t:=3443292) rfl
  have f5 : Tests 34 3696001 3696000 5 := Tests.leaf five_prime.arith (t:=739200) rfl
    (h739200.miss (by decide) (by decide) (by decide))
  have h8 : Residue 34 3696001 8 797727 := h4.sq (t:=483169) rfl
  have h16 : Residue 34 3696001 16 2002352 := h8.sq (t:=172177) rfl
  have h32 : Residue 34 3696001 32 2735107 := h16.sq (t:=1084797) rfl
  have h64 : Residue 34 3696001 64 789421 := h32.sq (t:=2024028) rfl
  have h128 : Residue 34 3696001 128 2786631 := h64.sq (t:=168610) rfl
  have h257 : Residue 34 3696001 257 3311344 := h128.bit (t:=71434130) rfl
  have h515 : Residue 34 3696001 515 2946954 := h257.bit (t:=100868470) rfl
  have h1031 : Residue 34 3696001 1031 2893737 := h515.bit (t:=79890207) rfl
  have h2062 : Residue 34 3696001 2062 2215555 := h1031.sq (t:=2265614) rfl
  have h4125 : Residue 34 3696001 4125 937220 := h2062.bit (t:=45155630) rfl
  have h8250 : Residue 34 3696001 8250 818743 := h4125.sq (t:=237657) rfl
  have h16500 : Residue 34 3696001 16500 94680 := h8250.sq (t:=181369) rfl
  have h33000 : Residue 34 3696001 33000 1499975 := h16500.sq (t:=2425) rfl
  have h66000 : Residue 34 3696001 66000 2871880 := h33000.sq (t:=608745) rfl
  have h132000 : Residue 34 3696001 132000 1974882 := h66000.sq (t:=2231518) rfl
  have h264000 : Residue 34 3696001 264000 1906687 := h132000.sq (t:=1055237) rfl
  have h528000 : Residue 34 3696001 528000 2204351 := h264000.sq (t:=983618) rfl
  have f7 : Tests 34 3696001 3696000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=528000) rfl
    (h528000.miss (by decide) (by decide) (by decide))
  have h10 : Residue 34 3696001 10 1868163 := h5.sq (t:=317581) rfl
  have h20 : Residue 34 3696001 20 2738297 := h10.sq (t:=944272) rfl
  have h41 : Residue 34 3696001 41 2077529 := h20.bit (t:=68977577) rfl
  have h82 : Residue 34 3696001 82 3306059 := h41.sq (t:=1167782) rfl
  have h164 : Residue 34 3696001 164 1282224 := h82.sq (t:=2957257) rfl
  have h328 : Residue 34 3696001 328 2565345 := h164.sq (t:=444831) rfl
  have h656 : Residue 34 3696001 656 2772454 := h328.sq (t:=1780571) rfl
  have h1312 : Residue 34 3696001 1312 1822436 := h656.sq (t:=2079680) rfl
  have h2625 : Residue 34 3696001 2625 1974437 := h1312.bit (t:=30552827) rfl
  have h5250 : Residue 34 3696001 5250 60207 := h2625.sq (t:=1054762) rfl
  have h10500 : Residue 34 3696001 10500 2801869 := h5250.sq (t:=980) rfl
  have h21000 : Residue 34 3696001 21000 1145117 := h10500.sq (t:=2124044) rfl
  have h42000 : Residue 34 3696001 42000 3532903 := h21000.sq (t:=354786) rfl
  have h84000 : Residue 34 3696001 84000 838407 := h42000.sq (t:=3377002) rfl
  have h168000 : Residue 34 3696001 168000 2347464 := h84000.sq (t:=190185) rfl
  have h336000 : Residue 34 3696001 336000 1276337 := h168000.sq (t:=1490959) rfl
  have f11 : Tests 34 3696001 3696000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=336000) rfl
    (h336000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h3696000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f3.pair f5)).pair ((f5.pair f5).pair (f7.pair f11))))

theorem prime_3696001 : Prime 3696001 := lucas (a:=34) (k:=3696000) (by decide) rfl ord_34_3696001_3696000

theorem test_195_3696001 : Case 720719999 Allowed 3696001 195 1 := by
  exact composite_q (nonprime (a:=2) (b:=98) (by decide) (by decide) rfl)

theorem node_195_3696000_1 : Node 720719999 26847 Allowed 195 3696000 1 :=
  leaf (major (b:=1) prime_3696001 rfl test_195_3696001)
theorem node_15_48048000_1 : Node 720719999 26847 Allowed 15 48048000 1 :=
  leaf (split_factor (a:=20791) (b:=2311) (tiny (r:=20791) (by decide) (by decide)) (tiny (r:=2311) (by decide) (by decide)))
theorem node_15_3696000_13 : Node 720719999 26847 Allowed 15 3696000 13 :=
  fork (r:=13) (m:=1) (a:=15) (b:=3696000) Spectrum.Records.prime_13 node_195_3696000_1 node_15_48048000_1
theorem node_15_336000_143 : Node 720719999 26847 Allowed 15 336000 143 :=
  fork (r:=11) (m:=13) (a:=15) (b:=336000) Spectrum.Records.prime_11 node_165_336000_13 node_15_3696000_13
theorem node_15_48000_1001 : Node 720719999 26847 Allowed 15 48000 1001 :=
  fork (r:=7) (m:=143) (a:=15) (b:=48000) Spectrum.Records.prime_7 node_105_48000_143 node_15_336000_143
theorem node_15_9600_5005 : Node 720719999 26847 Allowed 15 9600 5005 :=
  fork (r:=5) (m:=1001) (a:=15) (b:=9600) five_prime node_75_9600_1001 node_15_48000_1001
theorem node_15_1920_25025 : Node 720719999 26847 Allowed 15 1920 25025 :=
  fork (r:=5) (m:=5005) (a:=15) (b:=1920) five_prime node_75_1920_5005 node_15_9600_5005
theorem node_15_384_125125 : Node 720719999 26847 Allowed 15 384 125125 :=
  fork (r:=5) (m:=25025) (a:=15) (b:=384) five_prime node_75_384_25025 node_15_1920_25025
theorem node_3003_240000_1 : Node 720719999 26847 Allowed 3003 240000 1 :=
  leaf (split_factor (a:=107) (b:=2243) (tiny (r:=107) (by decide) (by decide)) (tiny (r:=2243) (by decide) (by decide)))
theorem ord_6_3319_3318 : Order 6 3319 3318 := by
  have h0 := Residue.one 6 3319
  have h1 : Residue 6 3319 1 6 := h0.bit (t:=0) rfl
  have h3 : Residue 6 3319 3 216 := h1.bit (t:=0) rfl
  have h6 : Residue 6 3319 6 190 := h3.sq (t:=14) rfl
  have h12 : Residue 6 3319 12 2910 := h6.sq (t:=10) rfl
  have h25 : Residue 6 3319 25 1348 := h12.bit (t:=15308) rfl
  have h51 : Residue 6 3319 51 3028 := h25.bit (t:=3284) rfl
  have h103 : Residue 6 3319 103 279 := h51.bit (t:=16575) rfl
  have h207 : Residue 6 3319 207 2386 := h103.bit (t:=140) rfl
  have h414 : Residue 6 3319 414 911 := h207.sq (t:=1715) rfl
  have h829 : Residue 6 3319 829 1026 := h414.bit (t:=1500) rfl
  have h1659 : Residue 6 3319 1659 3318 := h829.bit (t:=1902) rfl
  have h3318 : Residue 6 3319 3318 1 := h1659.sq (t:=3317) rfl
  have f2 : Tests 6 3319 3318 2 := Tests.leaf primeTwo.arith (t:=1659) rfl
    (h1659.miss (by decide) (by decide) (by decide))
  have h2 : Residue 6 3319 2 36 := h1.sq (t:=0) rfl
  have h4 : Residue 6 3319 4 1296 := h2.sq (t:=0) rfl
  have h8 : Residue 6 3319 8 202 := h4.sq (t:=506) rfl
  have h17 : Residue 6 3319 17 2537 := h8.bit (t:=73) rfl
  have h34 : Residue 6 3319 34 828 := h17.sq (t:=1939) rfl
  have h69 : Residue 6 3319 69 1263 := h34.bit (t:=1239) rfl
  have h138 : Residue 6 3319 138 2049 := h69.sq (t:=480) rfl
  have h276 : Residue 6 3319 276 3185 := h138.sq (t:=1264) rfl
  have h553 : Residue 6 3319 553 1528 := h276.bit (t:=18338) rfl
  have h1106 : Residue 6 3319 1106 1527 := h553.sq (t:=703) rfl
  have f3 : Tests 6 3319 3318 3 := Tests.leaf primeThree.arith (t:=1106) rfl
    (h1106.miss (by decide) (by decide) (by decide))
  have h7 : Residue 6 3319 7 1140 := h3.bit (t:=84) rfl
  have h14 : Residue 6 3319 14 1871 := h7.sq (t:=391) rfl
  have h29 : Residue 6 3319 29 1214 := h14.bit (t:=6328) rfl
  have h59 : Residue 6 3319 59 960 := h29.bit (t:=2664) rfl
  have h118 : Residue 6 3319 118 2237 := h59.sq (t:=277) rfl
  have h237 : Residue 6 3319 237 1340 := h118.bit (t:=9046) rfl
  have h474 : Residue 6 3319 474 21 := h237.sq (t:=541) rfl
  have f7 : Tests 6 3319 3318 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=474) rfl
    (h474.miss (by decide) (by decide) (by decide))
  have h5 : Residue 6 3319 5 1138 := h2.bit (t:=2) rfl
  have h10 : Residue 6 3319 10 634 := h5.sq (t:=390) rfl
  have h21 : Residue 6 3319 21 2142 := h10.bit (t:=726) rfl
  have h42 : Residue 6 3319 42 1306 := h21.sq (t:=1382) rfl
  have f79 : Tests 6 3319 3318 79 := Tests.leaf Spectrum.Records.prime_79.arith (t:=42) rfl
    (h42.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h3318 ((f2.pair f3).pair (f7.pair f79))

theorem prime_3319 : Prime 3319 := lucas (a:=6) (k:=3318) (by decide) rfl ord_6_3319_3318

theorem ord_7_33191_33190 : Order 7 33191 33190 := by
  have h0 := Residue.one 7 33191
  have h1 : Residue 7 33191 1 7 := h0.bit (t:=0) rfl
  have h2 : Residue 7 33191 2 49 := h1.sq (t:=0) rfl
  have h4 : Residue 7 33191 4 2401 := h2.sq (t:=0) rfl
  have h8 : Residue 7 33191 8 22758 := h4.sq (t:=173) rfl
  have h16 : Residue 7 33191 16 14200 := h8.sq (t:=15604) rfl
  have h32 : Residue 7 33191 32 4675 := h16.sq (t:=6075) rfl
  have h64 : Residue 7 33191 64 15947 := h32.sq (t:=658) rfl
  have h129 : Residue 7 33191 129 14760 := h64.bit (t:=53633) rfl
  have h259 : Residue 7 33191 259 9514 := h129.bit (t:=45946) rfl
  have h518 : Residue 7 33191 518 4339 := h259.sq (t:=2727) rfl
  have h1037 : Residue 7 33191 1037 20177 := h518.bit (t:=3970) rfl
  have h2074 : Residue 7 33191 2074 23714 := h1037.sq (t:=12265) rfl
  have h4148 : Residue 7 33191 4148 31874 := h2074.sq (t:=16942) rfl
  have h8297 : Residue 7 33191 8297 26708 := h4148.bit (t:=214264) rfl
  have h16595 : Residue 7 33191 16595 33190 := h8297.bit (t:=150438) rfl
  have h33190 : Residue 7 33191 33190 1 := h16595.sq (t:=33189) rfl
  have f2 : Tests 7 33191 33190 2 := Tests.leaf primeTwo.arith (t:=16595) rfl
    (h16595.miss (by decide) (by decide) (by decide))
  have h3 : Residue 7 33191 3 343 := h1.bit (t:=0) rfl
  have h6 : Residue 7 33191 6 18076 := h3.sq (t:=3) rfl
  have h12 : Residue 7 33191 12 9572 := h6.sq (t:=9844) rfl
  have h25 : Residue 7 33191 25 12595 := h12.bit (t:=19323) rfl
  have h51 : Residue 7 33191 51 79 := h25.bit (t:=33456) rfl
  have h103 : Residue 7 33191 103 10496 := h51.bit (t:=1) rfl
  have h207 : Residue 7 33191 207 2418 := h103.bit (t:=23234) rfl
  have h414 : Residue 7 33191 414 5108 := h207.sq (t:=176) rfl
  have h829 : Residue 7 33191 829 24766 := h414.bit (t:=5502) rfl
  have h1659 : Residue 7 33191 1659 28296 := h829.bit (t:=129356) rfl
  have h3319 : Residue 7 33191 3319 13052 := h1659.bit (t:=168860) rfl
  have h6638 : Residue 7 33191 6638 18492 := h3319.sq (t:=5132) rfl
  have f5 : Tests 7 33191 33190 5 := Tests.leaf five_prime.arith (t:=6638) rfl
    (h6638.miss (by decide) (by decide) (by decide))
  have h5 : Residue 7 33191 5 16807 := h2.bit (t:=0) rfl
  have h10 : Residue 7 33191 10 19839 := h5.sq (t:=8510) rfl
  have f3319 : Tests 7 33191 33190 3319 := Tests.leaf prime_3319.arith (t:=10) rfl
    (h10.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h33190 (f2.pair (f5.pair f3319))

theorem prime_33191 : Prime 33191 := lucas (a:=7) (k:=33190) (by decide) rfl ord_7_33191_33190

theorem ord_5_66383_66382 : Order 5 66383 66382 := by
  have h0 := Residue.one 5 66383
  have h1 : Residue 5 66383 1 5 := h0.bit (t:=0) rfl
  have h2 : Residue 5 66383 2 25 := h1.sq (t:=0) rfl
  have h4 : Residue 5 66383 4 625 := h2.sq (t:=0) rfl
  have h8 : Residue 5 66383 8 58710 := h4.sq (t:=5) rfl
  have h16 : Residue 5 66383 16 59591 := h8.sq (t:=51923) rfl
  have h32 : Residue 5 66383 32 61462 := h16.sq (t:=53493) rfl
  have h64 : Residue 5 66383 64 52829 := h32.sq (t:=56905) rfl
  have h129 : Residue 5 66383 129 13009 := h64.bit (t:=210212) rfl
  have h259 : Residue 5 66383 259 52687 := h129.bit (t:=12746) rfl
  have h518 : Residue 5 66383 518 48441 := h259.sq (t:=41816) rfl
  have h1037 : Residue 5 66383 1037 54602 := h518.bit (t:=176741) rfl
  have h2074 : Residue 5 66383 2074 51491 := h1037.sq (t:=44911) rfl
  have h4148 : Residue 5 66383 4148 52444 := h2074.sq (t:=39939) rfl
  have h8297 : Residue 5 66383 8297 29783 := h4148.bit (t:=207159) rfl
  have h16595 : Residue 5 66383 16595 20832 := h8297.bit (t:=66811) rfl
  have h33191 : Residue 5 66383 33191 66382 := h16595.bit (t:=32686) rfl
  have h66382 : Residue 5 66383 66382 1 := h33191.sq (t:=66381) rfl
  have f2 : Tests 5 66383 66382 2 := Tests.leaf primeTwo.arith (t:=33191) rfl
    (h33191.miss (by decide) (by decide) (by decide))
  have f33191 : Tests 5 66383 66382 33191 := Tests.leaf prime_33191.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h66382 (f2.pair f33191)

theorem prime_66383 : Prime 66383 := lucas (a:=5) (k:=66382) (by decide) rfl ord_5_66383_66382

theorem test_231_66383 : Case 720719999 Allowed 66383 231 47 := by
  exact composite_q (nonprime (a:=2) (b:=5429) (by decide) (by decide) rfl)

theorem node_231_3120000_1 : Node 720719999 26847 Allowed 231 3120000 1 :=
  leaf (split_factor (a:=66383) (b:=47) (major (b:=47) prime_66383 rfl test_231_66383) (tiny (r:=47) (by decide) (by decide)))
theorem node_231_240000_13 : Node 720719999 26847 Allowed 231 240000 13 :=
  fork (r:=13) (m:=1) (a:=231) (b:=240000) Spectrum.Records.prime_13 node_3003_240000_1 node_231_3120000_1
theorem node_273_2640000_1 : Node 720719999 26847 Allowed 273 2640000 1 :=
  leaf (split_factor (a:=6097) (b:=433) (tiny (r:=6097) (by decide) (by decide)) (tiny (r:=433) (by decide) (by decide)))
theorem node_21_34320000_1 : Node 720719999 26847 Allowed 21 34320000 1 :=
  leaf (split_factor (a:=16717) (b:=2053) (tiny (r:=16717) (by decide) (by decide)) (tiny (r:=2053) (by decide) (by decide)))
theorem node_21_2640000_13 : Node 720719999 26847 Allowed 21 2640000 13 :=
  fork (r:=13) (m:=1) (a:=21) (b:=2640000) Spectrum.Records.prime_13 node_273_2640000_1 node_21_34320000_1
theorem node_21_240000_143 : Node 720719999 26847 Allowed 21 240000 143 :=
  fork (r:=11) (m:=13) (a:=21) (b:=240000) Spectrum.Records.prime_11 node_231_240000_13 node_21_2640000_13
theorem ord_19_27541_27540 : Order 19 27541 27540 := by
  have h0 := Residue.one 19 27541
  have h1 : Residue 19 27541 1 19 := h0.bit (t:=0) rfl
  have h3 : Residue 19 27541 3 6859 := h1.bit (t:=0) rfl
  have h6 : Residue 19 27541 6 5853 := h3.sq (t:=1708) rfl
  have h13 : Residue 19 27541 13 18118 := h6.bit (t:=23633) rfl
  have h26 : Residue 19 27541 26 745 := h13.sq (t:=11919) rfl
  have h53 : Residue 19 27541 53 24813 := h26.bit (t:=382) rfl
  have h107 : Residue 19 27541 107 2202 := h53.bit (t:=424749) rfl
  have h215 : Residue 19 27541 215 2631 := h107.bit (t:=3345) rfl
  have h430 : Residue 19 27541 430 9370 := h215.sq (t:=251) rfl
  have h860 : Residue 19 27541 860 23733 := h430.sq (t:=3187) rfl
  have h1721 : Residue 19 27541 1721 23793 := h860.bit (t:=388578) rfl
  have h3442 : Residue 19 27541 3442 1594 := h1721.sq (t:=20555) rfl
  have h6885 : Residue 19 27541 6885 24052 := h3442.bit (t:=1752) rfl
  have h13770 : Residue 19 27541 13770 27540 := h6885.sq (t:=21004) rfl
  have h27540 : Residue 19 27541 27540 1 := h13770.sq (t:=27539) rfl
  have f2 : Tests 19 27541 27540 2 := Tests.leaf primeTwo.arith (t:=13770) rfl
    (h13770.miss (by decide) (by decide) (by decide))
  have h2 : Residue 19 27541 2 361 := h1.sq (t:=0) rfl
  have h4 : Residue 19 27541 4 20157 := h2.sq (t:=4) rfl
  have h8 : Residue 19 27541 8 19817 := h4.sq (t:=14752) rfl
  have h17 : Residue 19 27541 17 10866 := h8.bit (t:=270925) rfl
  have h35 : Residue 19 27541 35 4550 := h17.bit (t:=81454) rfl
  have h71 : Residue 19 27541 71 6938 := h35.bit (t:=14282) rfl
  have h143 : Residue 19 27541 143 27049 := h71.bit (t:=33207) rfl
  have h286 : Residue 19 27541 286 21736 := h143.sq (t:=26565) rfl
  have h573 : Residue 19 27541 573 16848 := h286.bit (t:=325936) rfl
  have h1147 : Residue 19 27541 1147 3110 := h573.bit (t:=195826) rfl
  have h2295 : Residue 19 27541 2295 16348 := h1147.bit (t:=6672) rfl
  have h4590 : Residue 19 27541 4590 26781 := h2295.sq (t:=9703) rfl
  have h9180 : Residue 19 27541 9180 26780 := h4590.sq (t:=26041) rfl
  have f3 : Tests 19 27541 27540 3 := Tests.leaf primeThree.arith (t:=9180) rfl
    (h9180.miss (by decide) (by decide) (by decide))
  have h5 : Residue 19 27541 5 24950 := h2.bit (t:=89) rfl
  have h10 : Residue 19 27541 10 20818 := h5.sq (t:=22602) rfl
  have h21 : Residue 19 27541 21 19930 := h10.bit (t:=298986) rfl
  have h43 : Residue 19 27541 43 25657 := h21.bit (t:=274023) rfl
  have h86 : Residue 19 27541 86 24208 := h43.sq (t:=23901) rfl
  have h172 : Residue 19 27541 172 9866 := h86.sq (t:=21278) rfl
  have h344 : Residue 19 27541 344 8062 := h172.sq (t:=3534) rfl
  have h688 : Residue 19 27541 688 26625 := h344.sq (t:=2359) rfl
  have h1377 : Residue 19 27541 1377 23366 := h688.bit (t:=489049) rfl
  have h2754 : Residue 19 27541 2754 24713 := h1377.sq (t:=19823) rfl
  have h5508 : Residue 19 27541 5508 10694 := h2754.sq (t:=22175) rfl
  have f5 : Tests 19 27541 27540 5 := Tests.leaf five_prime.arith (t:=5508) rfl
    (h5508.miss (by decide) (by decide) (by decide))
  have h12 : Residue 19 27541 12 24146 := h6.sq (t:=1243) rfl
  have h25 : Residue 19 27541 25 15984 := h12.bit (t:=402220) rfl
  have h50 : Residue 19 27541 50 17940 := h25.sq (t:=9276) rfl
  have h101 : Residue 19 27541 101 17547 := h50.bit (t:=222033) rfl
  have h202 : Residue 19 27541 202 16370 := h101.sq (t:=11179) rfl
  have h405 : Residue 19 27541 405 1348 := h202.bit (t:=184872) rfl
  have h810 : Residue 19 27541 810 26939 := h405.sq (t:=65) rfl
  have h1620 : Residue 19 27541 1620 4371 := h810.sq (t:=26350) rfl
  have f17 : Tests 19 27541 27540 17 := Tests.leaf Spectrum.Records.prime_17.arith (t:=1620) rfl
    (h1620.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h27540 (((f2.pair f2).pair (f3.pair f3)).pair ((f3.pair f3).pair (f5.pair f17)))

theorem prime_27541 : Prime 27541 := lucas (a:=19) (k:=27540) (by decide) rfl ord_19_27541_27540

theorem test_429_27541 : Case 720719999 Allowed 27541 429 61 := by
  exact lower_tail (by decide)

theorem node_429_1680000_1 : Node 720719999 26847 Allowed 429 1680000 1 :=
  leaf (split_factor (a:=27541) (b:=61) (major (b:=61) prime_27541 rfl test_429_27541) (tiny (r:=61) (by decide) (by decide)))
theorem ord_2_507907_507906 : Order 2 507907 507906 := by
  have h0 := Residue.one 2 507907
  have h1 : Residue 2 507907 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 507907 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 507907 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 507907 15 32768 := h7.bit (t:=0) rfl
  have h31 : Residue 2 507907 31 52852 := h15.bit (t:=4228) rfl
  have h62 : Residue 2 507907 62 353311 := h31.sq (t:=5499) rfl
  have h124 : Residue 2 507907 124 359331 := h62.sq (t:=245770) rfl
  have h248 : Residue 2 507907 248 173742 := h124.sq (t:=254217) rfl
  have h496 : Residue 2 507907 496 353740 := h248.sq (t:=59432) rfl
  have h992 : Residue 2 507907 992 463731 := h496.sq (t:=246367) rfl
  have h1984 : Residue 2 507907 1984 140282 := h992.sq (t:=423397) rfl
  have h3968 : Residue 2 507907 3968 182809 := h1984.sq (t:=38745) rfl
  have h7936 : Residue 2 507907 7936 373602 := h3968.sq (t:=65797) rfl
  have h15872 : Residue 2 507907 15872 23827 := h7936.sq (t:=274811) rfl
  have h31744 : Residue 2 507907 31744 393810 := h15872.sq (t:=1117) rfl
  have h63488 : Residue 2 507907 63488 468999 := h31744.sq (t:=305343) rfl
  have h126976 : Residue 2 507907 126976 269604 := h63488.sq (t:=433071) rfl
  have h253953 : Residue 2 507907 253953 507906 := h126976.bit (t:=286218) rfl
  have h507906 : Residue 2 507907 507906 1 := h253953.sq (t:=507905) rfl
  have f2 : Tests 2 507907 507906 2 := Tests.leaf primeTwo.arith (t:=253953) rfl
    (h253953.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 507907 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 507907 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 507907 10 1024 := h5.sq (t:=0) rfl
  have h20 : Residue 2 507907 20 32762 := h10.sq (t:=2) rfl
  have h41 : Residue 2 507907 41 282306 := h20.bit (t:=4226) rfl
  have h82 : Residue 2 507907 82 482359 := h41.sq (t:=156911) rfl
  have h165 : Residue 2 507907 165 79618 := h82.bit (t:=916192) rfl
  have h330 : Residue 2 507907 330 346564 := h165.sq (t:=12480) rfl
  have h661 : Residue 2 507907 661 120263 := h330.bit (t:=472947) rfl
  have h1322 : Residue 2 507907 1322 29437 := h661.sq (t:=28476) rfl
  have h2645 : Residue 2 507907 2645 95254 := h1322.bit (t:=3412) rfl
  have h5290 : Residue 2 507907 5290 73868 := h2645.sq (t:=17864) rfl
  have h10581 : Residue 2 507907 10581 73046 := h5290.bit (t:=21486) rfl
  have h21162 : Residue 2 507907 21162 155081 := h10581.sq (t:=10505) rfl
  have h42325 : Residue 2 507907 42325 424408 := h21162.bit (t:=94702) rfl
  have h84651 : Residue 2 507907 84651 87224 := h42325.bit (t:=709272) rfl
  have h169302 : Residue 2 507907 169302 87223 := h84651.sq (t:=14979) rfl
  have f3 : Tests 2 507907 507906 3 := Tests.leaf primeThree.arith (t:=169302) rfl
    (h169302.miss (by decide) (by decide) (by decide))
  have h4 : Residue 2 507907 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 507907 8 256 := h4.sq (t:=0) rfl
  have h17 : Residue 2 507907 17 131072 := h8.bit (t:=0) rfl
  have h35 : Residue 2 507907 35 337725 := h17.bit (t:=67649) rfl
  have h70 : Residue 2 507907 70 40170 := h35.sq (t:=224565) rfl
  have h141 : Residue 2 507907 141 16722 := h70.bit (t:=6354) rfl
  have h283 : Residue 2 507907 283 44961 := h141.bit (t:=1101) rfl
  have h566 : Residue 2 507907 566 21661 := h283.sq (t:=3980) rfl
  have h1133 : Residue 2 507907 1133 293613 := h566.bit (t:=1847) rfl
  have h2267 : Residue 2 507907 2267 29876 := h1133.bit (t:=339466) rfl
  have h4534 : Residue 2 507907 4534 182777 := h2267.sq (t:=1757) rfl
  have h9069 : Residue 2 507907 9069 205515 := h4534.bit (t:=131549) rfl
  have h18139 : Residue 2 507907 18139 277745 := h9069.bit (t:=166315) rfl
  have h36279 : Residue 2 507907 36279 200195 := h18139.bit (t:=303765) rfl
  have h72558 : Residue 2 507907 72558 112469 := h36279.sq (t:=78908) rfl
  have f7 : Tests 2 507907 507906 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=72558) rfl
    (h72558.miss (by decide) (by decide) (by decide))
  have h34 : Residue 2 507907 34 422816 := h17.sq (t:=33824) rfl
  have h68 : Residue 2 507907 68 263996 := h34.sq (t:=351980) rfl
  have h136 : Residue 2 507907 136 413197 := h68.sq (t:=137217) rfl
  have h273 : Residue 2 507907 273 185053 := h136.bit (t:=672295) rfl
  have h547 : Residue 2 507907 547 506203 := h273.bit (t:=134845) rfl
  have h1094 : Residue 2 507907 1094 364081 := h547.sq (t:=504504) rfl
  have h2189 : Residue 2 507907 2189 271867 := h1094.bit (t:=521965) rfl
  have h4378 : Residue 2 507907 4378 23235 := h2189.sq (t:=145522) rfl
  have h8757 : Residue 2 507907 8757 428075 := h4378.bit (t:=2125) rfl
  have h17514 : Residue 2 507907 17514 439095 := h8757.sq (t:=360790) rfl
  have f29 : Tests 2 507907 507906 29 := Tests.leaf Spectrum.Records.prime_29.arith (t:=17514) rfl
    (h17514.miss (by decide) (by decide) (by decide))
  have h14 : Residue 2 507907 14 16384 := h7.sq (t:=0) rfl
  have h28 : Residue 2 507907 28 260560 := h14.sq (t:=528) rfl
  have h57 : Residue 2 507907 57 185634 := h28.bit (t:=267338) rfl
  have h114 : Residue 2 507907 114 15727 := h57.sq (t:=67847) rfl
  have h228 : Residue 2 507907 228 495727 := h114.sq (t:=486) rfl
  have h456 : Residue 2 507907 456 43556 := h228.sq (t:=483839) rfl
  have h913 : Residue 2 507907 913 184982 := h456.bit (t:=7470) rfl
  have h1827 : Residue 2 507907 1827 275654 := h913.bit (t:=134742) rfl
  have h3654 : Residue 2 507907 3654 208888 := h1827.sq (t:=149604) rfl
  have f139 : Tests 2 507907 507906 139 := Tests.leaf prime_139.arith (t:=3654) rfl
    (h3654.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h507906 ((f2.pair (f3.pair f3)).pair (f7.pair (f29.pair f139)))

theorem prime_507907 : Prime 507907 := lucas (a:=2) (k:=507906) (by decide) rfl ord_2_507907_507906

theorem test_33_507907 : Case 720719999 Allowed 507907 33 43 := by
  exact composite_q (nonprime (a:=2) (b:=710) (by decide) (by decide) rfl)

theorem node_33_21840000_1 : Node 720719999 26847 Allowed 33 21840000 1 :=
  leaf (split_factor (a:=507907) (b:=43) (major (b:=43) prime_507907 rfl test_33_507907) (tiny (r:=43) (by decide) (by decide)))
theorem node_33_1680000_13 : Node 720719999 26847 Allowed 33 1680000 13 :=
  fork (r:=13) (m:=1) (a:=33) (b:=1680000) Spectrum.Records.prime_13 node_429_1680000_1 node_33_21840000_1
theorem ord_26_18480001_18480000 : Order 26 18480001 18480000 := by
  have h0 := Residue.one 26 18480001
  have h1 : Residue 26 18480001 1 26 := h0.bit (t:=0) rfl
  have h2 : Residue 26 18480001 2 676 := h1.sq (t:=0) rfl
  have h4 : Residue 26 18480001 4 456976 := h2.sq (t:=0) rfl
  have h8 : Residue 26 18480001 8 3053276 := h4.sq (t:=11300) rfl
  have h17 : Residue 26 18480001 17 13760514 := h8.bit (t:=13116062) rfl
  have h35 : Residue 26 18480001 35 10865140 := h17.bit (t:=266403956) rfl
  have h70 : Residue 26 18480001 70 4431545 := h35.sq (t:=6388055) rfl
  have h140 : Residue 26 18480001 140 4904331 := h70.sq (t:=1062694) rfl
  have h281 : Residue 26 18480001 281 16496544 := h140.bit (t:=33840042) rfl
  have h563 : Residue 26 18480001 563 4227083 := h281.bit (t:=382875253) rfl
  have h1127 : Residue 26 18480001 1127 4451830 := h563.bit (t:=25139284) rfl
  have h2255 : Residue 26 18480001 2255 18227823 := h1127.bit (t:=27883577) rfl
  have h4511 : Residue 26 18480001 4511 13166313 := h2255.bit (t:=467456241) rfl
  have h9023 : Residue 26 18480001 9023 2149985 := h4511.bit (t:=243893209) rfl
  have h18046 : Residue 26 18480001 18046 14370094 := h9023.sq (t:=250131) rfl
  have h36093 : Residue 26 18480001 36093 13780010 := h18046.bit (t:=290529726) rfl
  have h72187 : Residue 26 18480001 72187 11483223 := h36093.bit (t:=267159377) rfl
  have h144375 : Residue 26 18480001 144375 3357443 := h72187.bit (t:=185523511) rfl
  have h288750 : Residue 26 18480001 288750 10968270 := h144375.sq (t:=609979) rfl
  have h577500 : Residue 26 18480001 577500 6763001 := h288750.sq (t:=6509899) rfl
  have h1155000 : Residue 26 18480001 1155000 13730992 := h577500.sq (t:=2475009) rfl
  have h2310000 : Residue 26 18480001 2310000 861676 := h1155000.sq (t:=10202388) rfl
  have h4620000 : Residue 26 18480001 4620000 14528799 := h2310000.sq (t:=40177) rfl
  have h9240000 : Residue 26 18480001 9240000 18480000 := h4620000.sq (t:=11422401) rfl
  have h18480000 : Residue 26 18480001 18480000 1 := h9240000.sq (t:=18479999) rfl
  have f2 : Tests 26 18480001 18480000 2 := Tests.leaf primeTwo.arith (t:=9240000) rfl
    (h9240000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 26 18480001 5 11881376 := h2.bit (t:=0) rfl
  have h11 : Residue 26 18480001 11 16936073 := h5.bit (t:=198611703) rfl
  have h23 : Residue 26 18480001 23 9725075 := h11.bit (t:=403549479) rfl
  have h46 : Residue 26 18480001 46 5277818 := h23.sq (t:=5117807) rfl
  have h93 : Residue 26 18480001 93 8038781 := h46.bit (t:=39190443) rfl
  have h187 : Residue 26 18480001 187 5556593 := h93.bit (t:=90918393) rfl
  have h375 : Residue 26 18480001 375 10439003 := h187.bit (t:=43439871) rfl
  have h751 : Residue 26 18480001 751 11727556 := h375.bit (t:=153316678) rfl
  have h1503 : Residue 26 18480001 1503 8839122 := h751.bit (t:=193502414) rfl
  have h3007 : Residue 26 18480001 3007 10839721 := h1503.bit (t:=109923263) rfl
  have h6015 : Residue 26 18480001 6015 12230654 := h3007.bit (t:=165313212) rfl
  have h12031 : Residue 26 18480001 12031 6660058 := h6015.bit (t:=210460558) rfl
  have h24062 : Residue 26 18480001 24062 8883128 := h12031.sq (t:=2400236) rfl
  have h48125 : Residue 26 18480001 48125 14733480 := h24062.bit (t:=111020504) rfl
  have h96250 : Residue 26 18480001 96250 8763895 := h48125.sq (t:=11746505) rfl
  have h192500 : Residue 26 18480001 192500 14614865 := h96250.sq (t:=4156160) rfl
  have h385000 : Residue 26 18480001 385000 6530094 := h192500.sq (t:=11558131) rfl
  have h770000 : Residue 26 18480001 770000 5821362 := h385000.sq (t:=2307474) rfl
  have h1540000 : Residue 26 18480001 1540000 17781265 := h770000.sq (t:=1833779) rfl
  have h3080000 : Residue 26 18480001 3080000 8851277 := h1540000.sq (t:=17108948) rfl
  have h6160000 : Residue 26 18480001 6160000 8851276 := h3080000.sq (t:=4239453) rfl
  have f3 : Tests 26 18480001 18480000 3 := Tests.leaf primeThree.arith (t:=6160000) rfl
    (h6160000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 26 18480001 3 17576 := h1.bit (t:=0) rfl
  have h7 : Residue 26 18480001 7 11489742 := h3.bit (t:=434) rfl
  have h14 : Residue 26 18480001 14 11042941 := h7.sq (t:=7143623) rfl
  have h28 : Residue 26 18480001 28 13090643 := h14.sq (t:=6598838) rfl
  have h56 : Residue 26 18480001 56 14240456 := h28.sq (t:=9272993) rfl
  have h112 : Residue 26 18480001 112 434420 := h56.sq (t:=10973516) rfl
  have h225 : Residue 26 18480001 225 3200884 := h112.bit (t:=265516) rfl
  have h451 : Residue 26 18480001 451 10222970 := h225.bit (t:=14414886) rfl
  have h902 : Residue 26 18480001 902 16045646 := h451.sq (t:=5655254) rfl
  have h1804 : Residue 26 18480001 1804 9945350 := h902.sq (t:=13931966) rfl
  have h3609 : Residue 26 18480001 3609 10305936 := h1804.bit (t:=139159064) rfl
  have h7218 : Residue 26 18480001 7218 7968677 := h3609.sq (t:=5747419) rfl
  have h14437 : Residue 26 18480001 14437 1728995 := h7218.bit (t:=89339559) rfl
  have h28875 : Residue 26 18480001 28875 17214752 := h14437.bit (t:=4205898) rfl
  have h57750 : Residue 26 18480001 57750 6465375 := h28875.sq (t:=16036129) rfl
  have h115500 : Residue 26 18480001 115500 13868663 := h57750.sq (t:=2261962) rfl
  have h231000 : Residue 26 18480001 231000 18439572 := h115500.sq (t:=10407997) rfl
  have h462000 : Residue 26 18480001 462000 8263953 := h231000.sq (t:=18399231) rfl
  have h924000 : Residue 26 18480001 924000 1570705 := h462000.sq (t:=3695504) rfl
  have h1848000 : Residue 26 18480001 1848000 15583524 := h924000.sq (t:=133501) rfl
  have h3696000 : Residue 26 18480001 3696000 9677548 := h1848000.sq (t:=13141028) rfl
  have f5 : Tests 26 18480001 18480000 5 := Tests.leaf five_prime.arith (t:=3696000) rfl
    (h3696000.miss (by decide) (by decide) (by decide))
  have h10 : Residue 26 18480001 10 12734465 := h5.sq (t:=7638911) rfl
  have h20 : Residue 26 18480001 20 7020977 := h10.sq (t:=8775248) rfl
  have h40 : Residue 26 18480001 40 8967099 := h20.sq (t:=2667430) rfl
  have h80 : Residue 26 18480001 80 14684673 := h40.sq (t:=4351128) rfl
  have h161 : Residue 26 18480001 161 16851094 := h80.bit (t:=303389060) rfl
  have h322 : Residue 26 18480001 322 16431071 := h161.sq (t:=15365765) rfl
  have h644 : Residue 26 18480001 644 12317730 := h322.sq (t:=14609311) rfl
  have h1289 : Residue 26 18480001 1289 587431 := h644.bit (t:=213467969) rfl
  have h2578 : Residue 26 18480001 2578 16601089 := h1289.sq (t:=18672) rfl
  have h5156 : Residue 26 18480001 5156 1792710 := h2578.sq (t:=14913211) rfl
  have h10312 : Residue 26 18480001 10312 7610193 := h5156.sq (t:=173907) rfl
  have h20625 : Residue 26 18480001 20625 3766283 := h10312.bit (t:=81482191) rfl
  have h41250 : Residue 26 18480001 41250 8468509 := h20625.sq (t:=767580) rfl
  have h82500 : Residue 26 18480001 82500 9122365 := h41250.sq (t:=3880716) rfl
  have h165000 : Residue 26 18480001 165000 10450112 := h82500.sq (t:=4503113) rfl
  have h330000 : Residue 26 18480001 330000 9943192 := h165000.sq (t:=5909352) rfl
  have h660000 : Residue 26 18480001 660000 4278915 := h330000.sq (t:=5349949) rfl
  have h1320000 : Residue 26 18480001 1320000 15626473 := h660000.sq (t:=990752) rfl
  have h2640000 : Residue 26 18480001 2640000 966166 := h1320000.sq (t:=13213563) rfl
  have f7 : Tests 26 18480001 18480000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=2640000) rfl
    (h2640000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 26 18480001 6 13235760 := h3.sq (t:=16) rfl
  have h12 : Residue 26 18480001 12 15297875 := h6.sq (t:=9479725) rfl
  have h25 : Residue 26 18480001 25 13750345 := h12.bit (t:=329255905) rfl
  have h51 : Residue 26 18480001 51 14724293 := h25.bit (t:=266010357) rfl
  have h102 : Residue 26 18480001 102 1337988 := h51.sq (t:=11731861) rfl
  have h205 : Residue 26 18480001 205 4493048 := h102.bit (t:=2518696) rfl
  have h410 : Residue 26 18480001 410 1157908 := h205.sq (t:=1092396) rfl
  have h820 : Residue 26 18480001 820 8383913 := h410.sq (t:=72551) rfl
  have h1640 : Residue 26 18480001 1640 1307998 := h820.sq (t:=3803571) rfl
  have h3281 : Residue 26 18480001 3281 4601052 := h1640.bit (t:=2407052) rfl
  have h6562 : Residue 26 18480001 6562 6761159 := h3281.sq (t:=1145545) rfl
  have h13125 : Residue 26 18480001 13125 12370102 := h6562.bit (t:=64315204) rfl
  have h26250 : Residue 26 18480001 26250 7130133 := h13125.sq (t:=8280271) rfl
  have h52500 : Residue 26 18480001 52500 18166673 := h26250.sq (t:=2751016) rfl
  have h105000 : Residue 26 18480001 105000 8670272 := h52500.sq (t:=17858657) rfl
  have h210000 : Residue 26 18480001 210000 3206148 := h105000.sq (t:=4067836) rfl
  have h420000 : Residue 26 18480001 420000 13801661 := h210000.sq (t:=556243) rfl
  have h840000 : Residue 26 18480001 840000 2051246 := h420000.sq (t:=10307675) rfl
  have h1680000 : Residue 26 18480001 1680000 9604832 := h840000.sq (t:=227684) rfl
  have f11 : Tests 26 18480001 18480000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=1680000) rfl
    (h1680000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h18480000 (((f2.pair (f2.pair f2)).pair ((f2.pair f2).pair (f2.pair f2))).pair ((f3.pair (f5.pair f5)).pair ((f5.pair f5).pair (f7.pair f11))))

theorem prime_18480001 : Prime 18480001 := lucas (a:=26) (k:=18480000) (by decide) rfl ord_26_18480001_18480000

theorem test_39_18480001 : Case 720719999 Allowed 18480001 39 1 := by
  exact composite_q (nonprime (a:=2) (b:=20) (by decide) (by decide) rfl)

theorem node_39_18480000_1 : Node 720719999 26847 Allowed 39 18480000 1 :=
  leaf (major (b:=1) prime_18480001 rfl test_39_18480001)
theorem ord_2_419_418 : Order 2 419 418 := by
  have h0 := Residue.one 2 419
  have h1 : Residue 2 419 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 419 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 419 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 419 13 231 := h6.bit (t:=19) rfl
  have h26 : Residue 2 419 26 148 := h13.sq (t:=127) rfl
  have h52 : Residue 2 419 52 116 := h26.sq (t:=52) rfl
  have h104 : Residue 2 419 104 48 := h52.sq (t:=32) rfl
  have h209 : Residue 2 419 209 418 := h104.bit (t:=10) rfl
  have h418 : Residue 2 419 418 1 := h209.sq (t:=417) rfl
  have f2 : Tests 2 419 418 2 := Tests.leaf primeTwo.arith (t:=209) rfl
    (h209.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 419 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 419 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 419 9 93 := h4.bit (t:=1) rfl
  have h19 : Residue 2 419 19 119 := h9.bit (t:=41) rfl
  have h38 : Residue 2 419 38 334 := h19.sq (t:=33) rfl
  have f11 : Tests 2 419 418 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=38) rfl
    (h38.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 419 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 419 11 372 := h5.bit (t:=4) rfl
  have h22 : Residue 2 419 22 114 := h11.sq (t:=330) rfl
  have f19 : Tests 2 419 418 19 := Tests.leaf prime_19.arith (t:=22) rfl
    (h22.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h418 (f2.pair (f11.pair f19))

theorem prime_419 : Prime 419 := lucas (a:=2) (k:=418) (by decide) rfl ord_2_419_418

theorem ord_3_43577_43576 : Order 3 43577 43576 := by
  have h0 := Residue.one 3 43577
  have h1 : Residue 3 43577 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 43577 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 43577 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 43577 10 15472 := h5.sq (t:=1) rfl
  have h21 : Residue 3 43577 21 42969 := h10.bit (t:=16479) rfl
  have h42 : Residue 3 43577 42 21048 := h21.sq (t:=42369) rfl
  have h85 : Residue 3 43577 85 43566 := h42.bit (t:=30498) rfl
  have h170 : Residue 3 43577 170 121 := h85.sq (t:=43555) rfl
  have h340 : Residue 3 43577 340 14641 := h170.sq (t:=0) rfl
  have h680 : Residue 3 43577 680 3618 := h340.sq (t:=4919) rfl
  have h1361 : Residue 3 43577 1361 6895 := h680.bit (t:=901) rfl
  have h2723 : Residue 3 43577 2723 39131 := h1361.bit (t:=3272) rfl
  have h5447 : Residue 3 43577 5447 36028 := h2723.bit (t:=105415) rfl
  have h10894 : Residue 3 43577 10894 32262 := h5447.sq (t:=29786) rfl
  have h21788 : Residue 3 43577 21788 43576 := h10894.sq (t:=23884) rfl
  have h43576 : Residue 3 43577 43576 1 := h21788.sq (t:=43575) rfl
  have f2 : Tests 3 43577 43576 2 := Tests.leaf primeTwo.arith (t:=21788) rfl
    (h21788.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 43577 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 43577 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 43577 13 25551 := h6.bit (t:=36) rfl
  have h26 : Residue 3 43577 26 26564 := h13.sq (t:=14981) rfl
  have h52 : Residue 3 43577 52 3735 := h26.sq (t:=16193) rfl
  have h104 : Residue 3 43577 104 5585 := h52.sq (t:=320) rfl
  have h209 : Residue 3 43577 209 16856 := h104.bit (t:=2147) rfl
  have h419 : Residue 3 43577 419 8088 := h209.bit (t:=19560) rfl
  have h838 : Residue 3 43577 838 6667 := h419.sq (t:=1501) rfl
  have h1676 : Residue 3 43577 1676 349 := h838.sq (t:=1020) rfl
  have h3352 : Residue 3 43577 3352 34647 := h1676.sq (t:=2) rfl
  have f13 : Tests 3 43577 43576 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=3352) rfl
    (h3352.miss (by decide) (by decide) (by decide))
  have f419 : Tests 3 43577 43576 419 := Tests.leaf prime_419.arith (t:=104) rfl
    (h104.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h43576 ((f2.pair f2).pair (f2.pair (f13.pair f419)))

theorem prime_43577 : Prime 43577 := lucas (a:=3) (k:=43576) (by decide) rfl ord_3_43577_43576

theorem test_3_43577 : Case 720719999 Allowed 43577 3 5513 := by
  exact lower_tail (by decide)

theorem node_3_240240000_1 : Node 720719999 26847 Allowed 3 240240000 1 :=
  leaf (split_factor (a:=43577) (b:=5513) (major (b:=5513) prime_43577 rfl test_3_43577) (tiny (r:=5513) (by decide) (by decide)))
theorem node_3_18480000_13 : Node 720719999 26847 Allowed 3 18480000 13 :=
  fork (r:=13) (m:=1) (a:=3) (b:=18480000) Spectrum.Records.prime_13 node_39_18480000_1 node_3_240240000_1
theorem node_3_1680000_143 : Node 720719999 26847 Allowed 3 1680000 143 :=
  fork (r:=11) (m:=13) (a:=3) (b:=1680000) Spectrum.Records.prime_11 node_33_1680000_13 node_3_18480000_13
theorem node_3_240000_1001 : Node 720719999 26847 Allowed 3 240000 1001 :=
  fork (r:=7) (m:=143) (a:=3) (b:=240000) Spectrum.Records.prime_7 node_21_240000_143 node_3_1680000_143
theorem node_3_48000_5005 : Node 720719999 26847 Allowed 3 48000 5005 :=
  fork (r:=5) (m:=1001) (a:=3) (b:=48000) five_prime node_15_48000_1001 node_3_240000_1001
theorem node_3_9600_25025 : Node 720719999 26847 Allowed 3 9600 25025 :=
  fork (r:=5) (m:=5005) (a:=3) (b:=9600) five_prime node_15_9600_5005 node_3_48000_5005
theorem node_3_1920_125125 : Node 720719999 26847 Allowed 3 1920 125125 :=
  fork (r:=5) (m:=25025) (a:=3) (b:=1920) five_prime node_15_1920_25025 node_3_9600_25025
theorem node_3_384_625625 : Node 720719999 26847 Allowed 3 384 625625 :=
  fork (r:=5) (m:=125125) (a:=3) (b:=384) five_prime node_15_384_125125 node_3_1920_125125
theorem node_3_128_1876875 : Node 720719999 26847 Allowed 3 128 1876875 :=
  fork (r:=3) (m:=625625) (a:=3) (b:=128) primeThree node_9_128_625625 node_3_384_625625
theorem node_48125_1152_13 : Node 720719999 26847 Allowed 48125 1152 13 :=
  prune (by decide) (by decide)
theorem node_56875_12672_1 : Node 720719999 26847 Allowed 56875 12672 1 :=
  prune (by decide) (by decide)
theorem node_4375_164736_1 : Node 720719999 26847 Allowed 4375 164736 1 :=
  leaf (split_factor (a:=257) (b:=641) (tiny (r:=257) (by decide) (by decide)) (tiny (r:=641) (by decide) (by decide)))
theorem node_4375_12672_13 : Node 720719999 26847 Allowed 4375 12672 13 :=
  fork (r:=13) (m:=1) (a:=4375) (b:=12672) Spectrum.Records.prime_13 node_56875_12672_1 node_4375_164736_1
theorem node_4375_1152_143 : Node 720719999 26847 Allowed 4375 1152 143 :=
  fork (r:=11) (m:=13) (a:=4375) (b:=1152) Spectrum.Records.prime_11 node_48125_1152_13 node_4375_12672_13
theorem node_89375_8064_1 : Node 720719999 26847 Allowed 89375 8064 1 :=
  prune (by decide) (by decide)
theorem node_6875_104832_1 : Node 720719999 26847 Allowed 6875 104832 1 :=
  leaf (split_factor (a:=79) (b:=1327) (tiny (r:=79) (by decide) (by decide)) (tiny (r:=1327) (by decide) (by decide)))
theorem node_6875_8064_13 : Node 720719999 26847 Allowed 6875 8064 13 :=
  fork (r:=13) (m:=1) (a:=6875) (b:=8064) Spectrum.Records.prime_13 node_89375_8064_1 node_6875_104832_1
theorem node_8125_88704_1 : Node 720719999 26847 Allowed 8125 88704 1 :=
  leaf (split_factor (a:=565) (b:=157) (tiny (r:=565) (by decide) (by decide)) (tiny (r:=157) (by decide) (by decide)))
theorem ord_15_1153153_1153152 : Order 15 1153153 1153152 := by
  have h0 := Residue.one 15 1153153
  have h1 : Residue 15 1153153 1 15 := h0.bit (t:=0) rfl
  have h2 : Residue 15 1153153 2 225 := h1.sq (t:=0) rfl
  have h4 : Residue 15 1153153 4 50625 := h2.sq (t:=0) rfl
  have h8 : Residue 15 1153153 8 584659 := h4.sq (t:=2222) rfl
  have h17 : Residue 15 1153153 17 10332 := h8.bit (t:=4446411) rfl
  have h35 : Residue 15 1153153 35 676996 := h17.bit (t:=1388) rfl
  have h70 : Residue 15 1153153 70 617860 := h35.sq (t:=397452) rfl
  have h140 : Residue 15 1153153 140 832103 := h70.sq (t:=331049) rfl
  have h281 : Residue 15 1153153 281 886985 := h140.bit (t:=9006550) rfl
  have h563 : Residue 15 1153153 563 988281 := h281.bit (t:=10233798) rfl
  have h1126 : Residue 15 1153153 1126 653868 := h563.sq (t:=846981) rfl
  have h2252 : Residue 15 1153153 2252 355144 := h1126.sq (t:=370760) rfl
  have h4504 : Residue 15 1153153 4504 1151361 := h2252.sq (t:=109375) rfl
  have h9009 : Residue 15 1153153 9009 889687 := h4504.bit (t:=17243576) rfl
  have h18018 : Residue 15 1153153 18018 288321 := h9009.sq (t:=686416) rfl
  have h36036 : Residue 15 1153153 36036 505577 := h18018.sq (t:=72088) rfl
  have h72072 : Residue 15 1153153 72072 208949 := h36036.sq (t:=221660) rfl
  have h144144 : Residue 15 1153153 144144 158868 := h72072.sq (t:=37861) rfl
  have h288288 : Residue 15 1153153 288288 1134866 := h144144.sq (t:=21886) rfl
  have h576576 : Residue 15 1153153 576576 1153152 := h288288.sq (t:=1116868) rfl
  have h1153152 : Residue 15 1153153 1153152 1 := h576576.sq (t:=1153151) rfl
  have f2 : Tests 15 1153153 1153152 2 := Tests.leaf primeTwo.arith (t:=576576) rfl
    (h576576.miss (by decide) (by decide) (by decide))
  have h5 : Residue 15 1153153 5 759375 := h2.bit (t:=0) rfl
  have h11 : Residue 15 1153153 11 179342 := h5.bit (t:=7500961) rfl
  have h23 : Residue 15 1153153 23 601779 := h11.bit (t:=418377) rfl
  have h46 : Residue 15 1153153 46 643568 := h23.sq (t:=314041) rfl
  have h93 : Residue 15 1153153 93 591691 := h46.bit (t:=5387573) rfl
  have h187 : Residue 15 1153153 187 992379 := h93.bit (t:=4554012) rfl
  have h375 : Residue 15 1153153 375 706103 := h187.bit (t:=12810304) rfl
  have h750 : Residue 15 1153153 750 756070 := h375.sq (t:=432363) rfl
  have h1501 : Residue 15 1153153 1501 1064570 := h750.bit (t:=7435810) rfl
  have h3003 : Residue 15 1153153 3003 738472 := h1501.bit (t:=14741876) rfl
  have h6006 : Residue 15 1153153 6006 1003248 := h3003.sq (t:=472912) rfl
  have h12012 : Residue 15 1153153 12012 16514 := h6006.sq (t:=872830) rfl
  have h24024 : Residue 15 1153153 24024 568088 := h12012.sq (t:=236) rfl
  have h48048 : Residue 15 1153153 48048 270858 := h24024.sq (t:=279862) rfl
  have h96096 : Residue 15 1153153 96096 462304 := h48048.sq (t:=63620) rfl
  have h192192 : Residue 15 1153153 192192 764549 := h96096.sq (t:=185339) rfl
  have h384384 : Residue 15 1153153 384384 764548 := h192192.sq (t:=506901) rfl
  have f3 : Tests 15 1153153 1153152 3 := Tests.leaf primeThree.arith (t:=384384) rfl
    (h384384.miss (by decide) (by decide) (by decide))
  have h10 : Residue 15 1153153 10 88833 := h5.sq (t:=500064) rfl
  have h20 : Residue 15 1153153 20 275910 := h10.sq (t:=6843) rfl
  have h40 : Residue 15 1153153 40 932805 := h20.sq (t:=66015) rfl
  have h80 : Residue 15 1153153 80 887192 := h40.sq (t:=754561) rfl
  have h160 : Residue 15 1153153 160 848501 := h80.sq (t:=682571) rfl
  have h321 : Residue 15 1153153 321 224884 := h160.bit (t:=9365027) rfl
  have h643 : Residue 15 1153153 643 879167 := h321.bit (t:=657841) rfl
  have h1287 : Residue 15 1153153 1287 1000418 := h643.bit (t:=10054189) rfl
  have h2574 : Residue 15 1153153 2574 848188 := h1287.sq (t:=867912) rfl
  have h5148 : Residue 15 1153153 5148 708622 := h2574.sq (t:=623874) rfl
  have h10296 : Residue 15 1153153 10296 52422 := h5148.sq (t:=435454) rfl
  have h20592 : Residue 15 1153153 20592 102485 := h10296.sq (t:=2383) rfl
  have h41184 : Residue 15 1153153 41184 257701 := h20592.sq (t:=9108) rfl
  have h82368 : Residue 15 1153153 82368 877284 := h41184.sq (t:=57589) rfl
  have h164736 : Residue 15 1153153 164736 219773 := h82368.sq (t:=667411) rfl
  have f7 : Tests 15 1153153 1153152 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=164736) rfl
    (h164736.miss (by decide) (by decide) (by decide))
  have h3 : Residue 15 1153153 3 3375 := h1.bit (t:=0) rfl
  have h6 : Residue 15 1153153 6 1012248 := h3.sq (t:=9) rfl
  have h12 : Residue 15 1153153 12 383824 := h6.sq (t:=888560) rfl
  have h25 : Residue 15 1153153 25 481374 := h12.bit (t:=1916322) rfl
  have h51 : Residue 15 1153153 51 902294 := h25.bit (t:=3014182) rfl
  have h102 : Residue 15 1153153 102 372365 := h51.sq (t:=706007) rfl
  have h204 : Residue 15 1153153 204 576505 := h102.sq (t:=120240) rfl
  have h409 : Residue 15 1153153 409 364972 := h204.bit (t:=4323251) rfl
  have h819 : Residue 15 1153153 819 208660 := h409.bit (t:=1732700) rfl
  have h1638 : Residue 15 1153153 1638 550932 := h819.sq (t:=37756) rfl
  have h3276 : Residue 15 1153153 3276 54882 := h1638.sq (t:=263214) rfl
  have h6552 : Residue 15 1153153 6552 1151441 := h3276.sq (t:=2611) rfl
  have h13104 : Residue 15 1153153 13104 624638 := h6552.sq (t:=1149731) rfl
  have h26208 : Residue 15 1153153 26208 1007188 := h13104.sq (t:=338352) rfl
  have h52416 : Residue 15 1153153 52416 126397 := h26208.sq (t:=879699) rfl
  have h104832 : Residue 15 1153153 104832 419947 := h52416.sq (t:=13854) rfl
  have f11 : Tests 15 1153153 1153152 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=104832) rfl
    (h104832.miss (by decide) (by decide) (by decide))
  have h21 : Residue 15 1153153 21 679191 := h10.bit (t:=102648) rfl
  have h43 : Residue 15 1153153 43 109185 := h21.bit (t:=6000510) rfl
  have h86 : Residue 15 1153153 86 68511 := h43.sq (t:=10338) rfl
  have h173 : Residue 15 1153153 173 600400 := h86.bit (t:=61055) rfl
  have h346 : Residue 15 1153153 346 1072741 := h173.sq (t:=312603) rfl
  have h693 : Residue 15 1153153 693 800483 := h346.bit (t:=14969044) rfl
  have h1386 : Residue 15 1153153 1386 505779 := h693.sq (t:=555670) rfl
  have h2772 : Residue 15 1153153 2772 394780 := h1386.sq (t:=221837) rfl
  have h5544 : Residue 15 1153153 5544 314144 := h2772.sq (t:=135152) rfl
  have h11088 : Residue 15 1153153 11088 772149 := h5544.sq (t:=85579) rfl
  have h22176 : Residue 15 1153153 22176 535764 := h11088.sq (t:=517029) rfl
  have h44352 : Residue 15 1153153 44352 218936 := h22176.sq (t:=248920) rfl
  have h88704 : Residue 15 1153153 88704 1014498 := h44352.sq (t:=41566) rfl
  have f13 : Tests 15 1153153 1153152 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=88704) rfl
    (h88704.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1153152 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f3.pair f3)).pair (f7.pair (f11.pair f13))))

theorem prime_1153153 : Prime 1153153 := lucas (a:=15) (k:=1153152) (by decide) rfl ord_15_1153153_1153152

theorem test_625_1153153 : Case 720719999 Allowed 1153153 625 1 := by
  exact composite_q (nonprime (a:=2) (b:=313) (by decide) (by decide) rfl)

theorem node_625_1153152_1 : Node 720719999 26847 Allowed 625 1153152 1 :=
  leaf (major (b:=1) prime_1153153 rfl test_625_1153153)
theorem node_625_88704_13 : Node 720719999 26847 Allowed 625 88704 13 :=
  fork (r:=13) (m:=1) (a:=625) (b:=88704) Spectrum.Records.prime_13 node_8125_88704_1 node_625_1153152_1
theorem node_625_8064_143 : Node 720719999 26847 Allowed 625 8064 143 :=
  fork (r:=11) (m:=13) (a:=625) (b:=8064) Spectrum.Records.prime_11 node_6875_8064_13 node_625_88704_13
theorem node_625_1152_1001 : Node 720719999 26847 Allowed 625 1152 1001 :=
  fork (r:=7) (m:=143) (a:=625) (b:=1152) Spectrum.Records.prime_7 node_4375_1152_143 node_625_8064_143
theorem node_125125_5760_1 : Node 720719999 26847 Allowed 125125 5760 1 :=
  prune (by decide) (by decide)
theorem node_9625_74880_1 : Node 720719999 26847 Allowed 9625 74880 1 :=
  leaf (split_factor (a:=103) (b:=727) (tiny (r:=103) (by decide) (by decide)) (tiny (r:=727) (by decide) (by decide)))
theorem node_9625_5760_13 : Node 720719999 26847 Allowed 9625 5760 13 :=
  fork (r:=13) (m:=1) (a:=9625) (b:=5760) Spectrum.Records.prime_13 node_125125_5760_1 node_9625_74880_1
theorem ord_37_63361_63360 : Order 37 63361 63360 := by
  have h0 := Residue.one 37 63361
  have h1 : Residue 37 63361 1 37 := h0.bit (t:=0) rfl
  have h3 : Residue 37 63361 3 50653 := h1.bit (t:=0) rfl
  have h7 : Residue 37 63361 7 55024 := h3.bit (t:=1498269) rfl
  have h15 : Residue 37 63361 15 9785 := h7.bit (t:=1768007) rfl
  have h30 : Residue 37 63361 30 7754 := h15.sq (t:=1511) rfl
  have h61 : Residue 37 63361 61 2382 := h30.bit (t:=35110) rfl
  have h123 : Residue 37 63361 123 20195 := h61.bit (t:=3313) rfl
  have h247 : Residue 37 63361 247 14526 := h123.bit (t:=238159) rfl
  have h495 : Residue 37 63361 495 20675 := h247.bit (t:=123217) rfl
  have h990 : Residue 37 63361 990 22319 := h495.sq (t:=6746) rfl
  have h1980 : Residue 37 63361 1980 56940 := h990.sq (t:=7861) rfl
  have h3960 : Residue 37 63361 3960 44591 := h1980.sq (t:=51169) rfl
  have h7920 : Residue 37 63361 7920 25740 := h3960.sq (t:=31381) rfl
  have h15840 : Residue 37 63361 15840 44984 := h7920.sq (t:=10456) rfl
  have h31680 : Residue 37 63361 31680 63360 := h15840.sq (t:=31936) rfl
  have h63360 : Residue 37 63361 63360 1 := h31680.sq (t:=63359) rfl
  have f2 : Tests 37 63361 63360 2 := Tests.leaf primeTwo.arith (t:=31680) rfl
    (h31680.miss (by decide) (by decide) (by decide))
  have h2 : Residue 37 63361 2 1369 := h1.sq (t:=0) rfl
  have h5 : Residue 37 63361 5 27023 := h2.bit (t:=1094) rfl
  have h10 : Residue 37 63361 10 7004 := h5.sq (t:=11525) rfl
  have h20 : Residue 37 63361 20 14602 := h10.sq (t:=774) rfl
  have h41 : Residue 37 63361 41 2838 := h20.bit (t:=124510) rfl
  have h82 : Residue 37 63361 82 7397 := h41.sq (t:=127) rfl
  have h165 : Residue 37 63361 165 30222 := h82.bit (t:=31951) rfl
  have h330 : Residue 37 63361 330 20469 := h165.sq (t:=14415) rfl
  have h660 : Residue 37 63361 660 37029 := h330.sq (t:=6612) rfl
  have h1320 : Residue 37 63361 1320 14801 := h660.sq (t:=21640) rfl
  have h2640 : Residue 37 63361 2640 30624 := h1320.sq (t:=3457) rfl
  have h5280 : Residue 37 63361 5280 23215 := h2640.sq (t:=14801) rfl
  have h10560 : Residue 37 63361 10560 50920 := h5280.sq (t:=8505) rfl
  have h21120 : Residue 37 63361 21120 50919 := h10560.sq (t:=40921) rfl
  have f3 : Tests 37 63361 63360 3 := Tests.leaf primeThree.arith (t:=21120) rfl
    (h21120.miss (by decide) (by decide) (by decide))
  have h6 : Residue 37 63361 6 49436 := h3.sq (t:=40493) rfl
  have h12 : Residue 37 63361 12 20965 := h6.sq (t:=38571) rfl
  have h24 : Residue 37 63361 24 59329 := h12.sq (t:=6936) rfl
  have h49 : Residue 37 63361 49 23915 := h24.bit (t:=2055482) rfl
  have h99 : Residue 37 63361 99 545 := h49.bit (t:=333980) rfl
  have h198 : Residue 37 63361 198 43581 := h99.sq (t:=4) rfl
  have h396 : Residue 37 63361 396 57586 := h198.sq (t:=29975) rfl
  have h792 : Residue 37 63361 792 22739 := h396.sq (t:=52337) rfl
  have h1584 : Residue 37 63361 1584 36361 := h792.sq (t:=8160) rfl
  have h3168 : Residue 37 63361 3168 31695 := h1584.sq (t:=20866) rfl
  have h6336 : Residue 37 63361 6336 47731 := h3168.sq (t:=15854) rfl
  have h12672 : Residue 37 63361 12672 40245 := h6336.sq (t:=35956) rfl
  have f5 : Tests 37 63361 63360 5 := Tests.leaf five_prime.arith (t:=12672) rfl
    (h12672.miss (by decide) (by decide) (by decide))
  have h11 : Residue 37 63361 11 5704 := h5.bit (t:=426429) rfl
  have h22 : Residue 37 63361 22 31423 := h11.sq (t:=513) rfl
  have h45 : Residue 37 63361 45 29773 := h22.bit (t:=576600) rfl
  have h90 : Residue 37 63361 90 11139 := h45.sq (t:=13990) rfl
  have h180 : Residue 37 63361 180 16483 := h90.sq (t:=1958) rfl
  have h360 : Residue 37 63361 360 60682 := h180.sq (t:=4287) rfl
  have h720 : Residue 37 63361 720 17248 := h360.sq (t:=58116) rfl
  have h1440 : Residue 37 63361 1440 13609 := h720.sq (t:=4695) rfl
  have h2880 : Residue 37 63361 2880 678 := h1440.sq (t:=2923) rfl
  have h5760 : Residue 37 63361 5760 16157 := h2880.sq (t:=7) rfl
  have f11 : Tests 37 63361 63360 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=5760) rfl
    (h5760.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h63360 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f2.pair f3)).pair (f3.pair (f5.pair f11))))

theorem prime_63361 : Prime 63361 := lucas (a:=37) (k:=63360) (by decide) rfl ord_37_63361_63360

theorem test_11375_63361 : Case 720719999 Allowed 63361 11375 1 := by
  exact composite_q (nonprime (a:=2) (b:=5688) (by decide) (by decide) rfl)

theorem node_11375_63360_1 : Node 720719999 26847 Allowed 11375 63360 1 :=
  leaf (major (b:=1) prime_63361 rfl test_11375_63361)
theorem node_875_823680_1 : Node 720719999 26847 Allowed 875 823680 1 :=
  leaf (split_factor (a:=307) (b:=2683) (tiny (r:=307) (by decide) (by decide)) (tiny (r:=2683) (by decide) (by decide)))
theorem node_875_63360_13 : Node 720719999 26847 Allowed 875 63360 13 :=
  fork (r:=13) (m:=1) (a:=875) (b:=63360) Spectrum.Records.prime_13 node_11375_63360_1 node_875_823680_1
theorem node_875_5760_143 : Node 720719999 26847 Allowed 875 5760 143 :=
  fork (r:=11) (m:=13) (a:=875) (b:=5760) Spectrum.Records.prime_11 node_9625_5760_13 node_875_63360_13
theorem node_17875_40320_1 : Node 720719999 26847 Allowed 17875 40320 1 :=
  leaf (split_factor (a:=61) (b:=661) (tiny (r:=61) (by decide) (by decide)) (tiny (r:=661) (by decide) (by decide)))
theorem node_1375_524160_1 : Node 720719999 26847 Allowed 1375 524160 1 :=
  leaf (split_factor (a:=187) (b:=2803) (tiny (r:=187) (by decide) (by decide)) (tiny (r:=2803) (by decide) (by decide)))
theorem node_1375_40320_13 : Node 720719999 26847 Allowed 1375 40320 13 :=
  fork (r:=13) (m:=1) (a:=1375) (b:=40320) Spectrum.Records.prime_13 node_17875_40320_1 node_1375_524160_1
theorem node_1625_443520_1 : Node 720719999 26847 Allowed 1625 443520 1 :=
  leaf (split_factor (a:=1417) (b:=313) (tiny (r:=1417) (by decide) (by decide)) (tiny (r:=313) (by decide) (by decide)))
theorem ord_3_739_738 : Order 3 739 738 := by
  have h0 := Residue.one 3 739
  have h1 : Residue 3 739 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 739 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 739 5 243 := h2.bit (t:=0) rfl
  have h11 : Residue 3 739 11 526 := h5.bit (t:=239) rfl
  have h23 : Residue 3 739 23 131 := h11.bit (t:=1123) rfl
  have h46 : Residue 3 739 46 164 := h23.sq (t:=23) rfl
  have h92 : Residue 3 739 92 292 := h46.sq (t:=36) rfl
  have h184 : Residue 3 739 184 279 := h92.sq (t:=115) rfl
  have h369 : Residue 3 739 369 738 := h184.bit (t:=315) rfl
  have h738 : Residue 3 739 738 1 := h369.sq (t:=737) rfl
  have f2 : Tests 3 739 738 2 := Tests.leaf primeTwo.arith (t:=369) rfl
    (h369.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 739 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 739 7 709 := h3.bit (t:=2) rfl
  have h15 : Residue 3 739 15 483 := h7.bit (t:=2040) rfl
  have h30 : Residue 3 739 30 504 := h15.sq (t:=315) rfl
  have h61 : Residue 3 739 61 139 := h30.bit (t:=1031) rfl
  have h123 : Residue 3 739 123 321 := h61.bit (t:=78) rfl
  have h246 : Residue 3 739 246 320 := h123.sq (t:=139) rfl
  have f3 : Tests 3 739 738 3 := Tests.leaf primeThree.arith (t:=246) rfl
    (h246.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 739 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 739 9 469 := h4.bit (t:=26) rfl
  have h18 : Residue 3 739 18 478 := h9.sq (t:=297) rfl
  have f41 : Tests 3 739 738 41 := Tests.leaf Spectrum.Records.prime_41.arith (t:=18) rfl
    (h18.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h738 ((f2.pair f3).pair (f3.pair f41))

theorem prime_739 : Prime 739 := lucas (a:=3) (k:=738) (by decide) rfl ord_3_739_738

theorem ord_2_69467_69466 : Order 2 69467 69466 := by
  have h0 := Residue.one 2 69467
  have h1 : Residue 2 69467 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 69467 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 69467 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 69467 8 256 := h4.sq (t:=0) rfl
  have h16 : Residue 2 69467 16 65536 := h8.sq (t:=0) rfl
  have h33 : Residue 2 69467 33 62174 := h16.bit (t:=123654) rfl
  have h67 : Residue 2 69467 67 21721 := h33.bit (t:=111293) rfl
  have h135 : Residue 2 69467 135 33421 := h67.bit (t:=13583) rfl
  have h271 : Residue 2 69467 271 6696 := h135.bit (t:=32158) rfl
  have h542 : Residue 2 69467 542 30201 := h271.sq (t:=645) rfl
  have h1085 : Residue 2 69467 1085 66849 := h542.bit (t:=26259) rfl
  have h2170 : Residue 2 69467 2170 46158 := h1085.sq (t:=64329) rfl
  have h4341 : Residue 2 69467 4341 16148 := h2170.bit (t:=61340) rfl
  have h8683 : Residue 2 69467 8683 27039 := h4341.bit (t:=7507) rfl
  have h17366 : Residue 2 69467 17366 36813 := h8683.sq (t:=10524) rfl
  have h34733 : Residue 2 69467 34733 69466 := h17366.bit (t:=39016) rfl
  have h69466 : Residue 2 69467 69466 1 := h34733.sq (t:=69465) rfl
  have f2 : Tests 2 69467 69466 2 := Tests.leaf primeTwo.arith (t:=34733) rfl
    (h34733.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 69467 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 69467 11 2048 := h5.bit (t:=0) rfl
  have h23 : Residue 2 69467 23 52568 := h11.bit (t:=120) rfl
  have h46 : Residue 2 69467 46 66831 := h23.sq (t:=39779) rfl
  have h92 : Residue 2 69467 92 1796 := h46.sq (t:=64295) rfl
  have h184 : Residue 2 69467 184 30134 := h92.sq (t:=46) rfl
  have h369 : Residue 2 69467 369 40131 := h184.bit (t:=26143) rfl
  have h739 : Residue 2 69467 739 17933 := h369.bit (t:=46367) rfl
  have h1478 : Residue 2 69467 1478 29746 := h739.sq (t:=4629) rfl
  have f47 : Tests 2 69467 69466 47 := Tests.leaf prime_47.arith (t:=1478) rfl
    (h1478.miss (by decide) (by decide) (by decide))
  have h47 : Residue 2 69467 47 64195 := h23.bit (t:=79559) rfl
  have h94 : Residue 2 69467 94 7184 := h47.sq (t:=59323) rfl
  have f739 : Tests 2 69467 69466 739 := Tests.leaf prime_739.arith (t:=94) rfl
    (h94.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h69466 (f2.pair (f47.pair f739))

theorem prime_69467 : Prime 69467 := lucas (a:=2) (k:=69466) (by decide) rfl ord_2_69467_69466

theorem test_125_69467 : Case 720719999 Allowed 69467 125 83 := by
  exact composite_q (nonprime (a:=2) (b:=5188) (by decide) (by decide) rfl)

theorem node_125_5765760_1 : Node 720719999 26847 Allowed 125 5765760 1 :=
  leaf (split_factor (a:=69467) (b:=83) (major (b:=83) prime_69467 rfl test_125_69467) (tiny (r:=83) (by decide) (by decide)))
theorem node_125_443520_13 : Node 720719999 26847 Allowed 125 443520 13 :=
  fork (r:=13) (m:=1) (a:=125) (b:=443520) Spectrum.Records.prime_13 node_1625_443520_1 node_125_5765760_1
theorem node_125_40320_143 : Node 720719999 26847 Allowed 125 40320 143 :=
  fork (r:=11) (m:=13) (a:=125) (b:=40320) Spectrum.Records.prime_11 node_1375_40320_13 node_125_443520_13
theorem node_125_5760_1001 : Node 720719999 26847 Allowed 125 5760 1001 :=
  fork (r:=7) (m:=143) (a:=125) (b:=5760) Spectrum.Records.prime_7 node_875_5760_143 node_125_40320_143
theorem node_125_1152_5005 : Node 720719999 26847 Allowed 125 1152 5005 :=
  fork (r:=5) (m:=1001) (a:=125) (b:=1152) five_prime node_625_1152_1001 node_125_5760_1001
theorem node_25025_28800_1 : Node 720719999 26847 Allowed 25025 28800 1 :=
  leaf (split_factor (a:=83) (b:=347) (tiny (r:=83) (by decide) (by decide)) (tiny (r:=347) (by decide) (by decide)))
theorem node_1925_374400_1 : Node 720719999 26847 Allowed 1925 374400 1 :=
  leaf (split_factor (a:=43) (b:=8707) (tiny (r:=43) (by decide) (by decide)) (tiny (r:=8707) (by decide) (by decide)))
theorem node_1925_28800_13 : Node 720719999 26847 Allowed 1925 28800 13 :=
  fork (r:=13) (m:=1) (a:=1925) (b:=28800) Spectrum.Records.prime_13 node_25025_28800_1 node_1925_374400_1
theorem ord_31_316801_316800 : Order 31 316801 316800 := by
  have h0 := Residue.one 31 316801
  have h1 : Residue 31 316801 1 31 := h0.bit (t:=0) rfl
  have h2 : Residue 31 316801 2 961 := h1.sq (t:=0) rfl
  have h4 : Residue 31 316801 4 289919 := h2.sq (t:=2) rfl
  have h9 : Residue 31 316801 9 267332 := h4.bit (t:=8224859) rfl
  have h19 : Residue 31 316801 19 206127 := h9.bit (t:=6993217) rfl
  have h38 : Residue 31 316801 38 257213 := h19.sq (t:=134116) rfl
  have h77 : Residue 31 316801 77 114614 := h38.bit (t:=6473825) rfl
  have h154 : Residue 31 316801 154 215531 := h77.sq (t:=41465) rfl
  have h309 : Residue 31 316801 309 257156 := h154.bit (t:=4545635) rfl
  have h618 : Residue 31 316801 618 167596 := h309.sq (t:=208740) rfl
  have h1237 : Residue 31 316801 1237 141554 := h618.bit (t:=2748542) rfl
  have h2475 : Residue 31 316801 2475 140059 := h1237.bit (t:=1960737) rfl
  have h4950 : Residue 31 316801 4950 205561 := h2475.sq (t:=61920) rfl
  have h9900 : Residue 31 316801 9900 90540 := h4950.sq (t:=133381) rfl
  have h19800 : Residue 31 316801 19800 265725 := h9900.sq (t:=25875) rfl
  have h39600 : Residue 31 316801 39600 218342 := h19800.sq (t:=222883) rfl
  have h79200 : Residue 31 316801 79200 64081 := h39600.sq (t:=150483) rfl
  have h158400 : Residue 31 316801 158400 316800 := h79200.sq (t:=12961) rfl
  have h316800 : Residue 31 316801 316800 1 := h158400.sq (t:=316799) rfl
  have f2 : Tests 31 316801 316800 2 := Tests.leaf primeTwo.arith (t:=158400) rfl
    (h158400.miss (by decide) (by decide) (by decide))
  have h3 : Residue 31 316801 3 29791 := h1.bit (t:=0) rfl
  have h6 : Residue 31 316801 6 144080 := h3.sq (t:=2801) rfl
  have h12 : Residue 31 316801 12 27273 := h6.sq (t:=65527) rfl
  have h25 : Residue 31 316801 25 268415 := h12.bit (t:=72784) rfl
  have h51 : Residue 31 316801 51 146582 := h25.bit (t:=7049993) rfl
  have h103 : Residue 31 316801 103 28342 := h51.bit (t:=2102502) rfl
  have h206 : Residue 31 316801 206 178429 := h103.sq (t:=2535) rfl
  have h412 : Residue 31 316801 412 308347 := h206.sq (t:=100494) rfl
  have h825 : Residue 31 316801 825 184203 := h412.bit (t:=9303676) rfl
  have h1650 : Residue 31 316801 1650 90905 := h825.sq (t:=107104) rfl
  have h3300 : Residue 31 316801 3300 281741 := h1650.sq (t:=26084) rfl
  have h6600 : Residue 31 316801 6600 15720 := h3300.sq (t:=250561) rfl
  have h13200 : Residue 31 316801 13200 13620 := h6600.sq (t:=780) rfl
  have h26400 : Residue 31 316801 26400 175815 := h13200.sq (t:=585) rfl
  have h52800 : Residue 31 316801 52800 7053 := h26400.sq (t:=97572) rfl
  have h105600 : Residue 31 316801 105600 7052 := h52800.sq (t:=157) rfl
  have f3 : Tests 31 316801 316800 3 := Tests.leaf primeThree.arith (t:=105600) rfl
    (h105600.miss (by decide) (by decide) (by decide))
  have h7 : Residue 31 316801 7 31266 := h3.bit (t:=86845) rfl
  have h15 : Residue 31 316801 15 212179 := h7.bit (t:=95657) rfl
  have h30 : Residue 31 316801 30 288334 := h15.sq (t:=142107) rfl
  have h61 : Residue 31 316801 61 103862 := h30.bit (t:=8135174) rfl
  have h123 : Residue 31 316801 123 184391 := h61.bit (t:=1055573) rfl
  have h247 : Residue 31 316801 247 221898 := h123.bit (t:=3327013) rfl
  have h495 : Residue 31 316801 495 270757 := h247.bit (t:=4818167) rfl
  have h990 : Residue 31 316801 990 17644 := h495.sq (t:=231405) rfl
  have h1980 : Residue 31 316801 1980 212154 := h990.sq (t:=982) rfl
  have h3960 : Residue 31 316801 3960 134442 := h1980.sq (t:=142074) rfl
  have h7920 : Residue 31 316801 7920 203911 := h3960.sq (t:=57053) rfl
  have h15840 : Residue 31 316801 15840 198273 := h7920.sq (t:=131248) rfl
  have h31680 : Residue 31 316801 31680 29638 := h15840.sq (t:=124091) rfl
  have h63360 : Residue 31 316801 63360 238672 := h31680.sq (t:=2772) rfl
  have f5 : Tests 31 316801 316800 5 := Tests.leaf five_prime.arith (t:=63360) rfl
    (h63360.miss (by decide) (by decide) (by decide))
  have h14 : Residue 31 316801 14 231671 := h7.sq (t:=3085) rfl
  have h28 : Residue 31 316801 28 294025 := h14.sq (t:=169416) rfl
  have h56 : Residue 31 316801 56 142939 := h28.sq (t:=272886) rfl
  have h112 : Residue 31 316801 112 110828 := h56.sq (t:=64493) rfl
  have h225 : Residue 31 316801 225 22388 := h112.bit (t:=1201916) rfl
  have h450 : Residue 31 316801 450 43362 := h225.sq (t:=1582) rfl
  have h900 : Residue 31 316801 900 49109 := h450.sq (t:=5935) rfl
  have h1800 : Residue 31 316801 1800 204669 := h900.sq (t:=7612) rfl
  have h3600 : Residue 31 316801 3600 70535 := h1800.sq (t:=132226) rfl
  have h7200 : Residue 31 316801 7200 143321 := h3600.sq (t:=15704) rfl
  have h14400 : Residue 31 316801 14400 165803 := h7200.sq (t:=64838) rfl
  have h28800 : Residue 31 316801 28800 228034 := h14400.sq (t:=86775) rfl
  have f11 : Tests 31 316801 316800 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=28800) rfl
    (h28800.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h316800 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f3.pair f3)).pair (f5.pair (f5.pair f11))))

theorem prime_316801 : Prime 316801 := lucas (a:=31) (k:=316800) (by decide) rfl ord_31_316801_316800

theorem test_2275_316801 : Case 720719999 Allowed 316801 2275 1 := by
  exact composite_q (nonprime (a:=2) (b:=1138) (by decide) (by decide) rfl)

theorem node_2275_316800_1 : Node 720719999 26847 Allowed 2275 316800 1 :=
  leaf (major (b:=1) prime_316801 rfl test_2275_316801)
theorem node_175_4118400_1 : Node 720719999 26847 Allowed 175 4118400 1 :=
  leaf (split_factor (a:=343) (b:=12007) (tiny (r:=343) (by decide) (by decide)) (tiny (r:=12007) (by decide) (by decide)))
theorem node_175_316800_13 : Node 720719999 26847 Allowed 175 316800 13 :=
  fork (r:=13) (m:=1) (a:=175) (b:=316800) Spectrum.Records.prime_13 node_2275_316800_1 node_175_4118400_1
theorem node_175_28800_143 : Node 720719999 26847 Allowed 175 28800 143 :=
  fork (r:=11) (m:=13) (a:=175) (b:=28800) Spectrum.Records.prime_11 node_1925_28800_13 node_175_316800_13
theorem node_3575_201600_1 : Node 720719999 26847 Allowed 3575 201600 1 :=
  leaf (split_factor (a:=449) (b:=449) (tiny (r:=449) (by decide) (by decide)) (tiny (r:=449) (by decide) (by decide)))
theorem node_275_2620800_1 : Node 720719999 26847 Allowed 275 2620800 1 :=
  leaf (split_factor (a:=157) (b:=16693) (tiny (r:=157) (by decide) (by decide)) (tiny (r:=16693) (by decide) (by decide)))
theorem node_275_201600_13 : Node 720719999 26847 Allowed 275 201600 13 :=
  fork (r:=13) (m:=1) (a:=275) (b:=201600) Spectrum.Records.prime_13 node_3575_201600_1 node_275_2620800_1
theorem node_325_2217600_1 : Node 720719999 26847 Allowed 325 2217600 1 :=
  leaf (split_factor (a:=1363) (b:=1627) (tiny (r:=1363) (by decide) (by decide)) (tiny (r:=1627) (by decide) (by decide)))
theorem ord_17_28828801_28828800 : Order 17 28828801 28828800 := by
  have h0 := Residue.one 17 28828801
  have h1 : Residue 17 28828801 1 17 := h0.bit (t:=0) rfl
  have h3 : Residue 17 28828801 3 4913 := h1.bit (t:=0) rfl
  have h6 : Residue 17 28828801 6 24137569 := h3.sq (t:=0) rfl
  have h13 : Residue 17 28828801 13 4738955 := h6.bit (t:=343565382) rfl
  have h27 : Residue 17 28828801 27 14542191 := h13.bit (t:=13243034) rfl
  have h54 : Residue 17 28828801 54 6103324 := h27.sq (t:=7335557) rfl
  have h109 : Residue 17 28828801 109 2131979 := h54.bit (t:=21966213) rfl
  have h219 : Residue 17 28828801 219 14403968 := h109.bit (t:=2680329) rfl
  have h439 : Residue 17 28828801 439 26808293 := h219.bit (t:=122345115) rfl
  have h879 : Residue 17 28828801 879 16677315 := h439.bit (t:=423799718) rfl
  have h1759 : Residue 17 28828801 1759 23662011 := h879.bit (t:=164011614) rfl
  have h3519 : Residue 17 28828801 3519 27022754 := h1759.bit (t:=330160903) rfl
  have h7038 : Residue 17 28828801 7038 28734666 := h3519.sq (t:=25329850) rfl
  have h14076 : Residue 17 28828801 14076 10956318 := h7038.sq (t:=28640838) rfl
  have h28153 : Residue 17 28828801 28153 28190020 := h14076.bit (t:=70786688) rfl
  have h56306 : Residue 17 28828801 56306 27145408 := h28153.sq (t:=27565392) rfl
  have h112612 : Residue 17 28828801 112612 27340552 := h56306.sq (t:=25560312) rfl
  have h225225 : Residue 17 28828801 225225 8935126 := h112612.bit (t:=440795242) rfl
  have h450450 : Residue 17 28828801 450450 13162546 := h225225.sq (t:=2769330) rfl
  have h900900 : Residue 17 28828801 900900 27688411 := h450450.sq (t:=6009705) rfl
  have h1801800 : Residue 17 28828801 1801800 22138990 := h900900.sq (t:=26593131) rfl
  have h3603600 : Residue 17 28828801 3603600 2530 := h1801800.sq (t:=17001570) rfl
  have h7207200 : Residue 17 28828801 7207200 6400900 := h3603600.sq (t:=0) rfl
  have h14414400 : Residue 17 28828801 14414400 28828800 := h7207200.sq (t:=1421200) rfl
  have h28828800 : Residue 17 28828801 28828800 1 := h14414400.sq (t:=28828799) rfl
  have f2 : Tests 17 28828801 28828800 2 := Tests.leaf primeTwo.arith (t:=14414400) rfl
    (h14414400.miss (by decide) (by decide) (by decide))
  have h2 : Residue 17 28828801 2 289 := h1.sq (t:=0) rfl
  have h4 : Residue 17 28828801 4 83521 := h2.sq (t:=0) rfl
  have h9 : Residue 17 28828801 9 15017984 := h4.bit (t:=4113) rfl
  have h18 : Residue 17 28828801 18 25104836 := h9.sq (t:=7823420) rfl
  have h36 : Residue 17 28828801 36 22401782 := h18.sq (t:=21861914) rfl
  have h73 : Residue 17 28828801 73 11891744 := h36.bit (t:=295928964) rfl
  have h146 : Residue 17 28828801 146 3761848 := h73.sq (t:=4905288) rfl
  have h293 : Residue 17 28828801 293 26895798 := h146.bit (t:=8344970) rfl
  have h586 : Residue 17 28828801 586 28529200 := h293.sq (t:=25092404) rfl
  have h1173 : Residue 17 28828801 1173 24469487 := h586.bit (t:=479956113) rfl
  have h2346 : Residue 17 28828801 2346 18877008 := h1173.sq (t:=20769361) rfl
  have h4692 : Residue 17 28828801 4692 9247459 := h2346.sq (t:=12360605) rfl
  have h9384 : Residue 17 28828801 9384 20145560 := h4692.sq (t:=2966321) rfl
  have h18768 : Residue 17 28828801 18768 1101487 := h9384.sq (t:=14077713) rfl
  have h37537 : Residue 17 28828801 37537 28056821 := h18768.bit (t:=715452) rfl
  have h75075 : Residue 17 28828801 75075 12826574 := h37537.bit (t:=464193723) rfl
  have h150150 : Residue 17 28828801 150150 20653049 := h75075.sq (t:=5706827) rfl
  have h300300 : Residue 17 28828801 300300 1506088 := h150150.sq (t:=14795913) rfl
  have h600600 : Residue 17 28828801 600600 22172263 := h300300.sq (t:=78681) rfl
  have h1201200 : Residue 17 28828801 1201200 5782857 := h600600.sq (t:=17052712) rfl
  have h2402400 : Residue 17 28828801 2402400 25922449 := h1201200.sq (t:=1160000) rfl
  have h4804800 : Residue 17 28828801 4804800 14426103 := h2402400.sq (t:=23309098) rfl
  have h9609600 : Residue 17 28828801 9609600 14426102 := h4804800.sq (t:=7218907) rfl
  have f3 : Tests 17 28828801 28828800 3 := Tests.leaf primeThree.arith (t:=9609600) rfl
    (h9609600.miss (by decide) (by decide) (by decide))
  have h5 : Residue 17 28828801 5 1419857 := h2.bit (t:=0) rfl
  have h10 : Residue 17 28828801 10 24675320 := h5.sq (t:=69929) rfl
  have h21 : Residue 17 28828801 21 10448590 := h10.bit (t:=359044210) rfl
  have h43 : Residue 17 28828801 43 1011665 := h21.bit (t:=64378035) rfl
  have h87 : Residue 17 28828801 87 21104300 := h43.bit (t:=603525) rfl
  have h175 : Residue 17 28828801 175 107159 := h87.bit (t:=262642041) rfl
  have h351 : Residue 17 28828801 351 12060206 := h175.bit (t:=6771) rfl
  have h703 : Residue 17 28828801 703 19784127 := h351.bit (t:=85769285) rfl
  have h1407 : Residue 17 28828801 1407 15392995 := h703.bit (t:=230810798) rfl
  have h2815 : Residue 17 28828801 2815 25244802 := h1407.bit (t:=139723223) rfl
  have h5630 : Residue 17 28828801 5630 1772038 := h2815.sq (t:=22106366) rfl
  have h11261 : Residue 17 28828801 11261 14924858 := h5630.bit (t:=1851690) rfl
  have h22522 : Residue 17 28828801 22522 4948668 := h11261.sq (t:=7726696) rfl
  have h45045 : Residue 17 28828801 45045 24907952 := h22522.bit (t:=14441056) rfl
  have h90090 : Residue 17 28828801 90090 12261148 := h45045.sq (t:=21520356) rfl
  have h180180 : Residue 17 28828801 180180 10714328 := h90090.sq (t:=5214776) rfl
  have h360360 : Residue 17 28828801 360360 19991166 := h180180.sq (t:=3982018) rfl
  have h720720 : Residue 17 28828801 720720 26346398 := h360360.sq (t:=13862758) rfl
  have h1441440 : Residue 17 28828801 1441440 24296654 := h720720.sq (t:=24077750) rfl
  have h2882880 : Residue 17 28828801 2882880 8689915 := h1441440.sq (t:=20477001) rfl
  have h5765760 : Residue 17 28828801 5765760 107009 := h2882880.sq (t:=2619416) rfl
  have f5 : Tests 17 28828801 28828800 5 := Tests.leaf five_prime.arith (t:=5765760) rfl
    (h5765760.miss (by decide) (by decide) (by decide))
  have h7 : Residue 17 28828801 7 6735459 := h3.bit (t:=14) rfl
  have h15 : Residue 17 28828801 15 14604348 := h7.bit (t:=26752029) rfl
  have h31 : Residue 17 28828801 31 20948381 := h15.bit (t:=125772787) rfl
  have h62 : Residue 17 28828801 62 5449469 := h31.sq (t:=15222092) rfl
  have h125 : Residue 17 28828801 125 28456741 := h62.bit (t:=17511796) rfl
  have h251 : Residue 17 28828801 251 20744371 := h125.bit (t:=477521206) rfl
  have h502 : Residue 17 28828801 502 3047392 := h251.sq (t:=14927049) rfl
  have h1005 : Residue 17 28828801 1005 1307292 := h502.bit (t:=5476196) rfl
  have h2010 : Residue 17 28828801 2010 12221183 := h1005.sq (t:=59281) rfl
  have h4021 : Residue 17 28828801 4021 2048287 := h2010.bit (t:=88074226) rfl
  have h8043 : Residue 17 28828801 8043 8219049 := h4021.bit (t:=2474024) rfl
  have h16087 : Residue 17 28828801 16087 12331757 := h8043.bit (t:=39835060) rfl
  have h32175 : Residue 17 28828801 32175 3160653 := h16087.bit (t:=89675180) rfl
  have h64350 : Residue 17 28828801 64350 92690 := h32175.sq (t:=346519) rfl
  have h128700 : Residue 17 28828801 128700 453402 := h64350.sq (t:=298) rfl
  have h257400 : Residue 17 28828801 257400 24022474 := h128700.sq (t:=7130) rfl
  have h514800 : Residue 17 28828801 514800 1530420 := h257400.sq (t:=20017456) rfl
  have h1029600 : Residue 17 28828801 1029600 18267956 := h514800.sq (t:=81244) rfl
  have h2059200 : Residue 17 28828801 2059200 23245275 := h1029600.sq (t:=11575861) rfl
  have h4118400 : Residue 17 28828801 4118400 8903266 := h2059200.sq (t:=18743159) rfl
  have f7 : Tests 17 28828801 28828800 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=4118400) rfl
    (h4118400.miss (by decide) (by decide) (by decide))
  have h19 : Residue 17 28828801 19 23178998 := h9.bit (t:=132998154) rfl
  have h39 : Residue 17 28828801 39 20421549 := h19.bit (t:=316819319) rfl
  have h79 : Residue 17 28828801 79 28772104 := h39.bit (t:=245923313) rfl
  have h159 : Residue 17 28828801 159 16768858 := h79.bit (t:=488163814) rfl
  have h319 : Residue 17 28828801 319 27142489 := h159.bit (t:=165817099) rfl
  have h639 : Residue 17 28828801 639 11353983 := h319.bit (t:=434431874) rfl
  have h1279 : Residue 17 28828801 1279 22193697 := h639.bit (t:=76018416) rfl
  have h2559 : Residue 17 28828801 2559 10803888 := h1279.bit (t:=290456865) rfl
  have h5118 : Residue 17 28828801 5118 14898077 := h2559.sq (t:=4048867) rfl
  have h10237 : Residue 17 28828801 10237 3471535 := h5118.bit (t:=130882858) rfl
  have h20475 : Residue 17 28828801 20475 10098767 := h10237.bit (t:=7106658) rfl
  have h40950 : Residue 17 28828801 40950 11385878 := h20475.sq (t:=3537611) rfl
  have h81900 : Residue 17 28828801 81900 630054 := h40950.sq (t:=4496830) rfl
  have h163800 : Residue 17 28828801 163800 24281947 := h81900.sq (t:=13769) rfl
  have h327600 : Residue 17 28828801 327600 27380191 := h163800.sq (t:=20452218) rfl
  have h655200 : Residue 17 28828801 655200 22507310 := h327600.sq (t:=26004371) rfl
  have h1310400 : Residue 17 28828801 1310400 4155324 := h655200.sq (t:=17571976) rfl
  have h2620800 : Residue 17 28828801 2620800 24302837 := h1310400.sq (t:=598939) rfl
  have f11 : Tests 17 28828801 28828800 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=2620800) rfl
    (h2620800.miss (by decide) (by decide) (by decide))
  have h8 : Residue 17 28828801 8 28016400 := h4.sq (t:=241) rfl
  have h16 : Residue 17 28828801 16 17643508 := h8.sq (t:=27226892) rfl
  have h33 : Residue 17 28828801 33 33899 := h16.bit (t:=183565989) rfl
  have h67 : Residue 17 28828801 67 18319140 := h33.bit (t:=677) rfl
  have h135 : Residue 17 28828801 135 5092056 := h67.bit (t:=197893944) rfl
  have h270 : Residue 17 28828801 270 7084522 := h135.sq (t:=899414) rfl
  have h541 : Residue 17 28828801 541 20619518 := h270.bit (t:=29596710) rfl
  have h1082 : Residue 17 28828801 1082 17654016 := h541.sq (t:=14747908) rfl
  have h2165 : Residue 17 28828801 2165 2005244 := h1082.bit (t:=183784708) rfl
  have h4331 : Residue 17 28828801 4331 22775375 := h2165.bit (t:=2371137) rfl
  have h8662 : Residue 17 28828801 8662 23331988 := h4331.sq (t:=17993037) rfl
  have h17325 : Residue 17 28828801 17325 11217476 := h8662.bit (t:=321015372) rfl
  have h34650 : Residue 17 28828801 34650 19007383 := h17325.sq (t:=4364793) rfl
  have h69300 : Residue 17 28828801 69300 5906356 := h34650.sq (t:=12531933) rfl
  have h138600 : Residue 17 28828801 138600 999860 := h69300.sq (t:=1210076) rfl
  have h277200 : Residue 17 28828801 277200 23687323 := h138600.sq (t:=34677) rfl
  have h554400 : Residue 17 28828801 554400 25145927 := h277200.sq (t:=19462802) rfl
  have h1108800 : Residue 17 28828801 1108800 13632590 := h554400.sq (t:=21933539) rfl
  have h2217600 : Residue 17 28828801 2217600 21040709 := h1108800.sq (t:=6446591) rfl
  have f13 : Tests 17 28828801 28828800 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=2217600) rfl
    (h2217600.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h28828800 (((f2.pair (f2.pair f2)).pair ((f2.pair f2).pair (f2.pair f2))).pair ((f3.pair (f3.pair f5)).pair ((f5.pair f7).pair (f11.pair f13))))

theorem prime_28828801 : Prime 28828801 := lucas (a:=17) (k:=28828800) (by decide) rfl ord_17_28828801_28828800

theorem test_25_28828801 : Case 720719999 Allowed 28828801 25 1 := by
  exact composite_q (nonprime (a:=2) (b:=13) (by decide) (by decide) rfl)

theorem node_25_28828800_1 : Node 720719999 26847 Allowed 25 28828800 1 :=
  leaf (major (b:=1) prime_28828801 rfl test_25_28828801)
theorem node_25_2217600_13 : Node 720719999 26847 Allowed 25 2217600 13 :=
  fork (r:=13) (m:=1) (a:=25) (b:=2217600) Spectrum.Records.prime_13 node_325_2217600_1 node_25_28828800_1
theorem node_25_201600_143 : Node 720719999 26847 Allowed 25 201600 143 :=
  fork (r:=11) (m:=13) (a:=25) (b:=201600) Spectrum.Records.prime_11 node_275_201600_13 node_25_2217600_13
theorem node_25_28800_1001 : Node 720719999 26847 Allowed 25 28800 1001 :=
  fork (r:=7) (m:=143) (a:=25) (b:=28800) Spectrum.Records.prime_7 node_175_28800_143 node_25_201600_143
theorem node_25_5760_5005 : Node 720719999 26847 Allowed 25 5760 5005 :=
  fork (r:=5) (m:=1001) (a:=25) (b:=5760) five_prime node_125_5760_1001 node_25_28800_1001
theorem node_25_1152_25025 : Node 720719999 26847 Allowed 25 1152 25025 :=
  fork (r:=5) (m:=5005) (a:=25) (b:=1152) five_prime node_125_1152_5005 node_25_5760_5005
theorem node_5005_144000_1 : Node 720719999 26847 Allowed 5005 144000 1 :=
  leaf (split_factor (a:=2717) (b:=53) (tiny (r:=2717) (by decide) (by decide)) (tiny (r:=53) (by decide) (by decide)))
theorem ord_7_1872001_1872000 : Order 7 1872001 1872000 := by
  have h0 := Residue.one 7 1872001
  have h1 : Residue 7 1872001 1 7 := h0.bit (t:=0) rfl
  have h3 : Residue 7 1872001 3 343 := h1.bit (t:=0) rfl
  have h7 : Residue 7 1872001 7 823543 := h3.bit (t:=0) rfl
  have h14 : Residue 7 1872001 14 854551 := h7.sq (t:=362298) rfl
  have h28 : Residue 7 1872001 28 1053507 := h14.sq (t:=390094) rfl
  have h57 : Residue 7 1872001 57 1627165 := h28.bit (t:=4150178) rfl
  have h114 : Residue 7 1872001 114 1322875 := h57.sq (t:=1414350) rfl
  have h228 : Residue 7 1872001 228 1186798 := h114.sq (t:=934827) rfl
  have h457 : Residue 7 1872001 457 1534844 := h228.bit (t:=5266784) rfl
  have h914 : Residue 7 1872001 914 1325926 := h457.sq (t:=1258410) rfl
  have h1828 : Residue 7 1872001 1828 1250332 := h914.sq (t:=939144) rfl
  have h3656 : Residue 7 1872001 3656 1483113 := h1828.sq (t:=835111) rfl
  have h7312 : Residue 7 1872001 7312 531757 := h3656.sq (t:=1175012) rfl
  have h14625 : Residue 7 1872001 14625 163994 := h7312.bit (t:=1057349) rfl
  have h29250 : Residue 7 1872001 29250 865670 := h14625.sq (t:=14366) rfl
  have h58500 : Residue 7 1872001 58500 84588 := h29250.sq (t:=400312) rfl
  have h117000 : Residue 7 1872001 117000 341922 := h58500.sq (t:=3822) rfl
  have h234000 : Residue 7 1872001 234000 447632 := h117000.sq (t:=62452) rfl
  have h468000 : Residue 7 1872001 468000 1036387 := h234000.sq (t:=107037) rfl
  have h936000 : Residue 7 1872001 936000 1872000 := h468000.sq (t:=573769) rfl
  have h1872000 : Residue 7 1872001 1872000 1 := h936000.sq (t:=1871999) rfl
  have f2 : Tests 7 1872001 1872000 2 := Tests.leaf primeTwo.arith (t:=936000) rfl
    (h936000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 7 1872001 2 49 := h1.sq (t:=0) rfl
  have h4 : Residue 7 1872001 4 2401 := h2.sq (t:=0) rfl
  have h9 : Residue 7 1872001 9 1041586 := h4.bit (t:=21) rfl
  have h19 : Residue 7 1872001 19 446985 := h9.bit (t:=4056787) rfl
  have h38 : Residue 7 1872001 38 667497 := h19.sq (t:=106728) rfl
  have h76 : Residue 7 1872001 76 1031001 := h38.sq (t:=238008) rfl
  have h152 : Residue 7 1872001 152 1582180 := h76.sq (t:=567821) rfl
  have h304 : Residue 7 1872001 304 1399172 := h152.sq (t:=1337228) rfl
  have h609 : Residue 7 1872001 609 470699 := h304.bit (t:=7320389) rfl
  have h1218 : Residue 7 1872001 1218 614248 := h609.sq (t:=118353) rfl
  have h2437 : Residue 7 1872001 2437 987683 := h1218.bit (t:=1410845) rfl
  have h4875 : Residue 7 1872001 4875 487656 := h2437.bit (t:=3647767) rfl
  have h9750 : Residue 7 1872001 9750 599302 := h4875.sq (t:=127034) rfl
  have h19500 : Residue 7 1872001 19500 775344 := h9750.sq (t:=191860) rfl
  have h39000 : Residue 7 1872001 39000 765205 := h19500.sq (t:=321131) rfl
  have h78000 : Residue 7 1872001 78000 1115238 := h39000.sq (t:=312787) rfl
  have h156000 : Residue 7 1872001 156000 204245 := h78000.sq (t:=664399) rfl
  have h312000 : Residue 7 1872001 312000 349741 := h156000.sq (t:=22284) rfl
  have h624000 : Residue 7 1872001 624000 349740 := h312000.sq (t:=65341) rfl
  have f3 : Tests 7 1872001 1872000 3 := Tests.leaf primeThree.arith (t:=624000) rfl
    (h624000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 7 1872001 5 16807 := h2.bit (t:=0) rfl
  have h11 : Residue 7 1872001 11 493687 := h5.bit (t:=1056) rfl
  have h22 : Residue 7 1872001 22 1683774 := h11.sq (t:=130195) rfl
  have h45 : Residue 7 1872001 45 1260222 := h22.bit (t:=10601310) rfl
  have h91 : Residue 7 1872001 91 742361 := h45.bit (t:=5938627) rfl
  have h182 : Residue 7 1872001 182 1479931 := h91.sq (t:=294390) rfl
  have h365 : Residue 7 1872001 365 403497 := h182.bit (t:=8189830) rfl
  have h731 : Residue 7 1872001 731 210266 := h365.bit (t:=608797) rfl
  have h1462 : Residue 7 1872001 1462 743139 := h731.sq (t:=23617) rfl
  have h2925 : Residue 7 1872001 2925 244190 := h1462.bit (t:=2065057) rfl
  have h5850 : Residue 7 1872001 5850 1780248 := h2925.sq (t:=31852) rfl
  have h11700 : Residue 7 1872001 11700 224512 := h5850.sq (t:=1692992) rfl
  have h23400 : Residue 7 1872001 23400 139218 := h11700.sq (t:=26926) rfl
  have h46800 : Residue 7 1872001 46800 825171 := h23400.sq (t:=10353) rfl
  have h93600 : Residue 7 1872001 93600 511509 := h46800.sq (t:=363732) rfl
  have h187200 : Residue 7 1872001 187200 1237316 := h93600.sq (t:=139765) rfl
  have h374400 : Residue 7 1872001 374400 386041 := h187200.sq (t:=817815) rfl
  have f5 : Tests 7 1872001 1872000 5 := Tests.leaf five_prime.arith (t:=374400) rfl
    (h374400.miss (by decide) (by decide) (by decide))
  have h8 : Residue 7 1872001 8 148798 := h4.sq (t:=3) rfl
  have h17 : Residue 7 1872001 17 1078837 := h8.bit (t:=82791) rfl
  have h35 : Residue 7 1872001 35 1371836 := h17.bit (t:=4352147) rfl
  have h70 : Residue 7 1872001 70 173590 := h35.sq (t:=1005306) rfl
  have h140 : Residue 7 1872001 140 1760004 := h70.sq (t:=16096) rfl
  have h281 : Residue 7 1872001 281 833160 := h140.bit (t:=11582952) rfl
  have h562 : Residue 7 1872001 562 766791 := h281.sq (t:=370809) rfl
  have h1125 : Residue 7 1872001 1125 1409169 := h562.bit (t:=2198598) rfl
  have h2250 : Residue 7 1872001 2250 385794 := h1125.sq (t:=1060767) rfl
  have h4500 : Residue 7 1872001 4500 1698930 := h2250.sq (t:=79506) rfl
  have h9000 : Residue 7 1872001 9000 1555041 := h4500.sq (t:=1541859) rfl
  have h18000 : Residue 7 1872001 18000 835934 := h9000.sq (t:=1291747) rfl
  have h36000 : Residue 7 1872001 36000 1375074 := h18000.sq (t:=373282) rfl
  have h72000 : Residue 7 1872001 72000 791419 := h36000.sq (t:=1010057) rfl
  have h144000 : Residue 7 1872001 144000 578976 := h72000.sq (t:=334585) rfl
  have f13 : Tests 7 1872001 1872000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=144000) rfl
    (h144000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1872000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f3.pair f3)).pair ((f5.pair f5).pair (f5.pair f13))))

theorem prime_1872001 : Prime 1872001 := lucas (a:=7) (k:=1872000) (by decide) rfl ord_7_1872001_1872000

theorem test_385_1872001 : Case 720719999 Allowed 1872001 385 1 := by
  exact composite_q (nonprime (a:=2) (b:=193) (by decide) (by decide) rfl)

theorem node_385_1872000_1 : Node 720719999 26847 Allowed 385 1872000 1 :=
  leaf (major (b:=1) prime_1872001 rfl test_385_1872001)
theorem node_385_144000_13 : Node 720719999 26847 Allowed 385 144000 13 :=
  fork (r:=13) (m:=1) (a:=385) (b:=144000) Spectrum.Records.prime_13 node_5005_144000_1 node_385_1872000_1
theorem ord_7_1584001_1584000 : Order 7 1584001 1584000 := by
  have h0 := Residue.one 7 1584001
  have h1 : Residue 7 1584001 1 7 := h0.bit (t:=0) rfl
  have h3 : Residue 7 1584001 3 343 := h1.bit (t:=0) rfl
  have h6 : Residue 7 1584001 6 117649 := h3.sq (t:=0) rfl
  have h12 : Residue 7 1584001 12 286463 := h6.sq (t:=8738) rfl
  have h24 : Residue 7 1584001 24 294563 := h12.sq (t:=51806) rfl
  have h48 : Residue 7 1584001 48 538192 := h24.sq (t:=54777) rfl
  have h96 : Residue 7 1584001 96 206004 := h48.sq (t:=182860) rfl
  have h193 : Residue 7 1584001 193 1572573 := h96.bit (t:=187539) rfl
  have h386 : Residue 7 1584001 386 711102 := h193.sq (t:=1561227) rfl
  have h773 : Residue 7 1584001 773 1474195 := h386.bit (t:=2234633) rfl
  have h1546 : Residue 7 1584001 1546 1526025 := h773.sq (t:=1372000) rfl
  have h3093 : Residue 7 1584001 3093 1349179 := h1546.bit (t:=10291196) rfl
  have h6187 : Residue 7 1584001 6187 238108 := h3093.bit (t:=8044179) rfl
  have h12375 : Residue 7 1584001 12375 1239101 := h6187.bit (t:=250547) rfl
  have h24750 : Residue 7 1584001 24750 702902 := h12375.sq (t:=969299) rfl
  have h49500 : Residue 7 1584001 49500 717691 := h24750.sq (t:=311913) rfl
  have h99000 : Residue 7 1584001 99000 1262305 := h49500.sq (t:=325176) rfl
  have h198000 : Residue 7 1584001 198000 779083 := h99000.sq (t:=1005942) rfl
  have h396000 : Residue 7 1584001 396000 145701 := h198000.sq (t:=383188) rfl
  have h792000 : Residue 7 1584001 792000 1584000 := h396000.sq (t:=13401) rfl
  have h1584000 : Residue 7 1584001 1584000 1 := h792000.sq (t:=1583999) rfl
  have f2 : Tests 7 1584001 1584000 2 := Tests.leaf primeTwo.arith (t:=792000) rfl
    (h792000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 7 1584001 2 49 := h1.sq (t:=0) rfl
  have h4 : Residue 7 1584001 4 2401 := h2.sq (t:=0) rfl
  have h8 : Residue 7 1584001 8 1012798 := h4.sq (t:=3) rfl
  have h16 : Residue 7 1584001 16 341229 := h8.sq (t:=647575) rfl
  have h32 : Residue 7 1584001 32 484933 := h16.sq (t:=73508) rfl
  have h64 : Residue 7 1584001 64 810030 := h32.sq (t:=148459) rfl
  have h128 : Residue 7 1584001 128 1530666 := h64.sq (t:=414234) rfl
  have h257 : Residue 7 1584001 257 1463005 := h128.bit (t:=10353887) rfl
  have h515 : Residue 7 1584001 515 111415 := h257.bit (t:=9458760) rfl
  have h1031 : Residue 7 1584001 1031 1156719 := h515.bit (t:=54856) rfl
  have h2062 : Residue 7 1584001 2062 1120266 := h1031.sq (t:=844695) rfl
  have h4125 : Residue 7 1584001 4125 453228 := h2062.bit (t:=5546064) rfl
  have h8250 : Residue 7 1584001 8250 786303 := h4125.sq (t:=129681) rfl
  have h16500 : Residue 7 1584001 16500 385486 := h8250.sq (t:=390323) rfl
  have h33000 : Residue 7 1584001 33000 1154384 := h16500.sq (t:=93812) rfl
  have h66000 : Residue 7 1584001 66000 1386168 := h33000.sq (t:=841288) rfl
  have h132000 : Residue 7 1584001 132000 399181 := h66000.sq (t:=1213043) rfl
  have h264000 : Residue 7 1584001 264000 1306165 := h132000.sq (t:=100596) rfl
  have h528000 : Residue 7 1584001 528000 1306164 := h264000.sq (t:=1077061) rfl
  have f3 : Tests 7 1584001 1584000 3 := Tests.leaf primeThree.arith (t:=528000) rfl
    (h528000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 7 1584001 9 753582 := h4.bit (t:=25) rfl
  have h19 : Residue 7 1584001 19 1409474 := h9.bit (t:=2509594) rfl
  have h38 : Residue 7 1584001 38 918500 := h19.sq (t:=1254176) rfl
  have h77 : Residue 7 1584001 77 1045786 := h38.bit (t:=3728214) rfl
  have h154 : Residue 7 1584001 154 1203350 := h77.sq (t:=690446) rfl
  have h309 : Residue 7 1584001 309 350288 := h154.bit (t:=6399212) rfl
  have h618 : Residue 7 1584001 618 213481 := h309.sq (t:=77463) rfl
  have h1237 : Residue 7 1584001 1237 1160127 := h618.bit (t:=201400) rfl
  have h2475 : Residue 7 1584001 2475 53140 := h1237.bit (t:=5947763) rfl
  have h4950 : Residue 7 1584001 4950 1169818 := h2475.sq (t:=1782) rfl
  have h9900 : Residue 7 1584001 9900 249189 := h4950.sq (t:=863935) rfl
  have h19800 : Residue 7 1584001 19800 734520 := h9900.sq (t:=39201) rfl
  have h39600 : Residue 7 1584001 39600 969795 := h19800.sq (t:=340605) rfl
  have h79200 : Residue 7 1584001 79200 164274 := h39600.sq (t:=593751) rfl
  have h158400 : Residue 7 1584001 158400 906040 := h79200.sq (t:=17036) rfl
  have h316800 : Residue 7 1584001 316800 1547351 := h158400.sq (t:=518249) rfl
  have f5 : Tests 7 1584001 1584000 5 := Tests.leaf five_prime.arith (t:=316800) rfl
    (h316800.miss (by decide) (by decide) (by decide))
  have h17 : Residue 7 1584001 17 804602 := h8.bit (t:=4533026) rfl
  have h35 : Residue 7 1584001 35 11914 := h17.bit (t:=2860914) rfl
  have h70 : Residue 7 1584001 70 967307 := h35.sq (t:=89) rfl
  have h140 : Residue 7 1584001 140 769541 := h70.sq (t:=590708) rfl
  have h281 : Residue 7 1584001 281 661753 := h140.bit (t:=2617014) rfl
  have h562 : Residue 7 1584001 562 948547 := h281.sq (t:=276462) rfl
  have h1125 : Residue 7 1584001 1125 734336 := h562.bit (t:=3976127) rfl
  have h2250 : Residue 7 1584001 2250 1564462 := h1125.sq (t:=340434) rfl
  have h4500 : Residue 7 1584001 4500 28280 := h2250.sq (t:=1545164) rfl
  have h9000 : Residue 7 1584001 9000 1421896 := h4500.sq (t:=504) rfl
  have h18000 : Residue 7 1584001 18000 1038436 := h9000.sq (t:=1276380) rfl
  have h36000 : Residue 7 1584001 36000 1045321 := h18000.sq (t:=680775) rfl
  have h72000 : Residue 7 1584001 72000 1415209 := h36000.sq (t:=689832) rfl
  have h144000 : Residue 7 1584001 144000 897278 := h72000.sq (t:=1264403) rfl
  have f11 : Tests 7 1584001 1584000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=144000) rfl
    (h144000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1584000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f3.pair f3)).pair ((f5.pair f5).pair (f5.pair f11))))

theorem prime_1584001 : Prime 1584001 := lucas (a:=7) (k:=1584000) (by decide) rfl ord_7_1584001_1584000

theorem test_455_1584001 : Case 720719999 Allowed 1584001 455 1 := by
  exact composite_q (nonprime (a:=2) (b:=228) (by decide) (by decide) rfl)

theorem node_455_1584000_1 : Node 720719999 26847 Allowed 455 1584000 1 :=
  leaf (major (b:=1) prime_1584001 rfl test_455_1584001)
theorem node_35_20592000_1 : Node 720719999 26847 Allowed 35 20592000 1 :=
  leaf (split_factor (a:=6931) (b:=2971) (tiny (r:=6931) (by decide) (by decide)) (tiny (r:=2971) (by decide) (by decide)))
theorem node_35_1584000_13 : Node 720719999 26847 Allowed 35 1584000 13 :=
  fork (r:=13) (m:=1) (a:=35) (b:=1584000) Spectrum.Records.prime_13 node_455_1584000_1 node_35_20592000_1
theorem node_35_144000_143 : Node 720719999 26847 Allowed 35 144000 143 :=
  fork (r:=11) (m:=13) (a:=35) (b:=144000) Spectrum.Records.prime_11 node_385_144000_13 node_35_1584000_13
theorem ord_13_1008001_1008000 : Order 13 1008001 1008000 := by
  have h0 := Residue.one 13 1008001
  have h1 : Residue 13 1008001 1 13 := h0.bit (t:=0) rfl
  have h3 : Residue 13 1008001 3 2197 := h1.bit (t:=0) rfl
  have h7 : Residue 13 1008001 7 252455 := h3.bit (t:=62) rfl
  have h15 : Residue 13 1008001 15 357366 := h7.bit (t:=821959) rfl
  have h30 : Residue 13 1008001 30 763260 := h15.sq (t:=126696) rfl
  have h61 : Residue 13 1008001 61 309558 := h30.bit (t:=7513242) rfl
  have h123 : Residue 13 1008001 123 975881 := h61.bit (t:=1235851) rfl
  have h246 : Residue 13 1008001 246 509377 := h123.sq (t:=944784) rfl
  have h492 : Residue 13 1008001 492 430724 := h246.sq (t:=257405) rfl
  have h984 : Residue 13 1008001 984 580126 := h492.sq (t:=184050) rfl
  have h1968 : Residue 13 1008001 1968 850002 := h984.sq (t:=333874) rfl
  have h3937 : Residue 13 1008001 3937 962062 := h1968.bit (t:=9317990) rfl
  have h7875 : Residue 13 1008001 7875 329156 := h3937.bit (t:=11936816) rfl
  have h15750 : Residue 13 1008001 15750 700853 := h7875.sq (t:=107483) rfl
  have h31500 : Residue 13 1008001 31500 72313 := h15750.sq (t:=487296) rfl
  have h63000 : Residue 13 1008001 63000 668782 := h31500.sq (t:=5187) rfl
  have h126000 : Residue 13 1008001 126000 167805 := h63000.sq (t:=443719) rfl
  have h252000 : Residue 13 1008001 252000 10090 := h126000.sq (t:=27935) rfl
  have h504000 : Residue 13 1008001 504000 1008000 := h252000.sq (t:=100) rfl
  have h1008000 : Residue 13 1008001 1008000 1 := h504000.sq (t:=1007999) rfl
  have f2 : Tests 13 1008001 1008000 2 := Tests.leaf primeTwo.arith (t:=504000) rfl
    (h504000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 13 1008001 2 169 := h1.sq (t:=0) rfl
  have h5 : Residue 13 1008001 5 371293 := h2.bit (t:=0) rfl
  have h10 : Residue 13 1008001 10 243085 := h5.sq (t:=136764) rfl
  have h20 : Residue 13 1008001 20 290604 := h10.sq (t:=58621) rfl
  have h41 : Residue 13 1008001 41 661464 := h20.bit (t:=1089144) rfl
  have h82 : Residue 13 1008001 82 701235 := h41.sq (t:=434061) rfl
  have h164 : Residue 13 1008001 164 421398 := h82.sq (t:=487827) rfl
  have h328 : Residue 13 1008001 328 770238 := h164.sq (t:=176166) rfl
  have h656 : Residue 13 1008001 656 532087 := h328.sq (t:=588557) rfl
  have h1312 : Residue 13 1008001 1312 342700 := h656.sq (t:=280869) rfl
  have h2625 : Residue 13 1008001 2625 103356 := h1312.bit (t:=1514644) rfl
  have h5250 : Residue 13 1008001 5250 676139 := h2625.sq (t:=10597) rfl
  have h10500 : Residue 13 1008001 10500 213786 := h5250.sq (t:=453535) rfl
  have h21000 : Residue 13 1008001 21000 680455 := h10500.sq (t:=45341) rfl
  have h42000 : Residue 13 1008001 42000 803682 := h21000.sq (t:=459343) rfl
  have h84000 : Residue 13 1008001 84000 900347 := h42000.sq (t:=640777) rfl
  have h168000 : Residue 13 1008001 168000 396219 := h84000.sq (t:=804190) rfl
  have h336000 : Residue 13 1008001 336000 396218 := h168000.sq (t:=155743) rfl
  have f3 : Tests 13 1008001 1008000 3 := Tests.leaf primeThree.arith (t:=336000) rfl
    (h336000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 13 1008001 6 794805 := h3.sq (t:=4) rfl
  have h12 : Residue 13 1008001 12 761325 := h6.sq (t:=626700) rfl
  have h24 : Residue 13 1008001 24 60610 := h12.sq (t:=575015) rfl
  have h49 : Residue 13 1008001 49 373923 := h24.bit (t:=47377) rfl
  have h98 : Residue 13 1008001 98 607221 := h49.sq (t:=138708) rfl
  have h196 : Residue 13 1008001 196 657051 := h98.sq (t:=365790) rfl
  have h393 : Residue 13 1008001 393 568053 := h196.bit (t:=5567760) rfl
  have h787 : Residue 13 1008001 787 802920 := h393.bit (t:=4161597) rfl
  have h1575 : Residue 13 1008001 1575 944877 := h787.bit (t:=8314323) rfl
  have h3150 : Residue 13 1008001 3150 11423 := h1575.sq (t:=885706) rfl
  have h6300 : Residue 13 1008001 6300 452800 := h3150.sq (t:=129) rfl
  have h12600 : Residue 13 1008001 12600 436600 := h6300.sq (t:=203400) rfl
  have h25200 : Residue 13 1008001 25200 522894 := h12600.sq (t:=189106) rfl
  have h50400 : Residue 13 1008001 50400 887989 := h25200.sq (t:=271247) rfl
  have h100800 : Residue 13 1008001 100800 561856 := h50400.sq (t:=782265) rfl
  have h201600 : Residue 13 1008001 201600 443560 := h100800.sq (t:=313176) rfl
  have f5 : Tests 13 1008001 1008000 5 := Tests.leaf five_prime.arith (t:=201600) rfl
    (h201600.miss (by decide) (by decide) (by decide))
  have h4 : Residue 13 1008001 4 28561 := h2.sq (t:=0) rfl
  have h8 : Residue 13 1008001 8 257912 := h4.sq (t:=809) rfl
  have h17 : Residue 13 1008001 17 922795 := h8.bit (t:=857877) rfl
  have h35 : Residue 13 1008001 35 670037 := h17.bit (t:=10982288) rfl
  have h70 : Residue 13 1008001 70 47983 := h35.sq (t:=445386) rfl
  have h140 : Residue 13 1008001 140 94005 := h70.sq (t:=2284) rfl
  have h281 : Residue 13 1008001 281 362357 := h140.bit (t:=113968) rfl
  have h562 : Residue 13 1008001 562 385189 := h281.sq (t:=130260) rfl
  have h1125 : Residue 13 1008001 1125 384866 := h562.bit (t:=1913507) rfl
  have h2250 : Residue 13 1008001 2250 123010 := h1125.sq (t:=146946) rfl
  have h4500 : Residue 13 1008001 4500 357089 := h2250.sq (t:=15011) rfl
  have h9000 : Residue 13 1008001 9000 427421 := h4500.sq (t:=126500) rfl
  have h18000 : Residue 13 1008001 18000 626003 := h9000.sq (t:=181238) rfl
  have h36000 : Residue 13 1008001 36000 215240 := h18000.sq (t:=388769) rfl
  have h72000 : Residue 13 1008001 72000 531640 := h36000.sq (t:=45960) rfl
  have h144000 : Residue 13 1008001 144000 633203 := h72000.sq (t:=280397) rfl
  have f7 : Tests 13 1008001 1008000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=144000) rfl
    (h144000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1008000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f3.pair f3)).pair ((f5.pair f5).pair (f5.pair f7))))

theorem prime_1008001 : Prime 1008001 := lucas (a:=13) (k:=1008000) (by decide) rfl ord_13_1008001_1008000

theorem test_715_1008001 : Case 720719999 Allowed 1008001 715 1 := by
  exact composite_q (nonprime (a:=2) (b:=358) (by decide) (by decide) rfl)

theorem node_715_1008000_1 : Node 720719999 26847 Allowed 715 1008000 1 :=
  leaf (major (b:=1) prime_1008001 rfl test_715_1008001)
theorem node_55_13104000_1 : Node 720719999 26847 Allowed 55 13104000 1 :=
  leaf (split_factor (a:=1091) (b:=12011) (tiny (r:=1091) (by decide) (by decide)) (tiny (r:=12011) (by decide) (by decide)))
theorem node_55_1008000_13 : Node 720719999 26847 Allowed 55 1008000 13 :=
  fork (r:=13) (m:=1) (a:=55) (b:=1008000) Spectrum.Records.prime_13 node_715_1008000_1 node_55_13104000_1
theorem node_65_11088000_1 : Node 720719999 26847 Allowed 65 11088000 1 :=
  leaf (split_factor (a:=437) (b:=25373) (tiny (r:=437) (by decide) (by decide)) (tiny (r:=25373) (by decide) (by decide)))
theorem ord_2_2151403_2151402 : Order 2 2151403 2151402 := by
  have h0 := Residue.one 2 2151403
  have h1 : Residue 2 2151403 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 2151403 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 2151403 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 2151403 8 256 := h4.sq (t:=0) rfl
  have h16 : Residue 2 2151403 16 65536 := h8.sq (t:=0) rfl
  have h32 : Residue 2 2151403 32 766908 := h16.sq (t:=1996) rfl
  have h65 : Residue 2 2151403 65 1110857 := h32.bit (t:=546757) rfl
  have h131 : Residue 2 2151403 131 932015 := h65.bit (t:=1147161) rfl
  have h262 : Residue 2 2151403 262 1484945 := h131.sq (t:=403760) rfl
  have h525 : Residue 2 2151403 525 1021604 := h262.bit (t:=2049882) rfl
  have h1050 : Residue 2 2151403 1050 1169277 := h525.sq (t:=485113) rfl
  have h2100 : Residue 2 2151403 2100 701841 := h1050.sq (t:=635496) rfl
  have h4201 : Residue 2 2151403 4201 1873817 := h2100.bit (t:=457915) rfl
  have h8403 : Residue 2 2151403 8403 826499 := h4201.bit (t:=3264093) rfl
  have h16807 : Residue 2 2151403 16807 49718 := h8403.bit (t:=635028) rfl
  have h33615 : Residue 2 2151403 33615 1986357 := h16807.bit (t:=2297) rfl
  have h67231 : Residue 2 2151403 67231 386063 := h33615.bit (t:=3667945) rfl
  have h134462 : Residue 2 2151403 134462 1894338 := h67231.sq (t:=69277) rfl
  have h268925 : Residue 2 2151403 268925 1990757 := h134462.bit (t:=3335977) rfl
  have h537850 : Residue 2 2151403 537850 1058331 := h268925.sq (t:=1842106) rfl
  have h1075701 : Residue 2 2151403 1075701 2151402 := h537850.bit (t:=1041240) rfl
  have h2151402 : Residue 2 2151403 2151402 1 := h1075701.sq (t:=2151401) rfl
  have f2 : Tests 2 2151403 2151402 2 := Tests.leaf primeTwo.arith (t:=1075701) rfl
    (h1075701.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 2151403 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 2151403 10 1024 := h5.sq (t:=0) rfl
  have h21 : Residue 2 2151403 21 2097152 := h10.bit (t:=0) rfl
  have h43 : Residue 2 2151403 43 103394 := h21.bit (t:=4088538) rfl
  have h87 : Residue 2 2151403 87 2146861 := h43.bit (t:=9937) rfl
  have h175 : Residue 2 2151403 175 382871 := h87.bit (t:=4284657) rfl
  have h350 : Residue 2 2151403 350 56430 := h175.sq (t:=68137) rfl
  have h700 : Residue 2 2151403 700 268460 := h350.sq (t:=1480) rfl
  have h1400 : Residue 2 2151403 1400 922503 := h700.sq (t:=33499) rfl
  have h2801 : Residue 2 2151403 2801 1325852 := h1400.bit (t:=791122) rfl
  have h5602 : Residue 2 2151403 5602 102843 := h2801.sq (t:=817087) rfl
  have h11205 : Residue 2 2151403 11205 771002 := h5602.bit (t:=9832) rfl
  have h22410 : Residue 2 2151403 22410 678089 := h11205.sq (t:=276305) rfl
  have h44820 : Residue 2 2151403 44820 388552 := h22410.sq (t:=213723) rfl
  have h89641 : Residue 2 2151403 89641 205164 := h44820.bit (t:=140348) rfl
  have h179283 : Residue 2 2151403 179283 134402 := h89641.bit (t:=39130) rfl
  have h358567 : Residue 2 2151403 358567 1436032 := h179283.bit (t:=16792) rfl
  have h717134 : Residue 2 2151403 717134 1436031 := h358567.sq (t:=958531) rfl
  have f3 : Tests 2 2151403 2151402 3 := Tests.leaf primeThree.arith (t:=717134) rfl
    (h717134.miss (by decide) (by decide) (by decide))
  have h11 : Residue 2 2151403 11 2048 := h5.bit (t:=0) rfl
  have h23 : Residue 2 2151403 23 1934399 := h11.bit (t:=3) rfl
  have h47 : Residue 2 2151403 47 1654304 := h23.bit (t:=3478566) rfl
  have h95 : Residue 2 2151403 95 988651 := h47.bit (t:=2544127) rfl
  have h190 : Residue 2 2151403 190 1086035 := h95.sq (t:=454322) rfl
  have h381 : Residue 2 2151403 381 1649249 := h190.bit (t:=1096467) rfl
  have h763 : Residue 2 2151403 763 447993 := h381.bit (t:=2528603) rfl
  have h1527 : Residue 2 2151403 1527 1744179 := h763.bit (t:=186573) rfl
  have h3055 : Residue 2 2151403 3055 334469 := h1527.bit (t:=2828071) rfl
  have h6111 : Residue 2 2151403 6111 1717534 := h3055.bit (t:=103996) rfl
  have h12223 : Residue 2 2151403 12223 2001740 := h6111.bit (t:=2742324) rfl
  have h24447 : Residue 2 2151403 24447 1513872 := h12223.bit (t:=3724976) rfl
  have h48895 : Residue 2 2151403 48895 1139596 := h24447.bit (t:=2130524) rfl
  have h97791 : Residue 2 2151403 97791 1515577 := h48895.bit (t:=1207285) rfl
  have h195582 : Residue 2 2151403 195582 261740 := h97791.sq (t:=1067663) rfl
  have f11 : Tests 2 2151403 2151402 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=195582) rfl
    (h195582.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 2151403 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 2151403 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 2151403 14 16384 := h7.sq (t:=0) rfl
  have h28 : Residue 2 2151403 28 1661484 := h14.sq (t:=124) rfl
  have h56 : Residue 2 2151403 56 1502269 := h28.sq (t:=1283129) rfl
  have h113 : Residue 2 2151403 113 165349 := h56.bit (t:=2097991) rfl
  have h227 : Residue 2 2151403 227 524954 := h113.bit (t:=25416) rfl
  have h454 : Residue 2 2151403 454 1340443 := h227.sq (t:=128091) rfl
  have h908 : Residue 2 2151403 908 192739 := h454.sq (t:=835170) rfl
  have h1817 : Residue 2 2151403 1817 93040 := h908.bit (t:=34534) rfl
  have h3634 : Residue 2 2151403 3634 1347331 := h1817.sq (t:=4023) rfl
  have h7268 : Residue 2 2151403 7268 757236 := h3634.sq (t:=843775) rfl
  have h14536 : Residue 2 2151403 14536 1523718 := h7268.sq (t:=266526) rfl
  have h29073 : Residue 2 2151403 29073 1904267 := h14536.bit (t:=2158327) rfl
  have h58146 : Residue 2 2151403 58146 22729 := h29073.sq (t:=1685520) rfl
  have f37 : Tests 2 2151403 2151402 37 := Tests.leaf Spectrum.Records.prime_37.arith (t:=58146) rfl
    (h58146.miss (by decide) (by decide) (by decide))
  have h9 : Residue 2 2151403 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 2151403 19 524288 := h9.bit (t:=0) rfl
  have h38 : Residue 2 2151403 38 1751246 := h19.sq (t:=127766) rfl
  have h76 : Residue 2 2151403 76 1002165 := h38.sq (t:=1425517) rfl
  have h152 : Residue 2 2151403 152 1678944 := h76.sq (t:=466827) rfl
  have h305 : Residue 2 2151403 305 1679638 := h152.bit (t:=2620478) rfl
  have h610 : Residue 2 2151403 610 1726278 := h305.sq (t:=1311322) rfl
  have h1221 : Residue 2 2151403 1221 1010414 := h610.bit (t:=2770318) rfl
  have h2442 : Residue 2 2151403 2442 1066164 := h1221.sq (t:=474544) rfl
  have f881 : Tests 2 2151403 2151402 881 := Tests.leaf prime_881.arith (t:=2442) rfl
    (h2442.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h2151402 ((f2.pair f3).pair (f11.pair (f37.pair f881)))

theorem prime_2151403 : Prime 2151403 := lucas (a:=2) (k:=2151402) (by decide) rfl ord_2_2151403_2151402

theorem test_5_2151403 : Case 720719999 Allowed 2151403 5 67 := by
  exact composite_q (nonprime (a:=2) (b:=168) (by decide) (by decide) rfl)

theorem node_5_144144000_1 : Node 720719999 26847 Allowed 5 144144000 1 :=
  leaf (split_factor (a:=2151403) (b:=67) (major (b:=67) prime_2151403 rfl test_5_2151403) (tiny (r:=67) (by decide) (by decide)))
theorem node_5_11088000_13 : Node 720719999 26847 Allowed 5 11088000 13 :=
  fork (r:=13) (m:=1) (a:=5) (b:=11088000) Spectrum.Records.prime_13 node_65_11088000_1 node_5_144144000_1
theorem node_5_1008000_143 : Node 720719999 26847 Allowed 5 1008000 143 :=
  fork (r:=11) (m:=13) (a:=5) (b:=1008000) Spectrum.Records.prime_11 node_55_1008000_13 node_5_11088000_13
theorem node_5_144000_1001 : Node 720719999 26847 Allowed 5 144000 1001 :=
  fork (r:=7) (m:=143) (a:=5) (b:=144000) Spectrum.Records.prime_7 node_35_144000_143 node_5_1008000_143
theorem node_5_28800_5005 : Node 720719999 26847 Allowed 5 28800 5005 :=
  fork (r:=5) (m:=1001) (a:=5) (b:=28800) five_prime node_25_28800_1001 node_5_144000_1001
theorem node_5_5760_25025 : Node 720719999 26847 Allowed 5 5760 25025 :=
  fork (r:=5) (m:=5005) (a:=5) (b:=5760) five_prime node_25_5760_5005 node_5_28800_5005
theorem node_5_1152_125125 : Node 720719999 26847 Allowed 5 1152 125125 :=
  fork (r:=5) (m:=25025) (a:=5) (b:=1152) five_prime node_25_1152_25025 node_5_5760_25025
theorem node_1001_720000_1 : Node 720719999 26847 Allowed 1001 720000 1 :=
  leaf (split_factor (a:=697) (b:=1033) (tiny (r:=697) (by decide) (by decide)) (tiny (r:=1033) (by decide) (by decide)))
theorem node_77_9360000_1 : Node 720719999 26847 Allowed 77 9360000 1 :=
  leaf (split_factor (a:=18389) (b:=509) (tiny (r:=18389) (by decide) (by decide)) (tiny (r:=509) (by decide) (by decide)))
theorem node_77_720000_13 : Node 720719999 26847 Allowed 77 720000 13 :=
  fork (r:=13) (m:=1) (a:=77) (b:=720000) Spectrum.Records.prime_13 node_1001_720000_1 node_77_9360000_1
theorem ord_3_39799_39798 : Order 3 39799 39798 := by
  have h0 := Residue.one 3 39799
  have h1 : Residue 3 39799 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 39799 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 39799 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 39799 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 39799 19 11270 := h9.bit (t:=29203) rfl
  have h38 : Residue 3 39799 38 14291 := h19.sq (t:=3191) rfl
  have h77 : Residue 3 39799 77 32237 := h38.bit (t:=15394) rfl
  have h155 : Residue 3 39799 155 17842 := h77.bit (t:=78335) rfl
  have h310 : Residue 3 39799 310 24562 := h155.sq (t:=7998) rfl
  have h621 : Residue 3 39799 621 16007 := h310.bit (t:=45475) rfl
  have h1243 : Residue 3 39799 1243 34060 := h621.bit (t:=19313) rfl
  have h2487 : Residue 3 39799 2487 27245 := h1243.bit (t:=87445) rfl
  have h4974 : Residue 3 39799 4974 38675 := h2487.sq (t:=18650) rfl
  have h9949 : Residue 3 39799 9949 9223 := h4974.bit (t:=112748) rfl
  have h19899 : Residue 3 39799 19899 39798 := h9949.bit (t:=6411) rfl
  have h39798 : Residue 3 39799 39798 1 := h19899.sq (t:=39797) rfl
  have f2 : Tests 3 39799 39798 2 := Tests.leaf primeTwo.arith (t:=19899) rfl
    (h19899.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 39799 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 39799 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 39799 12 14054 := h6.sq (t:=13) rfl
  have h25 : Residue 3 39799 25 17236 := h12.bit (t:=14888) rfl
  have h51 : Residue 3 39799 51 20081 := h25.bit (t:=22393) rfl
  have h103 : Residue 3 39799 103 9279 := h51.bit (t:=30396) rfl
  have h207 : Residue 3 39799 207 4013 := h103.bit (t:=6490) rfl
  have h414 : Residue 3 39799 414 25373 := h207.sq (t:=404) rfl
  have h829 : Residue 3 39799 829 1515 := h414.bit (t:=48528) rfl
  have h1658 : Residue 3 39799 1658 26682 := h829.sq (t:=57) rfl
  have h3316 : Residue 3 39799 3316 4612 := h1658.sq (t:=17888) rfl
  have h6633 : Residue 3 39799 6633 13835 := h3316.bit (t:=1603) rfl
  have h13266 : Residue 3 39799 13266 13834 := h6633.sq (t:=4809) rfl
  have f3 : Tests 3 39799 39798 3 := Tests.leaf primeThree.arith (t:=13266) rfl
    (h13266.miss (by decide) (by decide) (by decide))
  have h7 : Residue 3 39799 7 2187 := h3.bit (t:=0) rfl
  have h14 : Residue 3 39799 14 7089 := h7.sq (t:=120) rfl
  have h28 : Residue 3 39799 28 27583 := h14.sq (t:=1262) rfl
  have h56 : Residue 3 39799 56 24205 := h28.sq (t:=19116) rfl
  have h113 : Residue 3 39799 113 2838 := h56.bit (t:=44163) rfl
  have h226 : Residue 3 39799 226 14846 := h113.sq (t:=202) rfl
  have h452 : Residue 3 39799 452 36653 := h226.sq (t:=5537) rfl
  have h904 : Residue 3 39799 904 27164 := h452.sq (t:=33755) rfl
  have h1809 : Residue 3 39799 1809 28308 := h904.bit (t:=55620) rfl
  have h3618 : Residue 3 39799 3618 29798 := h1809.sq (t:=20134) rfl
  have f11 : Tests 3 39799 39798 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=3618) rfl
    (h3618.miss (by decide) (by decide) (by decide))
  have h18 : Residue 3 39799 18 17023 := h9.sq (t:=9734) rfl
  have h37 : Residue 3 39799 37 18030 := h18.bit (t:=21843) rfl
  have h74 : Residue 3 39799 74 2668 := h37.sq (t:=8168) rfl
  have h148 : Residue 3 39799 148 34002 := h74.sq (t:=178) rfl
  have h297 : Residue 3 39799 297 4760 := h148.bit (t:=87148) rfl
  have h594 : Residue 3 39799 594 11969 := h297.sq (t:=569) rfl
  have f67 : Tests 3 39799 39798 67 := Tests.leaf prime_67.arith (t:=594) rfl
    (h594.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h39798 ((f2.pair (f3.pair f3)).pair (f3.pair (f11.pair f67)))

theorem prime_39799 : Prime 39799 := lucas (a:=3) (k:=39798) (by decide) rfl ord_3_39799_39798

theorem test_91_39799 : Case 720719999 Allowed 39799 91 199 := by
  exact lower_tail (by decide)

theorem node_91_7920000_1 : Node 720719999 26847 Allowed 91 7920000 1 :=
  leaf (split_factor (a:=39799) (b:=199) (major (b:=199) prime_39799 rfl test_91_39799) (tiny (r:=199) (by decide) (by decide)))
theorem ord_2_149_148 : Order 2 149 148 := by
  have h0 := Residue.one 2 149
  have h1 : Residue 2 149 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 149 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 149 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 149 9 65 := h4.bit (t:=3) rfl
  have h18 : Residue 2 149 18 53 := h9.sq (t:=28) rfl
  have h37 : Residue 2 149 37 105 := h18.bit (t:=37) rfl
  have h74 : Residue 2 149 74 148 := h37.sq (t:=73) rfl
  have h148 : Residue 2 149 148 1 := h74.sq (t:=147) rfl
  have f2 : Tests 2 149 148 2 := Tests.leaf primeTwo.arith (t:=74) rfl
    (h74.miss (by decide) (by decide) (by decide))
  have f37 : Tests 2 149 148 37 := Tests.leaf Spectrum.Records.prime_37.arith (t:=4) rfl
    (h4.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h148 (f2.pair (f2.pair f37))

theorem prime_149 : Prime 149 := lucas (a:=2) (k:=148) (by decide) rfl ord_2_149_148

theorem ord_2_269_268 : Order 2 269 268 := by
  have h0 := Residue.one 2 269
  have h1 : Residue 2 269 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 269 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 269 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 269 8 256 := h4.sq (t:=0) rfl
  have h16 : Residue 2 269 16 169 := h8.sq (t:=243) rfl
  have h33 : Residue 2 269 33 94 := h16.bit (t:=212) rfl
  have h67 : Residue 2 269 67 187 := h33.bit (t:=65) rfl
  have h134 : Residue 2 269 134 268 := h67.sq (t:=129) rfl
  have h268 : Residue 2 269 268 1 := h134.sq (t:=267) rfl
  have f2 : Tests 2 269 268 2 := Tests.leaf primeTwo.arith (t:=134) rfl
    (h134.miss (by decide) (by decide) (by decide))
  have f67 : Tests 2 269 268 67 := Tests.leaf prime_67.arith (t:=4) rfl
    (h4.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h268 (f2.pair (f2.pair f67))

theorem prime_269 : Prime 269 := lucas (a:=2) (k:=268) (by decide) rfl ord_2_269_268

theorem ord_6_3229_3228 : Order 6 3229 3228 := by
  have h0 := Residue.one 6 3229
  have h1 : Residue 6 3229 1 6 := h0.bit (t:=0) rfl
  have h3 : Residue 6 3229 3 216 := h1.bit (t:=0) rfl
  have h6 : Residue 6 3229 6 1450 := h3.sq (t:=14) rfl
  have h12 : Residue 6 3229 12 421 := h6.sq (t:=651) rfl
  have h25 : Residue 6 3229 25 1105 := h12.bit (t:=329) rfl
  have h50 : Residue 6 3229 50 463 := h25.sq (t:=378) rfl
  have h100 : Residue 6 3229 100 1255 := h50.sq (t:=66) rfl
  have h201 : Residue 6 3229 201 2096 := h100.bit (t:=2926) rfl
  have h403 : Residue 6 3229 403 969 := h201.bit (t:=8163) rfl
  have h807 : Residue 6 3229 807 2390 := h403.bit (t:=1744) rfl
  have h1614 : Residue 6 3229 1614 3228 := h807.sq (t:=1768) rfl
  have h3228 : Residue 6 3229 3228 1 := h1614.sq (t:=3227) rfl
  have f2 : Tests 6 3229 3228 2 := Tests.leaf primeTwo.arith (t:=1614) rfl
    (h1614.miss (by decide) (by decide) (by decide))
  have h2 : Residue 6 3229 2 36 := h1.sq (t:=0) rfl
  have h4 : Residue 6 3229 4 1296 := h2.sq (t:=0) rfl
  have h8 : Residue 6 3229 8 536 := h4.sq (t:=520) rfl
  have h16 : Residue 6 3229 16 3144 := h8.sq (t:=88) rfl
  have h33 : Residue 6 3229 33 1373 := h16.bit (t:=18367) rfl
  have h67 : Residue 6 3229 67 2816 := h33.bit (t:=3502) rfl
  have h134 : Residue 6 3229 134 2661 := h67.sq (t:=2455) rfl
  have h269 : Residue 6 3229 269 1573 := h134.bit (t:=13157) rfl
  have h538 : Residue 6 3229 538 915 := h269.sq (t:=766) rfl
  have h1076 : Residue 6 3229 1076 914 := h538.sq (t:=259) rfl
  have f3 : Tests 6 3229 3228 3 := Tests.leaf primeThree.arith (t:=1076) rfl
    (h1076.miss (by decide) (by decide) (by decide))
  have f269 : Tests 6 3229 3228 269 := Tests.leaf prime_269.arith (t:=12) rfl
    (h12.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h3228 ((f2.pair f2).pair (f3.pair f269))

theorem prime_3229 : Prime 3229 := lucas (a:=6) (k:=3228) (by decide) rfl ord_6_3229_3228

theorem ord_2_962243_962242 : Order 2 962243 962242 := by
  have h0 := Residue.one 2 962243
  have h1 : Residue 2 962243 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 962243 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 962243 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 962243 14 16384 := h7.sq (t:=0) rfl
  have h29 : Residue 2 962243 29 901561 := h14.bit (t:=557) rfl
  have h58 : Residue 2 962243 58 763406 := h29.sq (t:=844705) rfl
  have h117 : Residue 2 962243 117 948856 := h58.bit (t:=1211312) rfl
  have h234 : Residue 2 962243 234 234571 := h117.sq (t:=935655) rfl
  have h469 : Residue 2 962243 469 187387 := h234.bit (t:=114365) rfl
  have h939 : Residue 2 962243 939 394669 := h469.bit (t:=72983) rfl
  have h1879 : Residue 2 962243 1879 105629 := h939.bit (t:=323751) rfl
  have h3758 : Residue 2 962243 3758 278056 := h1879.sq (t:=11595) rfl
  have h7517 : Residue 2 962243 7517 714901 := h3758.bit (t:=160697) rfl
  have h15035 : Residue 2 962243 15035 196777 := h7517.bit (t:=1062275) rfl
  have h30070 : Residue 2 962243 30070 529409 := h15035.sq (t:=40240) rfl
  have h60140 : Residue 2 962243 60140 408428 := h30070.sq (t:=291271) rfl
  have h120280 : Residue 2 962243 120280 909190 := h60140.sq (t:=173358) rfl
  have h240560 : Residue 2 962243 240560 60034 := h120280.sq (t:=859062) rfl
  have h481121 : Residue 2 962243 481121 962242 := h240560.bit (t:=7490) rfl
  have h962242 : Residue 2 962243 962242 1 := h481121.sq (t:=962241) rfl
  have f2 : Tests 2 962243 962242 2 := Tests.leaf primeTwo.arith (t:=481121) rfl
    (h481121.miss (by decide) (by decide) (by decide))
  have h6 : Residue 2 962243 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 962243 12 4096 := h6.sq (t:=0) rfl
  have h25 : Residue 2 962243 25 838170 := h12.bit (t:=34) rfl
  have h50 : Residue 2 962243 50 145815 := h25.sq (t:=730095) rfl
  have h100 : Residue 2 962243 100 292897 := h50.sq (t:=22096) rfl
  have h201 : Residue 2 962243 201 718131 := h100.bit (t:=178309) rfl
  have h403 : Residue 2 962243 403 805837 := h201.bit (t:=1071895) rfl
  have h807 : Residue 2 962243 807 428337 := h403.bit (t:=1349707) rfl
  have h1614 : Residue 2 962243 1614 750516 := h807.sq (t:=190671) rfl
  have h3229 : Residue 2 962243 3229 615776 := h1614.bit (t:=1170752) rfl
  have h6458 : Residue 2 962243 6458 530082 := h3229.sq (t:=394058) rfl
  have f149 : Tests 2 962243 962242 149 := Tests.leaf prime_149.arith (t:=6458) rfl
    (h6458.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 962243 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 962243 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 962243 9 512 := h4.bit (t:=0) rfl
  have h18 : Residue 2 962243 18 262144 := h9.sq (t:=0) rfl
  have h37 : Residue 2 962243 37 823539 := h18.bit (t:=142831) rfl
  have h74 : Residue 2 962243 74 675317 := h37.sq (t:=704828) rfl
  have h149 : Residue 2 962243 149 772493 := h74.bit (t:=947895) rfl
  have h298 : Residue 2 962243 298 816169 := h149.sq (t:=620160) rfl
  have f3229 : Tests 2 962243 962242 3229 := Tests.leaf prime_3229.arith (t:=298) rfl
    (h298.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h962242 (f2.pair (f149.pair f3229))

theorem prime_962243 : Prime 962243 := lucas (a:=2) (k:=962242) (by decide) rfl ord_2_962243_962242

theorem test_7_962243 : Case 720719999 Allowed 962243 7 107 := by
  exact composite_q (nonprime (a:=2) (b:=375) (by decide) (by decide) rfl)

theorem node_7_102960000_1 : Node 720719999 26847 Allowed 7 102960000 1 :=
  leaf (split_factor (a:=962243) (b:=107) (major (b:=107) prime_962243 rfl test_7_962243) (tiny (r:=107) (by decide) (by decide)))
theorem node_7_7920000_13 : Node 720719999 26847 Allowed 7 7920000 13 :=
  fork (r:=13) (m:=1) (a:=7) (b:=7920000) Spectrum.Records.prime_13 node_91_7920000_1 node_7_102960000_1
theorem node_7_720000_143 : Node 720719999 26847 Allowed 7 720000 143 :=
  fork (r:=11) (m:=13) (a:=7) (b:=720000) Spectrum.Records.prime_11 node_77_720000_13 node_7_7920000_13
theorem node_143_5040000_1 : Node 720719999 26847 Allowed 143 5040000 1 :=
  leaf (split_factor (a:=14039) (b:=359) (tiny (r:=14039) (by decide) (by decide)) (tiny (r:=359) (by decide) (by decide)))
theorem ord_11_65520001_65520000 : Order 11 65520001 65520000 := by
  have h0 := Residue.one 11 65520001
  have h1 : Residue 11 65520001 1 11 := h0.bit (t:=0) rfl
  have h3 : Residue 11 65520001 3 1331 := h1.bit (t:=0) rfl
  have h7 : Residue 11 65520001 7 19487171 := h3.bit (t:=0) rfl
  have h15 : Residue 11 65520001 15 63420339 := h7.bit (t:=63755312) rfl
  have h31 : Residue 11 65520001 31 18996538 := h15.bit (t:=675267593) rfl
  have h62 : Residue 11 65520001 62 15277684 := h31.sq (t:=5507760) rfl
  have h124 : Residue 11 65520001 124 28601469 := h62.sq (t:=3562387) rfl
  have h249 : Residue 11 65520001 249 10158069 := h124.bit (t:=137339502) rfl
  have h499 : Residue 11 65520001 499 3212653 := h249.bit (t:=17323718) rfl
  have h999 : Residue 11 65520001 999 64229708 := h499.bit (t:=1732791) rfl
  have h1999 : Residue 11 65520001 1999 51844831 := h999.bit (t:=692613073) rfl
  have h3999 : Residue 11 65520001 3999 25061182 := h1999.bit (t:=451262989) rfl
  have h7998 : Residue 11 65520001 7998 38291306 := h3999.sq (t:=9585818) rfl
  have h15996 : Residue 11 65520001 15996 38967369 := h7998.sq (t:=22378267) rfl
  have h31992 : Residue 11 65520001 31992 12006706 := h15996.sq (t:=23175455) rfl
  have h63984 : Residue 11 65520001 63984 17090177 := h31992.sq (t:=2200259) rfl
  have h127968 : Residue 11 65520001 127968 6713543 := h63984.sq (t:=4457786) rfl
  have h255937 : Residue 11 65520001 255937 46174364 := h127968.bit (t:=7566975) rfl
  have h511875 : Residue 11 65520001 511875 3460884 := h255937.bit (t:=357948572) rfl
  have h1023750 : Residue 11 65520001 1023750 6678646 := h511875.sq (t:=182810) rfl
  have h2047500 : Residue 11 65520001 2047500 64752543 := h1023750.sq (t:=680773) rfl
  have h4095000 : Residue 11 65520001 4095000 32492775 := h2047500.sq (t:=63994074) rfl
  have h8190000 : Residue 11 65520001 8190000 41806761 := h4095000.sq (t:=16113864) rfl
  have h16380000 : Residue 11 65520001 16380000 8555217 := h8190000.sq (t:=26675904) rfl
  have h32760000 : Residue 11 65520001 32760000 65520000 := h16380000.sq (t:=1117089) rfl
  have h65520000 : Residue 11 65520001 65520000 1 := h32760000.sq (t:=65519999) rfl
  have f2 : Tests 11 65520001 65520000 2 := Tests.leaf primeTwo.arith (t:=32760000) rfl
    (h32760000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 11 65520001 2 121 := h1.sq (t:=0) rfl
  have h5 : Residue 11 65520001 5 161051 := h2.bit (t:=0) rfl
  have h10 : Residue 11 65520001 10 57024206 := h5.sq (t:=395) rfl
  have h20 : Residue 11 65520001 20 61580400 := h10.sq (t:=49630036) rfl
  have h41 : Residue 11 65520001 41 8465518 := h20.bit (t:=636654482) rfl
  have h83 : Residue 11 65520001 83 45699896 := h41.bit (t:=12031668) rfl
  have h166 : Residue 11 65520001 166 61255352 := h83.sq (t:=31875464) rfl
  have h333 : Residue 11 65520001 333 50251800 := h166.bit (t:=629951144) rfl
  have h666 : Residue 11 65520001 666 25898435 := h333.sq (t:=38541565) rfl
  have h1333 : Residue 11 65520001 1333 2534360 := h666.bit (t:=112607115) rfl
  have h2666 : Residue 11 65520001 2666 54911570 := h1333.sq (t:=98030) rfl
  have h5332 : Residue 11 65520001 5332 16564136 := h2666.sq (t:=46020764) rfl
  have h10664 : Residue 11 65520001 10664 28038911 := h5332.sq (t:=4187585) rfl
  have h21328 : Residue 11 65520001 21328 10226829 := h10664.sq (t:=11999092) rfl
  have h42656 : Residue 11 65520001 42656 26278965 := h21328.sq (t:=1596276) rfl
  have h85312 : Residue 11 65520001 85312 45971177 := h42656.sq (t:=10540048) rfl
  have h170625 : Residue 11 65520001 170625 58653371 := h85312.bit (t:=354805248) rfl
  have h341250 : Residue 11 65520001 341250 56117264 := h170625.sq (t:=52506377) rfl
  have h682500 : Residue 11 65520001 682500 18621788 := h341250.sq (t:=48063908) rfl
  have h1365000 : Residue 11 65520001 1365000 27584347 := h682500.sq (t:=5292597) rfl
  have h2730000 : Residue 11 65520001 2730000 44523220 := h1365000.sq (t:=11613189) rfl
  have h5460000 : Residue 11 65520001 5460000 54033256 := h2730000.sq (t:=30255144) rfl
  have h10920000 : Residue 11 65520001 10920000 18841208 := h5460000.sq (t:=44560328) rfl
  have h21840000 : Residue 11 65520001 21840000 18841207 := h10920000.sq (t:=5418057) rfl
  have f3 : Tests 11 65520001 65520000 3 := Tests.leaf primeThree.arith (t:=21840000) rfl
    (h21840000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 11 65520001 6 1771561 := h3.sq (t:=0) rfl
  have h12 : Residue 11 65520001 12 20328821 := h6.sq (t:=47900) rfl
  have h24 : Residue 11 65520001 24 43422640 := h12.sq (t:=6307401) rfl
  have h49 : Residue 11 65520001 49 48189099 := h24.bit (t:=316556501) rfl
  have h99 : Residue 11 65520001 99 46722878 := h49.bit (t:=389866933) rfl
  have h199 : Residue 11 65520001 199 35408363 := h99.bit (t:=366503361) rfl
  have h399 : Residue 11 65520001 399 50767935 := h199.bit (t:=210489524) rfl
  have h799 : Residue 11 65520001 799 10055623 := h399.bit (t:=432710852) rfl
  have h1599 : Residue 11 65520001 1599 18043365 := h799.bit (t:=16976054) rfl
  have h3199 : Residue 11 65520001 3199 28297460 := h1599.bit (t:=54658015) rfl
  have h6398 : Residue 11 65520001 6398 36710199 := h3199.sq (t:=12221401) rfl
  have h12796 : Residue 11 65520001 12796 4931245 := h6398.sq (t:=20568356) rfl
  have h25593 : Residue 11 65520001 25593 7587721 := h12796.bit (t:=4082554) rfl
  have h51187 : Residue 11 65520001 51187 11406369 := h25593.bit (t:=9665882) rfl
  have h102375 : Residue 11 65520001 102375 19722704 := h51187.bit (t:=21843067) rfl
  have h204750 : Residue 11 65520001 204750 14334726 := h102375.sq (t:=5936890) rfl
  have h409500 : Residue 11 65520001 409500 18198868 := h204750.sq (t:=3136208) rfl
  have h819000 : Residue 11 65520001 819000 39906498 := h409500.sq (t:=5054926) rfl
  have h1638000 : Residue 11 65520001 1638000 27998013 := h819000.sq (t:=24305991) rfl
  have h3276000 : Residue 11 65520001 3276000 36224056 := h1638000.sq (t:=11964113) rfl
  have h6552000 : Residue 11 65520001 6552000 3543935 := h3276000.sq (t:=20027201) rfl
  have h13104000 : Residue 11 65520001 13104000 11812536 := h6552000.sq (t:=191689) rfl
  have f5 : Tests 11 65520001 65520000 5 := Tests.leaf five_prime.arith (t:=13104000) rfl
    (h13104000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 11 65520001 4 14641 := h2.sq (t:=0) rfl
  have h8 : Residue 11 65520001 8 17798878 := h4.sq (t:=3) rfl
  have h17 : Residue 11 65520001 17 8020902 := h8.bit (t:=53186822) rfl
  have h35 : Residue 11 65520001 35 61428614 := h17.bit (t:=10801030) rfl
  have h71 : Residue 11 65520001 71 50691113 := h35.bit (t:=633519843) rfl
  have h142 : Residue 11 65520001 142 50680380 := h71.sq (t:=39218389) rfl
  have h285 : Residue 11 65520001 285 21728778 := h142.bit (t:=431219622) rfl
  have h571 : Residue 11 65520001 571 40399677 := h285.bit (t:=79266447) rfl
  have h1142 : Residue 11 65520001 1142 13433861 := h571.sq (t:=24910468) rfl
  have h2285 : Residue 11 65520001 2285 33142076 := h1142.bit (t:=30298455) rfl
  have h4570 : Residue 11 65520001 4570 52265473 := h2285.sq (t:=16764303) rfl
  have h9140 : Residue 11 65520001 9140 64701428 := h4570.sq (t:=41692301) rfl
  have h18281 : Residue 11 65520001 18281 6807124 := h9140.bit (t:=702823900) rfl
  have h36562 : Residue 11 65520001 36562 13084158 := h18281.sq (t:=707218) rfl
  have h73125 : Residue 11 65520001 73125 56317044 := h36562.bit (t:=28741560) rfl
  have h146250 : Residue 11 65520001 146250 53771200 := h73125.sq (t:=48406736) rfl
  have h292500 : Residue 11 65520001 292500 62830851 := h146250.sq (t:=44129149) rfl
  have h585000 : Residue 11 65520001 585000 19692129 := h292500.sq (t:=60252072) rfl
  have h1170000 : Residue 11 65520001 1170000 15194144 := h585000.sq (t:=5918497) rfl
  have h2340000 : Residue 11 65520001 2340000 60689202 := h1170000.sq (t:=3523534) rfl
  have h4680000 : Residue 11 65520001 4680000 32622226 := h2340000.sq (t:=56214578) rfl
  have h9360000 : Residue 11 65520001 9360000 30152561 := h4680000.sq (t:=16242515) rfl
  have f7 : Tests 11 65520001 65520000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=9360000) rfl
    (h9360000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 11 65520001 9 64747656 := h4.bit (t:=35) rfl
  have h19 : Residue 11 65520001 19 53249128 := h9.bit (t:=703828568) rfl
  have h38 : Residue 11 65520001 38 58043987 := h19.sq (t:=43276397) rfl
  have h76 : Residue 11 65520001 76 62315163 := h38.sq (t:=51421006) rfl
  have h153 : Residue 11 65520001 153 63024313 := h76.bit (t:=651937946) rfl
  have h307 : Residue 11 65520001 307 24361103 := h153.bit (t:=666860556) rfl
  have h615 : Residue 11 65520001 615 33027525 := h307.bit (t:=99635174) rfl
  have h1230 : Residue 11 65520001 1230 5137008 := h615.sq (t:=16648617) rfl
  have h2460 : Residue 11 65520001 2460 15589304 := h1230.sq (t:=402760) rfl
  have h4921 : Residue 11 65520001 4921 50767442 := h2460.bit (t:=40801134) rfl
  have h9843 : Residue 11 65520001 9843 13794556 := h4921.bit (t:=432702448) rfl
  have h19687 : Residue 11 65520001 19687 6541190 := h9843.bit (t:=31947306) rfl
  have h39375 : Residue 11 65520001 39375 33353663 := h19687.bit (t:=7183437) rfl
  have h78750 : Residue 11 65520001 78750 52218528 := h39375.sq (t:=16979041) rfl
  have h157500 : Residue 11 65520001 157500 21589345 := h78750.sq (t:=41617439) rfl
  have h315000 : Residue 11 65520001 315000 30815170 := h157500.sq (t:=7113855) rfl
  have h630000 : Residue 11 65520001 630000 10676002 := h315000.sq (t:=14492898) rfl
  have h1260000 : Residue 11 65520001 1260000 62964429 := h630000.sq (t:=1739575) rfl
  have h2520000 : Residue 11 65520001 2520000 45587506 := h1260000.sq (t:=60508535) rfl
  have h5040000 : Residue 11 65520001 5040000 47101162 := h2520000.sq (t:=31718874) rfl
  have f13 : Tests 11 65520001 65520000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=5040000) rfl
    (h5040000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h65520000 (((f2.pair (f2.pair f2)).pair ((f2.pair f2).pair (f2.pair f2))).pair (((f3.pair f3).pair (f5.pair f5)).pair ((f5.pair f5).pair (f7.pair f13))))

theorem prime_65520001 : Prime 65520001 := lucas (a:=11) (k:=65520000) (by decide) rfl ord_11_65520001_65520000

theorem test_11_65520001 : Case 720719999 Allowed 65520001 11 1 := by
  exact composite_q (nonprime (a:=2) (b:=6) (by decide) (by decide) rfl)

theorem node_11_65520000_1 : Node 720719999 26847 Allowed 11 65520000 1 :=
  leaf (major (b:=1) prime_65520001 rfl test_11_65520001)
theorem node_11_5040000_13 : Node 720719999 26847 Allowed 11 5040000 13 :=
  fork (r:=13) (m:=1) (a:=11) (b:=5040000) Spectrum.Records.prime_13 node_143_5040000_1 node_11_65520000_1
theorem ord_5_8893_8892 : Order 5 8893 8892 := by
  have h0 := Residue.one 5 8893
  have h1 : Residue 5 8893 1 5 := h0.bit (t:=0) rfl
  have h2 : Residue 5 8893 2 25 := h1.sq (t:=0) rfl
  have h4 : Residue 5 8893 4 625 := h2.sq (t:=0) rfl
  have h8 : Residue 5 8893 8 8226 := h4.sq (t:=43) rfl
  have h17 : Residue 5 8893 17 1195 := h8.bit (t:=38045) rfl
  have h34 : Residue 5 8893 34 5145 := h17.sq (t:=160) rfl
  have h69 : Residue 5 8893 69 606 := h34.bit (t:=14883) rfl
  have h138 : Residue 5 8893 138 2623 := h69.sq (t:=41) rfl
  have h277 : Residue 5 8893 277 2521 := h138.bit (t:=3868) rfl
  have h555 : Residue 5 8893 555 2516 := h277.bit (t:=3573) rfl
  have h1111 : Residue 5 8893 1111 1093 := h555.bit (t:=3559) rfl
  have h2223 : Residue 5 8893 2223 6042 := h1111.bit (t:=671) rfl
  have h4446 : Residue 5 8893 4446 8892 := h2223.sq (t:=4104) rfl
  have h8892 : Residue 5 8893 8892 1 := h4446.sq (t:=8891) rfl
  have f2 : Tests 5 8893 8892 2 := Tests.leaf primeTwo.arith (t:=4446) rfl
    (h4446.miss (by decide) (by decide) (by decide))
  have h5 : Residue 5 8893 5 3125 := h2.bit (t:=0) rfl
  have h11 : Residue 5 8893 11 5555 := h5.bit (t:=5490) rfl
  have h23 : Residue 5 8893 23 5468 := h11.bit (t:=17349) rfl
  have h46 : Residue 5 8893 46 758 := h23.sq (t:=3362) rfl
  have h92 : Residue 5 8893 92 5412 := h46.sq (t:=64) rfl
  have h185 : Residue 5 8893 185 7689 := h92.bit (t:=16467) rfl
  have h370 : Residue 5 8893 370 57 := h185.sq (t:=6648) rfl
  have h741 : Residue 5 8893 741 7352 := h370.bit (t:=1) rfl
  have h1482 : Residue 5 8893 1482 250 := h741.sq (t:=6078) rfl
  have h2964 : Residue 5 8893 2964 249 := h1482.sq (t:=7) rfl
  have f3 : Tests 5 8893 8892 3 := Tests.leaf primeThree.arith (t:=2964) rfl
    (h2964.miss (by decide) (by decide) (by decide))
  have h10 : Residue 5 8893 10 1111 := h5.sq (t:=1098) rfl
  have h21 : Residue 5 8893 21 8756 := h10.bit (t:=693) rfl
  have h42 : Residue 5 8893 42 983 := h21.sq (t:=8621) rfl
  have h85 : Residue 5 8893 85 2546 := h42.bit (t:=543) rfl
  have h171 : Residue 5 8893 171 4488 := h85.bit (t:=3644) rfl
  have h342 : Residue 5 8893 342 8392 := h171.sq (t:=2264) rfl
  have h684 : Residue 5 8893 684 1997 := h342.sq (t:=7919) rfl
  have f13 : Tests 5 8893 8892 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=684) rfl
    (h684.miss (by decide) (by decide) (by decide))
  have h3 : Residue 5 8893 3 125 := h1.bit (t:=0) rfl
  have h7 : Residue 5 8893 7 6981 := h3.bit (t:=8) rfl
  have h14 : Residue 5 8893 14 721 := h7.sq (t:=5480) rfl
  have h29 : Residue 5 8893 29 2449 := h14.bit (t:=292) rfl
  have h58 : Residue 5 8893 58 3719 := h29.sq (t:=674) rfl
  have h117 : Residue 5 8893 117 2837 := h58.bit (t:=7776) rfl
  have h234 : Residue 5 8893 234 404 := h117.sq (t:=905) rfl
  have h468 : Residue 5 8893 468 3142 := h234.sq (t:=18) rfl
  have f19 : Tests 5 8893 8892 19 := Tests.leaf prime_19.arith (t:=468) rfl
    (h468.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h8892 ((f2.pair (f2.pair f3)).pair (f3.pair (f13.pair f19)))

theorem prime_8893 : Prime 8893 := lucas (a:=5) (k:=8892) (by decide) rfl ord_5_8893_8892

theorem ord_3_53359_53358 : Order 3 53359 53358 := by
  have h0 := Residue.one 3 53359
  have h1 : Residue 3 53359 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 53359 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 53359 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 53359 13 46912 := h6.bit (t:=29) rfl
  have h26 : Residue 3 53359 26 50507 := h13.sq (t:=41243) rfl
  have h52 : Residue 3 53359 52 23336 := h26.sq (t:=47807) rfl
  have h104 : Residue 3 53359 104 40301 := h52.sq (t:=10205) rfl
  have h208 : Residue 3 53359 208 29359 := h104.sq (t:=30438) rfl
  have h416 : Residue 3 53359 416 42954 := h208.sq (t:=16153) rfl
  have h833 : Residue 3 53359 833 49201 := h416.bit (t:=103733) rfl
  have h1667 : Residue 3 53359 1667 1944 := h833.bit (t:=136101) rfl
  have h3334 : Residue 3 53359 3334 44006 := h1667.sq (t:=70) rfl
  have h6669 : Residue 3 53359 6669 16265 := h3334.bit (t:=108877) rfl
  have h13339 : Residue 3 53359 13339 42268 := h6669.bit (t:=14873) rfl
  have h26679 : Residue 3 53359 26679 53358 := h13339.bit (t:=100446) rfl
  have h53358 : Residue 3 53359 53358 1 := h26679.sq (t:=53357) rfl
  have f2 : Tests 3 53359 53358 2 := Tests.leaf primeTwo.arith (t:=26679) rfl
    (h26679.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 53359 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 53359 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 53359 8 6561 := h4.sq (t:=0) rfl
  have h17 : Residue 3 53359 17 11383 := h8.bit (t:=2420) rfl
  have h34 : Residue 3 53359 34 17037 := h17.sq (t:=2428) rfl
  have h69 : Residue 3 53359 69 12586 := h34.bit (t:=16319) rfl
  have h138 : Residue 3 53359 138 37884 := h69.sq (t:=2968) rfl
  have h277 : Residue 3 53359 277 1299 := h138.bit (t:=80691) rfl
  have h555 : Residue 3 53359 555 46457 := h277.bit (t:=94) rfl
  have h1111 : Residue 3 53359 1111 17410 := h555.bit (t:=121343) rfl
  have h2223 : Residue 3 53359 2223 33581 := h1111.bit (t:=17041) rfl
  have h4446 : Residue 3 53359 4446 47814 := h2223.sq (t:=21133) rfl
  have h8893 : Residue 3 53359 8893 36723 := h4446.bit (t:=128535) rfl
  have h17786 : Residue 3 53359 17786 36722 := h8893.sq (t:=25273) rfl
  have f3 : Tests 3 53359 53358 3 := Tests.leaf primeThree.arith (t:=17786) rfl
    (h17786.miss (by decide) (by decide) (by decide))
  have f8893 : Tests 3 53359 53358 8893 := Tests.leaf prime_8893.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h53358 (f2.pair (f3.pair f8893))

theorem prime_53359 : Prime 53359 := lucas (a:=3) (k:=53358) (by decide) rfl ord_3_53359_53358

theorem test_13_53359 : Case 720719999 Allowed 53359 13 1039 := by
  exact lower_tail (by decide)

theorem node_13_55440000_1 : Node 720719999 26847 Allowed 13 55440000 1 :=
  leaf (split_factor (a:=53359) (b:=1039) (major (b:=1039) prime_53359 rfl test_13_53359) (tiny (r:=1039) (by decide) (by decide)))
theorem test_1_720720001 : Case 720719999 Allowed 720720001 1 1 := by
  have h0 := Residue.one 2 519437319841440001
  have h1 : Residue 2 519437319841440001 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 519437319841440001 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 519437319841440001 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 519437319841440001 14 16384 := h7.sq (t:=0) rfl
  have h28 : Residue 2 519437319841440001 28 268435456 := h14.sq (t:=0) rfl
  have h57 : Residue 2 519437319841440001 57 144115188075855872 := h28.bit (t:=0) rfl
  have h115 : Residue 2 519437319841440001 115 331214006962398848 := h57.bit (t:=79968021706561920) rfl
  have h230 : Residue 2 519437319841440001 230 124954536592972431 := h115.sq (t:=211195295789634673) rfl
  have h461 : Residue 2 519437319841440001 461 496904726351247506 := h230.bit (t:=60117498757812016) rfl
  have h922 : Residue 2 519437319841440001 922 269559507546136984 := h461.sq (t:=475349570850203052) rfl
  have h1845 : Residue 2 519437319841440001 1845 486398633221224235 := h922.bit (t:=279773228965128277) rfl
  have h3690 : Residue 2 519437319841440001 3690 148035925177886639 := h1845.sq (t:=455461364369608586) rfl
  have h7381 : Residue 2 519437319841440001 7381 104307696839619696 := h3690.bit (t:=84378362147572946) rfl
  have h14763 : Residue 2 519437319841440001 14763 74815716556505449 := h7381.bit (t:=41891851834239383) rfl
  have h29526 : Residue 2 519437319841440001 29526 386937751626526034 := h14763.sq (t:=10775874643685567) rfl
  have h59053 : Residue 2 519437319841440001 59053 445152079621324392 := h29526.bit (t:=576473110093413920) rfl
  have h118106 : Residue 2 519437319841440001 118106 315440813063380513 := h59053.sq (t:=381490444413349151) rfl
  have h236212 : Residue 2 519437319841440001 236212 274744899906535985 := h118106.sq (t:=191559025016647184) rfl
  have h472425 : Residue 2 519437319841440001 472425 114795956835886806 := h236212.bit (t:=290640495556593644) rfl
  have h944850 : Residue 2 519437319841440001 944850 511719731305131444 := h472425.sq (t:=25369974783270192) rfl
  have h1889701 : Residue 2 519437319841440001 1889701 478959578452454759 := h944850.bit (t:=1008233615123875513) rfl
  have h3779403 : Residue 2 519437319841440001 3779403 33122016942814315 := h1889701.bit (t:=883272221801001847) rfl
  have h7558807 : Residue 2 519437319841440001 7558807 389811521176159959 := h3779403.bit (t:=4224063094638491) rfl
  have h15117615 : Residue 2 519437319841440001 15117615 487372748559468071 := h7558807.bit (t:=585067788691255291) rfl
  have h30235231 : Residue 2 519437319841440001 30235231 281621031530617057 := h15117615.bit (t:=914575010170305025) rfl
  have h60470462 : Residue 2 519437319841440001 60470462 128648492609866071 := h30235231.sq (t:=152685227593155178) rfl
  have h120940925 : Residue 2 519437319841440001 120940925 29234058327134847 := h60470462.bit (t:=63724472688419235) rfl
  have h241881850 : Residue 2 519437319841440001 241881850 508739891449799423 := h120940925.sq (t:=1645299892073986) rfl
  have h483763701 : Residue 2 519437319841440001 483763701 76496075192451315 := h241881850.bit (t:=996525537407894543) rfl
  have h967527402 : Residue 2 519437319841440001 967527402 374257109593590429 := h483763701.sq (t:=11265362145398796) rfl
  have h1935054805 : Residue 2 519437319841440001 1935054805 293564468866453407 := h967527402.bit (t:=539308127202354675) rfl
  have h3870109611 : Residue 2 519437319841440001 3870109611 438595518883294907 := h1935054805.bit (t:=331820968917480391) rfl
  have h7740219222 : Residue 2 519437319841440001 7740219222 307559226504827196 := h3870109611.sq (t:=370335403014991453) rfl
  have h15480438444 : Residue 2 519437319841440001 15480438444 363461724233946948 := h7740219222.sq (t:=182106048593355468) rfl
  have h30960876889 : Residue 2 519437319841440001 30960876889 114319600697280321 := h15480438444.bit (t:=508644334694469087) rfl
  have h61921753778 : Residue 2 519437319841440001 61921753778 249139614553246201 := h30960876889.sq (t:=25159861651016840) rfl
  have h123843507557 : Residue 2 519437319841440001 123843507557 341125558591434207 := h61921753778.bit (t:=238991482393630595) rfl
  have h247687015114 : Residue 2 519437319841440001 247687015114 18558704090057863 := h123843507557.sq (t:=224024424659820986) rfl
  have h495374030228 : Residue 2 519437319841440001 495374030228 323285027900643044 := h247687015114.sq (t:=663074223483725) rfl
  have h990748060456 : Residue 2 519437319841440001 990748060456 335970951027917017 := h495374030228.sq (t:=201204659874308919) rfl
  have h1981496120913 : Residue 2 519437319841440001 1981496120913 199114690601133875 := h990748060456.bit (t:=434610589662902703) rfl
  have h3962992241826 : Residue 2 519437319841440001 3962992241826 97398559451892636 := h1981496120913.sq (t:=76326167756462989) rfl
  have h7925984483653 : Residue 2 519437319841440001 7925984483653 296739135119999658 := h3962992241826.bit (t:=36525983101097334) rfl
  have h15851968967307 : Residue 2 519437319841440001 15851968967307 282420225103550849 := h7925984483653.bit (t:=339036534142923079) rfl
  have h31703937934614 : Residue 2 519437319841440001 31703937934614 247209021279163804 := h15851968967307.sq (t:=153553047693776997) rfl
  have h63407875869228 : Residue 2 519437319841440001 63407875869228 452605560329290337 := h31703937934614.sq (t:=117650961660700079) rfl
  have h126815751738457 : Residue 2 519437319841440001 126815751738457 8684645073107453 := h63407875869228.bit (t:=788744995463639685) rfl
  have h253631503476914 : Residue 2 519437319841440001 253631503476914 301052151867345965 := h126815751738457.sq (t:=145201465441244) rfl
  have h507263006953828 : Residue 2 519437319841440001 507263006953828 207715189256337887 := h253631503476914.sq (t:=174481876218723338) rfl
  have h1014526013907656 : Residue 2 519437319841440001 1014526013907656 211424624094206938 := h507263006953828.sq (t:=83062187100777831) rfl
  have h2029052027815312 : Residue 2 519437319841440001 2029052027815312 355410456051637636 := h1014526013907656.sq (t:=86055371776178208) rfl
  have h4058104055630625 : Residue 2 519437319841440001 4058104055630625 460444953134786171 := h2029052027815312.bit (t:=486359325546310821) rfl
  have h8116208111261250 : Residue 2 519437319841440001 8116208111261250 451729360408229699 := h4058104055630625.sq (t:=408152334784131542) rfl
  have h16232416222522500 : Residue 2 519437319841440001 16232416222522500 292665241121460409 := h8116208111261250.sq (t:=392847042867690192) rfl
  have h32464832445045000 : Residue 2 519437319841440001 32464832445045000 465604282074905903 := h16232416222522500.sq (t:=164895628575221378) rfl
  have h64929664890090000 : Residue 2 519437319841440001 64929664890090000 347751666274772664 := h32464832445045000.sq (t:=417350350476672745) rfl
  have h129859329780180000 : Residue 2 519437319841440001 129859329780180000 519437319841440000 := h64929664890090000.sq (t:=232811961669976896) rfl
  have h259718659560360000 : Residue 2 519437319841440001 259718659560360000 1 := h129859329780180000.sq (t:=519437319841439999) rfl
  exact early_square (a:=720720000) (i:=259718659560360000) (q:=2) (m:=519437319841440001) (by decide) rfl (by decide) rfl rfl h259718659560360000

theorem node_1_720720000_1 : Node 720719999 26847 Allowed 1 720720000 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_720720001 rfl test_1_720720001)
theorem node_1_55440000_13 : Node 720719999 26847 Allowed 1 55440000 13 :=
  fork (r:=13) (m:=1) (a:=1) (b:=55440000) Spectrum.Records.prime_13 node_13_55440000_1 node_1_720720000_1
theorem node_1_5040000_143 : Node 720719999 26847 Allowed 1 5040000 143 :=
  fork (r:=11) (m:=13) (a:=1) (b:=5040000) Spectrum.Records.prime_11 node_11_5040000_13 node_1_55440000_13
theorem node_1_720000_1001 : Node 720719999 26847 Allowed 1 720000 1001 :=
  fork (r:=7) (m:=143) (a:=1) (b:=720000) Spectrum.Records.prime_7 node_7_720000_143 node_1_5040000_143
theorem node_1_144000_5005 : Node 720719999 26847 Allowed 1 144000 5005 :=
  fork (r:=5) (m:=1001) (a:=1) (b:=144000) five_prime node_5_144000_1001 node_1_720000_1001
theorem node_1_28800_25025 : Node 720719999 26847 Allowed 1 28800 25025 :=
  fork (r:=5) (m:=5005) (a:=1) (b:=28800) five_prime node_5_28800_5005 node_1_144000_5005
theorem node_1_5760_125125 : Node 720719999 26847 Allowed 1 5760 125125 :=
  fork (r:=5) (m:=25025) (a:=1) (b:=5760) five_prime node_5_5760_25025 node_1_28800_25025
theorem node_1_1152_625625 : Node 720719999 26847 Allowed 1 1152 625625 :=
  fork (r:=5) (m:=125125) (a:=1) (b:=1152) five_prime node_5_1152_125125 node_1_5760_125125
theorem node_1_384_1876875 : Node 720719999 26847 Allowed 1 384 1876875 :=
  fork (r:=3) (m:=625625) (a:=1) (b:=384) primeThree node_3_384_625625 node_1_1152_625625
theorem node_1_128_5630625 : Node 720719999 26847 Allowed 1 128 5630625 :=
  fork (r:=3) (m:=1876875) (a:=1) (b:=128) primeThree node_3_128_1876875 node_1_384_1876875
theorem node_1_64_11261250 : Node 720719999 26847 Allowed 1 64 11261250 :=
  fork (r:=2) (m:=5630625) (a:=1) (b:=64) primeTwo node_2_64_5630625 node_1_128_5630625
theorem node_1_32_22522500 : Node 720719999 26847 Allowed 1 32 22522500 :=
  fork (r:=2) (m:=11261250) (a:=1) (b:=32) primeTwo node_2_32_11261250 node_1_64_11261250
theorem node_1_16_45045000 : Node 720719999 26847 Allowed 1 16 45045000 :=
  fork (r:=2) (m:=22522500) (a:=1) (b:=16) primeTwo node_2_16_22522500 node_1_32_22522500
theorem node_1_8_90090000 : Node 720719999 26847 Allowed 1 8 90090000 :=
  fork (r:=2) (m:=45045000) (a:=1) (b:=8) primeTwo node_2_8_45045000 node_1_16_45045000
theorem node_1_4_180180000 : Node 720719999 26847 Allowed 1 4 180180000 :=
  fork (r:=2) (m:=90090000) (a:=1) (b:=4) primeTwo node_2_4_90090000 node_1_8_90090000
theorem node_1_2_360360000 : Node 720719999 26847 Allowed 1 2 360360000 :=
  fork (r:=2) (m:=180180000) (a:=1) (b:=2) primeTwo node_2_2_180180000 node_1_4_180180000
theorem node_1_1_720720000 : Node 720719999 26847 Allowed 1 1 720720000 :=
  fork (r:=2) (m:=360360000) (a:=1) (b:=1) primeTwo node_2_1_360360000 node_1_2_360360000

theorem cover : ∀ n, Preimage 720719999 n → Allowed n :=
  finish (c:=26846) (a:=26846) node_1_1_720720000 (by decide) (fun _ => ⟨14,by decide,rfl⟩) (by decide) (by decide)
theorem exact : Arithmetic.Size (Preimage 720719999) 15 :=
  ⟨pack_out collision15 (fun _ h => h),fun {k} s => covered (f:=key) cover k (pack_in s (fun _ h => h))⟩
end Spectrum.Records.Large
