module

public import Defect.Match

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace Spectrum.Records.Small
open Arithmetic (Order Tests Residue certifyOrder)
def key : Nat → Nat
  | 0 => 7266881
  | 1 => 8069293
  | 2 => 10474829
  | 3 => 18778217
  | _ => 0

def Allowed := Image 4 key

theorem node_480_1_35 : Node 16799 130 Allowed 480 1 35 :=
  prune (by decide) (by decide)
theorem node_480_5_7 : Node 16799 130 Allowed 480 5 7 :=
  prune (by decide) (by decide)
theorem node_672_25_1 : Node 16799 130 Allowed 672 25 1 :=
  prune (by decide) (by decide)
theorem node_96_175_1 : Node 16799 130 Allowed 96 175 1 :=
  leaf (split_factor (a:=16) (b:=11) (tiny (r:=16) (by decide) (by decide)) (tiny (r:=11) (by decide) (by decide)))
theorem node_96_25_7 : Node 16799 130 Allowed 96 25 7 :=
  fork (r:=7) (m:=1) (a:=96) (b:=25) Spectrum.Records.prime_7 node_672_25_1 node_96_175_1
theorem node_96_5_35 : Node 16799 130 Allowed 96 5 35 :=
  fork (r:=5) (m:=7) (a:=96) (b:=5) five_prime node_480_5_7 node_96_25_7
theorem node_96_1_175 : Node 16799 130 Allowed 96 1 175 :=
  fork (r:=5) (m:=35) (a:=96) (b:=1) five_prime node_480_1_35 node_96_5_35
theorem node_160_3_35 : Node 16799 130 Allowed 160 3 35 :=
  prune (by decide) (by decide)
theorem node_160_15_7 : Node 16799 130 Allowed 160 15 7 :=
  prune (by decide) (by decide)
theorem node_224_75_1 : Node 16799 130 Allowed 224 75 1 :=
  prune (by decide) (by decide)
theorem ord_2_131_130 : Order 2 131 130 := by
  have h0 := Residue.one 2 131
  have h1 : Residue 2 131 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 131 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 131 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 131 8 125 := h4.sq (t:=1) rfl
  have h16 : Residue 2 131 16 36 := h8.sq (t:=119) rfl
  have h32 : Residue 2 131 32 117 := h16.sq (t:=9) rfl
  have h65 : Residue 2 131 65 130 := h32.bit (t:=208) rfl
  have h130 : Residue 2 131 130 1 := h65.sq (t:=129) rfl
  have f2 : Tests 2 131 130 2 := Tests.leaf primeTwo.arith (t:=65) rfl
    (h65.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 131 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 131 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 131 13 70 := h6.bit (t:=62) rfl
  have h26 : Residue 2 131 26 53 := h13.sq (t:=37) rfl
  have f5 : Tests 2 131 130 5 := Tests.leaf five_prime.arith (t:=26) rfl
    (h26.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 131 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 131 10 107 := h5.sq (t:=7) rfl
  have f13 : Tests 2 131 130 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=10) rfl
    (h10.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h130 (f2.pair (f5.pair f13))

theorem prime_131 : Prime 131 := lucas (a:=2) (k:=130) (by decide) rfl ord_2_131_130

theorem ord_5_263_262 : Order 5 263 262 := by
  have h0 := Residue.one 5 263
  have h1 : Residue 5 263 1 5 := h0.bit (t:=0) rfl
  have h2 : Residue 5 263 2 25 := h1.sq (t:=0) rfl
  have h4 : Residue 5 263 4 99 := h2.sq (t:=2) rfl
  have h8 : Residue 5 263 8 70 := h4.sq (t:=37) rfl
  have h16 : Residue 5 263 16 166 := h8.sq (t:=18) rfl
  have h32 : Residue 5 263 32 204 := h16.sq (t:=104) rfl
  have h65 : Residue 5 263 65 47 := h32.bit (t:=791) rfl
  have h131 : Residue 5 263 131 262 := h65.bit (t:=41) rfl
  have h262 : Residue 5 263 262 1 := h131.sq (t:=261) rfl
  have f2 : Tests 5 263 262 2 := Tests.leaf primeTwo.arith (t:=131) rfl
    (h131.miss (by decide) (by decide) (by decide))
  have f131 : Tests 5 263 262 131 := Tests.leaf prime_131.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h262 (f2.pair f131)

theorem prime_263 : Prime 263 := lucas (a:=5) (k:=262) (by decide) rfl ord_5_263_262

theorem test_32_263 : Case 16799 Allowed 263 32 2 := by
  exact composite_q (nonprime (a:=5) (b:=13) (by decide) (by decide) rfl)

theorem node_32_525_1 : Node 16799 130 Allowed 32 525 1 :=
  leaf (split_factor (a:=263) (b:=2) (major (b:=2) prime_263 rfl test_32_263) (tiny (r:=2) (by decide) (by decide)))
theorem node_32_75_7 : Node 16799 130 Allowed 32 75 7 :=
  fork (r:=7) (m:=1) (a:=32) (b:=75) Spectrum.Records.prime_7 node_224_75_1 node_32_525_1
theorem node_32_15_35 : Node 16799 130 Allowed 32 15 35 :=
  fork (r:=5) (m:=7) (a:=32) (b:=15) five_prime node_160_15_7 node_32_75_7
theorem node_32_3_175 : Node 16799 130 Allowed 32 3 175 :=
  fork (r:=5) (m:=35) (a:=32) (b:=3) five_prime node_160_3_35 node_32_15_35
theorem node_32_1_525 : Node 16799 130 Allowed 32 1 525 :=
  fork (r:=3) (m:=175) (a:=32) (b:=1) primeThree node_96_1_175 node_32_3_175
theorem node_240_2_35 : Node 16799 130 Allowed 240 2 35 :=
  prune (by decide) (by decide)
theorem node_240_10_7 : Node 16799 130 Allowed 240 10 7 :=
  prune (by decide) (by decide)
theorem node_336_50_1 : Node 16799 130 Allowed 336 50 1 :=
  prune (by decide) (by decide)
theorem node_48_350_1 : Node 16799 130 Allowed 48 350 1 :=
  leaf (split_factor (a:=27) (b:=13) (tiny (r:=27) (by decide) (by decide)) (tiny (r:=13) (by decide) (by decide)))
theorem node_48_50_7 : Node 16799 130 Allowed 48 50 7 :=
  fork (r:=7) (m:=1) (a:=48) (b:=50) Spectrum.Records.prime_7 node_336_50_1 node_48_350_1
theorem node_48_10_35 : Node 16799 130 Allowed 48 10 35 :=
  fork (r:=5) (m:=7) (a:=48) (b:=10) five_prime node_240_10_7 node_48_50_7
theorem node_48_2_175 : Node 16799 130 Allowed 48 2 175 :=
  fork (r:=5) (m:=35) (a:=48) (b:=2) five_prime node_240_2_35 node_48_10_35
theorem node_400_6_7 : Node 16799 130 Allowed 400 6 7 :=
  prune (by decide) (by decide)
theorem node_560_30_1 : Node 16799 130 Allowed 560 30 1 :=
  prune (by decide) (by decide)
theorem ord_2_211_210 : Order 2 211 210 := by
  have h0 := Residue.one 2 211
  have h1 : Residue 2 211 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 211 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 211 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 211 13 174 := h6.bit (t:=38) rfl
  have h26 : Residue 2 211 26 103 := h13.sq (t:=143) rfl
  have h52 : Residue 2 211 52 59 := h26.sq (t:=50) rfl
  have h105 : Residue 2 211 105 210 := h52.bit (t:=32) rfl
  have h210 : Residue 2 211 210 1 := h105.sq (t:=209) rfl
  have f2 : Tests 2 211 210 2 := Tests.leaf primeTwo.arith (t:=105) rfl
    (h105.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 211 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 211 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 211 8 45 := h4.sq (t:=1) rfl
  have h17 : Residue 2 211 17 41 := h8.bit (t:=19) rfl
  have h35 : Residue 2 211 35 197 := h17.bit (t:=15) rfl
  have h70 : Residue 2 211 70 196 := h35.sq (t:=183) rfl
  have f3 : Tests 2 211 210 3 := Tests.leaf primeThree.arith (t:=70) rfl
    (h70.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 211 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 211 10 180 := h5.sq (t:=4) rfl
  have h21 : Residue 2 211 21 23 := h10.bit (t:=307) rfl
  have h42 : Residue 2 211 42 107 := h21.sq (t:=2) rfl
  have f5 : Tests 2 211 210 5 := Tests.leaf five_prime.arith (t:=42) rfl
    (h42.miss (by decide) (by decide) (by decide))
  have h7 : Residue 2 211 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 211 15 63 := h7.bit (t:=155) rfl
  have h30 : Residue 2 211 30 171 := h15.sq (t:=18) rfl
  have f7 : Tests 2 211 210 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=30) rfl
    (h30.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h210 ((f2.pair f3).pair (f5.pair f7))

theorem prime_211 : Prime 211 := lucas (a:=2) (k:=210) (by decide) rfl ord_2_211_210

theorem test_80_211 : Case 16799 Allowed 211 80 1 := by
  exact lower_tail (by decide)

theorem node_80_210_1 : Node 16799 130 Allowed 80 210 1 :=
  leaf (major (b:=1) prime_211 rfl test_80_211)
theorem node_80_30_7 : Node 16799 130 Allowed 80 30 7 :=
  fork (r:=7) (m:=1) (a:=80) (b:=30) Spectrum.Records.prime_7 node_560_30_1 node_80_210_1
theorem node_80_6_35 : Node 16799 130 Allowed 80 6 35 :=
  fork (r:=5) (m:=7) (a:=80) (b:=6) five_prime node_400_6_7 node_80_30_7
theorem ord_6_151_150 : Order 6 151 150 := by
  have h0 := Residue.one 6 151
  have h1 : Residue 6 151 1 6 := h0.bit (t:=0) rfl
  have h2 : Residue 6 151 2 36 := h1.sq (t:=0) rfl
  have h4 : Residue 6 151 4 88 := h2.sq (t:=8) rfl
  have h9 : Residue 6 151 9 107 := h4.bit (t:=307) rfl
  have h18 : Residue 6 151 18 124 := h9.sq (t:=75) rfl
  have h37 : Residue 6 151 37 146 := h18.bit (t:=610) rfl
  have h75 : Residue 6 151 75 150 := h37.bit (t:=846) rfl
  have h150 : Residue 6 151 150 1 := h75.sq (t:=149) rfl
  have f2 : Tests 6 151 150 2 := Tests.leaf primeTwo.arith (t:=75) rfl
    (h75.miss (by decide) (by decide) (by decide))
  have h3 : Residue 6 151 3 65 := h1.bit (t:=1) rfl
  have h6 : Residue 6 151 6 148 := h3.sq (t:=27) rfl
  have h12 : Residue 6 151 12 9 := h6.sq (t:=145) rfl
  have h25 : Residue 6 151 25 33 := h12.bit (t:=3) rfl
  have h50 : Residue 6 151 50 32 := h25.sq (t:=7) rfl
  have f3 : Tests 6 151 150 3 := Tests.leaf primeThree.arith (t:=50) rfl
    (h50.miss (by decide) (by decide) (by decide))
  have h7 : Residue 6 151 7 133 := h3.bit (t:=167) rfl
  have h15 : Residue 6 151 15 132 := h7.bit (t:=702) rfl
  have h30 : Residue 6 151 30 59 := h15.sq (t:=115) rfl
  have f5 : Tests 6 151 150 5 := Tests.leaf five_prime.arith (t:=30) rfl
    (h30.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h150 ((f2.pair f3).pair (f5.pair f5))

theorem prime_151 : Prime 151 := lucas (a:=6) (k:=150) (by decide) rfl ord_6_151_150

theorem test_112_151 : Case 16799 Allowed 151 112 1 := by
  exact lower_tail (by decide)

theorem node_112_150_1 : Node 16799 130 Allowed 112 150 1 :=
  leaf (major (b:=1) prime_151 rfl test_112_151)
theorem test_16_1051 : Case 16799 Allowed 1051 16 1 := by
  exact fun _ => ⟨3,by decide,rfl⟩

theorem node_16_1050_1 : Node 16799 130 Allowed 16 1050 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_1051 rfl test_16_1051)
theorem node_16_150_7 : Node 16799 130 Allowed 16 150 7 :=
  fork (r:=7) (m:=1) (a:=16) (b:=150) Spectrum.Records.prime_7 node_112_150_1 node_16_1050_1
theorem node_16_30_35 : Node 16799 130 Allowed 16 30 35 :=
  fork (r:=5) (m:=7) (a:=16) (b:=30) five_prime node_80_30_7 node_16_150_7
theorem node_16_6_175 : Node 16799 130 Allowed 16 6 175 :=
  fork (r:=5) (m:=35) (a:=16) (b:=6) five_prime node_80_6_35 node_16_30_35
theorem node_16_2_525 : Node 16799 130 Allowed 16 2 525 :=
  fork (r:=3) (m:=175) (a:=16) (b:=2) primeThree node_48_2_175 node_16_6_175
theorem node_16_1_1050 : Node 16799 130 Allowed 16 1 1050 :=
  fork (r:=2) (m:=525) (a:=16) (b:=1) primeTwo node_32_1_525 node_16_2_525
theorem node_600_4_7 : Node 16799 130 Allowed 600 4 7 :=
  prune (by decide) (by decide)
theorem node_840_20_1 : Node 16799 130 Allowed 840 20 1 :=
  prune (by decide) (by decide)
theorem node_120_140_1 : Node 16799 130 Allowed 120 140 1 :=
  leaf (split_factor (a:=3) (b:=47) (tiny (r:=3) (by decide) (by decide)) (tiny (r:=47) (by decide) (by decide)))
theorem node_120_20_7 : Node 16799 130 Allowed 120 20 7 :=
  fork (r:=7) (m:=1) (a:=120) (b:=20) Spectrum.Records.prime_7 node_840_20_1 node_120_140_1
theorem node_120_4_35 : Node 16799 130 Allowed 120 4 35 :=
  fork (r:=5) (m:=7) (a:=120) (b:=4) five_prime node_600_4_7 node_120_20_7
theorem node_168_100_1 : Node 16799 130 Allowed 168 100 1 :=
  prune (by decide) (by decide)
theorem ord_2_701_700 : Order 2 701 700 := by
  have h0 := Residue.one 2 701
  have h1 : Residue 2 701 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 701 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 701 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 701 10 323 := h5.sq (t:=1) rfl
  have h21 : Residue 2 701 21 461 := h10.bit (t:=297) rfl
  have h43 : Residue 2 701 43 236 := h21.bit (t:=606) rfl
  have h87 : Residue 2 701 87 634 := h43.bit (t:=158) rfl
  have h175 : Residue 2 701 175 566 := h87.bit (t:=1146) rfl
  have h350 : Residue 2 701 350 700 := h175.sq (t:=456) rfl
  have h700 : Residue 2 701 700 1 := h350.sq (t:=699) rfl
  have f2 : Tests 2 701 700 2 := Tests.leaf primeTwo.arith (t:=350) rfl
    (h350.miss (by decide) (by decide) (by decide))
  have h4 : Residue 2 701 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 701 8 256 := h4.sq (t:=0) rfl
  have h17 : Residue 2 701 17 686 := h8.bit (t:=186) rfl
  have h35 : Residue 2 701 35 450 := h17.bit (t:=1342) rfl
  have h70 : Residue 2 701 70 612 := h35.sq (t:=288) rfl
  have h140 : Residue 2 701 140 210 := h70.sq (t:=534) rfl
  have f5 : Tests 2 701 700 5 := Tests.leaf five_prime.arith (t:=140) rfl
    (h140.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 701 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 701 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 701 12 591 := h6.sq (t:=5) rfl
  have h25 : Residue 2 701 25 366 := h12.bit (t:=996) rfl
  have h50 : Residue 2 701 50 65 := h25.sq (t:=191) rfl
  have h100 : Residue 2 701 100 19 := h50.sq (t:=6) rfl
  have f7 : Tests 2 701 700 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=100) rfl
    (h100.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h700 ((f2.pair f2).pair (f5.pair (f5.pair f7)))

theorem prime_701 : Prime 701 := lucas (a:=2) (k:=700) (by decide) rfl ord_2_701_700

theorem test_24_701 : Case 16799 Allowed 701 24 1 := by
  exact composite_q (nonprime (a:=5) (b:=5) (by decide) (by decide) rfl)

theorem node_24_700_1 : Node 16799 130 Allowed 24 700 1 :=
  leaf (major (b:=1) prime_701 rfl test_24_701)
theorem node_24_100_7 : Node 16799 130 Allowed 24 100 7 :=
  fork (r:=7) (m:=1) (a:=24) (b:=100) Spectrum.Records.prime_7 node_168_100_1 node_24_700_1
theorem node_24_20_35 : Node 16799 130 Allowed 24 20 35 :=
  fork (r:=5) (m:=7) (a:=24) (b:=20) five_prime node_120_20_7 node_24_100_7
theorem node_24_4_175 : Node 16799 130 Allowed 24 4 175 :=
  fork (r:=5) (m:=35) (a:=24) (b:=4) five_prime node_120_4_35 node_24_20_35
theorem node_200_12_7 : Node 16799 130 Allowed 200 12 7 :=
  prune (by decide) (by decide)
theorem node_280_60_1 : Node 16799 130 Allowed 280 60 1 :=
  prune (by decide) (by decide)
theorem test_40_421 : Case 16799 Allowed 421 40 1 := by
  exact fun _ => ⟨0,by decide,rfl⟩

theorem node_40_420_1 : Node 16799 130 Allowed 40 420 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_421 rfl test_40_421)
theorem node_40_60_7 : Node 16799 130 Allowed 40 60 7 :=
  fork (r:=7) (m:=1) (a:=40) (b:=60) Spectrum.Records.prime_7 node_280_60_1 node_40_420_1
theorem node_40_12_35 : Node 16799 130 Allowed 40 12 35 :=
  fork (r:=5) (m:=7) (a:=40) (b:=12) five_prime node_200_12_7 node_40_60_7
theorem node_56_300_1 : Node 16799 130 Allowed 56 300 1 :=
  leaf (split_factor (a:=7) (b:=43) (tiny (r:=7) (by decide) (by decide)) (tiny (r:=43) (by decide) (by decide)))
theorem ord_2_19_18 : Order 2 19 18 := by
  have h0 := Residue.one 2 19
  have h1 : Residue 2 19 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 19 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 19 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 19 9 18 := h4.bit (t:=26) rfl
  have h18 : Residue 2 19 18 1 := h9.sq (t:=17) rfl
  have f2 : Tests 2 19 18 2 := Tests.leaf primeTwo.arith (t:=9) rfl
    (h9.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 19 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 19 6 7 := h3.sq (t:=3) rfl
  have f3 : Tests 2 19 18 3 := Tests.leaf primeThree.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h18 (f2.pair (f3.pair f3))

theorem prime_19 : Prime 19 := lucas (a:=2) (k:=18) (by decide) rfl ord_2_19_18

theorem ord_19_191_190 : Order 19 191 190 := by
  have h0 := Residue.one 19 191
  have h1 : Residue 19 191 1 19 := h0.bit (t:=0) rfl
  have h2 : Residue 19 191 2 170 := h1.sq (t:=1) rfl
  have h5 : Residue 19 191 5 166 := h2.bit (t:=2874) rfl
  have h11 : Residue 19 191 11 33 := h5.bit (t:=2741) rfl
  have h23 : Residue 19 191 23 63 := h11.bit (t:=108) rfl
  have h47 : Residue 19 191 47 157 := h23.bit (t:=394) rfl
  have h95 : Residue 19 191 95 190 := h47.bit (t:=2451) rfl
  have h190 : Residue 19 191 190 1 := h95.sq (t:=189) rfl
  have f2 : Tests 19 191 190 2 := Tests.leaf primeTwo.arith (t:=95) rfl
    (h95.miss (by decide) (by decide) (by decide))
  have h4 : Residue 19 191 4 59 := h2.sq (t:=151) rfl
  have h9 : Residue 19 191 9 53 := h4.bit (t:=346) rfl
  have h19 : Residue 19 191 19 82 := h9.bit (t:=279) rfl
  have h38 : Residue 19 191 38 39 := h19.sq (t:=35) rfl
  have f5 : Tests 19 191 190 5 := Tests.leaf five_prime.arith (t:=38) rfl
    (h38.miss (by decide) (by decide) (by decide))
  have h10 : Residue 19 191 10 52 := h5.sq (t:=144) rfl
  have f19 : Tests 19 191 190 19 := Tests.leaf prime_19.arith (t:=10) rfl
    (h10.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h190 (f2.pair (f5.pair f19))

theorem prime_191 : Prime 191 := lucas (a:=19) (k:=190) (by decide) rfl ord_19_191_190

theorem test_8_191 : Case 16799 Allowed 191 8 11 := by
  exact lower_tail (by decide)

theorem node_8_2100_1 : Node 16799 130 Allowed 8 2100 1 :=
  leaf (split_factor (a:=191) (b:=11) (major (b:=11) prime_191 rfl test_8_191) (tiny (r:=11) (by decide) (by decide)))
theorem node_8_300_7 : Node 16799 130 Allowed 8 300 7 :=
  fork (r:=7) (m:=1) (a:=8) (b:=300) Spectrum.Records.prime_7 node_56_300_1 node_8_2100_1
theorem node_8_60_35 : Node 16799 130 Allowed 8 60 35 :=
  fork (r:=5) (m:=7) (a:=8) (b:=60) five_prime node_40_60_7 node_8_300_7
theorem node_8_12_175 : Node 16799 130 Allowed 8 12 175 :=
  fork (r:=5) (m:=35) (a:=8) (b:=12) five_prime node_40_12_35 node_8_60_35
theorem node_8_4_525 : Node 16799 130 Allowed 8 4 525 :=
  fork (r:=3) (m:=175) (a:=8) (b:=4) primeThree node_24_4_175 node_8_12_175
theorem node_8_2_1050 : Node 16799 130 Allowed 8 2 1050 :=
  fork (r:=2) (m:=525) (a:=8) (b:=2) primeTwo node_16_2_525 node_8_4_525
theorem node_8_1_2100 : Node 16799 130 Allowed 8 1 2100 :=
  fork (r:=2) (m:=1050) (a:=8) (b:=1) primeTwo node_16_1_1050 node_8_2_1050
theorem node_300_8_7 : Node 16799 130 Allowed 300 8 7 :=
  prune (by decide) (by decide)
theorem node_420_40_1 : Node 16799 130 Allowed 420 40 1 :=
  prune (by decide) (by decide)
theorem ord_3_281_280 : Order 3 281 280 := by
  have h0 := Residue.one 3 281
  have h1 : Residue 3 281 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 281 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 281 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 281 8 98 := h4.sq (t:=23) rfl
  have h17 : Residue 3 281 17 150 := h8.bit (t:=102) rfl
  have h35 : Residue 3 281 35 60 := h17.bit (t:=240) rfl
  have h70 : Residue 3 281 70 228 := h35.sq (t:=12) rfl
  have h140 : Residue 3 281 140 280 := h70.sq (t:=184) rfl
  have h280 : Residue 3 281 280 1 := h140.sq (t:=279) rfl
  have f2 : Tests 3 281 280 2 := Tests.leaf primeTwo.arith (t:=140) rfl
    (h140.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 281 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 281 7 220 := h3.bit (t:=7) rfl
  have h14 : Residue 3 281 14 68 := h7.sq (t:=172) rfl
  have h28 : Residue 3 281 28 128 := h14.sq (t:=16) rfl
  have h56 : Residue 3 281 56 86 := h28.sq (t:=58) rfl
  have f5 : Tests 3 281 280 5 := Tests.leaf five_prime.arith (t:=56) rfl
    (h56.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 281 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 281 10 39 := h5.sq (t:=210) rfl
  have h20 : Residue 3 281 20 116 := h10.sq (t:=5) rfl
  have h40 : Residue 3 281 40 249 := h20.sq (t:=47) rfl
  have f7 : Tests 3 281 280 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=40) rfl
    (h40.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h280 ((f2.pair f2).pair (f2.pair (f5.pair f7)))

theorem prime_281 : Prime 281 := lucas (a:=3) (k:=280) (by decide) rfl ord_3_281_280

theorem test_60_281 : Case 16799 Allowed 281 60 1 := by
  have h0 := Residue.one 281 61
  have h1 : Residue 281 61 1 37 := h0.bit (t:=4) rfl
  have h2 : Residue 281 61 2 27 := h1.sq (t:=22) rfl
  have h5 : Residue 281 61 5 11 := h2.bit (t:=3358) rfl
  have h10 : Residue 281 61 10 60 := h5.sq (t:=1) rfl
  have h20 : Residue 281 61 20 1 := h10.sq (t:=59) rfl
  exact early (i:=20) (by decide) (by decide) h20

theorem node_60_280_1 : Node 16799 130 Allowed 60 280 1 :=
  leaf (major (b:=1) prime_281 rfl test_60_281)
theorem node_60_40_7 : Node 16799 130 Allowed 60 40 7 :=
  fork (r:=7) (m:=1) (a:=60) (b:=40) Spectrum.Records.prime_7 node_420_40_1 node_60_280_1
theorem node_60_8_35 : Node 16799 130 Allowed 60 8 35 :=
  fork (r:=5) (m:=7) (a:=60) (b:=8) five_prime node_300_8_7 node_60_40_7
theorem node_84_200_1 : Node 16799 130 Allowed 84 200 1 :=
  leaf (split_factor (a:=3) (b:=67) (tiny (r:=3) (by decide) (by decide)) (tiny (r:=67) (by decide) (by decide)))
theorem test_12_467 : Case 16799 Allowed 467 12 3 := by
  exact fun _ => ⟨1,by decide,rfl⟩

theorem node_12_1400_1 : Node 16799 130 Allowed 12 1400 1 :=
  leaf (split_factor (a:=467) (b:=3) (major (b:=3) Spectrum.Records.prime_467 rfl test_12_467) (tiny (r:=3) (by decide) (by decide)))
theorem node_12_200_7 : Node 16799 130 Allowed 12 200 7 :=
  fork (r:=7) (m:=1) (a:=12) (b:=200) Spectrum.Records.prime_7 node_84_200_1 node_12_1400_1
theorem node_12_40_35 : Node 16799 130 Allowed 12 40 35 :=
  fork (r:=5) (m:=7) (a:=12) (b:=40) five_prime node_60_40_7 node_12_200_7
theorem node_12_8_175 : Node 16799 130 Allowed 12 8 175 :=
  fork (r:=5) (m:=35) (a:=12) (b:=8) five_prime node_60_8_35 node_12_40_35
theorem node_700_24_1 : Node 16799 130 Allowed 700 24 1 :=
  prune (by decide) (by decide)
theorem node_100_168_1 : Node 16799 130 Allowed 100 168 1 :=
  leaf (split_factor (a:=13) (b:=13) (tiny (r:=13) (by decide) (by decide)) (tiny (r:=13) (by decide) (by decide)))
theorem node_100_24_7 : Node 16799 130 Allowed 100 24 7 :=
  fork (r:=7) (m:=1) (a:=100) (b:=24) Spectrum.Records.prime_7 node_700_24_1 node_100_168_1
theorem node_140_120_1 : Node 16799 130 Allowed 140 120 1 :=
  prune (by decide) (by decide)
theorem node_20_840_1 : Node 16799 130 Allowed 20 840 1 :=
  leaf (split_factor (a:=29) (b:=29) (tiny (r:=29) (by decide) (by decide)) (tiny (r:=29) (by decide) (by decide)))
theorem node_20_120_7 : Node 16799 130 Allowed 20 120 7 :=
  fork (r:=7) (m:=1) (a:=20) (b:=120) Spectrum.Records.prime_7 node_140_120_1 node_20_840_1
theorem node_20_24_35 : Node 16799 130 Allowed 20 24 35 :=
  fork (r:=5) (m:=7) (a:=20) (b:=24) five_prime node_100_24_7 node_20_120_7
theorem test_28_601 : Case 16799 Allowed 601 28 1 := by
  exact fun _ => ⟨2,by decide,rfl⟩

theorem node_28_600_1 : Node 16799 130 Allowed 28 600 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_601 rfl test_28_601)
theorem ord_11_4201_4200 : Order 11 4201 4200 := by
  have h0 := Residue.one 11 4201
  have h1 : Residue 11 4201 1 11 := h0.bit (t:=0) rfl
  have h2 : Residue 11 4201 2 121 := h1.sq (t:=0) rfl
  have h4 : Residue 11 4201 4 2038 := h2.sq (t:=3) rfl
  have h8 : Residue 11 4201 8 2856 := h4.sq (t:=988) rfl
  have h16 : Residue 11 4201 16 2595 := h8.sq (t:=1941) rfl
  have h32 : Residue 11 4201 32 4023 := h16.sq (t:=1602) rfl
  have h65 : Residue 11 4201 65 4042 := h32.bit (t:=42377) rfl
  have h131 : Residue 11 4201 131 825 := h65.bit (t:=42779) rfl
  have h262 : Residue 11 4201 262 63 := h131.sq (t:=162) rfl
  have h525 : Residue 11 4201 525 1649 := h262.bit (t:=10) rfl
  have h1050 : Residue 11 4201 1050 1154 := h525.sq (t:=647) rfl
  have h2100 : Residue 11 4201 2100 4200 := h1050.sq (t:=316) rfl
  have h4200 : Residue 11 4201 4200 1 := h2100.sq (t:=4199) rfl
  have f2 : Tests 11 4201 4200 2 := Tests.leaf primeTwo.arith (t:=2100) rfl
    (h2100.miss (by decide) (by decide) (by decide))
  have h5 : Residue 11 4201 5 1413 := h2.bit (t:=38) rfl
  have h10 : Residue 11 4201 10 1094 := h5.sq (t:=475) rfl
  have h21 : Residue 11 4201 21 3463 := h10.bit (t:=3133) rfl
  have h43 : Residue 11 4201 43 458 := h21.bit (t:=31401) rfl
  have h87 : Residue 11 4201 87 1055 := h43.bit (t:=549) rfl
  have h175 : Residue 11 4201 175 1561 := h87.bit (t:=2914) rfl
  have h350 : Residue 11 4201 350 141 := h175.sq (t:=580) rfl
  have h700 : Residue 11 4201 700 3077 := h350.sq (t:=4) rfl
  have h1400 : Residue 11 4201 1400 3076 := h700.sq (t:=2253) rfl
  have f3 : Tests 11 4201 4200 3 := Tests.leaf primeThree.arith (t:=1400) rfl
    (h1400.miss (by decide) (by decide) (by decide))
  have h3 : Residue 11 4201 3 1331 := h1.bit (t:=0) rfl
  have h6 : Residue 11 4201 6 2940 := h3.sq (t:=421) rfl
  have h13 : Residue 11 4201 13 2568 := h6.bit (t:=22632) rfl
  have h26 : Residue 11 4201 26 3255 := h13.sq (t:=1569) rfl
  have h52 : Residue 11 4201 52 103 := h26.sq (t:=2522) rfl
  have h105 : Residue 11 4201 105 3272 := h52.bit (t:=27) rfl
  have h210 : Residue 11 4201 210 1836 := h105.sq (t:=2548) rfl
  have h420 : Residue 11 4201 420 1694 := h210.sq (t:=802) rfl
  have h840 : Residue 11 4201 840 353 := h420.sq (t:=683) rfl
  have f5 : Tests 11 4201 4200 5 := Tests.leaf five_prime.arith (t:=840) rfl
    (h840.miss (by decide) (by decide) (by decide))
  have h9 : Residue 11 4201 9 2009 := h4.bit (t:=10875) rfl
  have h18 : Residue 11 4201 18 3121 := h9.sq (t:=960) rfl
  have h37 : Residue 11 4201 37 546 := h18.bit (t:=25505) rfl
  have h75 : Residue 11 4201 75 2496 := h37.bit (t:=780) rfl
  have h150 : Residue 11 4201 150 4134 := h75.sq (t:=1482) rfl
  have h300 : Residue 11 4201 300 288 := h150.sq (t:=4068) rfl
  have h600 : Residue 11 4201 600 3125 := h300.sq (t:=19) rfl
  have f7 : Tests 11 4201 4200 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=600) rfl
    (h600.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h4200 ((f2.pair (f2.pair f2)).pair ((f3.pair f5).pair (f5.pair f7)))

theorem prime_4201 : Prime 4201 := lucas (a:=11) (k:=4200) (by decide) rfl ord_11_4201_4200

theorem test_4_4201 : Case 16799 Allowed 4201 4 1 := by
  have h0 := Residue.one 4201 5
  have h1 : Residue 4201 5 1 1 := h0.bit (t:=840) rfl
  have h2 : Residue 4201 5 2 1 := h1.sq (t:=0) rfl
  exact early (i:=2) (by decide) (by decide) h2

theorem node_4_4200_1 : Node 16799 130 Allowed 4 4200 1 :=
  leaf (major (b:=1) prime_4201 rfl test_4_4201)
theorem node_4_600_7 : Node 16799 130 Allowed 4 600 7 :=
  fork (r:=7) (m:=1) (a:=4) (b:=600) Spectrum.Records.prime_7 node_28_600_1 node_4_4200_1
theorem node_4_120_35 : Node 16799 130 Allowed 4 120 35 :=
  fork (r:=5) (m:=7) (a:=4) (b:=120) five_prime node_20_120_7 node_4_600_7
theorem node_4_24_175 : Node 16799 130 Allowed 4 24 175 :=
  fork (r:=5) (m:=35) (a:=4) (b:=24) five_prime node_20_24_35 node_4_120_35
theorem node_4_8_525 : Node 16799 130 Allowed 4 8 525 :=
  fork (r:=3) (m:=175) (a:=4) (b:=8) primeThree node_12_8_175 node_4_24_175
theorem node_4_4_1050 : Node 16799 130 Allowed 4 4 1050 :=
  fork (r:=2) (m:=525) (a:=4) (b:=4) primeTwo node_8_4_525 node_4_8_525
theorem node_4_2_2100 : Node 16799 130 Allowed 4 2 2100 :=
  fork (r:=2) (m:=1050) (a:=4) (b:=2) primeTwo node_8_2_1050 node_4_4_1050
theorem node_4_1_4200 : Node 16799 130 Allowed 4 1 4200 :=
  fork (r:=2) (m:=2100) (a:=4) (b:=1) primeTwo node_8_1_2100 node_4_2_2100
theorem node_150_16_7 : Node 16799 130 Allowed 150 16 7 :=
  prune (by decide) (by decide)
theorem node_210_80_1 : Node 16799 130 Allowed 210 80 1 :=
  prune (by decide) (by decide)
theorem node_30_560_1 : Node 16799 130 Allowed 30 560 1 :=
  leaf (split_factor (a:=33) (b:=17) (tiny (r:=33) (by decide) (by decide)) (tiny (r:=17) (by decide) (by decide)))
theorem node_30_80_7 : Node 16799 130 Allowed 30 80 7 :=
  fork (r:=7) (m:=1) (a:=30) (b:=80) Spectrum.Records.prime_7 node_210_80_1 node_30_560_1
theorem node_30_16_35 : Node 16799 130 Allowed 30 16 35 :=
  fork (r:=5) (m:=7) (a:=30) (b:=16) five_prime node_150_16_7 node_30_80_7
theorem ord_3_401_400 : Order 3 401 400 := by
  have h0 := Residue.one 3 401
  have h1 : Residue 3 401 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 401 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 401 6 328 := h3.sq (t:=1) rfl
  have h12 : Residue 3 401 12 116 := h6.sq (t:=268) rfl
  have h25 : Residue 3 401 25 268 := h12.bit (t:=100) rfl
  have h50 : Residue 3 401 50 45 := h25.sq (t:=179) rfl
  have h100 : Residue 3 401 100 20 := h50.sq (t:=5) rfl
  have h200 : Residue 3 401 200 400 := h100.sq (t:=0) rfl
  have h400 : Residue 3 401 400 1 := h200.sq (t:=399) rfl
  have f2 : Tests 3 401 400 2 := Tests.leaf primeTwo.arith (t:=200) rfl
    (h200.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 401 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 401 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 401 10 102 := h5.sq (t:=147) rfl
  have h20 : Residue 3 401 20 379 := h10.sq (t:=25) rfl
  have h40 : Residue 3 401 40 83 := h20.sq (t:=358) rfl
  have h80 : Residue 3 401 80 72 := h40.sq (t:=17) rfl
  have f5 : Tests 3 401 400 5 := Tests.leaf five_prime.arith (t:=80) rfl
    (h80.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h400 ((f2.pair (f2.pair f2)).pair (f2.pair (f5.pair f5)))

theorem prime_401 : Prime 401 := lucas (a:=3) (k:=400) (by decide) rfl ord_3_401_400

theorem test_42_401 : Case 16799 Allowed 401 42 1 := by
  have h0 := Residue.one 401 43
  have h1 : Residue 401 43 1 14 := h0.bit (t:=9) rfl
  have h2 : Residue 401 43 2 24 := h1.sq (t:=4) rfl
  have h5 : Residue 401 43 5 23 := h2.bit (t:=5371) rfl
  have h10 : Residue 401 43 10 13 := h5.sq (t:=12) rfl
  have h21 : Residue 401 43 21 1 := h10.bit (t:=1576) rfl
  exact early (i:=21) (by decide) (by decide) h21

theorem node_42_400_1 : Node 16799 130 Allowed 42 400 1 :=
  leaf (major (b:=1) prime_401 rfl test_42_401)
theorem ord_3_2801_2800 : Order 3 2801 2800 := by
  have h0 := Residue.one 3 2801
  have h1 : Residue 3 2801 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 2801 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 2801 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 2801 10 228 := h5.sq (t:=21) rfl
  have h21 : Residue 3 2801 21 1897 := h10.bit (t:=55) rfl
  have h43 : Residue 3 2801 43 773 := h21.bit (t:=3854) rfl
  have h87 : Residue 3 2801 87 2748 := h43.bit (t:=639) rfl
  have h175 : Residue 3 2801 175 24 := h87.bit (t:=8088) rfl
  have h350 : Residue 3 2801 350 576 := h175.sq (t:=0) rfl
  have h700 : Residue 3 2801 700 1258 := h350.sq (t:=118) rfl
  have h1400 : Residue 3 2801 1400 2800 := h700.sq (t:=564) rfl
  have h2800 : Residue 3 2801 2800 1 := h1400.sq (t:=2799) rfl
  have f2 : Tests 3 2801 2800 2 := Tests.leaf primeTwo.arith (t:=1400) rfl
    (h1400.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 2801 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 2801 8 959 := h4.sq (t:=2) rfl
  have h17 : Residue 3 2801 17 58 := h8.bit (t:=985) rfl
  have h35 : Residue 3 2801 35 1689 := h17.bit (t:=3) rfl
  have h70 : Residue 3 2801 70 1303 := h35.sq (t:=1018) rfl
  have h140 : Residue 3 2801 140 403 := h70.sq (t:=606) rfl
  have h280 : Residue 3 2801 280 2752 := h140.sq (t:=57) rfl
  have h560 : Residue 3 2801 560 2401 := h280.sq (t:=2703) rfl
  have f5 : Tests 3 2801 2800 5 := Tests.leaf five_prime.arith (t:=560) rfl
    (h560.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 2801 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 2801 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 2801 12 2052 := h6.sq (t:=189) rfl
  have h25 : Residue 3 2801 25 2403 := h12.bit (t:=4509) rfl
  have h50 : Residue 3 2801 50 1548 := h25.sq (t:=2061) rfl
  have h100 : Residue 3 2801 100 1449 := h50.sq (t:=855) rfl
  have h200 : Residue 3 2801 200 1652 := h100.sq (t:=749) rfl
  have h400 : Residue 3 2801 400 930 := h200.sq (t:=974) rfl
  have f7 : Tests 3 2801 2800 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=400) rfl
    (h400.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h2800 ((f2.pair (f2.pair f2)).pair ((f2.pair f5).pair (f5.pair f7)))

theorem prime_2801 : Prime 2801 := lucas (a:=3) (k:=2800) (by decide) rfl ord_3_2801_2800

theorem test_6_2801 : Case 16799 Allowed 2801 6 1 := by
  have h0 := Residue.one 2801 7
  have h1 : Residue 2801 7 1 1 := h0.bit (t:=400) rfl
  have h3 : Residue 2801 7 3 1 := h1.bit (t:=400) rfl
  exact early (i:=3) (by decide) (by decide) h3

theorem node_6_2800_1 : Node 16799 130 Allowed 6 2800 1 :=
  leaf (major (b:=1) prime_2801 rfl test_6_2801)
theorem node_6_400_7 : Node 16799 130 Allowed 6 400 7 :=
  fork (r:=7) (m:=1) (a:=6) (b:=400) Spectrum.Records.prime_7 node_42_400_1 node_6_2800_1
theorem node_6_80_35 : Node 16799 130 Allowed 6 80 35 :=
  fork (r:=5) (m:=7) (a:=6) (b:=80) five_prime node_30_80_7 node_6_400_7
theorem node_6_16_175 : Node 16799 130 Allowed 6 16 175 :=
  fork (r:=5) (m:=35) (a:=6) (b:=16) five_prime node_30_16_35 node_6_80_35
theorem node_350_48_1 : Node 16799 130 Allowed 350 48 1 :=
  prune (by decide) (by decide)
theorem ord_10_337_336 : Order 10 337 336 := by
  have h0 := Residue.one 10 337
  have h1 : Residue 10 337 1 10 := h0.bit (t:=0) rfl
  have h2 : Residue 10 337 2 100 := h1.sq (t:=0) rfl
  have h5 : Residue 10 337 5 248 := h2.bit (t:=296) rfl
  have h10 : Residue 10 337 10 170 := h5.sq (t:=182) rfl
  have h21 : Residue 10 337 21 191 := h10.bit (t:=857) rfl
  have h42 : Residue 10 337 42 85 := h21.sq (t:=108) rfl
  have h84 : Residue 10 337 84 148 := h42.sq (t:=21) rfl
  have h168 : Residue 10 337 168 336 := h84.sq (t:=64) rfl
  have h336 : Residue 10 337 336 1 := h168.sq (t:=335) rfl
  have f2 : Tests 10 337 336 2 := Tests.leaf primeTwo.arith (t:=168) rfl
    (h168.miss (by decide) (by decide) (by decide))
  have h3 : Residue 10 337 3 326 := h1.bit (t:=2) rfl
  have h7 : Residue 10 337 7 199 := h3.bit (t:=3153) rfl
  have h14 : Residue 10 337 14 172 := h7.sq (t:=117) rfl
  have h28 : Residue 10 337 28 265 := h14.sq (t:=87) rfl
  have h56 : Residue 10 337 56 129 := h28.sq (t:=208) rfl
  have h112 : Residue 10 337 112 128 := h56.sq (t:=49) rfl
  have f3 : Tests 10 337 336 3 := Tests.leaf primeThree.arith (t:=112) rfl
    (h112.miss (by decide) (by decide) (by decide))
  have h6 : Residue 10 337 6 121 := h3.sq (t:=315) rfl
  have h12 : Residue 10 337 12 150 := h6.sq (t:=43) rfl
  have h24 : Residue 10 337 24 258 := h12.sq (t:=66) rfl
  have h48 : Residue 10 337 48 175 := h24.sq (t:=197) rfl
  have f7 : Tests 10 337 336 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=48) rfl
    (h48.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h336 ((f2.pair (f2.pair f2)).pair (f2.pair (f3.pair f7)))

theorem prime_337 : Prime 337 := lucas (a:=10) (k:=336) (by decide) rfl ord_10_337_336

theorem test_50_337 : Case 16799 Allowed 337 50 1 := by
  exact composite_q (nonprime (a:=3) (b:=17) (by decide) (by decide) rfl)

theorem node_50_336_1 : Node 16799 130 Allowed 50 336 1 :=
  leaf (major (b:=1) prime_337 rfl test_50_337)
theorem node_50_48_7 : Node 16799 130 Allowed 50 48 7 :=
  fork (r:=7) (m:=1) (a:=50) (b:=48) Spectrum.Records.prime_7 node_350_48_1 node_50_336_1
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

theorem test_70_241 : Case 16799 Allowed 241 70 1 := by
  exact lower_tail (by decide)

theorem node_70_240_1 : Node 16799 130 Allowed 70 240 1 :=
  leaf (major (b:=1) prime_241 rfl test_70_241)
theorem node_10_1680_1 : Node 16799 130 Allowed 10 1680 1 :=
  leaf (split_factor (a:=41) (b:=41) (tiny (r:=41) (by decide) (by decide)) (tiny (r:=41) (by decide) (by decide)))
theorem node_10_240_7 : Node 16799 130 Allowed 10 240 7 :=
  fork (r:=7) (m:=1) (a:=10) (b:=240) Spectrum.Records.prime_7 node_70_240_1 node_10_1680_1
theorem node_10_48_35 : Node 16799 130 Allowed 10 48 35 :=
  fork (r:=5) (m:=7) (a:=10) (b:=48) five_prime node_50_48_7 node_10_240_7
theorem ord_11_1201_1200 : Order 11 1201 1200 := by
  have h0 := Residue.one 11 1201
  have h1 : Residue 11 1201 1 11 := h0.bit (t:=0) rfl
  have h2 : Residue 11 1201 2 121 := h1.sq (t:=0) rfl
  have h4 : Residue 11 1201 4 229 := h2.sq (t:=12) rfl
  have h9 : Residue 11 1201 9 371 := h4.bit (t:=480) rfl
  have h18 : Residue 11 1201 18 727 := h9.sq (t:=114) rfl
  have h37 : Residue 11 1201 37 979 := h18.bit (t:=4840) rfl
  have h75 : Residue 11 1201 75 473 := h37.bit (t:=8778) rfl
  have h150 : Residue 11 1201 150 343 := h75.sq (t:=186) rfl
  have h300 : Residue 11 1201 300 1152 := h150.sq (t:=97) rfl
  have h600 : Residue 11 1201 600 1200 := h300.sq (t:=1104) rfl
  have h1200 : Residue 11 1201 1200 1 := h600.sq (t:=1199) rfl
  have f2 : Tests 11 1201 1200 2 := Tests.leaf primeTwo.arith (t:=600) rfl
    (h600.miss (by decide) (by decide) (by decide))
  have h3 : Residue 11 1201 3 130 := h1.bit (t:=1) rfl
  have h6 : Residue 11 1201 6 86 := h3.sq (t:=14) rfl
  have h12 : Residue 11 1201 12 190 := h6.sq (t:=6) rfl
  have h25 : Residue 11 1201 25 770 := h12.bit (t:=330) rfl
  have h50 : Residue 11 1201 50 807 := h25.sq (t:=493) rfl
  have h100 : Residue 11 1201 100 307 := h50.sq (t:=542) rfl
  have h200 : Residue 11 1201 200 571 := h100.sq (t:=78) rfl
  have h400 : Residue 11 1201 400 570 := h200.sq (t:=271) rfl
  have f3 : Tests 11 1201 1200 3 := Tests.leaf primeThree.arith (t:=400) rfl
    (h400.miss (by decide) (by decide) (by decide))
  have h7 : Residue 11 1201 7 946 := h3.bit (t:=154) rfl
  have h15 : Residue 11 1201 15 680 := h7.bit (t:=8196) rfl
  have h30 : Residue 11 1201 30 15 := h15.sq (t:=385) rfl
  have h60 : Residue 11 1201 60 225 := h30.sq (t:=0) rfl
  have h120 : Residue 11 1201 120 183 := h60.sq (t:=42) rfl
  have h240 : Residue 11 1201 240 1062 := h120.sq (t:=27) rfl
  have f5 : Tests 11 1201 1200 5 := Tests.leaf five_prime.arith (t:=240) rfl
    (h240.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1200 ((f2.pair (f2.pair f2)).pair ((f2.pair f3).pair (f5.pair f5)))

theorem prime_1201 : Prime 1201 := lucas (a:=11) (k:=1200) (by decide) rfl ord_11_1201_1200

theorem test_14_1201 : Case 16799 Allowed 1201 14 1 := by
  exact composite_q (nonprime (a:=3) (b:=5) (by decide) (by decide) rfl)

theorem node_14_1200_1 : Node 16799 130 Allowed 14 1200 1 :=
  leaf (major (b:=1) prime_1201 rfl test_14_1201)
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

theorem test_2_271 : Case 16799 Allowed 271 2 31 := by
  exact composite_q (nonprime (a:=3) (b:=21) (by decide) (by decide) rfl)

theorem node_2_8400_1 : Node 16799 130 Allowed 2 8400 1 :=
  leaf (split_factor (a:=271) (b:=31) (major (b:=31) prime_271 rfl test_2_271) (tiny (r:=31) (by decide) (by decide)))
theorem node_2_1200_7 : Node 16799 130 Allowed 2 1200 7 :=
  fork (r:=7) (m:=1) (a:=2) (b:=1200) Spectrum.Records.prime_7 node_14_1200_1 node_2_8400_1
theorem node_2_240_35 : Node 16799 130 Allowed 2 240 35 :=
  fork (r:=5) (m:=7) (a:=2) (b:=240) five_prime node_10_240_7 node_2_1200_7
theorem node_2_48_175 : Node 16799 130 Allowed 2 48 175 :=
  fork (r:=5) (m:=35) (a:=2) (b:=48) five_prime node_10_48_35 node_2_240_35
theorem node_2_16_525 : Node 16799 130 Allowed 2 16 525 :=
  fork (r:=3) (m:=175) (a:=2) (b:=16) primeThree node_6_16_175 node_2_48_175
theorem node_2_8_1050 : Node 16799 130 Allowed 2 8 1050 :=
  fork (r:=2) (m:=525) (a:=2) (b:=8) primeTwo node_4_8_525 node_2_16_525
theorem node_2_4_2100 : Node 16799 130 Allowed 2 4 2100 :=
  fork (r:=2) (m:=1050) (a:=2) (b:=4) primeTwo node_4_4_1050 node_2_8_1050
theorem node_2_2_4200 : Node 16799 130 Allowed 2 2 4200 :=
  fork (r:=2) (m:=2100) (a:=2) (b:=2) primeTwo node_4_2_2100 node_2_4_2100
theorem node_2_1_8400 : Node 16799 130 Allowed 2 1 8400 :=
  fork (r:=2) (m:=4200) (a:=2) (b:=1) primeTwo node_4_1_4200 node_2_2_4200
theorem node_525_32_1 : Node 16799 130 Allowed 525 32 1 :=
  prune (by decide) (by decide)
theorem node_75_224_1 : Node 16799 130 Allowed 75 224 1 :=
  leaf (split_factor (a:=45) (b:=5) (tiny (r:=45) (by decide) (by decide)) (tiny (r:=5) (by decide) (by decide)))
theorem node_75_32_7 : Node 16799 130 Allowed 75 32 7 :=
  fork (r:=7) (m:=1) (a:=75) (b:=32) Spectrum.Records.prime_7 node_525_32_1 node_75_224_1
theorem node_105_160_1 : Node 16799 130 Allowed 105 160 1 :=
  leaf (split_factor (a:=7) (b:=23) (tiny (r:=7) (by decide) (by decide)) (tiny (r:=23) (by decide) (by decide)))
theorem node_15_1120_1 : Node 16799 130 Allowed 15 1120 1 :=
  leaf (split_factor (a:=19) (b:=59) (tiny (r:=19) (by decide) (by decide)) (tiny (r:=59) (by decide) (by decide)))
theorem node_15_160_7 : Node 16799 130 Allowed 15 160 7 :=
  fork (r:=7) (m:=1) (a:=15) (b:=160) Spectrum.Records.prime_7 node_105_160_1 node_15_1120_1
theorem node_15_32_35 : Node 16799 130 Allowed 15 32 35 :=
  fork (r:=5) (m:=7) (a:=15) (b:=32) five_prime node_75_32_7 node_15_160_7
theorem node_21_800_1 : Node 16799 130 Allowed 21 800 1 :=
  leaf (split_factor (a:=9) (b:=89) (tiny (r:=9) (by decide) (by decide)) (tiny (r:=89) (by decide) (by decide)))
theorem ord_3_31_30 : Order 3 31 30 := by
  have h0 := Residue.one 3 31
  have h1 : Residue 3 31 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 31 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 31 7 17 := h3.bit (t:=70) rfl
  have h15 : Residue 3 31 15 30 := h7.bit (t:=27) rfl
  have h30 : Residue 3 31 30 1 := h15.sq (t:=29) rfl
  have f2 : Tests 3 31 30 2 := Tests.leaf primeTwo.arith (t:=15) rfl
    (h15.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 31 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 31 5 26 := h2.bit (t:=7) rfl
  have h10 : Residue 3 31 10 25 := h5.sq (t:=21) rfl
  have f3 : Tests 3 31 30 3 := Tests.leaf primeThree.arith (t:=10) rfl
    (h10.miss (by decide) (by decide) (by decide))
  have h6 : Residue 3 31 6 16 := h3.sq (t:=23) rfl
  have f5 : Tests 3 31 30 5 := Tests.leaf five_prime.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h30 (f2.pair (f3.pair f5))

theorem prime_31 : Prime 31 := lucas (a:=3) (k:=30) (by decide) rfl ord_3_31_30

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

theorem ord_2_1867_1866 : Order 2 1867 1866 := by
  have h0 := Residue.one 2 1867
  have h1 : Residue 2 1867 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 1867 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 1867 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 1867 14 1448 := h7.sq (t:=8) rfl
  have h29 : Residue 2 1867 29 126 := h14.bit (t:=2246) rfl
  have h58 : Residue 2 1867 58 940 := h29.sq (t:=8) rfl
  have h116 : Residue 2 1867 116 509 := h58.sq (t:=473) rfl
  have h233 : Residue 2 1867 233 1003 := h116.bit (t:=277) rfl
  have h466 : Residue 2 1867 466 1563 := h233.sq (t:=538) rfl
  have h933 : Residue 2 1867 933 1866 := h466.bit (t:=2616) rfl
  have h1866 : Residue 2 1867 1866 1 := h933.sq (t:=1865) rfl
  have f2 : Tests 2 1867 1866 2 := Tests.leaf primeTwo.arith (t:=933) rfl
    (h933.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 1867 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 1867 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 1867 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 1867 19 1528 := h9.bit (t:=280) rfl
  have h38 : Residue 2 1867 38 1034 := h19.sq (t:=1250) rfl
  have h77 : Residue 2 1867 77 597 := h38.bit (t:=1145) rfl
  have h155 : Residue 2 1867 155 1491 := h77.bit (t:=381) rfl
  have h311 : Residue 2 1867 311 835 := h155.bit (t:=2381) rfl
  have h622 : Residue 2 1867 622 834 := h311.sq (t:=373) rfl
  have f3 : Tests 2 1867 1866 3 := Tests.leaf primeThree.arith (t:=622) rfl
    (h622.miss (by decide) (by decide) (by decide))
  have h6 : Residue 2 1867 6 64 := h3.sq (t:=0) rfl
  have f311 : Tests 2 1867 1866 311 := Tests.leaf prime_311.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1866 (f2.pair (f3.pair f311))

theorem prime_1867 : Prime 1867 := lucas (a:=2) (k:=1866) (by decide) rfl ord_2_1867_1866

theorem test_3_1867 : Case 16799 Allowed 1867 3 3 := by
  exact composite_q (nonprime (a:=2) (b:=5) (by decide) (by decide) rfl)

theorem node_3_5600_1 : Node 16799 130 Allowed 3 5600 1 :=
  leaf (split_factor (a:=1867) (b:=3) (major (b:=3) prime_1867 rfl test_3_1867) (tiny (r:=3) (by decide) (by decide)))
theorem node_3_800_7 : Node 16799 130 Allowed 3 800 7 :=
  fork (r:=7) (m:=1) (a:=3) (b:=800) Spectrum.Records.prime_7 node_21_800_1 node_3_5600_1
theorem node_3_160_35 : Node 16799 130 Allowed 3 160 35 :=
  fork (r:=5) (m:=7) (a:=3) (b:=160) five_prime node_15_160_7 node_3_800_7
theorem node_3_32_175 : Node 16799 130 Allowed 3 32 175 :=
  fork (r:=5) (m:=35) (a:=3) (b:=32) five_prime node_15_32_35 node_3_160_35
theorem node_175_96_1 : Node 16799 130 Allowed 175 96 1 :=
  prune (by decide) (by decide)
theorem ord_5_673_672 : Order 5 673 672 := by
  have h0 := Residue.one 5 673
  have h1 : Residue 5 673 1 5 := h0.bit (t:=0) rfl
  have h2 : Residue 5 673 2 25 := h1.sq (t:=0) rfl
  have h5 : Residue 5 673 5 433 := h2.bit (t:=4) rfl
  have h10 : Residue 5 673 10 395 := h5.sq (t:=278) rfl
  have h21 : Residue 5 673 21 118 := h10.bit (t:=1159) rfl
  have h42 : Residue 5 673 42 464 := h21.sq (t:=20) rfl
  have h84 : Residue 5 673 84 609 := h42.sq (t:=319) rfl
  have h168 : Residue 5 673 168 58 := h84.sq (t:=551) rfl
  have h336 : Residue 5 673 336 672 := h168.sq (t:=4) rfl
  have h672 : Residue 5 673 672 1 := h336.sq (t:=671) rfl
  have f2 : Tests 5 673 672 2 := Tests.leaf primeTwo.arith (t:=336) rfl
    (h336.miss (by decide) (by decide) (by decide))
  have h3 : Residue 5 673 3 125 := h1.bit (t:=0) rfl
  have h7 : Residue 5 673 7 57 := h3.bit (t:=116) rfl
  have h14 : Residue 5 673 14 557 := h7.sq (t:=4) rfl
  have h28 : Residue 5 673 28 669 := h14.sq (t:=460) rfl
  have h56 : Residue 5 673 56 16 := h28.sq (t:=665) rfl
  have h112 : Residue 5 673 112 256 := h56.sq (t:=0) rfl
  have h224 : Residue 5 673 224 255 := h112.sq (t:=97) rfl
  have f3 : Tests 5 673 672 3 := Tests.leaf primeThree.arith (t:=224) rfl
    (h224.miss (by decide) (by decide) (by decide))
  have h6 : Residue 5 673 6 146 := h3.sq (t:=23) rfl
  have h12 : Residue 5 673 12 453 := h6.sq (t:=31) rfl
  have h24 : Residue 5 673 24 617 := h12.sq (t:=304) rfl
  have h48 : Residue 5 673 48 444 := h24.sq (t:=565) rfl
  have h96 : Residue 5 673 96 620 := h48.sq (t:=292) rfl
  have f7 : Tests 5 673 672 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=96) rfl
    (h96.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h672 ((f2.pair (f2.pair f2)).pair ((f2.pair f2).pair (f3.pair f7)))

theorem prime_673 : Prime 673 := lucas (a:=5) (k:=672) (by decide) rfl ord_5_673_672

theorem test_25_673 : Case 16799 Allowed 673 25 1 := by
  exact composite_q (nonprime (a:=2) (b:=13) (by decide) (by decide) rfl)

theorem node_25_672_1 : Node 16799 130 Allowed 25 672 1 :=
  leaf (major (b:=1) prime_673 rfl test_25_673)
theorem node_25_96_7 : Node 16799 130 Allowed 25 96 7 :=
  fork (r:=7) (m:=1) (a:=25) (b:=96) Spectrum.Records.prime_7 node_175_96_1 node_25_672_1
theorem node_35_480_1 : Node 16799 130 Allowed 35 480 1 :=
  leaf (split_factor (a:=13) (b:=37) (tiny (r:=13) (by decide) (by decide)) (tiny (r:=37) (by decide) (by decide)))
theorem ord_22_3361_3360 : Order 22 3361 3360 := by
  have h0 := Residue.one 22 3361
  have h1 : Residue 22 3361 1 22 := h0.bit (t:=0) rfl
  have h3 : Residue 22 3361 3 565 := h1.bit (t:=3) rfl
  have h6 : Residue 22 3361 6 3291 := h3.sq (t:=94) rfl
  have h13 : Residue 22 3361 13 248 := h6.bit (t:=70894) rfl
  have h26 : Residue 22 3361 26 1006 := h13.sq (t:=18) rfl
  have h52 : Residue 22 3361 52 375 := h26.sq (t:=301) rfl
  have h105 : Residue 22 3361 105 1630 := h52.bit (t:=920) rfl
  have h210 : Residue 22 3361 210 1710 := h105.sq (t:=790) rfl
  have h420 : Residue 22 3361 420 30 := h210.sq (t:=870) rfl
  have h840 : Residue 22 3361 840 900 := h420.sq (t:=0) rfl
  have h1680 : Residue 22 3361 1680 3360 := h840.sq (t:=240) rfl
  have h3360 : Residue 22 3361 3360 1 := h1680.sq (t:=3359) rfl
  have f2 : Tests 22 3361 3360 2 := Tests.leaf primeTwo.arith (t:=1680) rfl
    (h1680.miss (by decide) (by decide) (by decide))
  have h2 : Residue 22 3361 2 484 := h1.sq (t:=0) rfl
  have h4 : Residue 22 3361 4 2347 := h2.sq (t:=69) rfl
  have h8 : Residue 22 3361 8 3091 := h4.sq (t:=1638) rfl
  have h17 : Residue 22 3361 17 603 := h8.bit (t:=62539) rfl
  have h35 : Residue 22 3361 35 218 := h17.bit (t:=2380) rfl
  have h70 : Residue 22 3361 70 470 := h35.sq (t:=14) rfl
  have h140 : Residue 22 3361 140 2435 := h70.sq (t:=65) rfl
  have h280 : Residue 22 3361 280 421 := h140.sq (t:=1764) rfl
  have h560 : Residue 22 3361 560 2469 := h280.sq (t:=52) rfl
  have h1120 : Residue 22 3361 1120 2468 := h560.sq (t:=1813) rfl
  have f3 : Tests 22 3361 3360 3 := Tests.leaf primeThree.arith (t:=1120) rfl
    (h1120.miss (by decide) (by decide) (by decide))
  have h5 : Residue 22 3361 5 1219 := h2.bit (t:=1533) rfl
  have h10 : Residue 22 3361 10 399 := h5.sq (t:=442) rfl
  have h21 : Residue 22 3361 21 260 := h10.bit (t:=1042) rfl
  have h42 : Residue 22 3361 42 380 := h21.sq (t:=20) rfl
  have h84 : Residue 22 3361 84 3238 := h42.sq (t:=42) rfl
  have h168 : Residue 22 3361 168 1685 := h84.sq (t:=3119) rfl
  have h336 : Residue 22 3361 336 2541 := h168.sq (t:=844) rfl
  have h672 : Residue 22 3361 672 200 := h336.sq (t:=1921) rfl
  have f5 : Tests 22 3361 3360 5 := Tests.leaf five_prime.arith (t:=672) rfl
    (h672.miss (by decide) (by decide) (by decide))
  have h7 : Residue 22 3361 7 1821 := h3.bit (t:=2089) rfl
  have h15 : Residue 22 3361 15 2397 := h7.bit (t:=21705) rfl
  have h30 : Residue 22 3361 30 1660 := h15.sq (t:=1709) rfl
  have h60 : Residue 22 3361 60 2941 := h30.sq (t:=819) rfl
  have h120 : Residue 22 3361 120 1628 := h60.sq (t:=2573) rfl
  have h240 : Residue 22 3361 240 1916 := h120.sq (t:=788) rfl
  have h480 : Residue 22 3361 480 844 := h240.sq (t:=1092) rfl
  have f7 : Tests 22 3361 3360 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=480) rfl
    (h480.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h3360 (((f2.pair f2).pair (f2.pair f2)).pair ((f2.pair f3).pair (f5.pair f7)))

theorem prime_3361 : Prime 3361 := lucas (a:=22) (k:=3360) (by decide) rfl ord_22_3361_3360

theorem test_5_3361 : Case 16799 Allowed 3361 5 1 := by
  exact composite_q (nonprime (a:=2) (b:=3) (by decide) (by decide) rfl)

theorem node_5_3360_1 : Node 16799 130 Allowed 5 3360 1 :=
  leaf (major (b:=1) prime_3361 rfl test_5_3361)
theorem node_5_480_7 : Node 16799 130 Allowed 5 480 7 :=
  fork (r:=7) (m:=1) (a:=5) (b:=480) Spectrum.Records.prime_7 node_35_480_1 node_5_3360_1
theorem node_5_96_35 : Node 16799 130 Allowed 5 96 35 :=
  fork (r:=5) (m:=7) (a:=5) (b:=96) five_prime node_25_96_7 node_5_480_7
theorem node_7_2400_1 : Node 16799 130 Allowed 7 2400 1 :=
  leaf (split_factor (a:=49) (b:=49) (tiny (r:=49) (by decide) (by decide)) (tiny (r:=49) (by decide) (by decide)))
theorem ord_2_317_316 : Order 2 317 316 := by
  have h0 := Residue.one 2 317
  have h1 : Residue 2 317 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 317 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 317 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 317 9 195 := h4.bit (t:=1) rfl
  have h19 : Residue 2 317 19 287 := h9.bit (t:=239) rfl
  have h39 : Residue 2 317 39 215 := h19.bit (t:=519) rfl
  have h79 : Residue 2 317 79 203 := h39.bit (t:=291) rfl
  have h158 : Residue 2 317 158 316 := h79.sq (t:=129) rfl
  have h316 : Residue 2 317 316 1 := h158.sq (t:=315) rfl
  have f2 : Tests 2 317 316 2 := Tests.leaf primeTwo.arith (t:=158) rfl
    (h158.miss (by decide) (by decide) (by decide))
  have f79 : Tests 2 317 316 79 := Tests.leaf Spectrum.Records.prime_79.arith (t:=4) rfl
    (h4.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h316 (f2.pair (f2.pair f79))

theorem prime_317 : Prime 317 := lucas (a:=2) (k:=316) (by decide) rfl ord_2_317_316

theorem test_1_317 : Case 16799 Allowed 317 1 53 := by
  exact composite_q (nonprime (a:=2) (b:=27) (by decide) (by decide) rfl)

theorem node_1_16800_1 : Node 16799 130 Allowed 1 16800 1 :=
  leaf (split_factor (a:=317) (b:=53) (major (b:=53) prime_317 rfl test_1_317) (tiny (r:=53) (by decide) (by decide)))
theorem node_1_2400_7 : Node 16799 130 Allowed 1 2400 7 :=
  fork (r:=7) (m:=1) (a:=1) (b:=2400) Spectrum.Records.prime_7 node_7_2400_1 node_1_16800_1
theorem node_1_480_35 : Node 16799 130 Allowed 1 480 35 :=
  fork (r:=5) (m:=7) (a:=1) (b:=480) five_prime node_5_480_7 node_1_2400_7
theorem node_1_96_175 : Node 16799 130 Allowed 1 96 175 :=
  fork (r:=5) (m:=35) (a:=1) (b:=96) five_prime node_5_96_35 node_1_480_35
theorem node_1_32_525 : Node 16799 130 Allowed 1 32 525 :=
  fork (r:=3) (m:=175) (a:=1) (b:=32) primeThree node_3_32_175 node_1_96_175
theorem node_1_16_1050 : Node 16799 130 Allowed 1 16 1050 :=
  fork (r:=2) (m:=525) (a:=1) (b:=16) primeTwo node_2_16_525 node_1_32_525
theorem node_1_8_2100 : Node 16799 130 Allowed 1 8 2100 :=
  fork (r:=2) (m:=1050) (a:=1) (b:=8) primeTwo node_2_8_1050 node_1_16_1050
theorem node_1_4_4200 : Node 16799 130 Allowed 1 4 4200 :=
  fork (r:=2) (m:=2100) (a:=1) (b:=4) primeTwo node_2_4_2100 node_1_8_2100
theorem node_1_2_8400 : Node 16799 130 Allowed 1 2 8400 :=
  fork (r:=2) (m:=4200) (a:=1) (b:=2) primeTwo node_2_2_4200 node_1_4_4200
theorem node_1_1_16800 : Node 16799 130 Allowed 1 1 16800 :=
  fork (r:=2) (m:=8400) (a:=1) (b:=1) primeTwo node_2_1_8400 node_1_2_8400

theorem cover : ∀ n, Preimage 16799 n → Allowed n :=
  finish (c:=129) (a:=129) node_1_1_16800 (by decide) (fun hp => False.elim ((nonprime (a:=53) (b:=317) (by decide) (by decide) rfl) hp)) (by decide) (by decide)
theorem exact : Arithmetic.Size (Preimage 16799) 4 :=
  ⟨pack_out collision4 (fun _ h => h),fun {k} s => covered (f:=key) cover k (pack_in s (fun _ h => h))⟩
end Spectrum.Records.Small
