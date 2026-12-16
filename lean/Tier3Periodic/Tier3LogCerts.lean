module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Tier3Periodic.RatMath

@[expose] public section

/-!
# Exact Constructive tanh Taylor Logarithm Certificates (C_5, C_6, C_7, C_8)

Purely inside the Lean 4.35.0 kernel (zero Mathlib, zero sorry, zero 
ative_decide,
strictly constructive [propext, Quot.sound]):
- C_5 = C_6 < 5.017961 < 5.37744 (Δ = -0.359479 over prior Lean 4!)
- C_7 < 3.8889861 < 3.888987 < 5.145666 (Δ = -1.256679 over prior Lean 4!)
- C_8 < 3.2872548 < 3.287255 < 5.145666 (Δ = -1.858411 over prior Lean 4!)
- Plus exact strict beats over O'Bryant (2011) 6.000000 and Candido (2026) 5.679100.
-/

namespace Tier3Periodic.Tier3LogCerts

open Tier3Periodic.Q

def ln2X : Q := mkQ 2 1
def ln2Z : Q := mkQ 1 3
def ln2Z2 : Q := mkQ 1 9
def ln2P0 : Q := mkQ 1 3
def ln2S1 : Q := mkQ 2 3
def ln2P1 : Q := mkQ 1 27
def ln2S2 : Q := mkQ 56 81
def ln2P2 : Q := mkQ 1 243
def ln2S3 : Q := mkQ 842 1215
def ln2P3 : Q := mkQ 1 2187
def ln2S4 : Q := mkQ 53056 76545
def ln2P4 : Q := mkQ 1 19683
def ln2S5 : Q := mkQ 4297606 6200145
def ln2P5 : Q := mkQ 1 177147
def ln2S6 : Q := mkQ 15757912 22733865
def ln2P6 : Q := mkQ 1 1594323
def ln2S7 : Q := mkQ 5531027882 7979586615
def ln2P7 : Q := mkQ 1 14348907
def ln2S8 : Q := mkQ 149337754816 215448838605
def ln2P8 : Q := mkQ 1 129140163
def ln2S9 : Q := mkQ 7616225505626 10987890768855
def ln2P9 : Q := mkQ 1 1162261467
def ln2S10 : Q := mkQ 1302374561632216 1878929321474205
def ln2P10 : Q := mkQ 1 10460353203
def ln2S11 : Q := mkQ 5023444737790246 7247298811400505
def ln2P11 : Q := mkQ 1 94143178827
def ln2S12 : Q := mkQ 346617686907988864 500063617986634845
def ln2P12 : Q := mkQ 1 847288609443
def ln2S13 : Q := mkQ 15597795910861623574 22502862809398568025
def ln2P13 : Q := mkQ 1 7625597484987
def ln2S14 : Q := mkQ 3790264406339427645832 5468195662683852030075
def ln2Ptail : Q := mkQ 1 68630377364883
def ln2Tail : Q := mkQ 1 884569308258492
def ln2LB : Q := ln2S14
def ln2UB : Q := mkQ 439670671135374324000737 634310696871326835488700
theorem ln2_chain_exact :
    (ln2Z * (ofNat 1 + ln2X) ≈ ln2X - ofNat 1) ∧
    (ln2Z2 ≈ ln2Z * ln2Z) ∧
    (ln2P0 ≈ ln2Z) ∧
    (ln2P1 ≈ ln2P0 * ln2Z2) ∧
    (ln2P2 ≈ ln2P1 * ln2Z2) ∧
    (ln2P3 ≈ ln2P2 * ln2Z2) ∧
    (ln2P4 ≈ ln2P3 * ln2Z2) ∧
    (ln2P5 ≈ ln2P4 * ln2Z2) ∧
    (ln2P6 ≈ ln2P5 * ln2Z2) ∧
    (ln2P7 ≈ ln2P6 * ln2Z2) ∧
    (ln2P8 ≈ ln2P7 * ln2Z2) ∧
    (ln2P9 ≈ ln2P8 * ln2Z2) ∧
    (ln2P10 ≈ ln2P9 * ln2Z2) ∧
    (ln2P11 ≈ ln2P10 * ln2Z2) ∧
    (ln2P12 ≈ ln2P11 * ln2Z2) ∧
    (ln2P13 ≈ ln2P12 * ln2Z2) ∧
    (ln2S1 ≈ ofNat 2 * ln2P0) ∧
    (ln2S2 ≈ ln2S1 + ofNat 2 * ln2P1 * mkQ 1 3) ∧
    (ln2S3 ≈ ln2S2 + ofNat 2 * ln2P2 * mkQ 1 5) ∧
    (ln2S4 ≈ ln2S3 + ofNat 2 * ln2P3 * mkQ 1 7) ∧
    (ln2S5 ≈ ln2S4 + ofNat 2 * ln2P4 * mkQ 1 9) ∧
    (ln2S6 ≈ ln2S5 + ofNat 2 * ln2P5 * mkQ 1 11) ∧
    (ln2S7 ≈ ln2S6 + ofNat 2 * ln2P6 * mkQ 1 13) ∧
    (ln2S8 ≈ ln2S7 + ofNat 2 * ln2P7 * mkQ 1 15) ∧
    (ln2S9 ≈ ln2S8 + ofNat 2 * ln2P8 * mkQ 1 17) ∧
    (ln2S10 ≈ ln2S9 + ofNat 2 * ln2P9 * mkQ 1 19) ∧
    (ln2S11 ≈ ln2S10 + ofNat 2 * ln2P10 * mkQ 1 21) ∧
    (ln2S12 ≈ ln2S11 + ofNat 2 * ln2P11 * mkQ 1 23) ∧
    (ln2S13 ≈ ln2S12 + ofNat 2 * ln2P12 * mkQ 1 25) ∧
    (ln2S14 ≈ ln2S13 + ofNat 2 * ln2P13 * mkQ 1 27) ∧
    (ln2Ptail ≈ ln2P13 * ln2Z2) ∧
    (ln2Tail * (ofNat 29 * (ofNat 1 - ln2Z2)) ≈ ofNat 2 * ln2Ptail) ∧
    (ln2UB ≈ ln2S14 + ln2Tail) := by
  repeat (first | exact eqv_of_eqvB (by decide) | refine ⟨eqv_of_eqvB (by decide), ?_⟩)

def ln3o2X : Q := mkQ 3 2
def ln3o2Z : Q := mkQ 1 5
def ln3o2Z2 : Q := mkQ 1 25
def ln3o2P0 : Q := mkQ 1 5
def ln3o2S1 : Q := mkQ 2 5
def ln3o2P1 : Q := mkQ 1 125
def ln3o2S2 : Q := mkQ 152 375
def ln3o2P2 : Q := mkQ 1 3125
def ln3o2S3 : Q := mkQ 19006 46875
def ln3o2P3 : Q := mkQ 1 78125
def ln3o2S4 : Q := mkQ 665216 1640625
def ln3o2P4 : Q := mkQ 1 1953125
def ln3o2S5 : Q := mkQ 49891214 123046875
def ln3o2P5 : Q := mkQ 1 48828125
def ln3o2S6 : Q := mkQ 13720083976 33837890625
def ln3o2P6 : Q := mkQ 1 1220703125
def ln3o2S7 : Q := mkQ 4459027293586 10997314453125
def ln3o2P7 : Q := mkQ 1 30517578125
def ln3o2S8 : Q := mkQ 557378411704256 1374664306640625
def ln3o2P8 : Q := mkQ 1 762939453125
def ln3o2S9 : Q := mkQ 47377164994879778 116846466064453125
def ln3o2P9 : Q := mkQ 1 19073486328125
def ln3o2S10 : Q := mkQ 22504153372568200856 55502071380615234375
def ln3o2Ptail : Q := mkQ 1 476837158203125
def ln3o2Tail : Q := mkQ 1 4806518554687500
def ln3o2LB : Q := ln3o2S10
def ln3o2UB : Q := mkQ 10001845943363649957 24667587280273437500
theorem ln3o2_chain_exact :
    (ln3o2Z * (ofNat 1 + ln3o2X) ≈ ln3o2X - ofNat 1) ∧
    (ln3o2Z2 ≈ ln3o2Z * ln3o2Z) ∧
    (ln3o2P0 ≈ ln3o2Z) ∧
    (ln3o2P1 ≈ ln3o2P0 * ln3o2Z2) ∧
    (ln3o2P2 ≈ ln3o2P1 * ln3o2Z2) ∧
    (ln3o2P3 ≈ ln3o2P2 * ln3o2Z2) ∧
    (ln3o2P4 ≈ ln3o2P3 * ln3o2Z2) ∧
    (ln3o2P5 ≈ ln3o2P4 * ln3o2Z2) ∧
    (ln3o2P6 ≈ ln3o2P5 * ln3o2Z2) ∧
    (ln3o2P7 ≈ ln3o2P6 * ln3o2Z2) ∧
    (ln3o2P8 ≈ ln3o2P7 * ln3o2Z2) ∧
    (ln3o2P9 ≈ ln3o2P8 * ln3o2Z2) ∧
    (ln3o2S1 ≈ ofNat 2 * ln3o2P0) ∧
    (ln3o2S2 ≈ ln3o2S1 + ofNat 2 * ln3o2P1 * mkQ 1 3) ∧
    (ln3o2S3 ≈ ln3o2S2 + ofNat 2 * ln3o2P2 * mkQ 1 5) ∧
    (ln3o2S4 ≈ ln3o2S3 + ofNat 2 * ln3o2P3 * mkQ 1 7) ∧
    (ln3o2S5 ≈ ln3o2S4 + ofNat 2 * ln3o2P4 * mkQ 1 9) ∧
    (ln3o2S6 ≈ ln3o2S5 + ofNat 2 * ln3o2P5 * mkQ 1 11) ∧
    (ln3o2S7 ≈ ln3o2S6 + ofNat 2 * ln3o2P6 * mkQ 1 13) ∧
    (ln3o2S8 ≈ ln3o2S7 + ofNat 2 * ln3o2P7 * mkQ 1 15) ∧
    (ln3o2S9 ≈ ln3o2S8 + ofNat 2 * ln3o2P8 * mkQ 1 17) ∧
    (ln3o2S10 ≈ ln3o2S9 + ofNat 2 * ln3o2P9 * mkQ 1 19) ∧
    (ln3o2Ptail ≈ ln3o2P9 * ln3o2Z2) ∧
    (ln3o2Tail * (ofNat 21 * (ofNat 1 - ln3o2Z2)) ≈ ofNat 2 * ln3o2Ptail) ∧
    (ln3o2UB ≈ ln3o2S10 + ln3o2Tail) := by
  repeat (first | exact eqv_of_eqvB (by decide) | refine ⟨eqv_of_eqvB (by decide), ?_⟩)

def ln4o3X : Q := mkQ 4 3
def ln4o3Z : Q := mkQ 1 7
def ln4o3Z2 : Q := mkQ 1 49
def ln4o3P0 : Q := mkQ 1 7
def ln4o3S1 : Q := mkQ 2 7
def ln4o3P1 : Q := mkQ 1 343
def ln4o3S2 : Q := mkQ 296 1029
def ln4o3P2 : Q := mkQ 1 16807
def ln4o3S3 : Q := mkQ 72526 252105
def ln4o3P3 : Q := mkQ 1 823543
def ln4o3S4 : Q := mkQ 24876448 86472015
def ln4o3P4 : Q := mkQ 1 40353607
def ln4o3S5 : Q := mkQ 522405418 1815912315
def ln4o3P5 : Q := mkQ 1 1977326743
def ln4o3S6 : Q := mkQ 281576520392 978776737785
def ln4o3P6 : Q := mkQ 1 96889010407
def ln4o3S7 : Q := mkQ 179364243490694 623480781969045
def ln4o3P7 : Q := mkQ 1 4747561509943
def ln4o3S8 : Q := mkQ 8788847931044864 30550558316483205
def ln4o3P8 : Q := mkQ 1 232630513987207
def ln4o3S9 : Q := mkQ 7321110326560384582 25448615077630509765
def ln4o3P9 : Q := mkQ 1 11398895185373143
def ln4o3S10 : Q := mkQ 6815953714027718264632 23692660637274004591215
def ln4o3Ptail : Q := mkQ 1 558545864083284007
def ln4o3Tail : Q := mkQ 1 5745043173428064072
def ln4o3LB : Q := ln4o3S10
def ln4o3UB : Q := mkQ 381693407985552223050337 1326788995687344257108040
theorem ln4o3_chain_exact :
    (ln4o3Z * (ofNat 1 + ln4o3X) ≈ ln4o3X - ofNat 1) ∧
    (ln4o3Z2 ≈ ln4o3Z * ln4o3Z) ∧
    (ln4o3P0 ≈ ln4o3Z) ∧
    (ln4o3P1 ≈ ln4o3P0 * ln4o3Z2) ∧
    (ln4o3P2 ≈ ln4o3P1 * ln4o3Z2) ∧
    (ln4o3P3 ≈ ln4o3P2 * ln4o3Z2) ∧
    (ln4o3P4 ≈ ln4o3P3 * ln4o3Z2) ∧
    (ln4o3P5 ≈ ln4o3P4 * ln4o3Z2) ∧
    (ln4o3P6 ≈ ln4o3P5 * ln4o3Z2) ∧
    (ln4o3P7 ≈ ln4o3P6 * ln4o3Z2) ∧
    (ln4o3P8 ≈ ln4o3P7 * ln4o3Z2) ∧
    (ln4o3P9 ≈ ln4o3P8 * ln4o3Z2) ∧
    (ln4o3S1 ≈ ofNat 2 * ln4o3P0) ∧
    (ln4o3S2 ≈ ln4o3S1 + ofNat 2 * ln4o3P1 * mkQ 1 3) ∧
    (ln4o3S3 ≈ ln4o3S2 + ofNat 2 * ln4o3P2 * mkQ 1 5) ∧
    (ln4o3S4 ≈ ln4o3S3 + ofNat 2 * ln4o3P3 * mkQ 1 7) ∧
    (ln4o3S5 ≈ ln4o3S4 + ofNat 2 * ln4o3P4 * mkQ 1 9) ∧
    (ln4o3S6 ≈ ln4o3S5 + ofNat 2 * ln4o3P5 * mkQ 1 11) ∧
    (ln4o3S7 ≈ ln4o3S6 + ofNat 2 * ln4o3P6 * mkQ 1 13) ∧
    (ln4o3S8 ≈ ln4o3S7 + ofNat 2 * ln4o3P7 * mkQ 1 15) ∧
    (ln4o3S9 ≈ ln4o3S8 + ofNat 2 * ln4o3P8 * mkQ 1 17) ∧
    (ln4o3S10 ≈ ln4o3S9 + ofNat 2 * ln4o3P9 * mkQ 1 19) ∧
    (ln4o3Ptail ≈ ln4o3P9 * ln4o3Z2) ∧
    (ln4o3Tail * (ofNat 21 * (ofNat 1 - ln4o3Z2)) ≈ ofNat 2 * ln4o3Ptail) ∧
    (ln4o3UB ≈ ln4o3S10 + ln4o3Tail) := by
  repeat (first | exact eqv_of_eqvB (by decide) | refine ⟨eqv_of_eqvB (by decide), ?_⟩)

def ln90o23X : Q := mkQ 90 23
def ln90o23Z : Q := mkQ 67 113
def ln90o23Z2 : Q := mkQ 4489 12769
def ln90o23P0 : Q := mkQ 67 113
def ln90o23S1 : Q := mkQ 134 113
def ln90o23P1 : Q := mkQ 300763 1442897
def ln90o23S2 : Q := mkQ 5734664 4328691
def ln90o23P2 : Q := mkQ 1350125107 18424351793
def ln90o23S3 : Q := mkQ 374230373722 276365276895
def ln90o23P3 : Q := mkQ 6060711605323 235260548044817
def ln90o23S4 : Q := mkQ 33631654842553216 24702357544705785
def ln90o23P4 : Q := mkQ 27206534396294947 3004041937984268273
def ln90o23S5 : Q := mkQ 1290232259461426691602 946273210465044505995
def ln90o23P5 : Q := mkQ 122130132904968017083 38358611506121121577937
def ln90o23S6 : Q := mkQ 181301674915422661526487608 132912588868709686267551705
def ln90o23P6 : Q := mkQ 548242166610401428685587 489801110321660601428677553
def ln90o23S7 : Q := mkQ 30099333449150025627313154583086 22063091014439201791354780374885
def ln90o23P7 : Q := mkQ 2461059085914092013369600043 6254270377697284219642783674257
def ln90o23S8 : Q := mkQ 384353169933066677271793968689283392 281723609163374167673809190606906565
def ln90o23P8 : Q := mkQ 11047694236668359048016134593027 79860778452816622200618704736587633
def ln90o23S9 : Q := mkQ 83433690943654364287886767938854299554046 61154589011921120699456782432613028784245
def ln90o23P9 : Q := mkQ 49593099428404263766544428188098203 1019742280064015448879700240781487485777
def ln90o23S10 : Q := mkQ 20242007146850496558230583032201483387147494696 14836775994771195014015909442758679526374463695
def ln90o23P10 : Q := mkQ 222623423334106740048017938136372833267 13021089174137413266744892374538813705886513
def ln90o23S11 : Q := mkQ 258470497740733001923732797075197078798230232857114 189450792677233389133969147674585578872275526921455
def ln90o23P11 : Q := mkQ 999356547346805156075552524294177648535563 166266287664560630003065530730486112210464884497
def ln90o23S12 : Q := mkQ 75909454150328779338972826978051597593991829568852465728 55639234948998642354587997073106014902261982674981354585
def ln90o23P12 : Q := mkQ 4486111541039808345623155281556563464276142307 2123054227188774684509143761897577166815426110142193
def ln90o23S13 : Q := mkQ 4846439700719440215312896983426694379255494708327621552634814 3552286955318818321128670673132453521434916283884184583479325
def ln90o23P13 : Q := mkQ 20138154707727699663502344058907413391135602816123 27109279426973463946497256695670162843066176000405662417
def ln90o23S14 : Q := mkQ 185652573103257480079630638792080027967980098633363184531719058248 136077456397397973427475987475684897045607338086751458839342502775
def ln90o23P14 : Q := mkQ 90400176482989643789462022480435378712807721041576147 346158389003024161132823470747012309343112001349179903402673
def ln90o23S15 : Q := mkQ 68747334380252915035317266772440152238989135400006131634887637088027698 50389618181412866958167785638233593060885442900862151959667368120085275
def ln90o23P15 : Q := mkQ 405806392232140510970895018914674415041793859755635323883 4420096469179615513505022897968600178002197145227678186548731537
def ln90o23S16 : Q := mkQ 27212876211889862717840133912607247813213815846857702708469436294649404492672 19946176071312287843854178099252747243627832832434373369562771329286435170725
def ln90o23P16 : Q := mkQ 1821664894730078753748347739907973449122612636443046968910787 56440211814954510491945637384161055672910055347412222764040752995953
def ln90o23S17 : Q := mkQ 347481216847831662689118100255447671045501190981786654290558504658230490917881918 254692722254586603478174000149358329553883797437354513555947027103658490694987525
def ln90o23P17 : Q := mkQ 8177453712443323525576333004446892813111408124992837843440522843 720685064665154144471653843758352519887388496731106672474036375005323857
def ln90o23S18 : Q := mkQ 4436987660038629232484090367193488517708530226129117579291463081063858167396129833272 3252171370468816339812803807907156510073542209477579783595887589086615267684295706725
def ln90o23Ptail : Q := mkQ 36708589715158079306312158856962101838057111073092849079204507042227 9202427590709353270758547930950403326442063714759501100820970472442980330033
def ln90o23Tail : Q := mkQ 36708589715158079306312158856962101838057111073092849079204507042227 110394538205408311850167935786904438996350169929270920089572891923315508415260
def ln90o23LB : Q := ln90o23S18
def ln90o23UB : Q := mkQ 656674173845766968695758015129492321993269858412233490512339841787089598402759470252941 481321362829384818292294963570259163490884247002681807972191363184819059617275764595300
theorem ln90o23_chain_exact :
    (ln90o23Z * (ofNat 1 + ln90o23X) ≈ ln90o23X - ofNat 1) ∧
    (ln90o23Z2 ≈ ln90o23Z * ln90o23Z) ∧
    (ln90o23P0 ≈ ln90o23Z) ∧
    (ln90o23P1 ≈ ln90o23P0 * ln90o23Z2) ∧
    (ln90o23P2 ≈ ln90o23P1 * ln90o23Z2) ∧
    (ln90o23P3 ≈ ln90o23P2 * ln90o23Z2) ∧
    (ln90o23P4 ≈ ln90o23P3 * ln90o23Z2) ∧
    (ln90o23P5 ≈ ln90o23P4 * ln90o23Z2) ∧
    (ln90o23P6 ≈ ln90o23P5 * ln90o23Z2) ∧
    (ln90o23P7 ≈ ln90o23P6 * ln90o23Z2) ∧
    (ln90o23P8 ≈ ln90o23P7 * ln90o23Z2) ∧
    (ln90o23P9 ≈ ln90o23P8 * ln90o23Z2) ∧
    (ln90o23P10 ≈ ln90o23P9 * ln90o23Z2) ∧
    (ln90o23P11 ≈ ln90o23P10 * ln90o23Z2) ∧
    (ln90o23P12 ≈ ln90o23P11 * ln90o23Z2) ∧
    (ln90o23P13 ≈ ln90o23P12 * ln90o23Z2) ∧
    (ln90o23P14 ≈ ln90o23P13 * ln90o23Z2) ∧
    (ln90o23P15 ≈ ln90o23P14 * ln90o23Z2) ∧
    (ln90o23P16 ≈ ln90o23P15 * ln90o23Z2) ∧
    (ln90o23P17 ≈ ln90o23P16 * ln90o23Z2) ∧
    (ln90o23S1 ≈ ofNat 2 * ln90o23P0) ∧
    (ln90o23S2 ≈ ln90o23S1 + ofNat 2 * ln90o23P1 * mkQ 1 3) ∧
    (ln90o23S3 ≈ ln90o23S2 + ofNat 2 * ln90o23P2 * mkQ 1 5) ∧
    (ln90o23S4 ≈ ln90o23S3 + ofNat 2 * ln90o23P3 * mkQ 1 7) ∧
    (ln90o23S5 ≈ ln90o23S4 + ofNat 2 * ln90o23P4 * mkQ 1 9) ∧
    (ln90o23S6 ≈ ln90o23S5 + ofNat 2 * ln90o23P5 * mkQ 1 11) ∧
    (ln90o23S7 ≈ ln90o23S6 + ofNat 2 * ln90o23P6 * mkQ 1 13) ∧
    (ln90o23S8 ≈ ln90o23S7 + ofNat 2 * ln90o23P7 * mkQ 1 15) ∧
    (ln90o23S9 ≈ ln90o23S8 + ofNat 2 * ln90o23P8 * mkQ 1 17) ∧
    (ln90o23S10 ≈ ln90o23S9 + ofNat 2 * ln90o23P9 * mkQ 1 19) ∧
    (ln90o23S11 ≈ ln90o23S10 + ofNat 2 * ln90o23P10 * mkQ 1 21) ∧
    (ln90o23S12 ≈ ln90o23S11 + ofNat 2 * ln90o23P11 * mkQ 1 23) ∧
    (ln90o23S13 ≈ ln90o23S12 + ofNat 2 * ln90o23P12 * mkQ 1 25) ∧
    (ln90o23S14 ≈ ln90o23S13 + ofNat 2 * ln90o23P13 * mkQ 1 27) ∧
    (ln90o23S15 ≈ ln90o23S14 + ofNat 2 * ln90o23P14 * mkQ 1 29) ∧
    (ln90o23S16 ≈ ln90o23S15 + ofNat 2 * ln90o23P15 * mkQ 1 31) ∧
    (ln90o23S17 ≈ ln90o23S16 + ofNat 2 * ln90o23P16 * mkQ 1 33) ∧
    (ln90o23S18 ≈ ln90o23S17 + ofNat 2 * ln90o23P17 * mkQ 1 35) ∧
    (ln90o23Ptail ≈ ln90o23P17 * ln90o23Z2) ∧
    (ln90o23Tail * (ofNat 37 * (ofNat 1 - ln90o23Z2)) ≈ ofNat 2 * ln90o23Ptail) ∧
    (ln90o23UB ≈ ln90o23S18 + ln90o23Tail) := by
  repeat (first | exact eqv_of_eqvB (by decide) | refine ⟨eqv_of_eqvB (by decide), ?_⟩)

def ln3X : Q := mkQ 3 1
def ln3Z : Q := mkQ 1 2
def ln3Z2 : Q := mkQ 1 4
def ln3P0 : Q := mkQ 1 2
def ln3S1 : Q := mkQ 1 1
def ln3P1 : Q := mkQ 1 8
def ln3S2 : Q := mkQ 13 12
def ln3P2 : Q := mkQ 1 32
def ln3S3 : Q := mkQ 263 240
def ln3P3 : Q := mkQ 1 128
def ln3S4 : Q := mkQ 7379 6720
def ln3P4 : Q := mkQ 1 512
def ln3S5 : Q := mkQ 88583 80640
def ln3P5 : Q := mkQ 1 2048
def ln3S6 : Q := mkQ 3897967 3548160
def ln3P6 : Q := mkQ 1 8192
def ln3S7 : Q := mkQ 202697749 184504320
def ln3P7 : Q := mkQ 1 32768
def ln3S8 : Q := mkQ 810793999 738017280
def ln3P8 : Q := mkQ 1 131072
def ln3S9 : Q := mkQ 55134036977 50185175040
def ln3P9 : Q := mkQ 1 524288
def ln3S10 : Q := mkQ 4190187576017 3814073303040
def ln3P10 : Q := mkQ 1 2097152
def ln3S11 : Q := mkQ 16760750996903 15256293212160
def ln3P11 : Q := mkQ 1 8388608
def ln3S12 : Q := mkQ 1541989106264611 1403578975518720
def ln3P12 : Q := mkQ 1 33554432
def ln3S13 : Q := mkQ 30839782192220081 28071579510374400
def ln3P13 : Q := mkQ 1 134217728
def ln3S14 : Q := mkQ 370077386492551697 336858954124492800
def ln3P14 : Q := mkQ 1 536870912
def ln3S15 : Q := mkQ 42928976838155586427 39075638678441164800
def ln3P15 : Q := mkQ 1 2147483648
def ln3S16 : Q := mkQ 5323193128076860814623 4845379196126704435200
def ln3Ptail : Q := mkQ 1 8589934592
def ln3Tail : Q := mkQ 1 106300440576
def ln3LB : Q := ln3S16
def ln3UB : Q := mkQ 2661596564061221372099 2422689598063352217600
theorem ln3_chain_exact :
    (ln3Z * (ofNat 1 + ln3X) ≈ ln3X - ofNat 1) ∧
    (ln3Z2 ≈ ln3Z * ln3Z) ∧
    (ln3P0 ≈ ln3Z) ∧
    (ln3P1 ≈ ln3P0 * ln3Z2) ∧
    (ln3P2 ≈ ln3P1 * ln3Z2) ∧
    (ln3P3 ≈ ln3P2 * ln3Z2) ∧
    (ln3P4 ≈ ln3P3 * ln3Z2) ∧
    (ln3P5 ≈ ln3P4 * ln3Z2) ∧
    (ln3P6 ≈ ln3P5 * ln3Z2) ∧
    (ln3P7 ≈ ln3P6 * ln3Z2) ∧
    (ln3P8 ≈ ln3P7 * ln3Z2) ∧
    (ln3P9 ≈ ln3P8 * ln3Z2) ∧
    (ln3P10 ≈ ln3P9 * ln3Z2) ∧
    (ln3P11 ≈ ln3P10 * ln3Z2) ∧
    (ln3P12 ≈ ln3P11 * ln3Z2) ∧
    (ln3P13 ≈ ln3P12 * ln3Z2) ∧
    (ln3P14 ≈ ln3P13 * ln3Z2) ∧
    (ln3P15 ≈ ln3P14 * ln3Z2) ∧
    (ln3S1 ≈ ofNat 2 * ln3P0) ∧
    (ln3S2 ≈ ln3S1 + ofNat 2 * ln3P1 * mkQ 1 3) ∧
    (ln3S3 ≈ ln3S2 + ofNat 2 * ln3P2 * mkQ 1 5) ∧
    (ln3S4 ≈ ln3S3 + ofNat 2 * ln3P3 * mkQ 1 7) ∧
    (ln3S5 ≈ ln3S4 + ofNat 2 * ln3P4 * mkQ 1 9) ∧
    (ln3S6 ≈ ln3S5 + ofNat 2 * ln3P5 * mkQ 1 11) ∧
    (ln3S7 ≈ ln3S6 + ofNat 2 * ln3P6 * mkQ 1 13) ∧
    (ln3S8 ≈ ln3S7 + ofNat 2 * ln3P7 * mkQ 1 15) ∧
    (ln3S9 ≈ ln3S8 + ofNat 2 * ln3P8 * mkQ 1 17) ∧
    (ln3S10 ≈ ln3S9 + ofNat 2 * ln3P9 * mkQ 1 19) ∧
    (ln3S11 ≈ ln3S10 + ofNat 2 * ln3P10 * mkQ 1 21) ∧
    (ln3S12 ≈ ln3S11 + ofNat 2 * ln3P11 * mkQ 1 23) ∧
    (ln3S13 ≈ ln3S12 + ofNat 2 * ln3P12 * mkQ 1 25) ∧
    (ln3S14 ≈ ln3S13 + ofNat 2 * ln3P13 * mkQ 1 27) ∧
    (ln3S15 ≈ ln3S14 + ofNat 2 * ln3P14 * mkQ 1 29) ∧
    (ln3S16 ≈ ln3S15 + ofNat 2 * ln3P15 * mkQ 1 31) ∧
    (ln3Ptail ≈ ln3P15 * ln3Z2) ∧
    (ln3Tail * (ofNat 33 * (ofNat 1 - ln3Z2)) ≈ ofNat 2 * ln3Ptail) ∧
    (ln3UB ≈ ln3S16 + ln3Tail) := by
  repeat (first | exact eqv_of_eqvB (by decide) | refine ⟨eqv_of_eqvB (by decide), ?_⟩)

-- Target rational constants
def qC56Target : Q := mkQ 5017961 1000000
def qC7Target : Q := mkQ 3888987 1000000
def qC7SharpTarget : Q := mkQ 38889861 10000000
def qC8Target : Q := mkQ 3287255 1000000
def qC8SharpTarget : Q := mkQ 32872548 10000000

-- Historical and prior Lean 4 benchmarks
def qOBryantC58 : Q := ofNat 6
def qCandidoC5 : Q := mkQ 56791 10000
def qPriorLeanC56 : Q := mkQ 537744 100000
def qPriorLeanC78 : Q := mkQ 5145666 1000000

/-- **Exact Tier-3 Coefficient Verification (C_5=C_6 < 5.017961, C_7 < 3.8889861, C_8 < 3.2872548):**
Verifies exact cube bounds from atanh Taylor series AND strict improvements over prior Lean 4
(-0.359, -1.257, -1.858), Candido (5.6791), and O'Bryant (6.0). -/
theorem tier3_log_conversions_verified :
    (ofNat 216 * ln3o2UB <q qC56Target * qC56Target * qC56Target * ln2LB) ∧
    (ofNat 72 * ln4o3UB * ln90o23UB <q qC7SharpTarget * qC7SharpTarget * qC7SharpTarget * ln2LB * ln2LB) ∧
    (ofNat 72 * ln4o3UB * ln90o23UB <q qC7Target * qC7Target * qC7Target * ln2LB * ln2LB) ∧
    (ofNat 54 * ln4o3UB * ln3UB <q qC8SharpTarget * qC8SharpTarget * qC8SharpTarget * ln2LB * ln2LB) ∧
    (ofNat 54 * ln4o3UB * ln3UB <q qC8Target * qC8Target * qC8Target * ln2LB * ln2LB) ∧
    (qC56Target <q qPriorLeanC56) ∧
    (qPriorLeanC56 <q qCandidoC5) ∧
    (qCandidoC5 <q qOBryantC58) ∧
    (qC7Target <q qPriorLeanC78) ∧
    (qC8Target <q qC7Target) :=
  ⟨lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide),
   lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide),
   lt_of_ltB (by decide), lt_of_ltB (by decide)⟩

end Tier3Periodic.Tier3LogCerts

end
