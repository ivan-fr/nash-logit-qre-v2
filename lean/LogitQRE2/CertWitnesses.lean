import LogitQRE2.KrawczykQRE
import LogitQRE2.CertBlocks

/-!
# Pure-Kernel Krawczyk Certification of Flagship Finite Logit QRE Witnesses

Author: Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465)

Pure-kernel certification (strictly `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `native_decide`) of all flagship finite witnesses:
1. `cert_3x3_9plus4_13qre`: New non-anti-identity `3 × 3` `9 + 4 = 13` regular Logit QREs (`λ = 1`).
2. `cert_3x3_strict_dom_9qre`: 1-round strictly dominated (BOTH players, `#Nash = 1`) `3 × 3`
   with `9` regular Logit QREs (`λ = 1/10`), plus formal proof of `StrictDomBoth` and unique Nash.
3. `cert_3x3_rank1_7qre`: Asymmetric Rank-1 `3 × 3` with `7` regular Logit QREs (`λ = 1/10`),
   strictly beating the symmetric Rank-1 exact ceiling `5`, plus formal proof of exact Rank-1 structure.
4. `cert_3x4_island_19qre`: Clean integer `3 × 4` Island-Split witness (`M = 36, c = 6, λ = 1`)
   with `19` regular Logit QREs.
5. `cert_3x4_island_nondegen_19qre`: Globally non-degenerate unique-Nash `3 × 4` Island-Split
   witness (`λ = 1/20`) with `19` regular Logit QREs.
(Unnormalized blocks `cert_block1_S3`, `cert_block2_S11`, `cert_block3_S39` are certified in `CertBlocks.lean`.)
-/

namespace LogitQRE2

open Matrix Finset

private def mkBox2W (c0 c1 r00 r01 r10 r11 : ℤ) : CertBox 2 :=
  ⟨fun i => match i.val with | 0 => c0 | _ => c1,
   fun i j => match i.val, j.val with
     | 0, 0 => r00 | 0, _ => r01
     | _, 0 => r10 | _, _ => r11⟩

/-! ### 1. New Non-Anti-Identity `3 × 3` `9 + 4 = 13` Regular Logit QREs (`λ = 1`) -/

def A_9plus4_int : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, 0, 0], ![-4, -120, 10], ![-4, 10, -120]]
def B_9plus4_int : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, -3, -3], ![0, -240, 5], ![0, 5, -240]]

def A_9plus4 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 0, 0], ![-4, -120, 10], ![-4, 10, -120]]
def B_9plus4 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, -3, -3], ![0, -240, 5], ![0, 5, -240]]

private lemma A_9plus4_eq : A_9plus4_int.map (Int.cast : ℤ → ℝ) = A_9plus4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A_9plus4, A_9plus4_int, Matrix.map]

private lemma B_9plus4_eq : B_9plus4_int.map (Int.cast : ℤ → ℝ) = B_9plus4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B_9plus4, B_9plus4_int, Matrix.map]

private def boxes_9plus4 : List (CertBox 2) :=
  [ mkBox2W 2199282101775957128929 2382020399246081551039 18441067702315598014 5676371393953602 (-6361450700120416) 18453105524409672032
  , mkBox2W 459004176645594891375 431708931427572146876 273344341054248621201 (-254897597620336079213) 285661100064397233323 (-267214356707701571808)
  , mkBox2W 215141619741601030919 158411877159755339503 (-45510875374632358718) 64329133906023102695 (-71716639555123433918) 90579805380663812035
  , mkBox2W 168690492937163513783 65405130270268294840 31431868061551274109 (-10453939144102674355) 50058397637630965889 (-29529542743879588614)
  , mkBox2W 155108960998646948294 0 23216778330149984247 1697039975983686606 0 26610858282117357460
  , mkBox2W 83301555317256288044 8628054143160668621 (-36952506021397472576) (-13777410236303397512) (-82517660133420219830) 15611921996657102687
  , mkBox2W 89275730564197511641 0 (-41026428563703911806) 11657680427553580297 0 (-17711067708596751211)
  , mkBox2W 76667073543644202171 0 38839902976692886591 16143216706427973791 0 71126336389548834172
  , mkBox2W 74673501174095619423 (-8628054143160668621) 45565154112022747254 (-16175821879062247055) 82517660133420219830 (-66905738136763117143)
  , mkBox2W 103285362666895218942 (-65405130270268294840) (-18626529576079691780) (-449074023697222480) (-50058397637630965889) 20528854893751377275
  , mkBox2W 56729742581845691416 (-158411877159755339503) 26205764180491075200 44907294149634140 71716639555123433918 18863165825540378117
  , mkBox2W 27295245218022744499 (-431708931427572146876) (-12316759010148612123) (-77216880472) (-285661100064397233323) 18446743356695661515
  , mkBox2W (-182738297470124422109) (-2382020399246081551039) 18447429153015718430 0 6361450700120416 18446744073709551616 ]

set_option maxRecDepth 32768 in
private lemma check_9plus4 :
    checkBimatrixList A_9plus4_int B_9plus4_int 1 1 13 68719476736 boxes_9plus4 = true := by rfl

private lemma disj_9plus4 :
    boxesDisjoint 68719476736 boxes_9plus4 = true := by rfl

/-- Pure-kernel certification of `13` pairwise distinct strictly regular Logit QREs for the
    new `9 + 4` `3 × 3` game at `λ = 1`. -/
theorem cert_3x3_9plus4_13qre :
    ∃ S : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)),
      S.card = 13 ∧ ∀ pq ∈ S, IsRegularLogitQRE A_9plus4 B_9plus4 1 pq.1 pq.2 := by
  have h := certify_bimatrix_witness A_9plus4_int B_9plus4_int 1 1 (by norm_num)
    13 68719476736 (by norm_num) boxes_9plus4 check_9plus4 disj_9plus4
  rw [A_9plus4_eq, B_9plus4_eq] at h
  simpa [boxes_9plus4] using h

/-! ### 2. 1-Round Strictly Dominated (Both Players) `3 × 3` `9` Regular Logit QREs (`#Nash = 1`) -/

def A_sdom_int : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, 1, -1], ![-30, -701, -29], ![-31, -32, -698]]
def B_sdom_int : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, -20, -21], ![1, -1102, -19], ![-1, -22, -1097]]

def A_sdom : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 1, -1], ![-30, -701, -29], ![-31, -32, -698]]
def B_sdom : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, -20, -21], ![1, -1102, -19], ![-1, -22, -1097]]

private lemma A_sdom_eq : A_sdom_int.map (Int.cast : ℤ → ℝ) = A_sdom := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A_sdom, A_sdom_int, Matrix.map]

private lemma B_sdom_eq : B_sdom_int.map (Int.cast : ℤ → ℝ) = B_sdom := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B_sdom, B_sdom_int, Matrix.map]

/-- Action `0` strictly dominates every other action for BOTH players in 1 single round. -/
theorem strict_dom_3x3_is_strictDomBoth : StrictDomBoth A_sdom B_sdom 0 0 := by
  constructor
  · intro i hi j; fin_cases i <;> fin_cases j <;> simp_all [A_sdom] <;> norm_num
  · intro j hj i; fin_cases j <;> fin_cases i <;> simp_all [B_sdom] <;> norm_num

/-- Consequently `(e₀, e₀)` is the UNIQUE Nash equilibrium (`#Nash = 1`). -/
theorem strict_dom_3x3_unique_nash (p q : Fin 3 → ℝ) :
    IsNash A_sdom B_sdom p q ↔ p = pureVec 0 ∧ q = pureVec 0 :=
  strictDomBoth_unique_nash strict_dom_3x3_is_strictDomBoth p q

private def boxes_sdom : List (CertBox 2) :=
  [ mkBox2W 191270708706892302580 135297113613851867655 17367550824362416046 1472184010943122198 (-7773473719753780475) 26615533669620850889
  , mkBox2W 189253066161599379673 117523537031459085394 23314653150368492718 (-4424809286480633249) 43521308484724721590 (-24641722535562875217)
  , mkBox2W 176430880379271415202 (-11546077804367617900) 19239096035238111109 54583518089075577 402318796106334775 18997355679714786272
  , mkBox2W 64793347416424502921 7767563080968063452 (-88597785380529967843) (-8953481986178563835) (-122124580857332584031) 21829488953398835207
  , mkBox2W 61635724759997069071 4517545736728607857 95410486134344726494 6438633626150437053 66465951966264567660 38503790422785494279
  , mkBox2W 66722104362432667671 (-1618402908215126025) (-53615939341125785769) 2932471123243504398 (-23785905579455280476) (-22578246840551350734)
  , mkBox2W 60592462123325708980 (-7192476587614805755) 56267208048576984495 (-1321775344900768628) 77628324420247341697 (-28076953304478795881)
  , mkBox2W 70081403992892144148 (-130955252763958507015) (-34201979197965933911) (-5014883234485762) (-58956111360283836469) 18696287404856501133
  , mkBox2W 60080010400071034921 (-142006923137377295382) 37669232651471519128 (-5636031999841) 20436137592124111780 18685475919001005393 ]

set_option maxRecDepth 32768 in
private lemma check_sdom :
    checkBimatrixList A_sdom_int B_sdom_int 1 10 12 68719476736 boxes_sdom = true := by rfl

private lemma disj_sdom :
    boxesDisjoint 68719476736 boxes_sdom = true := by rfl

/-- Pure-kernel certification of `9` pairwise distinct strictly regular Logit QREs for the
    1-round strictly dominated `3 × 3` game at `λ = 1/10`. -/
theorem cert_3x3_strict_dom_9qre :
    ∃ S : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)),
      S.card = 9 ∧ ∀ pq ∈ S, IsRegularLogitQRE A_sdom B_sdom ((1 : ℝ) / 10) pq.1 pq.2 := by
  have h := certify_bimatrix_witness A_sdom_int B_sdom_int 1 10 (by norm_num)
    12 68719476736 (by norm_num) boxes_sdom check_sdom disj_sdom
  rw [A_sdom_eq, B_sdom_eq] at h
  simpa [boxes_sdom] using h

/-! ### 3. Asymmetric Rank-1 `3 × 3` `7` Regular Logit QREs (Beating Symmetric Rank-1 Ceiling `5`) -/

def A_rank1_int : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![11, -1000, -1000], ![0, 0, 0], ![-1000, 0, 50]]
def B_rank1_int : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![120, 0, -820], ![0, 0, -420], ![-180, 0, 180]]

def A_rank1 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![11, -1000, -1000], ![0, 0, 0], ![-1000, 0, 50]]
def B_rank1 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![120, 0, -820], ![0, 0, -420], ![-180, 0, 180]]

private lemma A_rank1_eq : A_rank1_int.map (Int.cast : ℤ → ℝ) = A_rank1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A_rank1, A_rank1_int, Matrix.map]

private lemma B_rank1_eq : B_rank1_int.map (Int.cast : ℤ → ℝ) = B_rank1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B_rank1, B_rank1_int, Matrix.map]

/-- Exact strategic Rank-1 decomposition `B_rank1 i j = w i * u j + c j`. -/
theorem rank1_3x3_decomp :
    ∃ (w u c : Fin 3 → ℝ), ∀ i j : Fin 3, B_rank1 i j = w i * u j + c j := by
  refine ⟨![0, (2 : ℝ) / 5, 1], ![-300, 0, 1000], ![120, 0, -820], ?_⟩
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [B_rank1]

private def boxes_rank1 : List (CertBox 2) :=
  [ mkBox2W 1864496136744952470870 1844440847397268837628 19541127058805958450 (-1094382985096406834) 544198401340828858 17902545672368722758
  , mkBox2W 1799419017181631024760 1812080270786964786852 (-28189838138232187996) 46636582211941739612 (-23190742024834281259) 41637486098543832875
  , mkBox2W 10145709240540252830 922337203685477580509 18446744073709551620 (-1) 2 18446744073709551616
  , mkBox2W (-1803920984035428436411) 20265252777400958627 18446744073709551616 (-51005622352600457710) 0 (-6916568881702829418)
  , mkBox2W (-1844189419803596462048) 240933181827212357 18446744073709551616 2329208791469163608 0 19608712138367232882
  , mkBox2W (-1857727364075578635628) (-13062221697537280168) 18446744073709551616 (-21063123204403001628) 0 (-2608701142588132734)
  , mkBox2W (-1936908125640613958580) (-92233718269659526085) 18446744073709551616 837212256336 0 18446744910921429877 ]

set_option maxRecDepth 32768 in
private lemma check_rank1 :
    checkBimatrixList A_rank1_int B_rank1_int 1 10 12 68719476736 boxes_rank1 = true := by rfl

private lemma disj_rank1 :
    boxesDisjoint 68719476736 boxes_rank1 = true := by rfl

/-- Pure-kernel certification of `7` pairwise distinct strictly regular Logit QREs for the
    asymmetric Rank-1 `3 × 3` game at `λ = 1/10` (beating the symmetric Rank-1 exact ceiling `5`). -/
theorem cert_3x3_rank1_7qre :
    ∃ S : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)),
      S.card = 7 ∧ ∀ pq ∈ S, IsRegularLogitQRE A_rank1 B_rank1 ((1 : ℝ) / 10) pq.1 pq.2 := by
  have h := certify_bimatrix_witness A_rank1_int B_rank1_int 1 10 (by norm_num)
    12 68719476736 (by norm_num) boxes_rank1 check_rank1 disj_rank1
  rw [A_rank1_eq, B_rank1_eq] at h
  simpa [boxes_rank1] using h

/-! ### 4. Rectangular Island-Split `3 × 4` `19` Regular Logit QREs (Clean Integer & Non-Degenerate) -/

def A_3x4_int : Matrix (Fin 3) (Fin 4) ℤ :=
  ![![-36, 0, 0, 0], ![0, -36, 0, 0], ![0, 0, -36, 0]]
def B_3x4_int : Matrix (Fin 3) (Fin 4) ℤ :=
  ![![-36, 0, 0, -6], ![0, -36, 0, -6], ![0, 0, -36, -6]]

def A_3x4 : Matrix (Fin 3) (Fin 4) ℝ :=
  ![![-36, 0, 0, 0], ![0, -36, 0, 0], ![0, 0, -36, 0]]
def B_3x4 : Matrix (Fin 3) (Fin 4) ℝ :=
  ![![-36, 0, 0, -6], ![0, -36, 0, -6], ![0, 0, -36, -6]]

private lemma A_3x4_eq : A_3x4_int.map (Int.cast : ℤ → ℝ) = A_3x4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A_3x4, A_3x4_int, Matrix.map]

private lemma B_3x4_eq : B_3x4_int.map (Int.cast : ℤ → ℝ) = B_3x4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B_3x4, B_3x4_int, Matrix.map]

private def boxes_3x4_island : List (CertBox 2) :=
  [ mkBox2W (-331630378335269827614) (-331630378335269827614) 18446837151130123071 (-92847277378319) (-92847277378319) 18446837151130123071
  , mkBox2W (-615184369484365383010) (-47373527574262252096) 18446744073708617527 22333727687338236282 1103928 (-3942343389749582089)
  , mkBox2W (-662440729960356976190) 0 18446744073709559092 90801525380368 0 18446925676760319827
  , mkBox2W (-567810841910103130913) 47373527574262252096 18446744073707513599 (-44722815150795331971) (-1103928) (-3942343389748478161)
  , mkBox2W 0 331630378335269827614 18446929998407501390 0 92847277378319 18446744303852744752
  , mkBox2W (-47373527574262252096) (-615184369484365383010) (-3942343389749582089) 1103928 22333727687338236282 18446744073708617527
  , mkBox2W 567810841910103130913 615184369484365383010 (-26276071077087818372) 44722815150795331971 (-22333727687338236282) 40780471761046853810
  , mkBox2W 47373527574262252096 (-567810841910103130913) (-3942343389748478161) (-1103928) (-44722815150795331971) 18446744073707513599
  , mkBox2W 331630378335269827614 0 18446744303852744752 92847277378319 0 18446929998407501390
  , mkBox2W 615184369484365383010 567810841910103130913 40780471761046853810 (-22333727687338236282) 44722815150795331971 (-26276071077087818372)
  , mkBox2W 0 (-662440729960356976190) 18446925676760319827 0 90801525380368 18446744073709559092
  , mkBox2W 662440729960356976190 662440729960356976190 18446834875234939460 (-90801525380368) (-90801525380368) 18446834875234939460
  , mkBox2W 0 0 (-293192577190952123175) 0 0 (-293192577190952123175)
  , mkBox2W 5537051261413829640 0 (-49721422195782591326) 20854566049375363678 0 (-8012290097031863971)
  , mkBox2W (-5537051261413829640) (-5537051261413829640) (-28866856146407227649) (-20854566049375363678) (-20854566049375363678) (-28866856146407227649)
  , mkBox2W 0 5537051261413829640 (-8012290097031863971) 0 20854566049375363678 (-49721422195782591326)
  , mkBox2W (-692699328294423747) (-692699328294423747) 131864749425776631722 215498391082879165306 215498391082879165306 131864749425776631722
  , mkBox2W 0 692699328294423747 (-83633641657102533583) 0 (-215498391082879165306) 347363140508655797028
  , mkBox2W 692699328294423747 0 347363140508655797028 (-215498391082879165306) 0 (-83633641657102533583) ]

set_option maxRecDepth 32768 in
private lemma check_3x4_island :
    checkBimatrixList A_3x4_int B_3x4_int 1 1 11 68719476736 boxes_3x4_island = true := by rfl

private lemma disj_3x4_island :
    boxesDisjoint 68719476736 boxes_3x4_island = true := by rfl

/-- Pure-kernel certification of `19` pairwise distinct strictly regular Logit QREs for the
    clean integer `3 × 4` Island-Split witness (`M = 36, c = 6, λ = 1`). -/
theorem cert_3x4_island_19qre :
    ∃ S : Finset ((Fin 3 → ℝ) × (Fin 4 → ℝ)),
      S.card = 19 ∧ ∀ pq ∈ S, IsRegularLogitQRE A_3x4 B_3x4 1 pq.1 pq.2 := by
  have h := certify_bimatrix_witness A_3x4_int B_3x4_int 1 1 (by norm_num)
    11 68719476736 (by norm_num) boxes_3x4_island check_3x4_island disj_3x4_island
  rw [A_3x4_eq, B_3x4_eq] at h
  simpa [boxes_3x4_island] using h

def A_3x4_nd_int : Matrix (Fin 3) (Fin 4) ℤ :=
  ![![-1000, 1, -1, 1], ![-1, -1002, 2, -1], ![2, -1, -998, 0]]
def B_3x4_nd_int : Matrix (Fin 3) (Fin 4) ℤ :=
  ![![-1000, -1, 1, -140], ![1, -1002, -2, -139], ![-2, 1, -998, -141]]

def A_3x4_nd : Matrix (Fin 3) (Fin 4) ℝ :=
  ![![-1000, 1, -1, 1], ![-1, -1002, 2, -1], ![2, -1, -998, 0]]
def B_3x4_nd : Matrix (Fin 3) (Fin 4) ℝ :=
  ![![-1000, -1, 1, -140], ![1, -1002, -2, -139], ![-2, 1, -998, -141]]

private lemma A_3x4_nd_eq : A_3x4_nd_int.map (Int.cast : ℤ → ℝ) = A_3x4_nd := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A_3x4_nd, A_3x4_nd_int, Matrix.map]

private lemma B_3x4_nd_eq : B_3x4_nd_int.map (Int.cast : ℤ → ℝ) = B_3x4_nd := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B_3x4_nd, B_3x4_nd_int, Matrix.map]

private def boxes_3x4_nd : List (CertBox 2) :=
  [ mkBox2W (-426318116365059676442) (-497247082019654701967) 18446745126772237554 (-22727066101) (-1045900006578) 18446744096322437053
  , mkBox2W (-875302405372542069477) (-50520231891621605949) 18446744073709551615 21608714865044728655 1 (-3052990644427877448)
  , mkBox2W (-923316128400259693955) (-2765285372584301715) 18446744073709551616 (-10752220278964530) 0 18446723709207736222
  , mkBox2W (-811203435532013946727) 53523415207203913916 18446744073709551612 (-42847765090872446338) (-2) (-3062140540238999501)
  , mkBox2W (-71281814776084212349) 424949878928325972493 18446744121446322714 2202528301990 23939385534 18446745179358062598
  , mkBox2W (-53428128994292831978) (-867597127568261253635) (-3095734087174244393) 2 21395029209478391147 18446744073709551615
  , mkBox2W 918683793276460668762 921446355180807046559 18490775548408701818 (-44031474699150202) 44251390359008661 18402492683350542955
  , mkBox2W 822865641262248218092 873357337938335352373 (-24691783070124445067) 43138527143833996681 (-21634345201697855033) 40081089275407406648
  , mkBox2W 1843851811416787481 (-922436900469321851889) 18446713970632926583 0 30745748380764910 18446744073709551616
  , mkBox2W 50962383880228692811 (-823650791631795758273) (-3051761758544491698) (-1) (-43215282384862336906) 18446744073709551614
  , mkBox2W 483411759512013580515 45619145856260357284 18446743558678778824 562668981095 (-1036296688895) 18446745205763627481
  , mkBox2W 863486868351055273703 810311226118298791743 39643927649917225675 (-21197183576207674061) 42648665641548522964 (-24201921567838971352)
  , mkBox2W 10210289882181335499 8402922838268655039 5953092969503911209 (-11266753378737878222) (-12687361980381881431) 7241909078872907066
  , mkBox2W 17152187506432711228 (-18148756775797580) (-4426687964242423599) 1164140105697432017 166778757663416818 (-2264718142805241503)
  , mkBox2W 935294616146377733 (-8447900345468921002) 18548770294864411250 16773562597914312 12969137768724112717 (-6916137936648975280)
  , mkBox2W 958267763103883790 (-999254559861416273) 19084302178263096606 202675377989951684 (-464526943680592363) 20428539049672667346
  , mkBox2W (-17598477793439027001) (-17324565526289366693) (-2814459354630752586) (-1082142571909398206) (-946513694152254170) (-3180973575225673979)
  , mkBox2W (-10204576687626518302) (-948565171265038771) (-4375664031378209104) 11190824955760226251 (-41667891488825018) 18555822402468803044
  , mkBox2W (-18852968129059089) 17808272418677338662 (-1745580061285234573) (-128704828776030873) 905346151932209155 (-3688127689590680306) ]

set_option maxRecDepth 32768 in
private lemma check_3x4_nd :
    checkBimatrixList A_3x4_nd_int B_3x4_nd_int 1 20 12 68719476736 boxes_3x4_nd = true := by rfl

private lemma disj_3x4_nd :
    boxesDisjoint 68719476736 boxes_3x4_nd = true := by rfl

/-- Pure-kernel certification of `19` pairwise distinct strictly regular Logit QREs for the
    globally non-degenerate unique-Nash `3 × 4` Island-Split witness at `λ = 1/20`. -/
theorem cert_3x4_island_nondegen_19qre :
    ∃ S : Finset ((Fin 3 → ℝ) × (Fin 4 → ℝ)),
      S.card = 19 ∧ ∀ pq ∈ S, IsRegularLogitQRE A_3x4_nd B_3x4_nd ((1 : ℝ) / 20) pq.1 pq.2 := by
  have h := certify_bimatrix_witness A_3x4_nd_int B_3x4_nd_int 1 20 (by norm_num)
    12 68719476736 (by norm_num) boxes_3x4_nd check_3x4_nd disj_3x4_nd
  rw [A_3x4_nd_eq, B_3x4_nd_eq] at h
  simpa [boxes_3x4_nd] using h

end LogitQRE2
