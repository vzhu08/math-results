import AstraLive.HBulk
import AstraLive.HJetNormal

/- Each line checks an entire row of the bi-cubic geometric sum.
The only computation rule used here is kernel reduction. -/
namespace YoungRuns.HJet

-- Keep the large kernel reductions serial within this module.
set_option Elab.async false
set_option maxHeartbeats 6700000
set_option maxRecDepth 8192

theorem tailRow0 :
    (Bulk.row (Bulk.lift tail0) (tailShort.map Bulk.lift)).decode =
      ⟨⟨-3038204960532331/2810830815000000,2060004461429/4324355100000⟩,⟨-65210841117187/216217755000000,120238310059333/351353851875000⟩⟩ := by decide +kernel

theorem tailRow1 :
    (Bulk.row (Bulk.lift tail1) (tailShort.map Bulk.lift)).decode =
      ⟨⟨43428161416151/468471802500000,-55264835051/1441451700000⟩,⟨848725141367/36036292500000,-3301507299541/117117950625000⟩⟩ := by decide +kernel

theorem tailRow2 :
    (Bulk.row (Bulk.lift tail2) (tailShort.map Bulk.lift)).decode =
      ⟨⟨212000584138351271/4872106746000000,963902894941499/187388721000000⟩,⟨-2438495580805097/749554884000000,-3352022778816167/243605337300000⟩⟩ := by decide +kernel

theorem tailRow3 :
    (Bulk.row (Bulk.lift tail3) (tailShort.map Bulk.lift)).decode =
      ⟨⟨-34708986984885833/32886720535500000,-60486048688661/1686498489000000⟩,⟨2453993165501/105406155562500,21984856881813023/65773441071000000⟩⟩ := by decide +kernel

theorem tailRow4 :
    (Bulk.row (Bulk.lift tail4) (tailShort.map Bulk.lift)).decode =
      ⟨⟨-514461540372031/2810830815000000,-4397492335079/21621775500000⟩,⟨27860892343673/216217755000000,20453955790123/351353851875000⟩⟩ := by decide +kernel

theorem tailRow5 :
    (Bulk.row (Bulk.lift tail5) (tailShort.map Bulk.lift)).decode =
      ⟨⟨51159215693851/468471802500000,-4368027149/2402419500000⟩,⟨2113424041/1334677500000,-3949090274021/117117950625000⟩⟩ := by decide +kernel

theorem tailRow6 :
    (Bulk.row (Bulk.lift tail6) (tailShort.map Bulk.lift)).decode =
      ⟨⟨-5889241607272061/374777442000000,6281611912897/3603629250000⟩,⟨-31783963376723/28829034000000,465584169935071/93694360500000⟩⟩ := by decide +kernel

theorem tailRow7 :
    (Bulk.row (Bulk.lift tail7) (tailShort.map Bulk.lift)).decode =
      ⟨⟨164988014475019/1264873866750000,202009444109/1801814625000⟩,⟨-256611404191/3603629250000,-13178382625079/316218466687500⟩⟩ := by decide +kernel

theorem tailRow8 :
    (Bulk.row (Bulk.lift tail8) (tailShort.map Bulk.lift)).decode =
      ⟨⟨7676452182437/13513609687500,-215477438327/415803375000⟩,⟨681804099487/2079016875000,-9716891664433/54054438750000⟩⟩ := by decide +kernel

theorem tailRow9 :
    (Bulk.row (Bulk.lift tail9) (tailShort.map Bulk.lift)).decode =
      ⟨⟨-2036699387399/27027219375000,38785282619/831606750000⟩,⟨-60608020367/2079016875000,1273628948063/54054438750000⟩⟩ := by decide +kernel

theorem tailRow10 :
    (Bulk.row (Bulk.lift tail10) (tailShort.map Bulk.lift)).decode =
      ⟨⟨228481487118579191/4872106746000000,-2326586371803271/187388721000000⟩,⟨5885868729561283/749554884000000,-361260752731103/24360533730000⟩⟩ := by decide +kernel

theorem tailRow11 :
    (Bulk.row (Bulk.lift tail11) (tailShort.map Bulk.lift)).decode =
      ⟨⟨-43226607437103593/32886720535500000,-115453414794827/562166163000000⟩,⟨2281747077091/17567692593750,27355163944014923/65773441071000000⟩⟩ := by decide +kernel

end YoungRuns.HJet
