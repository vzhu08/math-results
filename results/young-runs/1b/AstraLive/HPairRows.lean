import AstraLive.HBulk
import AstraLive.HJetNormal

/- Each line checks an entire row of the bi-cubic geometric sum.
The only computation rule used here is kernel reduction. -/
namespace YoungRuns.HJet

-- Keep the large kernel reductions serial within this module.
set_option Elab.async false
set_option maxHeartbeats 6700000
set_option maxRecDepth 8192

theorem leftRow0 :
    (Bulk.row (Bulk.lift left0) (rightShort.map Bulk.lift)).decode =
      ⟨⟨88742680963/1312200000,7292880497/437400000⟩,⟨-4649012069/437400000,-5591839123/262440000⟩⟩ := by decide +kernel

theorem leftRow1 :
    (Bulk.row (Bulk.lift left1) (rightShort.map Bulk.lift)).decode =
      ⟨⟨-41768365799/437400000,-1949874697/87480000⟩,⟨6179391623/437400000,65987283901/2187000000⟩⟩ := by decide +kernel

theorem leftRow2 :
    (Bulk.row (Bulk.lift left2) (rightShort.map Bulk.lift)).decode =
      ⟨⟨3672661391/131220000,50634683/9112500⟩,⟨-255625477/72900000,-7266275851/820125000⟩⟩ := by decide +kernel

theorem leftRow3 :
    (Bulk.row (Bulk.lift left3) (rightShort.map Bulk.lift)).decode =
      ⟨⟨735330256241/80080650000,319158937/256668750⟩,⟨-269617003/342225000,-290552269309/100100812500⟩⟩ := by decide +kernel

theorem leftRow4 :
    (Bulk.row (Bulk.lift left4) (rightShort.map Bulk.lift)).decode =
      ⟨⟨-41535128639/437400000,8729250641/437400000⟩,⟨-1105838821/87480000,65629310791/2187000000⟩⟩ := by decide +kernel

theorem leftRow5 :
    (Bulk.row (Bulk.lift left5) (rightShort.map Bulk.lift)).decode =
      ⟨⟨88042969483/1312200000,-6445515989/437400000⟩,⟨4104400667/437400000,-27744411749/1312200000⟩⟩ := by decide +kernel

theorem leftRow6 :
    (Bulk.row (Bulk.lift left6) (rightShort.map Bulk.lift)).decode =
      ⟨⟨3672661391/131220000,-31320953/6075000⟩,⟨79071353/24300000,-7266275851/820125000⟩⟩ := by decide +kernel

theorem leftRow7 :
    (Bulk.row (Bulk.lift left7) (rightShort.map Bulk.lift)).decode =
      ⟨⟨-6133275008/5005040625,-1712831/28518750⟩,⟨331189/8555625,19291331743/50050406250⟩⟩ := by decide +kernel

theorem leftRow8 :
    (Bulk.row (Bulk.lift left8) (rightShort.map Bulk.lift)).decode =
      ⟨⟨870358669/656100000,397383551/437400000⟩,⟨-26088359/43740000,-2890804457/6561000000⟩⟩ := by decide +kernel

theorem leftRow9 :
    (Bulk.row (Bulk.lift left9) (rightShort.map Bulk.lift)).decode =
      ⟨⟨520502929/656100000,-44925043/87480000⟩,⟨77648737/218700000,-1816885127/6561000000⟩⟩ := by decide +kernel

theorem leftRow10 :
    (Bulk.row (Bulk.lift left10) (rightShort.map Bulk.lift)).decode =
      ⟨⟨-734382457/328050000,-7306507/18225000⟩,⟨9205709/36450000,583374569/820125000⟩⟩ := by decide +kernel

theorem leftRow11 :
    (Bulk.row (Bulk.lift left11) (rightShort.map Bulk.lift)).decode =
      ⟨⟨735330256241/80080650000,-151871729/128334375⟩,⟨85456481/114075000,-290552269309/100100812500⟩⟩ := by decide +kernel

end YoungRuns.HJet
