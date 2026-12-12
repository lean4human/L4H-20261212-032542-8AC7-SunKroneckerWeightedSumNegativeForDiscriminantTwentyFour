import CheckLow00
import CheckLow01
import CheckLow02
import CheckLow03
import CheckLow04
import CheckLow05
import CheckHigh00
import CheckHigh01
import CheckHigh02
import CheckHigh03
import CheckHigh04
import CheckHigh05
import CheckHigh06
import CheckHigh07
import CheckHigh08
import CheckHigh09
import CheckHigh10
import CheckHigh11
import CheckHigh12
import CheckHigh13
import CheckHigh14
import CheckHigh15
import CheckHigh16
import CheckHigh17

open SunDiscriminant24

theorem SunDiscriminant24.allSmall : checkRange (fun i => i) 1 2966 = true :=
  (checkRange_append (checkRange_append (checkRange_append (checkRange_append (checkRange_append Low_1 Low_242) (checkRange_append Low_382 (checkRange_append Low_499 Low_603))) (checkRange_append (checkRange_append Low_698 (checkRange_append Low_787 Low_871)) (checkRange_append Low_951 (checkRange_append Low_1028 Low_1102)))) (checkRange_append (checkRange_append (checkRange_append Low_1174 Low_1244) (checkRange_append Low_1312 (checkRange_append Low_1378 Low_1442))) (checkRange_append (checkRange_append Low_1505 (checkRange_append Low_1566 Low_1626)) (checkRange_append Low_1685 (checkRange_append Low_1743 Low_1800))))) (checkRange_append (checkRange_append (checkRange_append (checkRange_append Low_1856 Low_1911) (checkRange_append Low_1966 (checkRange_append Low_2020 Low_2073))) (checkRange_append (checkRange_append Low_2126 (checkRange_append Low_2178 Low_2229)) (checkRange_append Low_2280 (checkRange_append Low_2330 Low_2380)))) (checkRange_append (checkRange_append (checkRange_append Low_2429 (checkRange_append Low_2477 Low_2525)) (checkRange_append Low_2573 (checkRange_append Low_2620 Low_2667))) (checkRange_append (checkRange_append Low_2713 (checkRange_append Low_2759 Low_2805)) (checkRange_append Low_2850 (checkRange_append Low_2895 Low_2939))))))

theorem SunDiscriminant24.allQuotients : checkRange (fun i => 8797853 / i) 1 2966 = true :=
  (checkRange_append (checkRange_append (checkRange_append (checkRange_append (checkRange_append (checkRange_append (checkRange_append High_1 High_2) (checkRange_append High_3 High_4)) (checkRange_append (checkRange_append High_5 High_6) (checkRange_append High_8 High_10))) (checkRange_append (checkRange_append (checkRange_append High_12 High_14) (checkRange_append High_17 High_20)) (checkRange_append (checkRange_append High_23 High_27) (checkRange_append High_31 (checkRange_append High_35 High_39))))) (checkRange_append (checkRange_append (checkRange_append (checkRange_append High_44 High_49) (checkRange_append High_54 High_60)) (checkRange_append (checkRange_append High_66 High_72) (checkRange_append High_79 High_86))) (checkRange_append (checkRange_append (checkRange_append High_93 High_100) (checkRange_append High_108 High_116)) (checkRange_append (checkRange_append High_124 High_133) (checkRange_append High_142 (checkRange_append High_151 High_161)))))) (checkRange_append (checkRange_append (checkRange_append (checkRange_append (checkRange_append High_171 High_181) (checkRange_append High_192 High_203)) (checkRange_append (checkRange_append High_214 High_226) (checkRange_append High_238 High_250))) (checkRange_append (checkRange_append (checkRange_append High_262 High_275) (checkRange_append High_288 High_301)) (checkRange_append (checkRange_append High_315 High_329) (checkRange_append High_343 (checkRange_append High_358 High_373))))) (checkRange_append (checkRange_append (checkRange_append (checkRange_append High_388 High_404) (checkRange_append High_420 High_436)) (checkRange_append (checkRange_append High_453 High_470) (checkRange_append High_487 (checkRange_append High_505 High_523)))) (checkRange_append (checkRange_append (checkRange_append High_541 High_560) (checkRange_append High_579 High_598)) (checkRange_append (checkRange_append High_618 High_638) (checkRange_append High_658 (checkRange_append High_679 High_700))))))) (checkRange_append (checkRange_append (checkRange_append (checkRange_append (checkRange_append (checkRange_append High_721 High_742) (checkRange_append High_764 High_786)) (checkRange_append (checkRange_append High_808 High_831) (checkRange_append High_854 High_877))) (checkRange_append (checkRange_append (checkRange_append High_901 High_925) (checkRange_append High_949 High_974)) (checkRange_append (checkRange_append High_999 High_1024) (checkRange_append High_1050 (checkRange_append High_1076 High_1102))))) (checkRange_append (checkRange_append (checkRange_append (checkRange_append High_1129 High_1156) (checkRange_append High_1183 High_1211)) (checkRange_append (checkRange_append High_1239 High_1267) (checkRange_append High_1296 High_1325))) (checkRange_append (checkRange_append (checkRange_append High_1354 High_1384) (checkRange_append High_1414 High_1444)) (checkRange_append (checkRange_append High_1475 High_1506) (checkRange_append High_1537 (checkRange_append High_1569 High_1601)))))) (checkRange_append (checkRange_append (checkRange_append (checkRange_append (checkRange_append High_1633 High_1666) (checkRange_append High_1699 High_1732)) (checkRange_append (checkRange_append High_1766 High_1800) (checkRange_append High_1834 High_1869))) (checkRange_append (checkRange_append (checkRange_append High_1904 High_1939) (checkRange_append High_1975 High_2011)) (checkRange_append (checkRange_append High_2047 High_2083) (checkRange_append High_2120 (checkRange_append High_2157 High_2195))))) (checkRange_append (checkRange_append (checkRange_append (checkRange_append High_2233 High_2271) (checkRange_append High_2310 High_2349)) (checkRange_append (checkRange_append High_2388 High_2428) (checkRange_append High_2468 (checkRange_append High_2508 High_2549)))) (checkRange_append (checkRange_append (checkRange_append High_2590 High_2631) (checkRange_append High_2673 High_2715)) (checkRange_append (checkRange_append High_2757 High_2799) (checkRange_append High_2842 (checkRange_append High_2885 High_2929))))))))

theorem SunDiscriminant24.checked (n : ℕ) (hp : 0 < n) (h : inCertificate n) :
    certificate n = certificateStep certificate n := by
  obtain h | ⟨j, hj⟩ := h
  · exact checkRange_at allSmall hp (by omega)
  · rw [hj]
    exact checkRange_at allQuotients (by omega) (by omega)
