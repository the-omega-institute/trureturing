/- GID: D5/S3/Combinatorics/Graph/Distances/ExactFour/Coverage/Trees
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/ExactFour/Coverage/Trees
   mirror-E: none(waiver:proof-only)
   anchors: []
   utility: kind=none
   digest: Representative search trees for vertex augmentation. -/

module

public import D5.S3.Combinatorics.Graph.Distances.ExactFour.RelabelChecker

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour.Census

def tree6 : CodeTree := (.node 19648 (.node 13448 (.node 7560 (.node 6208 (.node 3136 (.node 2112 (.node 1024
  (.node 0 .empty .empty) .empty) (.node 3072 .empty .empty)) (.node 5256 (.node 4232 (.node 3264 .empty
  .empty) .empty) (.node 5312 .empty .empty))) (.node 7232 (.node 6536 (.node 6488 (.node 6344 .empty .empty)
  .empty) (.node 7168 .empty .empty)) (.node 7368 (.node 7360 (.node 7304 .empty .empty) .empty) (.node 7512
  .empty .empty)))) (.node 11464 (.node 9352 (.node 7640 (.node 7624 (.node 7616 .empty .empty) .empty) (.node
  7672 .empty .empty)) (.node 10578 (.node 10440 (.node 9608 .empty .empty) .empty) (.node 11400 .empty
  .empty))) (.node 11720 (.node 11656 (.node 11608 (.node 11602 .empty .empty) .empty) (.node 11712 .empty
  .empty)) (.node 11976 (.node 11736 (.node 11730 .empty .empty) .empty) (.node 12480 .empty .empty)))))
  (.node 15752 (.node 14792 (.node 13784 (.node 13528 (.node 13512 (.node 13504 .empty .empty) .empty) (.node
  13778 .empty .empty)) (.node 14536 (.node 14400 (.node 14024 .empty .empty) .empty) (.node 14680 .empty
  .empty))) (.node 15552 (.node 15424 (.node 15360 (.node 14810 .empty .empty) .empty) (.node 15496 .empty
  .empty)) (.node 15698 (.node 15576 (.node 15560 .empty .empty) .empty) (.node 15704 .empty .empty)))) (.node
  16320 (.node 15832 (.node 15816 (.node 15808 (.node 15770 .empty .empty) .empty) (.node 15826 .empty
  .empty)) (.node 15866 (.node 15864 (.node 15834 .empty .empty) .empty) (.node 16072 .empty .empty))) (.node
  16350 (.node 16344 (.node 16338 (.node 16328 .empty .empty) .empty) (.node 16346 .empty .empty)) (.node
  17472 (.node 16362 .empty .empty) (.node 19520 .empty .empty)))))) (.node 30426 (.node 27848 (.node 23944
  (.node 22920 (.node 21704 (.node 21696 (.node 19656 .empty .empty) .empty) (.node 21842 .empty .empty))
  (.node 23752 (.node 23744 (.node 23616 .empty .empty) .empty) (.node 23890 .empty .empty))) (.node 24026
  (.node 24018 (.node 24008 (.node 24000 .empty .empty) .empty) (.node 24024 .empty .empty)) (.node 26184
  (.node 26056 (.node 25992 .empty .empty) .empty) (.node 27784 .empty .empty)))) (.node 28360 (.node 28104
  (.node 28040 (.node 27992 (.node 27864 .empty .empty) .empty) (.node 28096 .empty .empty)) (.node 28122
  (.node 28120 (.node 28114 .empty .empty) .empty) (.node 28232 .empty .empty))) (.node 30162 (.node 28864
  (.node 28378 (.node 28376 .empty .empty) .empty) (.node 29888 .empty .empty)) (.node 30408 (.node 30168
  .empty .empty) (.node 30424 .empty .empty))))) (.node 32248 (.node 31960 (.node 31744 (.node 31176 (.node
  31064 (.node 30570 .empty .empty) .empty) (.node 31576 .empty .empty)) (.node 31936 (.node 31880 (.node
  31808 .empty .empty) .empty) (.node 31944 .empty .empty))) (.node 32192 (.node 32136 (.node 32088 (.node
  32082 .empty .empty) .empty) (.node 32154 .empty .empty)) (.node 32216 (.node 32210 (.node 32200 .empty
  .empty) .empty) (.node 32218 .empty .empty)))) (.node 32722 (.node 32474 (.node 32456 (.node 32328 (.node
  32250 .empty .empty) .empty) (.node 32472 .empty .empty)) (.node 32704 (.node 32618 (.node 32600 .empty
  .empty) .empty) (.node 32712 .empty .empty))) (.node 32760 (.node 32734 (.node 32730 (.node 32728 .empty
  .empty) .empty) (.node 32746 .empty .empty)) (.node 32766 (.node 32762 .empty .empty) (.node 32767 .empty
  .empty)))))))

def tree7 : CodeTree := (.node 1420680 (.node 892296 (.node 595080 (.node 464064 (.node 366656 (.node 232448
  (.node 166912 (.node 99328 (.node 66560 (.node 32768 (.node 0 .empty .empty) .empty) (.node 98304 .empty
  .empty)) (.node 133184 (.node 101376 .empty .empty) (.node 165952 .empty .empty))) (.node 202816 (.node
  199744 (.node 197632 .empty .empty) (.node 201920 .empty .empty)) (.node 230400 (.node 229376 .empty .empty)
  (.node 231488 .empty .empty)))) (.node 299144 (.node 236544 (.node 234688 (.node 232512 .empty .empty)
  (.node 235584 .empty .empty)) (.node 236736 (.node 236608 .empty .empty) (.node 236992 .empty .empty)))
  (.node 333888 (.node 301448 (.node 300224 .empty .empty) (.node 332992 .empty .empty)) (.node 365704 (.node
  364680 .empty .empty) (.node 365760 .empty .empty))))) (.node 429120 (.node 396288 (.node 367808 (.node
  367680 (.node 367616 (.node 366984 .empty .empty) .empty) (.node 367752 .empty .empty)) (.node 368064 (.node
  368008 .empty .empty) (.node 395328 .empty .empty))) (.node 399560 (.node 396480 (.node 396352 .empty
  .empty) (.node 398472 .empty .empty)) (.node 428096 (.node 400576 .empty .empty) (.node 429056 .empty
  .empty)))) (.node 437696 (.node 433288 (.node 431240 (.node 429248 .empty .empty) (.node 432328 .empty
  .empty)) (.node 437384 (.node 433344 .empty .empty) (.node 437640 .empty .empty))) (.node 439496 (.node
  439432 (.node 437704 .empty .empty) (.node 439488 .empty .empty)) (.node 461888 (.node 459776 .empty .empty)
  (.node 464008 .empty .empty)))))) (.node 502920 (.node 494656 (.node 472264 (.node 466120 (.node 465984
  (.node 465096 (.node 464960 .empty .empty) .empty) (.node 466056 .empty .empty)) (.node 470472 (.node 466376
  .empty .empty) (.node 472256 .empty .empty))) (.node 491520 (.node 473152 (.node 472280 .empty .empty)
  (.node 473288 .empty .empty)) (.node 493632 (.node 492544 .empty .empty) (.node 494592 .empty .empty))))
  (.node 498688 (.node 496832 (.node 495752 (.node 494784 .empty .empty) (.node 496776 .empty .empty)) (.node
  497864 (.node 497728 .empty .empty) (.node 498056 .empty .empty))) (.node 498888 (.node 498824 (.node 498752
  .empty .empty) (.node 498880 .empty .empty)) (.node 499136 (.node 499080 .empty .empty) (.node 499144 .empty
  .empty))))) (.node 507072 (.node 505048 (.node 504000 (.node 503232 (.node 503176 .empty .empty) (.node
  503240 .empty .empty)) (.node 505024 (.node 504968 .empty .empty) (.node 505032 .empty .empty))) (.node
  506312 (.node 505920 (.node 505544 .empty .empty) (.node 506056 .empty .empty)) (.node 506944 (.node 506880
  .empty .empty) (.node 507016 .empty .empty)))) (.node 507592 (.node 507272 (.node 507096 (.node 507080
  .empty .empty) (.node 507224 .empty .empty)) (.node 507336 (.node 507328 .empty .empty) (.node 507352 .empty
  .empty))) (.node 559168 (.node 507848 (.node 507840 .empty .empty) (.node 507864 .empty .empty)) (.node
  571456 (.node 563264 .empty .empty) (.node 592960 .empty .empty))))))) (.node 765064 (.node 726208 (.node
  638144 (.node 631944 (.node 627904 (.node 625728 (.node 624704 (.node 599176 .empty .empty) .empty) (.node
  627848 .empty .empty)) (.node 629824 (.node 628800 .empty .empty) (.node 629952 .empty .empty))) (.node
  636104 (.node 635072 (.node 633992 .empty .empty) (.node 636096 .empty .empty)) (.node 637128 (.node 636992
  .empty .empty) (.node 638016 .empty .empty)))) (.node 695496 (.node 691264 (.node 642112 (.node 638152
  .empty .empty) (.node 690240 .empty .empty)) (.node 694472 (.node 691392 .empty .empty) (.node 695488 .empty
  .empty))) (.node 703680 (.node 699736 (.node 698706 .empty .empty) (.node 702664 .empty .empty)) (.node
  724032 (.node 707648 .empty .empty) (.node 726152 .empty .empty))))) (.node 756800 (.node 732504 (.node
  730248 (.node 728264 (.node 728128 (.node 727240 .empty .empty) .empty) (.node 728456 .empty .empty)) (.node
  732296 (.node 730504 .empty .empty) (.node 732360 .empty .empty))) (.node 734408 (.node 734344 (.node 732552
  .empty .empty) (.node 734400 .empty .empty)) (.node 736648 (.node 734424 .empty .empty) (.node 755776 .empty
  .empty)))) (.node 761032 (.node 759872 (.node 758920 (.node 756928 .empty .empty) (.node 758976 .empty
  .empty)) (.node 760896 (.node 760008 .empty .empty) (.node 761024 .empty .empty))) (.node 763016 (.node
  761280 (.node 761224 .empty .empty) (.node 761288 .empty .empty)) (.node 764104 (.node 763272 .empty .empty)
  (.node 764242 .empty .empty)))))) (.node 773184 (.node 768344 (.node 767112 (.node 765376 (.node 765272
  (.node 765266 (.node 765128 .empty .empty) .empty) (.node 765320 .empty .empty)) (.node 765400 (.node 765384
  .empty .empty) (.node 766144 .empty .empty))) (.node 767442 (.node 767176 (.node 767168 .empty .empty)
  (.node 767192 .empty .empty)) (.node 768064 (.node 767448 .empty .empty) (.node 768200 .empty .empty))))
  (.node 769362 (.node 769160 (.node 769024 (.node 768456 .empty .empty) (.node 769088 .empty .empty)) (.node
  769224 (.node 769216 .empty .empty) (.node 769240 .empty .empty))) (.node 769480 (.node 769416 (.node 769368
  .empty .empty) (.node 769472 .empty .empty)) (.node 769496 (.node 769490 .empty .empty) (.node 769528 .empty
  .empty))))) (.node 857280 (.node 826368 (.node 777608 (.node 777408 (.node 777280 .empty .empty) (.node
  777416 .empty .empty)) (.node 825408 (.node 824512 .empty .empty) (.node 825544 .empty .empty))) (.node
  826760 (.node 826504 (.node 826432 .empty .empty) (.node 826560 .empty .empty)) (.node 834952 (.node 830600
  .empty .empty) (.node 843144 .empty .empty)))) (.node 891224 (.node 889992 (.node 863432 (.node 859200
  .empty .empty) (.node 888968 .empty .empty)) (.node 890944 (.node 890048 .empty .empty) (.node 891080 .empty
  .empty))) (.node 892040 (.node 891904 (.node 891272 .empty .empty) (.node 891968 .empty .empty)) (.node
  892104 (.node 892096 .empty .empty) (.node 892248 .empty .empty)))))))) (.node 1026386 (.node 965848 (.node
  912584 (.node 900296 (.node 896712 (.node 896136 (.node 894088 (.node 892360 (.node 892352 .empty .empty)
  .empty) (.node 895176 .empty .empty)) (.node 896392 (.node 896200 .empty .empty) (.node 896456 .empty
  .empty))) (.node 898760 (.node 898248 (.node 898184 .empty .empty) (.node 898264 .empty .empty)) (.node
  899416 (.node 899272 .empty .empty) (.node 900232 .empty .empty)))) (.node 900562 (.node 900488 (.node
  900434 (.node 900312 .empty .empty) (.node 900440 .empty .empty)) (.node 900544 (.node 900506 .empty .empty)
  (.node 900552 .empty .empty))) (.node 908480 (.node 900808 (.node 900568 .empty .empty) (.node 908352 .empty
  .empty)) (.node 908680 (.node 908488 .empty .empty) (.node 912520 .empty .empty))))) (.node 957632 (.node
  933056 (.node 920576 (.node 912840 (.node 912776 (.node 912600 .empty .empty) .empty) (.node 912968 .empty
  .empty)) (.node 924808 (.node 922816 .empty .empty) (.node 924864 .empty .empty))) (.node 953536 (.node
  953344 (.node 952384 .empty .empty) (.node 953408 .empty .empty)) (.node 956616 (.node 955584 .empty .empty)
  (.node 957576 .empty .empty)))) (.node 961992 (.node 961736 (.node 957912 (.node 957640 .empty .empty)
  (.node 961672 .empty .empty)) (.node 961928 (.node 961880 .empty .empty) (.node 961984 .empty .empty)))
  (.node 963784 (.node 962248 (.node 962002 .empty .empty) (.node 963776 .empty .empty)) (.node 965824 (.node
  965768 .empty .empty) (.node 965832 .empty .empty)))))) (.node 998744 (.node 988352 (.node 978264 (.node
  969792 (.node 966104 (.node 966098 (.node 965976 .empty .empty) .empty) (.node 966344 .empty .empty)) (.node
  974024 (.node 974016 .empty .empty) (.node 974162 .empty .empty))) (.node 980160 (.node 978376 (.node 978312
  .empty .empty) (.node 978504 .empty .empty)) (.node 986176 (.node 984064 .empty .empty) (.node 988296 .empty
  .empty)))) (.node 994642 (.node 990552 (.node 990272 (.node 989384 .empty .empty) (.node 990408 .empty
  .empty)) (.node 990664 (.node 990600 .empty .empty) (.node 994504 .empty .empty))) (.node 996544 (.node
  994760 (.node 994648 .empty .empty) (.node 994770 .empty .empty)) (.node 998464 (.node 996552 .empty .empty)
  (.node 998600 .empty .empty))))) (.node 1022152 (.node 1017920 (.node 1011032 (.node 998874 (.node 998856
  .empty .empty) (.node 1006984 .empty .empty)) (.node 1015808 (.node 1012928 .empty .empty) (.node 1016832
  .empty .empty))) (.node 1020040 (.node 1018944 (.node 1018880 .empty .empty) (.node 1019072 .empty .empty))
  (.node 1021120 (.node 1021064 .empty .empty) (.node 1022016 .empty .empty)))) (.node 1023320 (.node 1023040
  (.node 1022344 (.node 1022296 .empty .empty) (.node 1022976 .empty .empty)) (.node 1023168 (.node 1023112
  .empty .empty) (.node 1023176 .empty .empty))) (.node 1023448 (.node 1023424 (.node 1023368 .empty .empty)
  (.node 1023432 .empty .empty)) (.node 1025416 (.node 1025160 .empty .empty) (.node 1026248 .empty
  .empty))))))) (.node 1045976 (.node 1031578 (.node 1029592 (.node 1027544 (.node 1027464 (.node 1027410
  (.node 1027272 (.node 1027208 .empty .empty) .empty) (.node 1027416 .empty .empty)) (.node 1027528 (.node
  1027520 .empty .empty) (.node 1027538 .empty .empty))) (.node 1029312 (.node 1028288 (.node 1027784 .empty
  .empty) (.node 1029256 .empty .empty)) (.node 1029336 (.node 1029320 .empty .empty) (.node 1029586 .empty
  .empty)))) (.node 1031232 (.node 1030488 (.node 1030208 (.node 1029832 .empty .empty) (.node 1030344 .empty
  .empty)) (.node 1030618 (.node 1030600 .empty .empty) (.node 1031168 .empty .empty))) (.node 1031384 (.node
  1031360 (.node 1031304 .empty .empty) (.node 1031368 .empty .empty)) (.node 1031512 (.node 1031506 .empty
  .empty) (.node 1031560 .empty .empty))))) (.node 1039552 (.node 1032128 (.node 1031640 (.node 1031624 (.node
  1031616 .empty .empty) (.node 1031634 .empty .empty)) (.node 1031672 (.node 1031642 .empty .empty) (.node
  1031880 .empty .empty))) (.node 1032154 (.node 1032146 (.node 1032136 .empty .empty) (.node 1032152 .empty
  .empty)) (.node 1035328 (.node 1032170 .empty .empty) (.node 1039424 .empty .empty)))) (.node 1043672 (.node
  1041800 (.node 1039698 (.node 1039560 .empty .empty) (.node 1039752 .empty .empty)) (.node 1043592 (.node
  1041864 .empty .empty) (.node 1043656 .empty .empty))) (.node 1043928 (.node 1043848 (.node 1043800 .empty
  .empty) (.node 1043912 .empty .empty)) (.node 1044040 (.node 1043930 .empty .empty) (.node 1045696 .empty
  .empty)))))) (.node 1278976 (.node 1048056 (.node 1047896 (.node 1047744 (.node 1047616 (.node 1047552
  (.node 1046872 .empty .empty) .empty) (.node 1047688 .empty .empty)) (.node 1047768 (.node 1047752 .empty
  .empty) (.node 1047890 .empty .empty))) (.node 1048008 (.node 1047962 (.node 1047944 .empty .empty) (.node
  1048000 .empty .empty)) (.node 1048024 (.node 1048018 .empty .empty) (.node 1048026 .empty .empty)))) (.node
  1082368 (.node 1048280 (.node 1048136 (.node 1048058 .empty .empty) (.node 1048264 .empty .empty)) (.node
  1048408 (.node 1048282 .empty .empty) (.node 1048426 .empty .empty))) (.node 1215488 (.node 1149952 (.node
  1147904 .empty .empty) (.node 1150016 .empty .empty)) (.node 1217672 (.node 1215552 .empty .empty) (.node
  1251392 .empty .empty))))) (.node 1382464 (.node 1285256 (.node 1284160 (.node 1281088 (.node 1281024 .empty
  .empty) (.node 1283208 .empty .empty)) (.node 1285120 (.node 1284296 .empty .empty) (.node 1285184 .empty
  .empty))) (.node 1350792 (.node 1285320 (.node 1285312 .empty .empty) (.node 1285512 .empty .empty)) (.node
  1352840 (.node 1351048 .empty .empty) (.node 1353096 .empty .empty)))) (.node 1416536 (.node 1416256 (.node
  1415368 (.node 1415232 .empty .empty) (.node 1416192 .empty .empty)) (.node 1416384 (.node 1416328 .empty
  .empty) (.node 1416392 .empty .empty))) (.node 1420424 (.node 1418376 (.node 1416584 .empty .empty) (.node
  1418632 .empty .empty)) (.node 1420626 (.node 1420488 .empty .empty) (.node 1420632 .empty .empty)))))))))
  (.node 1949120 (.node 1783000 (.node 1555592 (.node 1521864 (.node 1486296 (.node 1481864 (.node 1477632
  (.node 1444864 (.node 1420760 (.node 1420744 .empty .empty) .empty) (.node 1449152 .empty .empty)) (.node
  1479816 (.node 1477696 .empty .empty) (.node 1480904 .empty .empty))) (.node 1485960 (.node 1481928 (.node
  1481920 .empty .empty) (.node 1483912 .empty .empty)) (.node 1486216 (.node 1486024 .empty .empty) (.node
  1486280 .empty .empty)))) (.node 1514888 (.node 1488088 (.node 1488064 (.node 1488008 .empty .empty) (.node
  1488072 .empty .empty)) (.node 1514560 (.node 1513536 .empty .empty) (.node 1514632 .empty .empty))) (.node
  1520840 (.node 1519048 (.node 1518936 .empty .empty) (.node 1520832 .empty .empty)) (.node 1521112 (.node
  1520856 .empty .empty) (.node 1521728 .empty .empty))))) (.node 1551560 (.node 1547400 (.node 1546304 (.node
  1543232 (.node 1543168 (.node 1541120 .empty .empty) .empty) (.node 1545352 .empty .empty)) (.node 1547264
  (.node 1546440 .empty .empty) (.node 1547328 .empty .empty))) (.node 1547656 (.node 1547464 (.node 1547456
  .empty .empty) (.node 1547608 .empty .empty)) (.node 1549704 (.node 1549448 .empty .empty) (.node 1551496
  .empty .empty)))) (.node 1553608 (.node 1551816 (.node 1551704 (.node 1551698 .empty .empty) (.node 1551752
  .empty .empty)) (.node 1553544 (.node 1551832 .empty .empty) (.node 1553600 .empty .empty))) (.node 1554632
  (.node 1553880 (.node 1553624 .empty .empty) (.node 1554496 .empty .empty)) (.node 1555456 (.node 1554776
  .empty .empty) (.node 1555520 .empty .empty)))))) (.node 1684672 (.node 1620032 (.node 1555912 (.node
  1555800 (.node 1555672 (.node 1555656 (.node 1555648 .empty .empty) .empty) (.node 1555794 .empty .empty))
  (.node 1555866 (.node 1555848 .empty .empty) (.node 1555904 .empty .empty))) (.node 1555960 (.node 1555928
  (.node 1555922 .empty .empty) (.node 1555930 .empty .empty)) (.node 1611840 (.node 1556168 .empty .empty)
  (.node 1612864 .empty .empty)))) (.node 1677376 (.node 1674304 (.node 1623104 (.node 1621056 .empty .empty)
  (.node 1673280 .empty .empty)) (.node 1676424 (.node 1674432 .empty .empty) (.node 1676480 .empty .empty)))
  (.node 1678536 (.node 1678400 (.node 1677512 .empty .empty) (.node 1678528 .empty .empty)) (.node 1682632
  (.node 1682568 .empty .empty) (.node 1683648 .empty .empty))))) (.node 1752256 (.node 1690688 (.node 1686592
  (.node 1685568 (.node 1684680 .empty .empty) (.node 1685704 .empty .empty)) (.node 1686728 (.node 1686720
  .empty .empty) (.node 1688640 .empty .empty))) (.node 1749184 (.node 1690824 (.node 1690816 .empty .empty)
  (.node 1744064 .empty .empty)) (.node 1750216 (.node 1750208 .empty .empty) (.node 1751240 .empty .empty))))
  (.node 1776008 (.node 1756352 (.node 1752402 (.node 1752264 .empty .empty) (.node 1756224 .empty .empty))
  (.node 1758546 (.node 1756360 .empty .empty) (.node 1774784 .empty .empty))) (.node 1781128 (.node 1777032
  (.node 1776704 .empty .empty) (.node 1780872 .empty .empty)) (.node 1782976 (.node 1782920 .empty .empty)
  (.node 1782984 .empty .empty))))))) (.node 1826264 (.node 1817032 (.node 1809864 (.node 1808448 (.node
  1805376 (.node 1792392 (.node 1791168 (.node 1785224 .empty .empty) .empty) (.node 1804352 .empty .empty))
  (.node 1807496 (.node 1805504 .empty .empty) (.node 1807552 .empty .empty))) (.node 1809600 (.node 1808776
  (.node 1808584 .empty .empty) (.node 1809472 .empty .empty)) (.node 1809800 (.node 1809608 .empty .empty)
  (.node 1809856 .empty .empty)))) (.node 1814720 (.node 1813896 (.node 1813640 (.node 1809880 .empty .empty)
  (.node 1813704 .empty .empty)) (.node 1813960 (.node 1813952 .empty .empty) (.node 1813970 .empty .empty)))
  (.node 1815768 (.node 1815744 (.node 1815688 .empty .empty) (.node 1815752 .empty .empty)) (.node 1816640
  (.node 1816018 .empty .empty) (.node 1816776 .empty .empty))))) (.node 1819712 (.node 1817944 (.node 1817792
  (.node 1817664 (.node 1817600 .empty .empty) (.node 1817736 .empty .empty)) (.node 1817816 (.node 1817800
  .empty .empty) (.node 1817938 .empty .empty))) (.node 1818056 (.node 1818010 (.node 1817992 .empty .empty)
  (.node 1818048 .empty .empty)) (.node 1818072 (.node 1818066 .empty .empty) (.node 1818074 .empty .empty))))
  (.node 1825856 (.node 1823936 (.node 1821888 (.node 1821760 .empty .empty) (.node 1821896 .empty .empty))
  (.node 1824082 (.node 1823944 .empty .empty) (.node 1825160 .empty .empty))) (.node 1826184 (.node 1825992
  (.node 1825984 .empty .empty) (.node 1826130 .empty .empty)) (.node 1826248 (.node 1826240 .empty .empty)
  (.node 1826258 .empty .empty)))))) (.node 1940544 (.node 1883528 (.node 1875400 (.node 1875008 (.node
  1873984 (.node 1873088 (.node 1826266 .empty .empty) .empty) (.node 1874944 .empty .empty)) (.node 1875136
  (.node 1875080 .empty .empty) (.node 1875336 .empty .empty))) (.node 1879496 (.node 1879176 (.node 1877384
  .empty .empty) (.node 1879432 .empty .empty)) (.node 1882568 (.node 1881288 .empty .empty) (.node 1883336
  .empty .empty)))) (.node 1893832 (.node 1890696 (.node 1887432 (.node 1883592 .empty .empty) (.node 1889472
  .empty .empty)) (.node 1891784 (.node 1891720 .empty .empty) (.node 1893768 .empty .empty))) (.node 1922240
  (.node 1905856 (.node 1893960 .empty .empty) (.node 1907776 .empty .empty)) (.node 1939520 (.node 1938624
  .empty .empty) (.node 1940480 .empty .empty))))) (.node 1946760 (.node 1943752 (.node 1940928 (.node 1940672
  (.node 1940616 .empty .empty) (.node 1940872 .empty .empty)) (.node 1942664 (.node 1940936 .empty .empty)
  (.node 1942920 .empty .empty))) (.node 1944968 (.node 1944776 (.node 1944712 .empty .empty) (.node 1944920
  .empty .empty)) (.node 1945048 (.node 1945032 .empty .empty) (.node 1945288 .empty .empty)))) (.node 1948104
  (.node 1947096 (.node 1946840 (.node 1946824 .empty .empty) (.node 1947090 .empty .empty)) (.node 1947848
  (.node 1947336 .empty .empty) (.node 1947992 .empty .empty))) (.node 1949010 (.node 1948872 (.node 1948808
  .empty .empty) (.node 1948888 .empty .empty)) (.node 1949064 (.node 1949016 .empty .empty) (.node 1949082
  .empty .empty)))))))) (.node 2074824 (.node 2022866 (.node 1973384 (.node 1959304 (.node 1957056 (.node
  1952968 (.node 1949144 (.node 1949138 (.node 1949128 .empty .empty) .empty) (.node 1949384 .empty .empty))
  (.node 1956232 (.node 1955008 .empty .empty) (.node 1956928 .empty .empty))) (.node 1957320 (.node 1957256
  (.node 1957064 .empty .empty) (.node 1957312 .empty .empty)) (.node 1957336 (.node 1957330 .empty .empty)
  (.node 1957338 .empty .empty)))) (.node 1961416 (.node 1961160 (.node 1959496 (.node 1959368 .empty .empty)
  (.node 1961096 .empty .empty)) (.node 1961304 (.node 1961176 .empty .empty) (.node 1961352 .empty .empty)))
  (.node 1961672 (.node 1961434 (.node 1961432 .empty .empty) (.node 1961544 .empty .empty)) (.node 1961690
  (.node 1961688 .empty .empty) (.node 1969152 .empty .empty))))) (.node 2012360 (.node 2010248 (.node 1989824
  (.node 1981632 (.node 1979584 (.node 1973440 .empty .empty) .empty) (.node 1985728 .empty .empty)) (.node
  2006152 (.node 2001920 .empty .empty) (.node 2006208 .empty .empty))) (.node 2010568 (.node 2010504 (.node
  2010456 .empty .empty) (.node 2010560 .empty .empty)) (.node 2010824 (.node 2010584 .empty .empty) (.node
  2012352 .empty .empty)))) (.node 2014680 (.node 2014408 (.node 2014344 (.node 2013528 .empty .empty) (.node
  2014400 .empty .empty)) (.node 2014552 (.node 2014424 .empty .empty) (.node 2014674 .empty .empty))) (.node
  2018504 (.node 2018368 (.node 2014920 .empty .empty) (.node 2018496 .empty .empty)) (.node 2022600 (.node
  2022592 .empty .empty) (.node 2022738 .empty .empty)))))) (.node 2059608 (.node 2036928 (.node 2027080
  (.node 2026944 (.node 2026840 (.node 2022874 (.node 2022872 .empty .empty) .empty) (.node 2026888 .empty
  .empty)) (.node 2026962 (.node 2026952 .empty .empty) (.node 2026968 .empty .empty))) (.node 2028736 (.node
  2027224 (.node 2027208 .empty .empty) (.node 2027226 .empty .empty)) (.node 2029272 (.node 2029016 .empty
  .empty) (.node 2029418 .empty .empty)))) (.node 2045400 (.node 2043224 (.node 2039176 (.node 2038848 .empty
  .empty) (.node 2039240 .empty .empty)) (.node 2045120 (.node 2043336 .empty .empty) (.node 2045128 .empty
  .empty))) (.node 2047432 (.node 2047176 (.node 2047040 .empty .empty) (.node 2047320 .empty .empty)) (.node
  2055560 (.node 2053312 .empty .empty) (.node 2055624 .empty .empty))))) (.node 2070728 (.node 2066496 (.node
  2062040 (.node 2061504 (.node 2059720 .empty .empty) (.node 2061784 .empty .empty)) (.node 2064384 (.node
  2062680 .empty .empty) (.node 2065408 .empty .empty))) (.node 2068616 (.node 2067520 (.node 2067456 .empty
  .empty) (.node 2067648 .empty .empty)) (.node 2069696 (.node 2069640 .empty .empty) (.node 2070592 .empty
  .empty)))) (.node 2071896 (.node 2071616 (.node 2070920 (.node 2070872 .empty .empty) (.node 2071552 .empty
  .empty)) (.node 2071744 (.node 2071688 .empty .empty) (.node 2071752 .empty .empty))) (.node 2072024 (.node
  2072000 (.node 2071944 .empty .empty) (.node 2072008 .empty .empty)) (.node 2073736 (.node 2072056 .empty
  .empty) (.node 2073992 .empty .empty))))))) (.node 2088402 (.node 2080136 (.node 2078162 (.node 2076114
  (.node 2075992 (.node 2075848 (.node 2075784 (.node 2074962 .empty .empty) .empty) (.node 2075986 .empty
  .empty)) (.node 2076096 (.node 2076040 .empty .empty) (.node 2076104 .empty .empty))) (.node 2077832 (.node
  2076360 (.node 2076120 .empty .empty) (.node 2076864 .empty .empty)) (.node 2077896 (.node 2077888 .empty
  .empty) (.node 2077912 .empty .empty)))) (.node 2079744 (.node 2078920 (.node 2078408 (.node 2078168 .empty
  .empty) (.node 2078784 .empty .empty)) (.node 2079176 (.node 2079064 .empty .empty) (.node 2079194 .empty
  .empty))) (.node 2079944 (.node 2079880 (.node 2079808 .empty .empty) (.node 2079936 .empty .empty)) (.node
  2080082 (.node 2079960 .empty .empty) (.node 2080088 .empty .empty))))) (.node 2080746 (.node 2080250 (.node
  2080210 (.node 2080192 (.node 2080154 .empty .empty) (.node 2080200 .empty .empty)) (.node 2080218 (.node
  2080216 .empty .empty) (.node 2080248 .empty .empty))) (.node 2080722 (.node 2080704 (.node 2080456 .empty
  .empty) (.node 2080712 .empty .empty)) (.node 2080730 (.node 2080728 .empty .empty) (.node 2080734 .empty
  .empty)))) (.node 2087304 (.node 2084040 (.node 2083904 (.node 2081856 .empty .empty) (.node 2084032 .empty
  .empty)) (.node 2086088 (.node 2086080 .empty .empty) (.node 2086226 .empty .empty))) (.node 2088274 (.node
  2088128 (.node 2088000 .empty .empty) (.node 2088136 .empty .empty)) (.node 2088384 (.node 2088328 .empty
  .empty) (.node 2088392 .empty .empty)))))) (.node 2096264 (.node 2092744 (.node 2092376 (.node 2090568
  (.node 2090376 (.node 2088410 (.node 2088408 .empty .empty) .empty) (.node 2090440 .empty .empty)) (.node
  2092232 (.node 2092168 .empty .empty) (.node 2092248 .empty .empty))) (.node 2092498 (.node 2092480 (.node
  2092424 .empty .empty) (.node 2092488 .empty .empty)) (.node 2092506 (.node 2092504 .empty .empty) (.node
  2092616 .empty .empty)))) (.node 2094808 (.node 2094272 (.node 2092762 (.node 2092760 .empty .empty) (.node
  2093248 .empty .empty)) (.node 2094552 (.node 2094546 .empty .empty) (.node 2094792 .empty .empty))) (.node
  2095560 (.node 2094954 (.node 2094810 .empty .empty) (.node 2095448 .empty .empty)) (.node 2096128 (.node
  2095960 .empty .empty) (.node 2096192 .empty .empty))))) (.node 2096840 (.node 2096576 (.node 2096466 (.node
  2096328 (.node 2096320 .empty .empty) (.node 2096344 .empty .empty)) (.node 2096520 (.node 2096472 .empty
  .empty) (.node 2096538 .empty .empty))) (.node 2096602 (.node 2096594 (.node 2096584 .empty .empty) (.node
  2096600 .empty .empty)) (.node 2096634 (.node 2096632 .empty .empty) (.node 2096712 .empty .empty)))) (.node
  2097112 (.node 2097002 (.node 2096858 (.node 2096856 .empty .empty) (.node 2096984 .empty .empty)) (.node
  2097096 (.node 2097088 .empty .empty) (.node 2097106 .empty .empty))) (.node 2097144 (.node 2097118 (.node
  2097114 .empty .empty) (.node 2097130 .empty .empty)) (.node 2097150 (.node 2097146 .empty .empty) (.node
  2097151 .empty .empty))))))))))

end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour.Census
