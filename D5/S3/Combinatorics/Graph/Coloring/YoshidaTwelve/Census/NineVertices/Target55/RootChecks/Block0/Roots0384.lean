/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots0384
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots0384.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots0384

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 1244), (1, leaf 1237)],
  branch [(0, leaf 1289), (1, leaf 1290)],
  branch [(0, leaf 1291), (1, leaf 1292), (3, leaf 1293), (7, leaf 1294), (15, leaf 1295), (31, leaf 1265)],
  branch [(0, leaf 1266), (1, leaf 1267)],
  branch [(0, leaf 1296), (1, leaf 1281)],
  branch [(0, leaf 1268), (1, leaf 1237)],
  branch [(0, leaf 1224), (1, leaf 1225), (3, leaf 1226), (7, leaf 1227), (15, leaf 1228), (31, leaf 1229)],
  branch [(0, leaf 1269), (1, leaf 1270), (3, leaf 1271), (7, leaf 1272), (15, leaf 1273), (31, leaf 1274)],
  branch [(0, leaf 1230), (1, leaf 1231), (3, leaf 1232), (7, leaf 1233), (15, leaf 1234), (31, leaf 1235)],
  branch [(0, leaf 1250), (1, leaf 1281)],
  branch [(0, leaf 1236), (1, leaf 1237)],
  branch [(0, leaf 1297), (1, leaf 1298)],
  branch [(0, leaf 1299), (1, leaf 1300), (2, leaf 1301), (3, leaf 1302), (7, leaf 1303), (15, leaf 1304), (31, leaf 1265)],
  branch [(0, leaf 1266), (1, leaf 1267)],
  branch [(0, leaf 1268), (1, leaf 1237)],
  branch [(0, leaf 1305), (128, branch [(0, leaf 1073), (1, leaf 1074)]), (129, leaf 1306), (130, leaf 1307), (131, leaf 1308), (132, leaf 1309), (135, leaf 1310), (136, leaf 1311), (143, leaf 1312), (144, leaf 1313), (160, branch [(0, leaf
    1073), (1, leaf 1074)]), (192, branch [(0, leaf 1073), (1, leaf 1074)]), (224, branch [(0, leaf 1073), (1, leaf 1074)])],
  branch [(0, leaf 1314), (1, leaf 1315), (3, leaf 1316), (7, leaf 1317), (15, leaf 1318), (31, leaf 1319)],
  branch [(0, leaf 1320), (1, leaf 1321), (3, leaf 1322), (7, leaf 1323), (15, leaf 1324), (31, leaf 1325)],
  branch [(0, leaf 1314), (1, leaf 1326)],
  branch [(0, leaf 1327), (1, leaf 1328)],
  branch [(0, leaf 1314), (1, leaf 1315), (3, leaf 1316), (7, leaf 1317), (15, leaf 1318), (31, leaf 1319)],
  branch [(0, leaf 1327), (1, leaf 1329), (3, leaf 1330), (7, leaf 1331), (15, leaf 1332), (31, leaf 1333)],
  branch [(0, leaf 1334), (1, leaf 1335), (3, leaf 1336), (7, leaf 1337), (15, leaf 1338), (31, leaf 1339)],
  branch [(0, leaf 1340), (1, leaf 1328)],
  branch [(0, leaf 1334), (1, leaf 1341)],
  branch [(0, leaf 1340), (1, leaf 1342), (3, leaf 1343), (7, leaf 1344), (15, leaf 1345), (31, leaf 1333)],
  branch [(0, leaf 1334), (1, leaf 1341)],
  branch [(0, leaf 1346), (1, leaf 1347), (3, leaf 1348), (7, leaf 1349), (15, leaf 1350), (31, leaf 1351)],
  branch [(0, leaf 1352), (1, leaf 1353)],
  branch [(0, leaf 1320), (1, leaf 1321), (3, leaf 1322), (7, leaf 1323), (15, leaf 1324), (31, leaf 1325)],
  branch [(0, leaf 1354), (1, leaf 1355), (3, leaf 1356), (7, leaf 1357), (15, leaf 1358), (31, leaf 1333)],
  branch [(0, leaf 1314), (1, leaf 1326)],
  branch [(0, leaf 1327), (1, leaf 1328)],
  branch [(0, leaf 1334), (1, leaf 1341)],
  branch [(0, leaf 1314), (1, leaf 1315), (3, leaf 1316), (7, leaf 1317), (15, leaf 1318), (31, leaf 1319)],
  branch [(0, leaf 1327), (1, leaf 1329), (3, leaf 1330), (7, leaf 1331), (15, leaf 1332), (31, leaf 1333)],
  branch [(0, leaf 1340), (1, leaf 1328)],
  branch [(0, leaf 1359), (1, leaf 1360)],
  branch [(0, leaf 1361), (1, leaf 1362), (3, leaf 1363), (7, leaf 1364), (15, leaf 1365), (31, leaf 1351)],
  branch [(0, leaf 1352), (1, leaf 1353)],
  branch [(0, leaf 1366), (1, leaf 1328)],
  branch [(0, leaf 1320), (1, leaf 1321), (3, leaf 1322), (7, leaf 1323), (15, leaf 1324), (31, leaf 1325)],
  branch [(0, leaf 1314), (1, leaf 1326)],
  branch [(0, leaf 1327), (1, leaf 1328)],
  branch [(0, leaf 1367), (1, leaf 1368)],
  branch [(0, leaf 1369), (1, leaf 1370), (2, leaf 1371), (3, leaf 1372), (7, leaf 1373), (15, leaf 1374), (31, leaf 1351)],
  branch [(0, leaf 1352), (1, leaf 1353)],
  branch [(0, leaf 1375), (128, branch [(0, leaf 1075), (1, leaf 1076)]), (129, leaf 1376), (130, leaf 1377), (131, leaf 1378), (132, leaf 1379), (135, leaf 1380), (136, leaf 1381), (143, leaf 1382), (144, leaf 1383), (159, leaf 1384),
    (160, branch [(0, leaf 1075), (1, leaf 1076)]), (191, leaf 1385), (192, branch [(0, leaf 1075), (1, leaf 1076)]), (224, branch [(0, leaf 1075), (1, leaf 1076)]), (255, leaf 1386)],
  branch [(0, leaf 1387), (1, leaf 1388), (3, leaf 1389), (7, leaf 1390), (15, leaf 1391), (31, leaf 1392)],
  branch [(0, leaf 1393), (1, leaf 1394), (3, leaf 1395), (7, leaf 1396), (15, leaf 1397), (31, leaf 1398)],
  branch [(0, leaf 1399), (1, leaf 1400), (3, leaf 1401), (7, leaf 1402), (15, leaf 1403), (31, leaf 1404)],
  branch [(0, leaf 1405), (1, leaf 1406), (3, leaf 1407), (7, leaf 1408), (15, leaf 1409), (31, leaf 1410)],
  branch [(0, leaf 1405), (1, leaf 1411)],
  branch [(0, leaf 1412), (1, leaf 1413), (3, leaf 1414), (7, leaf 1415), (15, leaf 1416), (31, leaf 1417)],
  branch [(0, leaf 1418), (1, leaf 1419)],
  branch [(0, leaf 1420), (1, leaf 1421)],
  branch [(0, leaf 1387), (1, leaf 1388), (3, leaf 1389), (7, leaf 1390), (15, leaf 1391), (31, leaf 1392)],
  branch [(0, leaf 1393), (1, leaf 1394), (3, leaf 1395), (7, leaf 1396), (15, leaf 1397), (31, leaf 1398)],
  branch [(0, leaf 1422), (1, leaf 1423), (3, leaf 1424), (7, leaf 1425), (15, leaf 1426), (31, leaf 1427)],
  branch [(0, leaf 1428), (1, leaf 1421)],
  branch [(0, leaf 1405), (1, leaf 1411)],
  branch [(0, leaf 1387), (1, leaf 1388), (3, leaf 1389), (7, leaf 1390), (15, leaf 1391), (31, leaf 1392)],
  branch [(0, leaf 1393), (1, leaf 1394), (3, leaf 1395), (7, leaf 1396), (15, leaf 1397), (31, leaf 1398)],
  branch [(0, leaf 1429), (1, leaf 1430)],
  branch [(0, leaf 1431), (1, leaf 1432), (3, leaf 1433), (7, leaf 1434), (15, leaf 1435), (31, leaf 1417)],
  branch [(0, leaf 1418), (1, leaf 1419)],
  branch [(0, leaf 1420), (1, leaf 1421)],
  branch [(0, leaf 1412), (1, leaf 1413), (3, leaf 1414), (7, leaf 1415), (15, leaf 1416), (31, leaf 1417)],
  branch [(0, leaf 1418), (1, leaf 1419)],
  branch [(0, leaf 1420), (1, leaf 1421)],
  branch [(0, leaf 1387), (1, leaf 1388), (3, leaf 1389), (7, leaf 1390), (15, leaf 1391), (31, leaf 1392)],
  branch [(0, leaf 1393), (1, leaf 1394), (3, leaf 1395), (7, leaf 1396), (15, leaf 1397), (31, leaf 1398)],
  branch [(0, leaf 1422), (1, leaf 1423), (3, leaf 1424), (7, leaf 1425), (15, leaf 1426), (31, leaf 1427)],
  branch [(0, leaf 1428), (1, leaf 1421)],
  branch [(0, leaf 1405), (1, leaf 1411)],
  branch [(0, leaf 1297), (1, leaf 1298)],
  branch [(0, leaf 1429), (1, leaf 1430)],
  branch [(0, leaf 1436), (1, leaf 1437), (2, leaf 1438), (3, leaf 1439), (7, leaf 1440), (15, leaf 1441), (31, leaf 1417)],
  branch [(0, leaf 1418), (1, leaf 1419)],
  branch [(0, leaf 1420), (1, leaf 1421)],
  branch [(0, leaf 1442), (128, branch [(0, leaf 1077), (1, leaf 1078)]), (129, leaf 1443), (130, leaf 1444), (131, leaf 1445), (132, leaf 1446), (135, leaf 1447), (136, leaf 1448), (143, leaf 1449), (144, leaf 1450), (160, branch [(0, leaf
    1077), (1, leaf 1078)]), (192, branch [(0, leaf 1077), (1, leaf 1078)]), (224, branch [(0, leaf 1077), (1, leaf 1078)])],
  branch [(0, leaf 1451), (1, leaf 1452), (3, leaf 1453), (7, leaf 1454), (15, leaf 1455), (31, leaf 1456)],
  branch [(0, leaf 1457), (1, leaf 1458)],
  branch [(0, leaf 1457), (1, leaf 1459), (3, leaf 1460), (7, leaf 1461), (15, leaf 1462), (31, leaf 1456)],
  branch [(0, leaf 1463), (1, leaf 1458)],
  branch [(0, leaf 1464), (1, leaf 1458)],
  branch [(0, leaf 1465), (1, leaf 1466), (3, leaf 1467), (7, leaf 1468), (15, leaf 1469), (31, leaf 1470)],
  branch [(0, leaf 1471), (1, leaf 1472)],
  branch [(0, leaf 1473), (1, leaf 1474)],
  branch [(0, leaf 1475), (1, leaf 1458)],
  branch [(0, leaf 1476), (1, leaf 1477), (3, leaf 1478), (7, leaf 1479), (15, leaf 1480), (31, leaf 1481)],
  branch [(0, leaf 1482), (1, leaf 1483), (3, leaf 1484), (7, leaf 1485), (15, leaf 1486), (31, leaf 1487)],
  branch [(0, leaf 1451), (1, leaf 1452), (3, leaf 1453), (7, leaf 1454), (15, leaf 1455), (31, leaf 1456)],
  branch [(0, leaf 1488), (1, leaf 1489)],
  branch [(0, leaf 1490), (1, leaf 1474)],
  branch [(0, leaf 1457), (1, leaf 1458)],
  branch [(0, leaf 1464), (1, leaf 1458)],
  branch [(0, leaf 1476), (1, leaf 1477), (3, leaf 1478), (7, leaf 1479), (15, leaf 1480), (31, leaf 1481)],
  branch [(0, leaf 1482), (1, leaf 1483), (3, leaf 1484), (7, leaf 1485), (15, leaf 1486), (31, leaf 1487)],
  branch [(0, leaf 1451), (1, leaf 1452), (3, leaf 1453), (7, leaf 1454), (15, leaf 1455), (31, leaf 1456)],
  branch [(0, leaf 1488), (1, leaf 1489)],
  branch [(0, leaf 1490), (1, leaf 1474)],
  branch [(0, leaf 1457), (1, leaf 1458)],
  branch [(0, leaf 1488), (1, leaf 1491), (3, leaf 1492), (7, leaf 1493), (15, leaf 1494), (31, leaf 1495)],
  branch [(0, leaf 1496), (1, leaf 1497)],
  branch [(0, leaf 1498), (1, leaf 1499), (3, leaf 1500), (7, leaf 1501), (15, leaf 1502), (31, leaf 1470)],
  branch [(0, leaf 1471), (1, leaf 1472)],
  branch [(0, leaf 1473), (1, leaf 1474)],
  branch [(0, leaf 1475), (1, leaf 1458)],
  branch [(0, leaf 1465), (1, leaf 1466), (3, leaf 1467), (7, leaf 1468), (15, leaf 1469), (31, leaf 1470)],
  branch [(0, leaf 1471), (1, leaf 1472)],
  branch [(0, leaf 1473), (1, leaf 1474)],
  branch [(0, leaf 1475), (1, leaf 1458)],
  branch [(0, leaf 1476), (1, leaf 1477), (3, leaf 1478), (7, leaf 1479), (15, leaf 1480), (31, leaf 1481)],
  branch [(0, leaf 1482), (1, leaf 1483), (3, leaf 1484), (7, leaf 1485), (15, leaf 1486), (31, leaf 1487)],
  branch [(0, leaf 1451), (1, leaf 1452), (3, leaf 1453), (7, leaf 1454), (15, leaf 1455), (31, leaf 1456)],
  branch [(0, leaf 1488), (1, leaf 1489)],
  branch [(0, leaf 1490), (1, leaf 1474)],
  branch [(0, leaf 1457), (1, leaf 1458)],
  branch [(0, leaf 1464), (1, leaf 1458)],
  branch [(0, leaf 1503), (1, leaf 1504)],
  branch [(0, leaf 1496), (1, leaf 1497)],
  branch [(0, leaf 1505), (1, leaf 1506), (2, leaf 1507), (3, leaf 1508), (7, leaf 1509), (15, leaf 1510), (31, leaf 1470)],
  branch [(0, leaf 1471), (1, leaf 1472)],
  branch [(0, leaf 1473), (1, leaf 1474)],
  branch [(0, leaf 1475), (1, leaf 1458)],
  branch [(0, leaf 1511), (128, branch [(0, leaf 1075), (1, leaf 1079)]), (129, leaf 1512), (130, leaf 1513), (131, leaf 1514), (132, leaf 1515), (135, leaf 1516), (136, leaf 1517), (144, leaf 1518), (160, branch [(0, leaf 1075), (1, leaf
    1079)]), (192, branch [(0, leaf 1075), (1, leaf 1079)]), (224, branch [(0, leaf 1075), (1, leaf 1079)])],
  branch [(0, leaf 1519), (1, leaf 1520)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 384) (leaf 0))

private theorem checked384_388 (i : Nat) (hl : 384 ≤ i) (hh : i < 388) :
    checkRoot i = true :=
  checkBlock_sound (start := 384) (count := 4) rfl i hl hh
private theorem checked388_392 (i : Nat) (hl : 388 ≤ i) (hh : i < 392) :
    checkRoot i = true :=
  checkBlock_sound (start := 388) (count := 4) rfl i hl hh
private theorem checked384_392 (i : Nat) (hl : 384 ≤ i) (hh : i < 392) :
    checkRoot i = true :=
  replay_split checked384_388 checked388_392 i hl hh
private theorem checked392_396 (i : Nat) (hl : 392 ≤ i) (hh : i < 396) :
    checkRoot i = true :=
  checkBlock_sound (start := 392) (count := 4) rfl i hl hh
private theorem checked396_400 (i : Nat) (hl : 396 ≤ i) (hh : i < 400) :
    checkRoot i = true :=
  checkBlock_sound (start := 396) (count := 4) rfl i hl hh
private theorem checked392_400 (i : Nat) (hl : 392 ≤ i) (hh : i < 400) :
    checkRoot i = true :=
  replay_split checked392_396 checked396_400 i hl hh
private theorem checked384_400 (i : Nat) (hl : 384 ≤ i) (hh : i < 400) :
    checkRoot i = true :=
  replay_split checked384_392 checked392_400 i hl hh
private theorem checked400_404 (i : Nat) (hl : 400 ≤ i) (hh : i < 404) :
    checkRoot i = true :=
  checkBlock_sound (start := 400) (count := 4) rfl i hl hh
private theorem checked404_408 (i : Nat) (hl : 404 ≤ i) (hh : i < 408) :
    checkRoot i = true :=
  checkBlock_sound (start := 404) (count := 4) rfl i hl hh
private theorem checked400_408 (i : Nat) (hl : 400 ≤ i) (hh : i < 408) :
    checkRoot i = true :=
  replay_split checked400_404 checked404_408 i hl hh
private theorem checked408_412 (i : Nat) (hl : 408 ≤ i) (hh : i < 412) :
    checkRoot i = true :=
  checkBlock_sound (start := 408) (count := 4) rfl i hl hh
private theorem checked412_416 (i : Nat) (hl : 412 ≤ i) (hh : i < 416) :
    checkRoot i = true :=
  checkBlock_sound (start := 412) (count := 4) rfl i hl hh
private theorem checked408_416 (i : Nat) (hl : 408 ≤ i) (hh : i < 416) :
    checkRoot i = true :=
  replay_split checked408_412 checked412_416 i hl hh
private theorem checked400_416 (i : Nat) (hl : 400 ≤ i) (hh : i < 416) :
    checkRoot i = true :=
  replay_split checked400_408 checked408_416 i hl hh
private theorem checked384_416 (i : Nat) (hl : 384 ≤ i) (hh : i < 416) :
    checkRoot i = true :=
  replay_split checked384_400 checked400_416 i hl hh
private theorem checked416_420 (i : Nat) (hl : 416 ≤ i) (hh : i < 420) :
    checkRoot i = true :=
  checkBlock_sound (start := 416) (count := 4) rfl i hl hh
private theorem checked420_424 (i : Nat) (hl : 420 ≤ i) (hh : i < 424) :
    checkRoot i = true :=
  checkBlock_sound (start := 420) (count := 4) rfl i hl hh
private theorem checked416_424 (i : Nat) (hl : 416 ≤ i) (hh : i < 424) :
    checkRoot i = true :=
  replay_split checked416_420 checked420_424 i hl hh
private theorem checked424_428 (i : Nat) (hl : 424 ≤ i) (hh : i < 428) :
    checkRoot i = true :=
  checkBlock_sound (start := 424) (count := 4) rfl i hl hh
private theorem checked428_432 (i : Nat) (hl : 428 ≤ i) (hh : i < 432) :
    checkRoot i = true :=
  checkBlock_sound (start := 428) (count := 4) rfl i hl hh
private theorem checked424_432 (i : Nat) (hl : 424 ≤ i) (hh : i < 432) :
    checkRoot i = true :=
  replay_split checked424_428 checked428_432 i hl hh
private theorem checked416_432 (i : Nat) (hl : 416 ≤ i) (hh : i < 432) :
    checkRoot i = true :=
  replay_split checked416_424 checked424_432 i hl hh
private theorem checked432_436 (i : Nat) (hl : 432 ≤ i) (hh : i < 436) :
    checkRoot i = true :=
  checkBlock_sound (start := 432) (count := 4) rfl i hl hh
private theorem checked436_440 (i : Nat) (hl : 436 ≤ i) (hh : i < 440) :
    checkRoot i = true :=
  checkBlock_sound (start := 436) (count := 4) rfl i hl hh
private theorem checked432_440 (i : Nat) (hl : 432 ≤ i) (hh : i < 440) :
    checkRoot i = true :=
  replay_split checked432_436 checked436_440 i hl hh
private theorem checked440_444 (i : Nat) (hl : 440 ≤ i) (hh : i < 444) :
    checkRoot i = true :=
  checkBlock_sound (start := 440) (count := 4) rfl i hl hh
private theorem checked444_448 (i : Nat) (hl : 444 ≤ i) (hh : i < 448) :
    checkRoot i = true :=
  checkBlock_sound (start := 444) (count := 4) rfl i hl hh
private theorem checked440_448 (i : Nat) (hl : 440 ≤ i) (hh : i < 448) :
    checkRoot i = true :=
  replay_split checked440_444 checked444_448 i hl hh
private theorem checked432_448 (i : Nat) (hl : 432 ≤ i) (hh : i < 448) :
    checkRoot i = true :=
  replay_split checked432_440 checked440_448 i hl hh
private theorem checked416_448 (i : Nat) (hl : 416 ≤ i) (hh : i < 448) :
    checkRoot i = true :=
  replay_split checked416_432 checked432_448 i hl hh
private theorem checked384_448 (i : Nat) (hl : 384 ≤ i) (hh : i < 448) :
    checkRoot i = true :=
  replay_split checked384_416 checked416_448 i hl hh
private theorem checked448_452 (i : Nat) (hl : 448 ≤ i) (hh : i < 452) :
    checkRoot i = true :=
  checkBlock_sound (start := 448) (count := 4) rfl i hl hh
private theorem checked452_456 (i : Nat) (hl : 452 ≤ i) (hh : i < 456) :
    checkRoot i = true :=
  checkBlock_sound (start := 452) (count := 4) rfl i hl hh
private theorem checked448_456 (i : Nat) (hl : 448 ≤ i) (hh : i < 456) :
    checkRoot i = true :=
  replay_split checked448_452 checked452_456 i hl hh
private theorem checked456_460 (i : Nat) (hl : 456 ≤ i) (hh : i < 460) :
    checkRoot i = true :=
  checkBlock_sound (start := 456) (count := 4) rfl i hl hh
private theorem checked460_464 (i : Nat) (hl : 460 ≤ i) (hh : i < 464) :
    checkRoot i = true :=
  checkBlock_sound (start := 460) (count := 4) rfl i hl hh
private theorem checked456_464 (i : Nat) (hl : 456 ≤ i) (hh : i < 464) :
    checkRoot i = true :=
  replay_split checked456_460 checked460_464 i hl hh
private theorem checked448_464 (i : Nat) (hl : 448 ≤ i) (hh : i < 464) :
    checkRoot i = true :=
  replay_split checked448_456 checked456_464 i hl hh
private theorem checked464_468 (i : Nat) (hl : 464 ≤ i) (hh : i < 468) :
    checkRoot i = true :=
  checkBlock_sound (start := 464) (count := 4) rfl i hl hh
private theorem checked468_472 (i : Nat) (hl : 468 ≤ i) (hh : i < 472) :
    checkRoot i = true :=
  checkBlock_sound (start := 468) (count := 4) rfl i hl hh
private theorem checked464_472 (i : Nat) (hl : 464 ≤ i) (hh : i < 472) :
    checkRoot i = true :=
  replay_split checked464_468 checked468_472 i hl hh
private theorem checked472_476 (i : Nat) (hl : 472 ≤ i) (hh : i < 476) :
    checkRoot i = true :=
  checkBlock_sound (start := 472) (count := 4) rfl i hl hh
private theorem checked476_480 (i : Nat) (hl : 476 ≤ i) (hh : i < 480) :
    checkRoot i = true :=
  checkBlock_sound (start := 476) (count := 4) rfl i hl hh
private theorem checked472_480 (i : Nat) (hl : 472 ≤ i) (hh : i < 480) :
    checkRoot i = true :=
  replay_split checked472_476 checked476_480 i hl hh
private theorem checked464_480 (i : Nat) (hl : 464 ≤ i) (hh : i < 480) :
    checkRoot i = true :=
  replay_split checked464_472 checked472_480 i hl hh
private theorem checked448_480 (i : Nat) (hl : 448 ≤ i) (hh : i < 480) :
    checkRoot i = true :=
  replay_split checked448_464 checked464_480 i hl hh
private theorem checked480_484 (i : Nat) (hl : 480 ≤ i) (hh : i < 484) :
    checkRoot i = true :=
  checkBlock_sound (start := 480) (count := 4) rfl i hl hh
private theorem checked484_488 (i : Nat) (hl : 484 ≤ i) (hh : i < 488) :
    checkRoot i = true :=
  checkBlock_sound (start := 484) (count := 4) rfl i hl hh
private theorem checked480_488 (i : Nat) (hl : 480 ≤ i) (hh : i < 488) :
    checkRoot i = true :=
  replay_split checked480_484 checked484_488 i hl hh
private theorem checked488_492 (i : Nat) (hl : 488 ≤ i) (hh : i < 492) :
    checkRoot i = true :=
  checkBlock_sound (start := 488) (count := 4) rfl i hl hh
private theorem checked492_496 (i : Nat) (hl : 492 ≤ i) (hh : i < 496) :
    checkRoot i = true :=
  checkBlock_sound (start := 492) (count := 4) rfl i hl hh
private theorem checked488_496 (i : Nat) (hl : 488 ≤ i) (hh : i < 496) :
    checkRoot i = true :=
  replay_split checked488_492 checked492_496 i hl hh
private theorem checked480_496 (i : Nat) (hl : 480 ≤ i) (hh : i < 496) :
    checkRoot i = true :=
  replay_split checked480_488 checked488_496 i hl hh
private theorem checked496_500 (i : Nat) (hl : 496 ≤ i) (hh : i < 500) :
    checkRoot i = true :=
  checkBlock_sound (start := 496) (count := 4) rfl i hl hh
private theorem checked500_504 (i : Nat) (hl : 500 ≤ i) (hh : i < 504) :
    checkRoot i = true :=
  checkBlock_sound (start := 500) (count := 4) rfl i hl hh
private theorem checked496_504 (i : Nat) (hl : 496 ≤ i) (hh : i < 504) :
    checkRoot i = true :=
  replay_split checked496_500 checked500_504 i hl hh
private theorem checked504_508 (i : Nat) (hl : 504 ≤ i) (hh : i < 508) :
    checkRoot i = true :=
  checkBlock_sound (start := 504) (count := 4) rfl i hl hh
private theorem checked508_512 (i : Nat) (hl : 508 ≤ i) (hh : i < 512) :
    checkRoot i = true :=
  checkBlock_sound (start := 508) (count := 4) rfl i hl hh
private theorem checked504_512 (i : Nat) (hl : 504 ≤ i) (hh : i < 512) :
    checkRoot i = true :=
  replay_split checked504_508 checked508_512 i hl hh
private theorem checked496_512 (i : Nat) (hl : 496 ≤ i) (hh : i < 512) :
    checkRoot i = true :=
  replay_split checked496_504 checked504_512 i hl hh
private theorem checked480_512 (i : Nat) (hl : 480 ≤ i) (hh : i < 512) :
    checkRoot i = true :=
  replay_split checked480_496 checked496_512 i hl hh
private theorem checked448_512 (i : Nat) (hl : 448 ≤ i) (hh : i < 512) :
    checkRoot i = true :=
  replay_split checked448_480 checked480_512 i hl hh
private theorem checked384_512 (i : Nat) (hl : 384 ≤ i) (hh : i < 512) :
    checkRoot i = true :=
  replay_split checked384_448 checked448_512 i hl hh

theorem covered (i : Nat) (hl : 384 ≤ i)
    (hh : i < 512) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked384_512 i hl hh)

set_option linter.style.longLine.maxLineLength 329

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots0384
