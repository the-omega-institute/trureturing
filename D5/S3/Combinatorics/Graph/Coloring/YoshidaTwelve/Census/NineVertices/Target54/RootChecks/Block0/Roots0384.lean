/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots0384
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots0384.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots0384

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 1219), (1, leaf 1253)],
  branch [(0, leaf 1254), (1, leaf 1255)],
  branch [(0, leaf 1256), (1, leaf 1257), (3, leaf 1258), (7, leaf 1259), (15, leaf 1260), (31, leaf 1227)],
  branch [(0, leaf 1228), (1, leaf 1229)],
  branch [(0, leaf 1261), (1, leaf 1243)],
  branch [(0, leaf 1230), (1, leaf 1197)],
  branch [(0, leaf 1184), (1, leaf 1185), (3, leaf 1186), (7, leaf 1187), (15, leaf 1188), (31, leaf 1189)],
  branch [(0, leaf 1231), (1, leaf 1232), (3, leaf 1233), (7, leaf 1234), (15, leaf 1235), (31, leaf 1236)],
  branch [(0, leaf 1190), (1, leaf 1191), (3, leaf 1192), (7, leaf 1193), (15, leaf 1194), (31, leaf 1195)],
  branch [(0, leaf 1210), (1, leaf 1243)],
  branch [(0, leaf 1196), (1, leaf 1197)],
  branch [(0, leaf 1262), (1, leaf 1263)],
  branch [(0, leaf 1264), (1, leaf 1265), (2, leaf 1266), (3, leaf 1267), (7, leaf 1268), (15, leaf 1269), (31, leaf 1227)],
  branch [(0, leaf 1228), (1, leaf 1229)],
  branch [(0, leaf 1230), (1, leaf 1197)],
  branch [(0, leaf 1270), (128, branch [(0, leaf 1024), (1, leaf 1025)]), (129, leaf 1271), (130, leaf 1272), (131, leaf 1273), (132, leaf 1274), (135, leaf 1275), (136, leaf 1276), (143, leaf 1277), (144, leaf 1278), (160, branch [(0, leaf 1024), (1, leaf 1025)]), (192, branch [(0, leaf 1024), (1, leaf 1025)]), (224, branch
    [(0, leaf 1024), (1, leaf 1025)])],
  branch [(0, leaf 1279), (1, leaf 1280), (3, leaf 1281), (7, leaf 1282), (15, leaf 1283), (31, leaf 1284)],
  branch [(0, leaf 1285), (1, leaf 1286), (3, leaf 1287), (7, leaf 1288), (15, leaf 1289), (31, leaf 1290)],
  branch [(0, leaf 1279), (1, leaf 1280), (3, leaf 1281), (7, leaf 1291)],
  branch [(0, leaf 1292), (1, leaf 1293)],
  branch [(0, leaf 1279), (1, leaf 1280), (3, leaf 1281), (7, leaf 1282), (15, leaf 1283), (31, leaf 1284)],
  branch [(0, leaf 1294), (1, leaf 1295), (3, leaf 1296), (7, leaf 1297), (15, leaf 1298), (31, leaf 1299)],
  branch [(0, leaf 1300), (1, leaf 1301), (3, leaf 1302), (7, leaf 1303), (15, leaf 1304), (31, leaf 1305)],
  branch [(0, leaf 1306), (1, leaf 1307), (3, leaf 1308), (7, leaf 1309)],
  branch [(0, leaf 1300), (1, leaf 1310)],
  branch [(0, leaf 1306), (1, leaf 1307), (3, leaf 1308), (7, leaf 1311), (15, leaf 1312), (31, leaf 1313)],
  branch [(0, leaf 1300), (1, leaf 1314)],
  branch [(0, leaf 1315), (1, leaf 1316), (3, leaf 1317), (7, leaf 1318), (15, leaf 1319), (31, leaf 1320)],
  branch [(0, leaf 1321), (1, leaf 1322)],
  branch [(0, leaf 1285), (1, leaf 1286), (3, leaf 1287), (7, leaf 1288), (15, leaf 1289), (31, leaf 1290)],
  branch [(0, leaf 1323), (1, leaf 1324), (3, leaf 1325), (7, leaf 1326), (15, leaf 1327), (31, leaf 1328)],
  branch [(0, leaf 1279), (1, leaf 1280), (3, leaf 1281), (7, leaf 1291)],
  branch [(0, leaf 1292), (1, leaf 1293)],
  branch [(0, leaf 1300), (1, leaf 1329)],
  branch [(0, leaf 1279), (1, leaf 1280), (3, leaf 1281), (7, leaf 1282), (15, leaf 1283), (31, leaf 1330)],
  branch [(0, leaf 1294), (1, leaf 1295), (3, leaf 1296), (7, leaf 1297), (15, leaf 1298), (31, leaf 1299)],
  branch [(0, leaf 1306), (1, leaf 1331)],
  branch [(0, leaf 1332), (1, leaf 1333)],
  branch [(0, leaf 1334), (1, leaf 1335), (3, leaf 1336), (7, leaf 1337), (15, leaf 1338), (31, leaf 1320)],
  branch [(0, leaf 1321), (1, leaf 1322)],
  branch [(0, leaf 1339), (1, leaf 1293)],
  branch [(0, leaf 1285), (1, leaf 1286), (3, leaf 1287), (7, leaf 1288), (15, leaf 1289), (31, leaf 1290)],
  branch [(0, leaf 1279), (1, leaf 1340)],
  branch [(0, leaf 1292), (1, leaf 1293)],
  branch [(0, leaf 1341), (1, leaf 1342)],
  branch [(0, leaf 1343), (1, leaf 1344), (2, leaf 1345), (3, leaf 1346), (7, leaf 1347), (15, leaf 1348), (31, leaf 1320)],
  branch [(0, leaf 1321), (1, leaf 1322)],
  branch [(0, leaf 1349), (128, branch [(0, leaf 1026), (1, leaf 1027)]), (129, leaf 1350), (130, leaf 1351), (131, leaf 1352), (132, leaf 1353), (135, leaf 1354), (136, leaf 1355), (144, leaf 1356), (160, branch [(0, leaf 1026), (1, leaf 1027)]), (192, branch [(0, leaf 1026), (1, leaf 1027)]), (224, branch [(0, leaf 1026), (1,
    leaf 1027)])],
  branch [(0, leaf 1357), (1, leaf 1358), (3, leaf 1359), (7, leaf 1360), (15, leaf 1361), (31, leaf 1362)],
  branch [(0, leaf 1363), (1, leaf 1364), (3, leaf 1365), (7, leaf 1366), (15, leaf 1367), (31, leaf 1368)],
  branch [(0, leaf 1369), (1, leaf 1370), (3, leaf 1371), (7, leaf 1372), (15, leaf 1373), (31, leaf 1374)],
  branch [(0, leaf 1375), (1, leaf 1376), (3, leaf 1377), (7, leaf 1378), (15, leaf 1379), (31, leaf 1380)],
  branch [(0, leaf 1375), (1, leaf 1381)],
  branch [(0, leaf 1382), (1, leaf 1383), (3, leaf 1384), (7, leaf 1385), (15, leaf 1386), (31, leaf 1387)],
  branch [(0, leaf 1388), (1, leaf 1389)],
  branch [(0, leaf 1390), (1, leaf 1391)],
  branch [(0, leaf 1357), (1, leaf 1358), (3, leaf 1359), (7, leaf 1360), (15, leaf 1361), (31, leaf 1362)],
  branch [(0, leaf 1363), (1, leaf 1364), (3, leaf 1365), (7, leaf 1366), (15, leaf 1367), (31, leaf 1368)],
  branch [(0, leaf 1392), (1, leaf 1393), (3, leaf 1394), (7, leaf 1395), (15, leaf 1396), (31, leaf 1397)],
  branch [(0, leaf 1398), (1, leaf 1391)],
  branch [(0, leaf 1375), (1, leaf 1399)],
  branch [(0, leaf 1357), (1, leaf 1358), (3, leaf 1359), (7, leaf 1360), (15, leaf 1361), (31, leaf 1362)],
  branch [(0, leaf 1363), (1, leaf 1364), (3, leaf 1365), (7, leaf 1366), (15, leaf 1367), (31, leaf 1368)],
  branch [(0, leaf 1400), (1, leaf 1401)],
  branch [(0, leaf 1402), (1, leaf 1403), (3, leaf 1404), (7, leaf 1405), (15, leaf 1406), (31, leaf 1387)],
  branch [(0, leaf 1388), (1, leaf 1389)],
  branch [(0, leaf 1390), (1, leaf 1391)],
  branch [(0, leaf 1382), (1, leaf 1383), (3, leaf 1384), (7, leaf 1385), (15, leaf 1386), (31, leaf 1387)],
  branch [(0, leaf 1388), (1, leaf 1389)],
  branch [(0, leaf 1390), (1, leaf 1391)],
  branch [(0, leaf 1357), (1, leaf 1358), (3, leaf 1359), (7, leaf 1360), (15, leaf 1361), (31, leaf 1362)],
  branch [(0, leaf 1363), (1, leaf 1364), (3, leaf 1365), (7, leaf 1366), (15, leaf 1367), (31, leaf 1368)],
  branch [(0, leaf 1392), (1, leaf 1393), (3, leaf 1394), (7, leaf 1395), (15, leaf 1396), (31, leaf 1397)],
  branch [(0, leaf 1398), (1, leaf 1391)],
  branch [(0, leaf 1375), (1, leaf 1399)],
  branch [(0, leaf 1262), (1, leaf 1263)],
  branch [(0, leaf 1400), (1, leaf 1401)],
  branch [(0, leaf 1407), (1, leaf 1408), (2, leaf 1409), (3, leaf 1410), (7, leaf 1411), (15, leaf 1412), (31, leaf 1387)],
  branch [(0, leaf 1388), (1, leaf 1389)],
  branch [(0, leaf 1390), (1, leaf 1391)],
  branch [(0, leaf 1413), (128, branch [(0, leaf 1028), (1, leaf 1029)]), (129, leaf 1414), (130, leaf 1415), (131, leaf 1416), (132, leaf 1417), (135, leaf 1418), (136, leaf 1419), (143, leaf 1277), (144, leaf 1420), (160, branch [(0, leaf 1028), (1, leaf 1029)]), (192, branch [(0, leaf 1028), (1, leaf 1029)]), (224, branch
    [(0, leaf 1028), (1, leaf 1029)])],
  branch [(0, leaf 1421), (1, leaf 1422), (3, leaf 1423), (7, leaf 1424), (15, leaf 1425), (31, leaf 1426)],
  branch [(0, leaf 1427), (1, leaf 1428)],
  branch [(0, leaf 1427), (1, leaf 1429), (3, leaf 1430), (7, leaf 1431), (15, leaf 1432), (31, leaf 1426)],
  branch [(0, leaf 1433), (1, leaf 1428)],
  branch [(0, leaf 1434), (1, leaf 1428)],
  branch [(0, leaf 1435), (1, leaf 1436), (3, leaf 1437), (7, leaf 1438), (15, leaf 1439), (31, leaf 1440)],
  branch [(0, leaf 1441), (1, leaf 1442)],
  branch [(0, leaf 1443), (1, leaf 1444)],
  branch [(0, leaf 1445), (1, leaf 1428)],
  branch [(0, leaf 1446), (1, leaf 1447), (3, leaf 1448), (7, leaf 1449), (15, leaf 1450), (31, leaf 1451)],
  branch [(0, leaf 1452), (1, leaf 1453), (3, leaf 1454), (7, leaf 1455), (15, leaf 1456), (31, leaf 1457)],
  branch [(0, leaf 1421), (1, leaf 1422), (3, leaf 1423), (7, leaf 1424), (15, leaf 1425), (31, leaf 1426)],
  branch [(0, leaf 1458), (1, leaf 1459)],
  branch [(0, leaf 1460), (1, leaf 1444)],
  branch [(0, leaf 1427), (1, leaf 1428)],
  branch [(0, leaf 1434), (1, leaf 1428)],
  branch [(0, leaf 1446), (1, leaf 1447), (3, leaf 1448), (7, leaf 1449), (15, leaf 1450), (31, leaf 1451)],
  branch [(0, leaf 1452), (1, leaf 1453), (3, leaf 1454), (7, leaf 1455), (15, leaf 1456), (31, leaf 1457)],
  branch [(0, leaf 1421), (1, leaf 1422), (3, leaf 1423), (7, leaf 1424), (15, leaf 1425), (31, leaf 1426)],
  branch [(0, leaf 1458), (1, leaf 1459)],
  branch [(0, leaf 1460), (1, leaf 1444)],
  branch [(0, leaf 1427), (1, leaf 1428)],
  branch [(0, leaf 1458), (1, leaf 1461), (3, leaf 1462), (7, leaf 1463), (15, leaf 1464), (31, leaf 1465)],
  branch [(0, leaf 1466), (1, leaf 1467)],
  branch [(0, leaf 1468), (1, leaf 1469), (3, leaf 1470), (7, leaf 1471), (15, leaf 1472), (31, leaf 1440)],
  branch [(0, leaf 1441), (1, leaf 1442)],
  branch [(0, leaf 1443), (1, leaf 1444)],
  branch [(0, leaf 1445), (1, leaf 1428)],
  branch [(0, leaf 1435), (1, leaf 1436), (3, leaf 1437), (7, leaf 1438), (15, leaf 1439), (31, leaf 1440)],
  branch [(0, leaf 1441), (1, leaf 1442)],
  branch [(0, leaf 1443), (1, leaf 1444)],
  branch [(0, leaf 1445), (1, leaf 1428)],
  branch [(0, leaf 1446), (1, leaf 1447), (3, leaf 1448), (7, leaf 1449), (15, leaf 1450), (31, leaf 1451)],
  branch [(0, leaf 1452), (1, leaf 1453), (3, leaf 1454), (7, leaf 1455), (15, leaf 1456), (31, leaf 1457)],
  branch [(0, leaf 1421), (1, leaf 1422), (3, leaf 1423), (7, leaf 1424), (15, leaf 1425), (31, leaf 1426)],
  branch [(0, leaf 1458), (1, leaf 1459)],
  branch [(0, leaf 1460), (1, leaf 1444)],
  branch [(0, leaf 1427), (1, leaf 1428)],
  branch [(0, leaf 1434), (1, leaf 1428)],
  branch [(0, leaf 1473), (1, leaf 1474)],
  branch [(0, leaf 1466), (1, leaf 1467)],
  branch [(0, leaf 1475), (1, leaf 1476), (2, leaf 1477), (3, leaf 1478), (7, leaf 1479), (15, leaf 1480), (31, leaf 1440)],
  branch [(0, leaf 1441), (1, leaf 1442)],
  branch [(0, leaf 1443), (1, leaf 1444)],
  branch [(0, leaf 1445), (1, leaf 1428)],
  branch [(0, leaf 1481), (128, branch [(0, leaf 1030), (1, leaf 1031)]), (129, leaf 1482), (130, leaf 1483), (131, leaf 1484), (132, leaf 1485), (136, leaf 1486), (144, leaf 1487), (160, branch [(0, leaf 1030), (1, leaf 1031)]), (192, branch [(0, leaf 1030), (1, leaf 1031)]), (224, branch [(0, leaf 1030), (1, leaf 1031)])],
  branch [(0, leaf 1488), (1, leaf 1489)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 384 ≤ i)
    (hh : i < 512) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked384_512 i hl hh)

set_option linter.style.longLine.maxLineLength 329

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots0384
