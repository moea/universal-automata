import HDict
/-! Indexed certificate for the two endpoints of every span. -/
namespace CA.Fabric.Path
open Gate Gate.Node
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

def starts := Table.rows.map Span.leftTag
def stops := Table.rows.map Span.rightTag

theorem emptyLedger (tx : Bool) : Ledger tx [] 0 := by
  constructor <;> simp [tagSet]

def sender0 := [1, 0, 1334, 1336, 1338, 1340, 1342, 1344, 1346, 1348, 1349, 1347, 1350, 1351, 1352, 1353, 1345, 1354, 1356, 1357, 1358, 1359, 1355, 1360, 1361, 1362, 1363, 1343, 1364, 1366, 1368, 1369]
theorem sender0Ok : Ledger true Table.piece0 (codeMask sender0) :=
  checked_refs _ _ _ (by decide +kernel)
def sender1 := [1367, 1370, 1371, 1372, 1373, 1365, 1374, 1376, 1377, 1378, 1379, 1375, 1380, 1381, 1382, 1383, 1341, 1384, 1386, 1388, 1390, 1391, 1389, 1392, 1393, 1394, 1395, 1387, 1396, 1398, 1399, 1400]
theorem sender1Ok : Ledger true Table.piece1 (codeMask sender1) :=
  checked_refs _ _ _ (by decide +kernel)
def sender2 := [1401, 1397, 1402, 1403, 1404, 1405, 1385, 1406, 1408, 1410, 1411, 1409, 1412, 1413, 1414, 1415, 1407, 1416, 1418, 1419, 1420, 1421, 1417, 1422, 1423, 1424, 1425, 1339, 1426, 1428, 1430, 1432]
theorem sender2Ok : Ledger true Table.piece2 (codeMask sender2) :=
  checked_refs _ _ _ (by decide +kernel)
def sender3 := [1434, 1435, 1433, 1436, 1437, 1438, 1439, 1431, 1440, 1442, 1443, 1444, 1445, 1441, 1446, 1447, 1448, 1449, 1429, 1450, 1452, 1454, 1455, 1453, 1456, 1457, 1458, 1459, 1451, 1460, 1462, 1463]
theorem sender3Ok : Ledger true Table.piece3 (codeMask sender3) :=
  checked_refs _ _ _ (by decide +kernel)
def sender4 := [1464, 1465, 1461, 1466, 1467, 1468, 1469, 1427, 1470, 1472, 1474, 1476, 1477, 1475, 1478, 1479, 1480, 1481, 1473, 1482, 1484, 1485, 1486, 1487, 1483, 1488, 1489, 1490, 1491, 1471, 1492, 1494]
theorem sender4Ok : Ledger true Table.piece4 (codeMask sender4) :=
  checked_refs _ _ _ (by decide +kernel)
def sender5 := [1496, 1497, 1498, 1499, 1495, 1500, 1501, 1502, 1503, 1493, 1504, 1506, 1507, 1508, 1509, 1505, 1510, 1511, 1512, 1513, 1337, 1514, 1516, 1518, 1520, 1522, 1524, 1525, 1523, 1526, 1527, 1528]
theorem sender5Ok : Ledger true Table.piece5 (codeMask sender5) :=
  checked_refs _ _ _ (by decide +kernel)
def sender6 := [1529, 1521, 1530, 1532, 1533, 1534, 1535, 1531, 1536, 1537, 1538, 1539, 1519, 1540, 1542, 1544, 1545, 1543, 1546, 1547, 1548, 1549, 1541, 1550, 1552, 1553, 1554, 1555, 1551, 1556, 1557, 1558]
theorem sender6Ok : Ledger true Table.piece6 (codeMask sender6) :=
  checked_refs _ _ _ (by decide +kernel)
def sender7 := [1559, 1517, 1560, 1562, 1564, 1566, 1567, 1565, 1568, 1569, 1570, 1571, 1563, 1572, 1574, 1575, 1576, 1577, 1573, 1578, 1579, 1580, 1581, 1561, 1582, 1584, 1586, 1587, 1588, 1589, 1585, 1590]
theorem sender7Ok : Ledger true Table.piece7 (codeMask sender7) :=
  checked_refs _ _ _ (by decide +kernel)
def sender8 := [1591, 1592, 1593, 1583, 1594, 1596, 1597, 1598, 1599, 1595, 1600, 1601, 1602, 1603, 1515, 1604, 1606, 1608, 1610, 1612, 1613, 1611, 1614, 1615, 1616, 1617, 1609, 1618, 1620, 1621, 1622, 1623]
theorem sender8Ok : Ledger true Table.piece8 (codeMask sender8) :=
  checked_refs _ _ _ (by decide +kernel)
def sender9 := [1619, 1624, 1625, 1626, 1627, 1607, 1628, 1630, 1632, 1633, 1631, 1634, 1635, 1636, 1637, 1629, 1638, 1640, 1641, 1642, 1643, 1639, 1644, 1645, 1646, 1647, 1605, 1648, 1650, 1652, 1654, 1655]
theorem sender9Ok : Ledger true Table.piece9 (codeMask sender9) :=
  checked_refs _ _ _ (by decide +kernel)
def sender10 := [1653, 1656, 1657, 1658, 1659, 1651, 1660, 1662, 1663, 1664, 1665, 1661, 1666, 1667, 1668, 1669, 1649, 1670, 1672, 1674, 1675, 1676, 1677, 1673, 1678, 1679, 1680, 1681, 1671, 1682, 1684, 1685]
theorem sender10Ok : Ledger true Table.piece10 (codeMask sender10) :=
  checked_refs _ _ _ (by decide +kernel)
def sender11 := [1686, 1687, 1683, 1688, 1689, 1690, 1691, 1335, 1692, 1694, 1696, 1698, 1700, 1702, 1704, 1705, 1703, 1706, 1707, 1708, 1709, 1701, 1710, 1712, 1713, 1714, 1715, 1711, 1716, 1717, 1718, 1719]
theorem sender11Ok : Ledger true Table.piece11 (codeMask sender11) :=
  checked_refs _ _ _ (by decide +kernel)
def sender12 := [1699, 1720, 1722, 1724, 1725, 1723, 1726, 1727, 1728, 1729, 1721, 1730, 1732, 1733, 1734, 1735, 1731, 1736, 1737, 1738, 1739, 1697, 1740, 1742, 1744, 1746, 1747, 1745, 1748, 1749, 1750, 1751]
theorem sender12Ok : Ledger true Table.piece12 (codeMask sender12) :=
  checked_refs _ _ _ (by decide +kernel)
def sender13 := [1743, 1752, 1754, 1755, 1756, 1757, 1753, 1758, 1759, 1760, 1761, 1741, 1762, 1764, 1766, 1767, 1768, 1769, 1765, 1770, 1771, 1772, 1773, 1763, 1774, 1776, 1777, 1778, 1779, 1775, 1780, 1781]
theorem sender13Ok : Ledger true Table.piece13 (codeMask sender13) :=
  checked_refs _ _ _ (by decide +kernel)
def sender14 := [1782, 1783, 1695, 1784, 1786, 1788, 1790, 1792, 1793, 1791, 1794, 1795, 1796, 1797, 1789, 1798, 1800, 1801, 1802, 1803, 1799, 1804, 1805, 1806, 1807, 1787, 1808, 1810, 1812, 1813, 1811, 1814]
theorem sender14Ok : Ledger true Table.piece14 (codeMask sender14) :=
  checked_refs _ _ _ (by decide +kernel)
def sender15 := [1815, 1816, 1817, 1809, 1818, 1820, 1821, 1822, 1823, 1819, 1824, 1825, 1826, 1827, 1785, 1828, 1830, 1832, 1834, 1835, 1833, 1836, 1837, 1838, 1839, 1831, 1840, 1842, 1843, 1844, 1845, 1841]
theorem sender15Ok : Ledger true Table.piece15 (codeMask sender15) :=
  checked_refs _ _ _ (by decide +kernel)
def sender16 := [1846, 1847, 1848, 1849, 1829, 1850, 1852, 1854, 1855, 1856, 1857, 1853, 1858, 1859, 1860, 1861, 1851, 1862, 1864, 1865, 1866, 1867, 1863, 1868, 1869, 1870, 1871, 1693, 1872, 1874, 1876, 1878]
theorem sender16Ok : Ledger true Table.piece16 (codeMask sender16) :=
  checked_refs _ _ _ (by decide +kernel)
def sender17 := [1880, 1882, 1883, 1881, 1884, 1885, 1886, 1887, 1879, 1888, 1890, 1891, 1892, 1893, 1889, 1894, 1895, 1896, 1897, 1877, 1898, 1900, 1902, 1903, 1901, 1904, 1905, 1906, 1907, 1899, 1908, 1910]
theorem sender17Ok : Ledger true Table.piece17 (codeMask sender17) :=
  checked_refs _ _ _ (by decide +kernel)
def sender18 := [1911, 1912, 1913, 1909, 1914, 1915, 1916, 1917, 1875, 1918, 1920, 1922, 1924, 1925, 1923, 1926, 1927, 1928, 1929, 1921, 1930, 1932, 1933, 1934, 1935, 1931, 1936, 1937, 1938, 1939, 1919, 1940]
theorem sender18Ok : Ledger true Table.piece18 (codeMask sender18) :=
  checked_refs _ _ _ (by decide +kernel)
def sender19 := [1942, 1944, 1945, 1946, 1947, 1943, 1948, 1949, 1950, 1951, 1941, 1952, 1954, 1955, 1956, 1957, 1953, 1958, 1959, 1960, 1961, 1873, 1962, 1964, 1966, 1968, 1970, 1971, 1969, 1972, 1973, 1974]
theorem sender19Ok : Ledger true Table.piece19 (codeMask sender19) :=
  checked_refs _ _ _ (by decide +kernel)
def sender20 := [1975, 1967, 1976, 1978, 1979, 1980, 1981, 1977, 1982, 1983, 1984, 1985, 1965, 1986, 1988, 1990, 1991, 1989, 1992, 1993, 1994, 1995, 1987, 1996, 1998, 1999, 2000, 2001, 1997, 2002, 2003, 2004]
theorem sender20Ok : Ledger true Table.piece20 (codeMask sender20) :=
  checked_refs _ _ _ (by decide +kernel)
def sender21 := [2005, 1963, 2006, 2008, 2010, 2012, 2013, 2011, 2014, 2015, 2016, 2017, 2009, 2018, 2020, 2021, 2022, 2023, 2019, 2024, 2025, 2026, 2027, 2007, 2028, 2030, 2032, 2033, 2034, 2035, 2031, 2036]
theorem sender21Ok : Ledger true Table.piece21 (codeMask sender21) :=
  checked_refs _ _ _ (by decide +kernel)
def sender22 := [2037, 2038, 2039, 2029, 2040, 2042, 2043, 2044, 2045, 2041, 2046, 2047, 2048, 2049, 2584, 2050, 2052, 2053, 2054, 2055, 2051, 2056, 2057, 2058, 2059, 2594, 2595, 2586, 2587, 2588, 2589, 2634]
theorem sender22Ok : Ledger true Table.piece22 (codeMask sender22) :=
  checked_refs _ _ _ (by decide +kernel)
def sender23 := [2635, 2596, 2794, 2795, 2755, 2715, 2675, 2636, 2597, 2674, 2676, 2637, 2598, 2834, 2835, 2796, 2756, 2716, 2677, 2638, 2599, 2714, 2717, 2678, 2639, 2600, 2874, 2875, 2836, 2797, 2757, 2718]
theorem sender23Ok : Ledger true Table.piece23 (codeMask sender23) :=
  checked_refs _ _ _ (by decide +kernel)
def sender24 := [2679, 2640, 2601, 2754, 2758, 2719, 2680, 2641, 2602, 2914, 2915, 2876, 2837, 2798, 2759, 2720, 2681, 2642, 2603, 2585, 2590, 2591, 2592, 2593, 4, 2060, 2062, 2063, 2064, 2065, 2061, 2066]
theorem sender24Ok : Ledger true Table.piece24 (codeMask sender24) :=
  checked_refs _ _ _ (by decide +kernel)
def sender25 := [2068, 2604, 2069, 2605, 2643, 2067, 2070, 2606, 2644, 2682, 2071, 2607, 2645, 2683, 2721, 6, 8, 10, 12, 2072, 2073, 14, 2074, 2075, 16, 2076, 2077, 18, 2078, 2079, 20, 2080]
theorem sender25Ok : Ledger true Table.piece25 (codeMask sender25) :=
  checked_refs _ _ _ (by decide +kernel)
def sender26 := [2081, 22, 2082, 2084, 2086, 2087, 2085, 2088, 2089, 2090, 2091, 2083, 2092, 2094, 2095, 2096, 2097, 2093, 2098, 2099, 2100, 2101, 24, 2102, 2104, 2105, 2106, 2107, 2103, 2108, 2109, 2110]
theorem sender26Ok : Ledger true Table.piece26 (codeMask sender26) :=
  checked_refs _ _ _ (by decide +kernel)
def sender27 := [2111, 26, 2112, 2113, 28, 2114, 2115, 30, 2116, 2117, 32, 2118, 2119, 34, 2120, 2121, 36, 2122, 2123, 38, 2124, 2125, 2126, 2127, 40, 42, 44, 46, 48, 2128, 2608, 2129]
theorem sender27Ok : Ledger true Table.piece27 (codeMask sender27) :=
  checked_refs _ _ _ (by decide +kernel)
def sender28 := [2609, 2646, 50, 52, 2130, 2610, 2647, 2684, 2722, 2760, 2131, 2611, 2648, 2685, 2723, 2761, 2799, 54, 56, 58, 60, 62, 2132, 2612, 2649, 2133, 2613, 2650, 2686, 64, 66, 2134]
theorem sender28Ok : Ledger true Table.piece28 (codeMask sender28) :=
  checked_refs _ _ _ (by decide +kernel)
def sender29 := [2614, 2651, 2687, 2724, 2762, 2800, 2135, 2615, 2652, 2688, 2725, 2763, 2801, 2838, 68, 70, 72, 74, 76, 2136, 2616, 2653, 2689, 2137, 2617, 2654, 2690, 2726, 78, 80, 2138, 2618]
theorem sender29Ok : Ledger true Table.piece29 (codeMask sender29) :=
  checked_refs _ _ _ (by decide +kernel)
def sender30 := [2655, 2691, 2727, 2764, 2802, 2839, 2139, 2619, 2656, 2692, 2728, 2765, 2803, 2840, 2877, 82, 84, 86, 88, 90, 2140, 2620, 2657, 2693, 2729, 2141, 2621, 2658, 2694, 2730, 2766, 92]
theorem sender30Ok : Ledger true Table.piece30 (codeMask sender30) :=
  checked_refs _ _ _ (by decide +kernel)
def sender31 := [94, 2142, 2622, 2659, 2695, 2731, 2767, 2804, 2841, 2878, 2143, 2623, 2660, 2696, 2732, 2768, 2805, 2842, 2879, 2916, 96, 98, 100, 2144, 2145, 2146, 2147, 102, 104, 106, 2148, 2150]
theorem sender31Ok : Ledger true Table.piece31 (codeMask sender31) :=
  checked_refs _ _ _ (by decide +kernel)
def sender32 := [2151, 2624, 2661, 2697, 2733, 2769, 2149, 2152, 2625, 2662, 2698, 2734, 2770, 2806, 2153, 2154, 2626, 2663, 2699, 2735, 2771, 2807, 2843, 2155, 2627, 2664, 2700, 2736, 2772, 2808, 2844, 2880]
theorem sender32Ok : Ledger true Table.piece32 (codeMask sender32) :=
  checked_refs _ _ _ (by decide +kernel)
def sender33 := [108, 110, 2156, 2157, 112, 2158, 2159, 114, 116, 118, 120, 122, 2160, 2161, 124, 2162, 2163, 126, 128, 2164, 2165, 130, 2166, 2167, 132, 134, 2168, 2169, 2170, 2171, 136, 2172]
theorem sender33Ok : Ledger true Table.piece33 (codeMask sender33) :=
  checked_refs _ _ _ (by decide +kernel)
def sender34 := [2174, 2175, 2173, 2176, 2177, 2178, 2179, 138, 2180, 2182, 2184, 2185, 2183, 2186, 2187, 2181, 2188, 2190, 2191, 2189, 2192, 2193, 140, 2194, 2195, 2196, 2197, 142, 2198, 2199, 144, 2200]
theorem sender34Ok : Ledger true Table.piece34 (codeMask sender34) :=
  checked_refs _ _ _ (by decide +kernel)
def sender35 := [2201, 146, 2202, 2203, 148, 2204, 2206, 2207, 2205, 2208, 2209, 150, 2210, 2211, 152, 2212, 2214, 2216, 2217, 2215, 2218, 2219, 2213, 2220, 2222, 2223, 2221, 2224, 2225, 154, 156, 158]
theorem sender35Ok : Ledger true Table.piece35 (codeMask sender35) :=
  checked_refs _ _ _ (by decide +kernel)
def sender36 := [2226, 2227, 2228, 2229, 160, 162, 2230, 2232, 2234, 2235, 2236, 2237, 2233, 2238, 2240, 2241, 2239, 2242, 2243, 2231, 2244, 2246, 2248, 2249, 2247, 2250, 2251, 2245, 2252, 2254, 2255, 2253]
theorem sender36Ok : Ledger true Table.piece36 (codeMask sender36) :=
  checked_refs _ _ _ (by decide +kernel)
def sender37 := [2256, 2257, 164, 2258, 2259, 166, 168, 2260, 2261, 170, 2262, 2263, 172, 174, 2264, 2265, 176, 178, 2266, 2267, 180, 2268, 2269, 182, 184, 2270, 2271, 186, 188, 2272, 2273, 190]
theorem sender37Ok : Ledger true Table.piece37 (codeMask sender37) :=
  checked_refs _ _ _ (by decide +kernel)
def sender38 := [2274, 2275, 192, 194, 2276, 2277, 196, 198, 2278, 2279, 200, 202, 2280, 2281, 204, 206, 2282, 2283, 208, 210, 2284, 2285, 212, 214, 2286, 2287, 216, 218, 2288, 2289, 220, 222]
theorem sender38Ok : Ledger true Table.piece38 (codeMask sender38) :=
  checked_refs _ _ _ (by decide +kernel)
def sender39 := [224, 226, 2290, 2291, 228, 230, 232, 2292, 2293, 234, 236, 238, 2294, 2295, 240, 242, 244, 2296, 2297, 246, 248, 250, 2298, 2299, 252, 254, 256, 2300, 2301, 258, 260, 262]
theorem sender39Ok : Ledger true Table.piece39 (codeMask sender39) :=
  checked_refs _ _ _ (by decide +kernel)
def sender40 := [2302, 2303, 264, 266, 268, 2304, 2305, 270, 272, 2306, 2308, 2310, 2311, 2312, 2313, 2309, 2314, 2316, 2317, 2315, 2318, 2319, 2307, 2320, 2322, 2324, 2325, 2323, 2326, 2327, 2321, 2328]
theorem sender40Ok : Ledger true Table.piece40 (codeMask sender40) :=
  checked_refs _ _ _ (by decide +kernel)
def sender41 := [2330, 2331, 2329, 2332, 2333, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 2334, 2335, 2336, 2337, 294, 296, 298, 300, 302, 304, 306, 308, 310, 2338, 2340, 2341, 2339]
theorem sender41Ok : Ledger true Table.piece41 (codeMask sender41) :=
  checked_refs _ _ _ (by decide +kernel)
def sender42 := [2342, 2343, 312, 2344, 2346, 2347, 2348, 2349, 2345, 2350, 2352, 2353, 2351, 2354, 2355, 314, 2356, 2357, 316, 318, 2358, 2360, 2361, 2359, 2362, 2363, 2364, 2365, 320, 322, 2366, 2367]
theorem sender42Ok : Ledger true Table.piece42 (codeMask sender42) :=
  checked_refs _ _ _ (by decide +kernel)
def sender43 := [324, 2368, 2369, 326, 328, 330, 2370, 2371, 2372, 2373, 332, 334, 336, 2374, 2375, 2376, 2377, 338, 340, 342, 2378, 2380, 2381, 2379, 2382, 2383, 344, 346, 348, 350, 352, 354]
theorem sender43Ok : Ledger true Table.piece43 (codeMask sender43) :=
  checked_refs _ _ _ (by decide +kernel)
def sender44 := [2384, 2386, 2387, 2385, 2388, 2389, 356, 358, 360, 2390, 2391, 2392, 2393, 362, 364, 366, 2394, 2395, 2396, 2397, 368, 370, 372, 2398, 2399, 2400, 2401, 374, 376, 378, 2402, 2404]
theorem sender44Ok : Ledger true Table.piece44 (codeMask sender44) :=
  checked_refs _ _ _ (by decide +kernel)
def sender45 := [2405, 2403, 2406, 2407, 2408, 2409, 380, 382, 384, 2410, 2412, 2413, 2411, 2414, 2415, 2416, 2417, 386, 388, 390, 2418, 2420, 2421, 2419, 2422, 2423, 2424, 2425, 392, 394, 396, 2426]
theorem sender45Ok : Ledger true Table.piece45 (codeMask sender45) :=
  checked_refs _ _ _ (by decide +kernel)
def sender46 := [2428, 2429, 2427, 2430, 2431, 2432, 2433, 398, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 2434, 2436, 2437, 2435, 2438, 2439, 422, 424, 426, 428, 430, 432, 434]
theorem sender46Ok : Ledger true Table.piece46 (codeMask sender46) :=
  checked_refs _ _ _ (by decide +kernel)
def sender47 := [436, 438, 2440, 2441, 440, 2442, 2443, 442, 2444, 2445, 444, 446, 448, 450, 452, 454, 456, 2446, 2447, 2448, 2449, 458, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478]
theorem sender47Ok : Ledger true Table.piece47 (codeMask sender47) :=
  checked_refs _ _ _ (by decide +kernel)
def sender48 := [480, 2450, 2451, 2452, 2453, 482, 484, 486, 2454, 2455, 2456, 2457, 488, 490, 492, 494, 496, 498, 500, 2458, 2460, 2461, 2459, 2462, 2463, 502, 504, 506, 508, 510, 512, 514]
theorem sender48Ok : Ledger true Table.piece48 (codeMask sender48) :=
  checked_refs _ _ _ (by decide +kernel)
def sender49 := [516, 518, 520, 522, 524, 526, 528, 530, 532, 534, 536, 538, 540, 542, 544, 546, 548, 2464, 2465, 2466, 2467, 550, 552, 554, 556, 558, 560, 562, 564, 2468, 2469, 566]
theorem sender49Ok : Ledger true Table.piece49 (codeMask sender49) :=
  checked_refs _ _ _ (by decide +kernel)
def sender50 := [568, 570, 572, 574, 576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 600, 602, 604, 606, 608, 610, 612, 614, 616, 618, 620, 622, 2470, 2471, 624, 626]
theorem sender50Ok : Ledger true Table.piece50 (codeMask sender50) :=
  checked_refs _ _ _ (by decide +kernel)
def sender51 := [628, 630, 632, 634, 636, 638, 640, 642, 644, 646, 648, 650, 652, 654, 656, 658, 660, 662, 664, 666, 668, 670, 672, 674, 676, 678, 680, 682, 684, 686, 688, 690]
theorem sender51Ok : Ledger true Table.piece51 (codeMask sender51) :=
  checked_refs _ _ _ (by decide +kernel)
def sender52 := [692, 694, 696, 698, 2472, 2474, 2475, 2473, 2476, 2477, 2478, 2479, 700, 702, 704, 706, 708, 710, 712, 714, 716, 718, 2480, 2481, 720, 722, 724, 726, 728, 730, 732, 734]
theorem sender52Ok : Ledger true Table.piece52 (codeMask sender52) :=
  checked_refs _ _ _ (by decide +kernel)
def sender53 := [736, 738, 740, 742, 2482, 2483, 744, 746, 748, 2484, 2485, 750, 752, 754, 756, 758, 760, 762, 764, 766, 768, 770, 772, 774, 776, 778, 780, 782, 784, 786, 788, 790]
theorem sender53Ok : Ledger true Table.piece53 (codeMask sender53) :=
  checked_refs _ _ _ (by decide +kernel)
def sender54 := [792, 2486, 2488, 2490, 2491, 2489, 2492, 2493, 2487, 2494, 2496, 2497, 2495, 2498, 2499, 2500, 2501, 794, 796, 798, 800, 802, 804, 806, 808, 810, 812, 2502, 2504, 2505, 2503, 2506]
theorem sender54Ok : Ledger true Table.piece54 (codeMask sender54) :=
  checked_refs _ _ _ (by decide +kernel)
def sender55 := [2507, 814, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834, 836, 838, 840, 842, 844, 846, 848, 2508, 2509, 850, 852, 854, 856, 858, 860, 862, 864, 866, 2510, 2511]
theorem sender55Ok : Ledger true Table.piece55 (codeMask sender55) :=
  checked_refs _ _ _ (by decide +kernel)
def sender56 := [868, 870, 872, 874, 876, 878, 880, 882, 884, 2512, 2513, 886, 888, 2514, 2515, 890, 2516, 2517, 892, 894, 896, 898, 2518, 2520, 2521, 2519, 2522, 2523, 2524, 2525, 900, 2526]
theorem sender56Ok : Ledger true Table.piece56 (codeMask sender56) :=
  checked_refs _ _ _ (by decide +kernel)
def sender57 := [2527, 902, 904, 906, 2528, 2530, 2531, 2529, 2532, 2533, 2534, 2535, 908, 2536, 2537, 910, 912, 914, 916, 2538, 2539, 918, 920, 2540, 2542, 2543, 2541, 2544, 2545, 922, 2546, 2547]
theorem sender57Ok : Ledger true Table.piece57 (codeMask sender57) :=
  checked_refs _ _ _ (by decide +kernel)
def sender58 := [924, 926, 928, 930, 932, 934, 936, 938, 940, 942, 944, 946, 948, 950, 952, 954, 956, 958, 960, 962, 964, 966, 968, 970, 972, 974, 976, 978, 980, 982, 984, 986]
theorem sender58Ok : Ledger true Table.piece58 (codeMask sender58) :=
  checked_refs _ _ _ (by decide +kernel)
def sender59 := [988, 990, 992, 994, 996, 998, 2548, 2549, 1000, 1002, 1004, 1006, 1008, 1010, 1012, 1014, 2550, 2551, 2552, 2553, 1016, 1018, 1020, 1022, 1024, 1026, 1028, 1030, 2554, 2555, 1032, 1034]
theorem sender59Ok : Ledger true Table.piece59 (codeMask sender59) :=
  checked_refs _ _ _ (by decide +kernel)
def sender60 := [1036, 1038, 1040, 1042, 1044, 1046, 2556, 2557, 1048, 1050, 1052, 1054, 1056, 1058, 1060, 1062, 1064, 1066, 1068, 1070, 1072, 1074, 1076, 1078, 2558, 2560, 2561, 2559, 2562, 2563, 1080, 1082]
theorem sender60Ok : Ledger true Table.piece60 (codeMask sender60) :=
  checked_refs _ _ _ (by decide +kernel)
def sender61 := [1084, 1086, 1088, 1090, 1092, 2564, 2565, 1094, 1096, 1098, 1100, 1102, 1104, 1106, 1108, 1110, 1112, 1114, 1116, 1118, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 1138, 1140, 1142]
theorem sender61Ok : Ledger true Table.piece61 (codeMask sender61) :=
  checked_refs _ _ _ (by decide +kernel)
def sender62 := [1144, 1146, 1148, 1150, 1152, 1154, 1156, 1158, 1160, 1162, 1164, 1166, 1168, 1170, 1172, 1174, 1176, 1178, 1180, 1182, 1184, 1186, 1188, 1190, 1192, 1194, 1196, 1198, 1200, 1202, 1204, 1206]
theorem sender62Ok : Ledger true Table.piece62 (codeMask sender62) :=
  checked_refs _ _ _ (by decide +kernel)
def sender63 := [1208, 2566, 2567, 1210, 1212, 1214, 1216, 2568, 2569, 1218, 2570, 2571, 1220, 2572, 2573, 2574, 2575, 1222, 2576, 2577, 1224, 1226, 1228, 1230, 1232, 1234, 1236, 1238, 1240, 1242, 1244, 2578]
theorem sender63Ok : Ledger true Table.piece63 (codeMask sender63) :=
  checked_refs _ _ _ (by decide +kernel)
def sender64 := [2579, 1246, 1248, 2580, 2581, 1250, 1252, 1254, 1256, 1258, 1260, 1262, 1264, 1266, 1268, 1270, 2582, 2583, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1290, 1292, 1294, 1296, 1298]
theorem sender64Ok : Ledger true Table.piece64 (codeMask sender64) :=
  checked_refs _ _ _ (by decide +kernel)
def sender65 := [1300, 1302, 1304, 1306, 1308, 1310, 1312, 1314, 1316, 1318, 1320, 1322, 1324, 1326, 1328, 1330, 1332]
theorem sender65Ok : Ledger true Table.piece65 (codeMask sender65) :=
  checked_refs _ _ _ (by decide +kernel)
def senderMask : Nat := 111302624450096757509759550090438491059116716881324182575574664650580879296243768514275308793139007248388786435305919511517088653139734635678830407940594930733540006751529982237841818992431010530125435673539167747781448280844189582694623139679596354656943376587323949112237805551329210279637226314764973005840589445171942064729008141987921577558821619994955283912456936413285989679976080628190069512701563736974458745846039699970646623422938592642802803840017421175950347397107749422318478648747215878262228861783511354776316011025753547249677065671651934956155413729810495658896741186361157333462425033291496780475347127096381570024855464979662608637528289141641996242744259984331804188449455367578609550480064423292582709427442363748275052064085730694455845521094909242726536165876902358295787220647522961002001957672306737020694270769491639650756377047024932238716961687950675
theorem senderLedger : Ledger true Table.rows senderMask := by
  have h := emptyLedger true
  have h := sender65Ok.join h
  have h := sender64Ok.join h
  have h := sender63Ok.join h
  have h := sender62Ok.join h
  have h := sender61Ok.join h
  have h := sender60Ok.join h
  have h := sender59Ok.join h
  have h := sender58Ok.join h
  have h := sender57Ok.join h
  have h := sender56Ok.join h
  have h := sender55Ok.join h
  have h := sender54Ok.join h
  have h := sender53Ok.join h
  have h := sender52Ok.join h
  have h := sender51Ok.join h
  have h := sender50Ok.join h
  have h := sender49Ok.join h
  have h := sender48Ok.join h
  have h := sender47Ok.join h
  have h := sender46Ok.join h
  have h := sender45Ok.join h
  have h := sender44Ok.join h
  have h := sender43Ok.join h
  have h := sender42Ok.join h
  have h := sender41Ok.join h
  have h := sender40Ok.join h
  have h := sender39Ok.join h
  have h := sender38Ok.join h
  have h := sender37Ok.join h
  have h := sender36Ok.join h
  have h := sender35Ok.join h
  have h := sender34Ok.join h
  have h := sender33Ok.join h
  have h := sender32Ok.join h
  have h := sender31Ok.join h
  have h := sender30Ok.join h
  have h := sender29Ok.join h
  have h := sender28Ok.join h
  have h := sender27Ok.join h
  have h := sender26Ok.join h
  have h := sender25Ok.join h
  have h := sender24Ok.join h
  have h := sender23Ok.join h
  have h := sender22Ok.join h
  have h := sender21Ok.join h
  have h := sender20Ok.join h
  have h := sender19Ok.join h
  have h := sender18Ok.join h
  have h := sender17Ok.join h
  have h := sender16Ok.join h
  have h := sender15Ok.join h
  have h := sender14Ok.join h
  have h := sender13Ok.join h
  have h := sender12Ok.join h
  have h := sender11Ok.join h
  have h := sender10Ok.join h
  have h := sender9Ok.join h
  have h := sender8Ok.join h
  have h := sender7Ok.join h
  have h := sender6Ok.join h
  have h := sender5Ok.join h
  have h := sender4Ok.join h
  have h := sender3Ok.join h
  have h := sender2Ok.join h
  have h := sender1Ok.join h
  have h := sender0Ok.join h
  exact h
theorem senderFull : Complete true senderMask := by
  unfold Complete
  decide +kernel
theorem source_mem (x : Contact) : x ∈ starts ↔ x ∈ allSends :=
  senderLedger.equiv senderFull x
#print axioms source_mem
def receiver0 := [0, 1334, 1336, 1338, 1340, 1342, 1344, 1346, 1348, 97, 99, 1350, 101, 1352, 105, 107, 1354, 1356, 109, 1358, 111, 113, 1360, 117, 1362, 119, 121, 1364, 1366, 1368, 123, 127]
theorem receiver0Ok : Ledger false Table.piece0 (codeMask receiver0) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver1 := [1370, 131, 1372, 133, 135, 1374, 1376, 137, 1378, 139, 141, 1380, 143, 1382, 145, 149, 1384, 1386, 1388, 1390, 153, 157, 1392, 159, 1394, 161, 165, 1396, 1398, 175, 1400, 185]
theorem receiver1Ok : Ledger false Table.piece1 (codeMask receiver1) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver2 := [195, 1402, 203, 1404, 211, 219, 1406, 1408, 1410, 227, 233, 1412, 239, 1414, 245, 251, 1416, 1418, 257, 1420, 263, 269, 1422, 305, 1424, 309, 313, 1426, 1428, 1430, 1432, 1434]
theorem receiver2Ok : Ledger false Table.piece2 (codeMask receiver2) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver3 := [315, 319, 1436, 321, 1438, 323, 325, 1440, 1442, 329, 1444, 331, 335, 1446, 337, 1448, 341, 343, 1450, 1452, 1454, 347, 349, 1456, 353, 1458, 355, 359, 1460, 1462, 361, 1464]
theorem receiver3Ok : Ledger false Table.piece3 (codeMask receiver3) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver4 := [365, 367, 1466, 371, 1468, 373, 377, 1470, 1472, 1474, 1476, 379, 383, 1478, 385, 1480, 389, 391, 1482, 1484, 395, 1486, 397, 401, 1488, 403, 1490, 409, 411, 1492, 1494, 1496]
theorem receiver4Ok : Ledger false Table.piece4 (codeMask receiver4) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver5 := [413, 1498, 417, 419, 1500, 421, 1502, 423, 429, 1504, 1506, 431, 1508, 433, 437, 1510, 439, 1512, 441, 443, 1514, 1516, 1518, 1520, 1522, 1524, 447, 451, 1526, 455, 1528, 457]
theorem receiver5Ok : Ledger false Table.piece5 (codeMask receiver5) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver6 := [461, 1530, 1532, 465, 1534, 467, 471, 1536, 475, 1538, 479, 481, 1540, 1542, 1544, 485, 487, 1546, 491, 1548, 495, 499, 1550, 1552, 501, 1554, 505, 507, 1556, 513, 1558, 515]
theorem receiver6Ok : Ledger false Table.piece6 (codeMask receiver6) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver7 := [517, 1560, 1562, 1564, 1566, 521, 523, 1568, 529, 1570, 531, 533, 1572, 1574, 537, 1576, 539, 543, 1578, 547, 1580, 549, 553, 1582, 1584, 1586, 557, 1588, 559, 563, 1590, 565]
theorem receiver7Ok : Ledger false Table.piece7 (codeMask receiver7) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver8 := [1592, 569, 573, 1594, 1596, 577, 1598, 581, 585, 1600, 589, 1602, 591, 597, 1604, 1606, 1608, 1610, 1612, 599, 601, 1614, 605, 1616, 607, 613, 1618, 1620, 615, 1622, 617, 621]
theorem receiver8Ok : Ledger false Table.piece8 (codeMask receiver8) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver9 := [1624, 623, 1626, 625, 629, 1628, 1630, 1632, 633, 637, 1634, 641, 1636, 645, 649, 1638, 1640, 653, 1642, 657, 661, 1644, 665, 1646, 667, 673, 1648, 1650, 1652, 1654, 675, 677]
theorem receiver9Ok : Ledger false Table.piece9 (codeMask receiver9) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver10 := [1656, 681, 1658, 683, 689, 1660, 1662, 691, 1664, 693, 697, 1666, 699, 1668, 705, 707, 1670, 1672, 1674, 709, 1676, 713, 717, 1678, 719, 1680, 723, 725, 1682, 1684, 729, 1686]
theorem receiver10Ok : Ledger false Table.piece10 (codeMask receiver10) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver11 := [733, 737, 1688, 741, 1690, 743, 747, 1692, 1694, 1696, 1698, 1700, 1702, 1704, 749, 753, 1706, 757, 1708, 761, 765, 1710, 1712, 769, 1714, 773, 775, 1716, 781, 1718, 783, 785]
theorem receiver11Ok : Ledger false Table.piece11 (codeMask receiver11) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver12 := [1720, 1722, 1724, 789, 791, 1726, 793, 1728, 799, 801, 1730, 1732, 803, 1734, 807, 811, 1736, 815, 1738, 821, 823, 1740, 1742, 1744, 1746, 825, 829, 1748, 831, 1750, 833, 839]
theorem receiver12Ok : Ledger false Table.piece12 (codeMask receiver12) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver13 := [1752, 1754, 841, 1756, 843, 847, 1758, 849, 1760, 851, 857, 1762, 1764, 1766, 859, 1768, 861, 865, 1770, 867, 1772, 869, 875, 1774, 1776, 877, 1778, 879, 883, 1780, 885, 1782]
theorem receiver13Ok : Ledger false Table.piece13 (codeMask receiver13) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver14 := [887, 889, 1784, 1786, 1788, 1790, 1792, 891, 895, 1794, 897, 1796, 899, 901, 1798, 1800, 905, 1802, 909, 913, 1804, 917, 1806, 919, 921, 1808, 1810, 1812, 923, 929, 1814, 931]
theorem receiver14Ok : Ledger false Table.piece14 (codeMask receiver14) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver15 := [1816, 933, 937, 1818, 1820, 939, 1822, 945, 947, 1824, 949, 1826, 953, 955, 1828, 1830, 1832, 1834, 957, 959, 1836, 965, 1838, 967, 969, 1840, 1842, 973, 1844, 977, 981, 1846]
theorem receiver15Ok : Ledger false Table.piece15 (codeMask receiver15) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver16 := [987, 1848, 989, 991, 1850, 1852, 1854, 995, 1856, 999, 1001, 1858, 1005, 1860, 1007, 1009, 1862, 1864, 1013, 1866, 1015, 1021, 1868, 1023, 1870, 1025, 1029, 1872, 1874, 1876, 1878, 1880]
theorem receiver16Ok : Ledger false Table.piece16 (codeMask receiver16) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver17 := [1882, 1031, 1037, 1884, 1039, 1886, 1041, 1045, 1888, 1890, 1047, 1892, 1053, 1055, 1894, 1057, 1896, 1061, 1063, 1898, 1900, 1902, 1069, 1071, 1904, 1073, 1906, 1077, 1079, 1908, 1910, 1083]
theorem receiver17Ok : Ledger false Table.piece17 (codeMask receiver17) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver18 := [1912, 1085, 1089, 1914, 1093, 1916, 1097, 1101, 1918, 1920, 1922, 1924, 1105, 1109, 1926, 1113, 1928, 1117, 1121, 1930, 1932, 1125, 1934, 1129, 1133, 1936, 1137, 1938, 1141, 1145, 1940, 1942]
theorem receiver18Ok : Ledger false Table.piece18 (codeMask receiver18) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver19 := [1944, 1149, 1946, 1153, 1157, 1948, 1159, 1950, 1165, 1167, 1952, 1954, 1169, 1956, 1173, 1175, 1958, 1177, 1960, 1179, 1185, 1962, 1964, 1966, 1968, 1970, 1187, 1189, 1972, 1193, 1974, 1197]
theorem receiver19Ok : Ledger false Table.piece19 (codeMask receiver19) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver20 := [1199, 1976, 1978, 1203, 1980, 1207, 1209, 1982, 1213, 1984, 1215, 1219, 1986, 1988, 1990, 1221, 1227, 1992, 1233, 1994, 1235, 1237, 1996, 1998, 1241, 2000, 1243, 1247, 2002, 1253, 2004, 1259]
theorem receiver20Ok : Ledger false Table.piece20 (codeMask receiver20) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver21 := [1261, 2006, 2008, 2010, 2012, 1263, 1267, 2014, 1269, 2016, 1275, 1277, 2018, 2020, 1279, 2022, 1283, 1289, 2024, 1291, 2026, 1293, 1297, 2028, 2030, 2032, 1299, 2034, 1305, 1307, 2036, 1309]
theorem receiver21Ok : Ledger false Table.piece21 (codeMask receiver21) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver22 := [2038, 1313, 1315, 2040, 2042, 1321, 2044, 1323, 1325, 2046, 1329, 2048, 1331, 2594, 2050, 2052, 112, 2054, 406, 510, 2056, 594, 2058, 670, 942, 2595, 120, 402, 506, 590, 666, 2637]
theorem receiver22Ok : Ledger false Table.piece22 (codeMask receiver22) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver23 := [2596, 814, 2797, 2757, 2717, 2677, 2638, 2597, 819, 2678, 2639, 2598, 832, 2837, 2798, 2758, 2718, 2679, 2640, 2599, 837, 2719, 2680, 2641, 2600, 850, 2877, 2838, 2799, 2759, 2720, 2681]
theorem receiver23Ok : Ledger false Table.piece23 (codeMask receiver23) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver24 := [2642, 2601, 855, 2760, 2721, 2682, 2643, 2602, 868, 2917, 2878, 2839, 2800, 2761, 2722, 2683, 2644, 2603, 873, 938, 40, 54, 68, 82, 2060, 2062, 6, 2064, 96, 797, 2066, 2068]
theorem receiver24Ok : Ledger false Table.piece24 (codeMask receiver24) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver25 := [2604, 2634, 2605, 2645, 2674, 2070, 2606, 2646, 2684, 2714, 2607, 2647, 2685, 2723, 2754, 100, 108, 118, 2072, 132, 427, 2074, 134, 527, 2076, 136, 611, 2078, 138, 687, 2080, 130]
theorem receiver25Ok : Ledger false Table.piece25 (codeMask receiver25) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver26 := [963, 2082, 2084, 2086, 703, 790, 2088, 796, 2090, 818, 836, 2092, 2094, 854, 2096, 872, 1272, 2098, 1286, 2100, 1302, 1318, 2102, 2104, 779, 2106, 918, 926, 2108, 1050, 2110, 1230]
theorem receiver26Ok : Ledger false Table.piece26 (codeMask receiver26) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver27 := [1256, 2112, 886, 975, 2114, 890, 983, 2116, 997, 1014, 2118, 1019, 1030, 2120, 1035, 1208, 2122, 1067, 1163, 2124, 1183, 2126, 1226, 1257, 42, 44, 1274, 48, 2128, 2608, 2635, 2609]
theorem receiver27Ok : Ledger false Table.piece27 (codeMask receiver27) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver28 := [2648, 2636, 52, 2130, 2610, 2649, 2686, 2724, 2762, 2795, 2611, 2650, 2687, 2725, 2763, 2801, 2796, 56, 58, 1288, 62, 2132, 2612, 2651, 2675, 2613, 2652, 2688, 2676, 66, 2134, 2614]
theorem receiver28Ok : Ledger false Table.piece28 (codeMask receiver28) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver29 := [2653, 2689, 2726, 2764, 2802, 2835, 2615, 2654, 2690, 2727, 2765, 2803, 2840, 2836, 70, 72, 1304, 76, 2136, 2616, 2655, 2691, 2715, 2617, 2656, 2692, 2728, 2716, 80, 2138, 2618, 2657]
theorem receiver29Ok : Ledger false Table.piece29 (codeMask receiver29) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver30 := [2693, 2729, 2766, 2804, 2841, 2875, 2619, 2658, 2694, 2730, 2767, 2805, 2842, 2879, 2876, 84, 86, 1320, 90, 2140, 2620, 2659, 2695, 2731, 2755, 2621, 2660, 2696, 2732, 2768, 2756, 94]
theorem receiver30Ok : Ledger false Table.piece30 (codeMask receiver30) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver31 := [2142, 2622, 2661, 2697, 2733, 2769, 2806, 2843, 2880, 2915, 2623, 2662, 2698, 2734, 2770, 2807, 2844, 2881, 2918, 2916, 98, 102, 2144, 103, 2146, 700, 794, 104, 106, 2148, 2150, 4]
theorem receiver31Ok : Ledger false Table.piece31 (codeMask receiver31) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver32 := [2624, 2663, 2699, 2735, 2771, 2794, 2152, 2625, 2664, 2700, 2736, 2772, 2808, 2834, 2154, 2626, 2665, 2701, 2737, 2773, 2809, 2845, 2874, 2627, 2666, 2702, 2738, 2774, 2810, 2846, 2882, 2914]
theorem receiver32Ok : Ledger false Table.piece32 (codeMask receiver32) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver33 := [110, 2156, 114, 125, 2158, 115, 312, 116, 8, 122, 126, 2160, 124, 306, 2162, 129, 809, 128, 2164, 156, 311, 2166, 160, 272, 140, 2168, 144, 2170, 178, 188, 2172, 2174]
theorem receiver33Ok : Ledger false Table.piece33 (codeMask receiver33) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver34 := [148, 198, 2176, 206, 2178, 214, 222, 2180, 2182, 2184, 152, 230, 2186, 236, 242, 2188, 2190, 248, 254, 2192, 260, 266, 2194, 142, 2196, 169, 189, 2198, 147, 179, 2200, 146]
theorem receiver34Ok : Ledger false Table.piece34 (codeMask receiver34) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver35 := [168, 2202, 151, 199, 2204, 2206, 150, 170, 2208, 180, 190, 2210, 155, 231, 2212, 2214, 2216, 154, 172, 2218, 182, 192, 2220, 2222, 200, 208, 2224, 216, 224, 164, 158, 2226]
theorem receiver35Ok : Ledger false Table.piece35 (codeMask receiver35) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver36 := [163, 2228, 273, 808, 162, 2230, 2232, 2234, 167, 2236, 177, 187, 2238, 2240, 197, 205, 2242, 213, 221, 2244, 2246, 2248, 229, 235, 2250, 241, 247, 2252, 2254, 253, 259, 2256]
theorem receiver36Ok : Ledger false Table.piece36 (codeMask receiver36) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver37 := [265, 271, 2258, 166, 274, 320, 2260, 171, 207, 2262, 173, 237, 174, 2264, 176, 276, 438, 2266, 181, 215, 2268, 183, 243, 184, 2270, 186, 278, 442, 2272, 191, 223, 2274]
theorem receiver37Ok : Ledger false Table.piece37 (codeMask receiver37) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver38 := [193, 249, 194, 2276, 196, 280, 324, 2278, 201, 255, 202, 2280, 204, 282, 718, 2282, 209, 261, 210, 2284, 212, 284, 330, 2286, 217, 267, 218, 2288, 220, 286, 336, 225]
theorem receiver38Ok : Ledger false Table.piece38 (codeMask receiver38) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver39 := [226, 2290, 228, 288, 622, 232, 2292, 234, 290, 724, 238, 2294, 240, 292, 456, 244, 2296, 246, 294, 342, 250, 2298, 252, 296, 548, 256, 2300, 258, 298, 348, 262, 2302]
theorem receiver39Ok : Ledger false Table.piece39 (codeMask receiver39) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver40 := [264, 300, 466, 268, 2304, 270, 302, 354, 2306, 2308, 2310, 275, 2312, 277, 279, 2314, 2316, 281, 283, 2318, 285, 287, 2320, 2322, 2324, 289, 291, 2326, 293, 295, 2328, 2330]
theorem receiver40Ok : Ledger false Table.piece40 (codeMask receiver40) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver41 := [297, 299, 2332, 301, 303, 742, 748, 558, 564, 360, 366, 480, 486, 372, 2334, 304, 2336, 310, 2, 378, 384, 390, 500, 396, 307, 308, 10, 2338, 2340, 314, 702, 2342]
theorem receiver41Ok : Ledger false Table.piece41 (codeMask receiver41) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver42 := [778, 1162, 2344, 2346, 316, 2348, 405, 509, 2350, 2352, 593, 669, 2354, 914, 941, 2356, 317, 698, 318, 2358, 2360, 418, 426, 2362, 526, 2364, 610, 686, 322, 2366, 326, 714]
theorem receiver42Ok : Ledger false Table.piece42 (codeMask receiver42) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver43 := [2368, 327, 541, 328, 332, 2370, 333, 2372, 449, 1099, 334, 338, 2374, 339, 2376, 453, 545, 340, 344, 2378, 2380, 345, 463, 2382, 631, 731, 346, 350, 351, 352, 356, 2384]
theorem receiver43Ok : Ledger false Table.piece43 (codeMask receiver43) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver44 := [2386, 357, 555, 2388, 639, 739, 358, 362, 2390, 363, 2392, 473, 1123, 364, 368, 2394, 369, 2396, 477, 1127, 370, 374, 2398, 375, 2400, 643, 1139, 376, 380, 2402, 2404, 381]
theorem receiver44Ok : Ledger false Table.piece44 (codeMask receiver44) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver45 := [579, 2406, 647, 2408, 755, 1143, 382, 386, 2410, 2412, 387, 493, 2414, 651, 2416, 759, 1147, 388, 392, 2418, 2420, 393, 497, 2422, 655, 2424, 763, 1151, 394, 398, 2426, 2428]
theorem receiver45Ok : Ledger false Table.piece45 (codeMask receiver45) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver46 := [399, 587, 2430, 663, 2432, 771, 1155, 400, 407, 404, 408, 412, 410, 414, 415, 416, 422, 420, 2434, 2436, 425, 525, 2438, 609, 685, 424, 428, 432, 430, 434, 435, 436]
theorem receiver46Ok : Ledger false Table.piece46 (codeMask receiver46) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver47 := [12, 2440, 440, 715, 2442, 444, 1094, 2444, 445, 538, 446, 448, 450, 452, 454, 458, 2446, 459, 2448, 627, 1107, 460, 462, 464, 468, 469, 470, 472, 474, 476, 478, 482]
theorem receiver47Ok : Ledger false Table.piece47 (codeMask receiver47) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver48 := [2450, 483, 2452, 571, 1131, 484, 488, 2454, 489, 2456, 575, 1135, 490, 492, 494, 496, 498, 502, 2458, 2460, 503, 583, 2462, 659, 767, 504, 511, 508, 512, 516, 514, 518]
theorem receiver48Ok : Ledger false Table.piece48 (codeMask receiver48) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver49 := [519, 520, 522, 524, 528, 532, 530, 534, 535, 536, 14, 540, 542, 544, 546, 550, 2464, 551, 2466, 635, 735, 552, 554, 556, 560, 561, 562, 566, 2468, 567, 1119, 568]
theorem receiver49Ok : Ledger false Table.piece49 (codeMask receiver49) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver50 := [570, 572, 574, 576, 578, 580, 582, 584, 586, 588, 595, 592, 596, 600, 598, 602, 603, 604, 606, 608, 612, 616, 614, 618, 619, 620, 16, 2470, 624, 1103, 626, 628]
theorem receiver50Ok : Ledger false Table.piece50 (codeMask receiver50) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver51 := [630, 632, 634, 636, 638, 640, 642, 644, 646, 648, 650, 652, 654, 656, 658, 660, 662, 664, 671, 668, 672, 676, 674, 678, 679, 680, 682, 684, 688, 692, 690, 694]
theorem receiver51Ok : Ledger false Table.piece51 (codeMask receiver51) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver52 := [695, 696, 18, 2472, 2474, 701, 777, 2476, 978, 2478, 1090, 1161, 704, 708, 706, 710, 711, 712, 22, 716, 720, 2480, 721, 1095, 722, 726, 727, 728, 730, 732, 734, 736]
theorem receiver52Ok : Ledger false Table.piece52 (codeMask receiver52) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver53 := [738, 740, 744, 2482, 745, 1111, 746, 750, 2484, 751, 1115, 752, 754, 756, 758, 760, 762, 764, 766, 768, 770, 772, 774, 776, 780, 784, 782, 786, 787, 788, 24, 792]
theorem receiver53Ok : Ledger false Table.piece53 (codeMask receiver53) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver54 := [2486, 2488, 2490, 795, 817, 2492, 835, 853, 2494, 2496, 871, 1285, 2498, 1301, 2500, 1317, 1333, 798, 802, 800, 804, 805, 806, 810, 813, 812, 2502, 2504, 896, 996, 2506, 1018]
theorem receiver54Ok : Ledger false Table.piece54 (codeMask receiver54) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver55 := [1034, 816, 820, 824, 822, 826, 827, 828, 830, 900, 834, 838, 842, 840, 844, 845, 846, 848, 2508, 984, 1000, 852, 856, 860, 858, 862, 863, 864, 866, 2510, 927, 1046]
theorem receiver55Ok : Ledger false Table.piece55 (codeMask receiver55) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver56 := [870, 874, 878, 876, 880, 881, 882, 884, 2512, 922, 1051, 888, 2514, 892, 911, 2516, 893, 1078, 894, 904, 898, 2518, 2520, 903, 1017, 2522, 1033, 2524, 1087, 1217, 2526, 902]
theorem receiver56Ok : Ledger false Table.piece56 (codeMask receiver56) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver57 := [1194, 907, 906, 2528, 2530, 908, 974, 2532, 982, 2534, 985, 1066, 2536, 910, 998, 912, 915, 916, 2538, 954, 962, 920, 2540, 2542, 925, 1049, 2544, 1229, 1255, 2546, 924, 1250]
theorem receiver57Ok : Ledger false Table.piece57 (codeMask receiver57) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver58 := [928, 932, 930, 934, 935, 936, 943, 940, 944, 948, 946, 950, 951, 952, 958, 956, 961, 960, 964, 968, 966, 970, 971, 972, 20, 976, 979, 980, 26, 986, 990, 988]
theorem receiver58Ok : Ledger false Table.piece58 (codeMask receiver58) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver59 := [992, 993, 994, 28, 1004, 2548, 1003, 1065, 1002, 1008, 1006, 1010, 1011, 1012, 30, 2550, 1016, 2552, 1081, 1201, 1020, 1024, 1022, 1026, 1027, 1028, 32, 2554, 1032, 1205, 1036, 1040]
theorem receiver59Ok : Ledger false Table.piece59 (codeMask receiver59) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver60 := [1038, 1042, 1043, 1044, 34, 2556, 1048, 1224, 1052, 1056, 1054, 1058, 1059, 1060, 1062, 1064, 1068, 1072, 1070, 1074, 1075, 1076, 36, 2558, 2560, 1080, 1195, 2562, 1225, 1251, 1082, 1084]
theorem receiver60Ok : Ledger false Table.piece60 (codeMask receiver60) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver61 := [1086, 1088, 1091, 1092, 2564, 1174, 1182, 1096, 1098, 1100, 1102, 1104, 1106, 1108, 1110, 1112, 1114, 1116, 1118, 1120, 1122, 1124, 1126, 1128, 1130, 1132, 1134, 1136, 1138, 1140, 1142, 1144]
theorem receiver61Ok : Ledger false Table.piece61 (codeMask receiver61) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver62 := [1146, 1148, 1150, 1152, 1154, 1156, 1158, 1160, 1164, 1168, 1166, 1170, 1171, 1172, 1178, 1176, 1181, 1180, 1184, 1188, 1186, 1190, 1191, 1192, 38, 1196, 1198, 1200, 1202, 1204, 1206, 1210]
theorem receiver62Ok : Ledger false Table.piece62 (codeMask receiver62) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver63 := [2566, 1211, 1218, 1212, 1214, 1216, 2568, 1220, 1273, 2570, 1223, 1244, 2572, 1222, 2574, 1242, 1284, 2576, 1287, 1298, 1231, 1228, 1232, 1236, 1234, 1238, 1239, 1240, 1246, 1245, 2578, 1249]
theorem receiver63Ok : Ledger false Table.piece63 (codeMask receiver63) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver64 := [1271, 1248, 2580, 1303, 1314, 1252, 1254, 1258, 1262, 1260, 1264, 1265, 1266, 1268, 1270, 2582, 1319, 1330, 1278, 1276, 1280, 1281, 1282, 46, 50, 1292, 1290, 1294, 1295, 1296, 60, 1300]
theorem receiver64Ok : Ledger false Table.piece64 (codeMask receiver64) :=
  checked_refs _ _ _ (by decide +kernel)
def receiver65 := [64, 1308, 1306, 1310, 1311, 1312, 74, 1316, 78, 1324, 1322, 1326, 1327, 1328, 88, 1332, 92]
theorem receiver65Ok : Ledger false Table.piece65 (codeMask receiver65) :=
  checked_refs _ _ _ (by decide +kernel)
def receiverMask : Nat := 492911622563970487481934237867565545737055593377180630850695258850222414226712731125305735283701974037458970151831778699669541929344052510758720105767598870929546915459766834019147302682494388594708910982857770457691540608159417896000223096523318332517771801530711887478019684778094825762504329049720586002175881215829638209347628683281830261642362374801352131527953055732628646916912832134936483784548388880189062635186619663933226124021009303967451442539100427132262580054841024657781337216817349248168918280065199635210700806539902670349299974270770048123302185743340413983673039196645344276881778248886713132528239116216180787436934935517359905624174790940639086187935993073929556478062752028819669462172283648513123081600637607244914523641415931571484066892490558372252354499180630934675356326265528821550430320863026794507689607040177529987274242691798865365019913409090901
theorem receiverLedger : Ledger false Table.rows receiverMask := by
  have h := emptyLedger false
  have h := receiver65Ok.join h
  have h := receiver64Ok.join h
  have h := receiver63Ok.join h
  have h := receiver62Ok.join h
  have h := receiver61Ok.join h
  have h := receiver60Ok.join h
  have h := receiver59Ok.join h
  have h := receiver58Ok.join h
  have h := receiver57Ok.join h
  have h := receiver56Ok.join h
  have h := receiver55Ok.join h
  have h := receiver54Ok.join h
  have h := receiver53Ok.join h
  have h := receiver52Ok.join h
  have h := receiver51Ok.join h
  have h := receiver50Ok.join h
  have h := receiver49Ok.join h
  have h := receiver48Ok.join h
  have h := receiver47Ok.join h
  have h := receiver46Ok.join h
  have h := receiver45Ok.join h
  have h := receiver44Ok.join h
  have h := receiver43Ok.join h
  have h := receiver42Ok.join h
  have h := receiver41Ok.join h
  have h := receiver40Ok.join h
  have h := receiver39Ok.join h
  have h := receiver38Ok.join h
  have h := receiver37Ok.join h
  have h := receiver36Ok.join h
  have h := receiver35Ok.join h
  have h := receiver34Ok.join h
  have h := receiver33Ok.join h
  have h := receiver32Ok.join h
  have h := receiver31Ok.join h
  have h := receiver30Ok.join h
  have h := receiver29Ok.join h
  have h := receiver28Ok.join h
  have h := receiver27Ok.join h
  have h := receiver26Ok.join h
  have h := receiver25Ok.join h
  have h := receiver24Ok.join h
  have h := receiver23Ok.join h
  have h := receiver22Ok.join h
  have h := receiver21Ok.join h
  have h := receiver20Ok.join h
  have h := receiver19Ok.join h
  have h := receiver18Ok.join h
  have h := receiver17Ok.join h
  have h := receiver16Ok.join h
  have h := receiver15Ok.join h
  have h := receiver14Ok.join h
  have h := receiver13Ok.join h
  have h := receiver12Ok.join h
  have h := receiver11Ok.join h
  have h := receiver10Ok.join h
  have h := receiver9Ok.join h
  have h := receiver8Ok.join h
  have h := receiver7Ok.join h
  have h := receiver6Ok.join h
  have h := receiver5Ok.join h
  have h := receiver4Ok.join h
  have h := receiver3Ok.join h
  have h := receiver2Ok.join h
  have h := receiver1Ok.join h
  have h := receiver0Ok.join h
  exact h
theorem receiverFull : Complete false receiverMask := by
  unfold Complete
  decide +kernel
theorem target_mem (x : Contact) : x ∈ stops ↔ x ∈ allReceives :=
  receiverLedger.equiv receiverFull x
#print axioms target_mem
end CA.Fabric.Path
