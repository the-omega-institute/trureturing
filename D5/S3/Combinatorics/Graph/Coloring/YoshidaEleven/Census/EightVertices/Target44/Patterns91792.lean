/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Patterns91792
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G???No. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns91792

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked1792_1800 : ∀ i, 1792 ≤ i → i < 1800 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1792) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1800_1808 : ∀ i, 1800 ≤ i → i < 1808 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1800) (count := 8) rfl

private theorem checked1792_1808 : ∀ i, 1792 ≤ i → i < 1808 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1792_1800 checked1800_1808

set_option maxHeartbeats 1000000 in
private theorem checked1808_1816 : ∀ i, 1808 ≤ i → i < 1816 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1808) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1816_1824 : ∀ i, 1816 ≤ i → i < 1824 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1816) (count := 8) rfl

private theorem checked1808_1824 : ∀ i, 1808 ≤ i → i < 1824 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1808_1816 checked1816_1824

private theorem checked1792_1824 : ∀ i, 1792 ≤ i → i < 1824 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1792_1808 checked1808_1824

set_option maxHeartbeats 1000000 in
private theorem checked1824_1832 : ∀ i, 1824 ≤ i → i < 1832 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1824) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1832_1840 : ∀ i, 1832 ≤ i → i < 1840 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1832) (count := 8) rfl

private theorem checked1824_1840 : ∀ i, 1824 ≤ i → i < 1840 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1824_1832 checked1832_1840

set_option maxHeartbeats 1000000 in
private theorem checked1840_1848 : ∀ i, 1840 ≤ i → i < 1848 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1840) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1848_1856 : ∀ i, 1848 ≤ i → i < 1856 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1848) (count := 8) rfl

private theorem checked1840_1856 : ∀ i, 1840 ≤ i → i < 1856 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1840_1848 checked1848_1856

private theorem checked1824_1856 : ∀ i, 1824 ≤ i → i < 1856 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1824_1840 checked1840_1856

private theorem checked1792_1856 : ∀ i, 1792 ≤ i → i < 1856 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1792_1824 checked1824_1856

set_option maxHeartbeats 1000000 in
private theorem checked1856_1864 : ∀ i, 1856 ≤ i → i < 1864 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1856) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1864_1872 : ∀ i, 1864 ≤ i → i < 1872 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1864) (count := 8) rfl

private theorem checked1856_1872 : ∀ i, 1856 ≤ i → i < 1872 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1856_1864 checked1864_1872

set_option maxHeartbeats 1000000 in
private theorem checked1872_1880 : ∀ i, 1872 ≤ i → i < 1880 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1872) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1880_1888 : ∀ i, 1880 ≤ i → i < 1888 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1880) (count := 8) rfl

private theorem checked1872_1888 : ∀ i, 1872 ≤ i → i < 1888 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1872_1880 checked1880_1888

private theorem checked1856_1888 : ∀ i, 1856 ≤ i → i < 1888 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1856_1872 checked1872_1888

set_option maxHeartbeats 1000000 in
private theorem checked1888_1896 : ∀ i, 1888 ≤ i → i < 1896 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1888) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1896_1904 : ∀ i, 1896 ≤ i → i < 1904 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1896) (count := 8) rfl

private theorem checked1888_1904 : ∀ i, 1888 ≤ i → i < 1904 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1888_1896 checked1896_1904

set_option maxHeartbeats 1000000 in
private theorem checked1904_1912 : ∀ i, 1904 ≤ i → i < 1912 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1904) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1912_1920 : ∀ i, 1912 ≤ i → i < 1920 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1912) (count := 8) rfl

private theorem checked1904_1920 : ∀ i, 1904 ≤ i → i < 1920 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1904_1912 checked1912_1920

private theorem checked1888_1920 : ∀ i, 1888 ≤ i → i < 1920 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1888_1904 checked1904_1920

private theorem checked1856_1920 : ∀ i, 1856 ≤ i → i < 1920 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1856_1888 checked1888_1920

private theorem checked1792_1920 : ∀ i, 1792 ≤ i → i < 1920 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1792_1856 checked1856_1920

set_option maxHeartbeats 1000000 in
private theorem checked1920_1928 : ∀ i, 1920 ≤ i → i < 1928 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1920) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1928_1936 : ∀ i, 1928 ≤ i → i < 1936 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1928) (count := 8) rfl

private theorem checked1920_1936 : ∀ i, 1920 ≤ i → i < 1936 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1920_1928 checked1928_1936

set_option maxHeartbeats 1000000 in
private theorem checked1936_1944 : ∀ i, 1936 ≤ i → i < 1944 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1936) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1944_1952 : ∀ i, 1944 ≤ i → i < 1952 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1944) (count := 8) rfl

private theorem checked1936_1952 : ∀ i, 1936 ≤ i → i < 1952 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1936_1944 checked1944_1952

private theorem checked1920_1952 : ∀ i, 1920 ≤ i → i < 1952 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1920_1936 checked1936_1952

set_option maxHeartbeats 1000000 in
private theorem checked1952_1960 : ∀ i, 1952 ≤ i → i < 1960 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1952) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1960_1968 : ∀ i, 1960 ≤ i → i < 1968 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1960) (count := 8) rfl

private theorem checked1952_1968 : ∀ i, 1952 ≤ i → i < 1968 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1952_1960 checked1960_1968

set_option maxHeartbeats 1000000 in
private theorem checked1968_1976 : ∀ i, 1968 ≤ i → i < 1976 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1968) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1976_1984 : ∀ i, 1976 ≤ i → i < 1984 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1976) (count := 8) rfl

private theorem checked1968_1984 : ∀ i, 1968 ≤ i → i < 1984 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1968_1976 checked1976_1984

private theorem checked1952_1984 : ∀ i, 1952 ≤ i → i < 1984 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1952_1968 checked1968_1984

private theorem checked1920_1984 : ∀ i, 1920 ≤ i → i < 1984 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1920_1952 checked1952_1984

set_option maxHeartbeats 1000000 in
private theorem checked1984_1992 : ∀ i, 1984 ≤ i → i < 1992 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1984) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1992_2000 : ∀ i, 1992 ≤ i → i < 2000 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1992) (count := 8) rfl

private theorem checked1984_2000 : ∀ i, 1984 ≤ i → i < 2000 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1984_1992 checked1992_2000

set_option maxHeartbeats 1000000 in
private theorem checked2000_2008 : ∀ i, 2000 ≤ i → i < 2008 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2000) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2008_2016 : ∀ i, 2008 ≤ i → i < 2016 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2008) (count := 8) rfl

private theorem checked2000_2016 : ∀ i, 2000 ≤ i → i < 2016 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2000_2008 checked2008_2016

private theorem checked1984_2016 : ∀ i, 1984 ≤ i → i < 2016 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1984_2000 checked2000_2016

set_option maxHeartbeats 1000000 in
private theorem checked2016_2024 : ∀ i, 2016 ≤ i → i < 2024 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2016) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2024_2032 : ∀ i, 2024 ≤ i → i < 2032 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2024) (count := 8) rfl

private theorem checked2016_2032 : ∀ i, 2016 ≤ i → i < 2032 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2016_2024 checked2024_2032

set_option maxHeartbeats 1000000 in
private theorem checked2032_2040 : ∀ i, 2032 ≤ i → i < 2040 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2032) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2040_2048 : ∀ i, 2040 ≤ i → i < 2048 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2040) (count := 8) rfl

private theorem checked2032_2048 : ∀ i, 2032 ≤ i → i < 2048 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2032_2040 checked2040_2048

private theorem checked2016_2048 : ∀ i, 2016 ≤ i → i < 2048 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2016_2032 checked2032_2048

private theorem checked1984_2048 : ∀ i, 1984 ≤ i → i < 2048 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1984_2016 checked2016_2048

private theorem checked1920_2048 : ∀ i, 1920 ≤ i → i < 2048 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1920_1984 checked1984_2048

theorem checked1792_2048 : ∀ i, 1792 ≤ i → i < 2048 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1792_1920 checked1920_2048

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns91792
