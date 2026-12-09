/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction88
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction88.checked1760
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1760 : List Schedule := []

theorem checked1760 : fastSearch 7 13 [4, 3, 2, 1, 0, 5, 7, 6] = out1760 := by decide +kernel

def out1761 : List Schedule := []

theorem checked1761 : fastSearch 7 13 [1, 0, 3, 2, 5, 4, 7, 6] = out1761 := by decide +kernel

def out1762 : List Schedule := []

theorem checked1762 : fastSearch 7 13 [3, 2, 1, 0, 5, 4, 7, 6] = out1762 := by decide +kernel

def out1763 : List Schedule := []

theorem checked1763 : fastSearch 7 13 [0, 1, 2, 5, 4, 3, 7, 6] = out1763 := by decide +kernel

def out1764 : List Schedule := []

theorem checked1764 : fastSearch 7 13 [2, 1, 0, 5, 4, 3, 7, 6] = out1764 := by decide +kernel

def out1765 : List Schedule := []

theorem checked1765 : fastSearch 7 13 [0, 1, 5, 4, 3, 2, 7, 6] = out1765 := by decide +kernel

def out1766 : List Schedule := []

theorem checked1766 : fastSearch 7 13 [1, 0, 5, 4, 3, 2, 7, 6] = out1766 := by decide +kernel

def out1767 : List Schedule := []

theorem checked1767 : fastSearch 7 13 [0, 5, 4, 3, 2, 1, 7, 6] = out1767 := by decide +kernel

def out1768 : List Schedule := []

theorem checked1768 : fastSearch 7 13 [5, 4, 3, 2, 1, 0, 7, 6] = out1768 := by decide +kernel

def out1769 : List Schedule := []

theorem checked1769 : fastSearch 7 13 [2, 1, 0, 3, 4, 7, 6, 5] = out1769 := by decide +kernel

def out1770 : List Schedule := []

theorem checked1770 : fastSearch 7 13 [1, 0, 3, 2, 4, 7, 6, 5] = out1770 := by decide +kernel

def out1771 : List Schedule := []

theorem checked1771 : fastSearch 7 13 [0, 3, 2, 1, 4, 7, 6, 5] = out1771 := by decide +kernel

def out1772 : List Schedule := []

theorem checked1772 : fastSearch 7 13 [3, 2, 1, 0, 4, 7, 6, 5] = out1772 := by decide +kernel

def out1773 : List Schedule := []

theorem checked1773 : fastSearch 7 13 [1, 0, 2, 4, 3, 7, 6, 5] = out1773 := by decide +kernel

def out1774 : List Schedule := []

theorem checked1774 : fastSearch 7 13 [0, 2, 1, 4, 3, 7, 6, 5] = out1774 := by decide +kernel

def out1775 : List Schedule := []

theorem checked1775 : fastSearch 7 13 [2, 1, 0, 4, 3, 7, 6, 5] = out1775 := by decide +kernel

def out1776 : List Schedule := []

theorem checked1776 : fastSearch 7 13 [0, 1, 4, 3, 2, 7, 6, 5] = out1776 := by decide +kernel

def out1777 : List Schedule := []

theorem checked1777 : fastSearch 7 13 [1, 0, 4, 3, 2, 7, 6, 5] = out1777 := by decide +kernel

def out1778 : List Schedule := []

theorem checked1778 : fastSearch 7 13 [0, 4, 3, 2, 1, 7, 6, 5] = out1778 := by decide +kernel

def out1779 : List Schedule := []

theorem checked1779 : fastSearch 7 13 [4, 3, 2, 1, 0, 7, 6, 5] = out1779 := by decide +kernel

end MarkedDeterminantCoverage7
