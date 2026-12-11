/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateData/Rows3
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Typed coverage rows for the bounded four-factor domain. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateIndex
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual00
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual01
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual02
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual03
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual04
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual05
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual06
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual07
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual08
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual09
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual10
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual11
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual12
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual13
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual14
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual15
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual16
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual17
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual18
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Residual19
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Sieve07
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Sieve08
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateData.Sieve09

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate

def row_2_5 : List (Entry 2 5) := [
  quarticEntry 6 6 5 quartic_2_5_6_6, quarticEntry 6 7 5 quartic_2_5_6_7,
  quarticEntry 6 8 5 quartic_2_5_6_8, quarticEntry 6 9 11 quartic_2_5_6_9,
  quarticEntry 7 7 5 quartic_2_5_7_7, quarticEntry 12 12 5 quartic_2_5_12_12,
  quarticEntry 12 13 5 quartic_2_5_12_13, sieveEntry 12 14 7 triple_2_5_12_7 (by decide +kernel),
  sieveEntry 12 15 5 triple_2_5_12_5 (by decide +kernel), quarticEntry 12 16 11 quartic_2_5_12_16,
  sieveEntry 12 17 17 triple_2_5_12_17 (by decide +kernel), quarticEntry 12 18 5 quartic_2_5_12_18,
  sieveEntry 12 19 19 triple_2_5_12_19 (by decide +kernel), sieveEntry 12 20 5 triple_2_5_12_5 (by decide +kernel),
  sieveEntry 12 21 7 triple_2_5_12_7 (by decide +kernel), sieveEntry 12 22 11 triple_2_5_12_11 (by decide +kernel),
  sieveEntry 12 23 23 triple_2_5_12_23 (by decide +kernel), quarticEntry 12 24 7 quartic_2_5_12_24,
  sieveEntry 12 25 5 triple_2_5_12_5 (by decide +kernel), quarticEntry 12 26 11 quartic_2_5_12_26,
  quarticEntry 12 27 5 quartic_2_5_12_27, sieveEntry 12 28 7 triple_2_5_12_7 (by decide +kernel),
  sieveEntry 12 29 29 triple_2_5_12_29 (by decide +kernel), sieveEntry 12 30 5 triple_2_5_12_5 (by decide +kernel),
  sieveEntry 12 31 31 triple_2_5_12_31 (by decide +kernel), quarticEntry 12 32 5 quartic_2_5_12_32,
  sieveEntry 12 33 11 triple_2_5_12_11 (by decide +kernel), sieveEntry 12 34 17 triple_2_5_12_17 (by decide +kernel),
  sieveEntry 12 35 5 triple_2_5_12_5 (by decide +kernel), quarticEntry 12 36 11 quartic_2_5_12_36,
  sieveEntry 12 37 37 triple_2_5_12_37 (by decide +kernel), sieveEntry 12 38 19 triple_2_5_12_19 (by decide +kernel),
  quarticEntry 12 39 7 quartic_2_5_12_39, sieveEntry 13 13 13 triple_2_5_13_13 (by decide +kernel),
  quarticEntry 13 14 13 quartic_2_5_13_14, sieveEntry 13 15 5 triple_2_5_13_5 (by decide +kernel),
  quarticEntry 13 16 5 quartic_2_5_13_16, sieveEntry 13 17 17 triple_2_5_13_17 (by decide +kernel),
  quarticEntry 13 18 11 quartic_2_5_13_18, sieveEntry 13 19 19 triple_2_5_13_19 (by decide +kernel),
  sieveEntry 13 20 5 triple_2_5_13_5 (by decide +kernel), quarticEntry 13 21 5 quartic_2_5_13_21,
  sieveEntry 13 22 11 triple_2_5_13_11 (by decide +kernel), sieveEntry 13 23 23 triple_2_5_13_23 (by decide +kernel),
  quarticEntry 13 24 11 quartic_2_5_13_24, sieveEntry 13 25 5 triple_2_5_13_5 (by decide +kernel),
  sieveEntry 13 26 13 triple_2_5_13_13 (by decide +kernel), quarticEntry 13 27 5 quartic_2_5_13_27,
  quarticEntry 13 28 11 quartic_2_5_13_28, sieveEntry 13 29 29 triple_2_5_13_29 (by decide +kernel),
  sieveEntry 13 30 5 triple_2_5_13_5 (by decide +kernel), sieveEntry 13 31 31 triple_2_5_13_31 (by decide +kernel),
  quarticEntry 14 14 11 quartic_2_5_14_14, quarticEntry 14 15 7 quartic_2_5_14_15,
  quarticEntry 14 16 11 quartic_2_5_14_16, sieveEntry 14 17 17 triple_2_5_14_17 (by decide +kernel),
  quarticEntry 14 18 7 quartic_2_5_14_18, sieveEntry 14 19 19 triple_2_5_14_19 (by decide +kernel),
  quarticEntry 14 20 11 quartic_2_5_14_20, quarticEntry 14 21 13 quartic_2_5_14_21,
  quarticEntry 14 22 7 quartic_2_5_14_22, sieveEntry 14 23 23 triple_2_5_14_23 (by decide +kernel),
  quarticEntry 14 24 11 quartic_2_5_14_24, quarticEntry 14 25 17 quartic_2_5_14_25,
  sieveEntry 14 26 13 triple_2_5_14_13 (by decide +kernel), quarticEntry 14 27 13 quartic_2_5_14_27,
  sieveEntry 15 15 5 triple_2_5_15_5 (by decide +kernel), quarticEntry 15 16 5 quartic_2_5_15_16,
  sieveEntry 15 17 17 triple_2_5_15_17 (by decide +kernel), quarticEntry 15 18 7 quartic_2_5_15_18,
  sieveEntry 15 19 19 triple_2_5_15_19 (by decide +kernel), sieveEntry 15 20 5 triple_2_5_15_5 (by decide +kernel),
  sieveEntry 15 21 7 triple_2_5_15_7 (by decide +kernel), sieveEntry 15 22 11 triple_2_5_15_11 (by decide +kernel),
  sieveEntry 15 23 23 triple_2_5_15_23 (by decide +kernel), quarticEntry 15 24 11 quartic_2_5_15_24,
  quarticEntry 16 16 5 quartic_2_5_16_16, quarticEntry 16 17 5 quartic_2_5_16_17,
  quarticEntry 16 18 5 quartic_2_5_16_18, sieveEntry 16 19 19 triple_2_5_16_19 (by decide +kernel),
  sieveEntry 16 20 5 triple_2_5_16_5 (by decide +kernel), quarticEntry 16 21 5 quartic_2_5_16_21,
  sieveEntry 17 17 17 triple_2_5_17_17 (by decide +kernel), quarticEntry 17 18 7 quartic_2_5_17_18,
  sieveEntry 17 19 19 triple_2_5_17_19 (by decide +kernel), sieveEntry 17 20 5 triple_2_5_17_5 (by decide +kernel),
  quarticEntry 18 18 5 quartic_2_5_18_18, quarticEntry 18 19 7 quartic_2_5_18_19]

def row_2_6 : List (Entry 2 6) := [
  quarticEntry 6 7 5 quartic_2_6_6_7, quarticEntry 6 9 11 quartic_2_6_6_9,
  sieveEntry 6 11 11 triple_2_6_6_11 (by decide +kernel), sieveEntry 6 13 13 triple_2_6_6_13 (by decide +kernel),
  sieveEntry 6 15 5 triple_2_6_6_5 (by decide +kernel), sieveEntry 6 17 17 triple_2_6_6_17 (by decide +kernel),
  sieveEntry 6 19 19 triple_2_6_6_19 (by decide +kernel), quarticEntry 6 21 13 quartic_2_6_6_21,
  sieveEntry 6 23 23 triple_2_6_6_23 (by decide +kernel), sieveEntry 6 25 5 triple_2_6_6_5 (by decide +kernel),
  quarticEntry 6 27 5 quartic_2_6_6_27, sieveEntry 6 29 29 triple_2_6_6_29 (by decide +kernel),
  sieveEntry 6 31 31 triple_2_6_6_31 (by decide +kernel), sieveEntry 6 33 11 triple_2_6_6_11 (by decide +kernel),
  sieveEntry 6 35 5 triple_2_6_6_5 (by decide +kernel), sieveEntry 6 37 37 triple_2_6_6_37 (by decide +kernel),
  sieveEntry 6 39 13 triple_2_6_6_13 (by decide +kernel), sieveEntry 6 41 41 triple_2_6_6_41 (by decide +kernel),
  sieveEntry 6 43 43 triple_2_6_6_43 (by decide +kernel), sieveEntry 6 45 5 triple_2_6_6_5 (by decide +kernel),
  sieveEntry 6 47 47 triple_2_6_6_47 (by decide +kernel), quarticEntry 6 49 11 quartic_2_6_6_49,
  sieveEntry 6 51 17 triple_2_6_6_17 (by decide +kernel), sieveEntry 6 53 53 triple_2_6_6_53 (by decide +kernel),
  sieveEntry 6 55 5 triple_2_6_6_5 (by decide +kernel), sieveEntry 6 57 19 triple_2_6_6_19 (by decide +kernel),
  sieveEntry 6 59 59 triple_2_6_6_59 (by decide +kernel), sieveEntry 6 61 61 triple_2_6_6_61 (by decide +kernel),
  quarticEntry 6 63 5 quartic_2_6_6_63, sieveEntry 6 65 5 triple_2_6_6_5 (by decide +kernel),
  quarticEntry 7 7 5 quartic_2_6_7_7, quarticEntry 7 8 5 quartic_2_6_7_8,
  quarticEntry 7 9 11 quartic_2_6_7_9, quarticEntry 8 9 11 quartic_2_6_8_9,
  sieveEntry 8 11 11 triple_2_6_8_11 (by decide +kernel), sieveEntry 8 13 13 triple_2_6_8_13 (by decide +kernel),
  sieveEntry 8 15 5 triple_2_6_8_5 (by decide +kernel), sieveEntry 8 17 17 triple_2_6_8_17 (by decide +kernel),
  sieveEntry 8 19 19 triple_2_6_8_19 (by decide +kernel), quarticEntry 8 21 13 quartic_2_6_8_21,
  sieveEntry 8 23 23 triple_2_6_8_23 (by decide +kernel), sieveEntry 8 25 5 triple_2_6_8_5 (by decide +kernel),
  quarticEntry 8 27 5 quartic_2_6_8_27, sieveEntry 8 29 29 triple_2_6_8_29 (by decide +kernel),
  sieveEntry 8 31 31 triple_2_6_8_31 (by decide +kernel), sieveEntry 8 33 11 triple_2_6_8_11 (by decide +kernel),
  sieveEntry 8 35 5 triple_2_6_8_5 (by decide +kernel), sieveEntry 8 37 37 triple_2_6_8_37 (by decide +kernel),
  sieveEntry 8 39 13 triple_2_6_8_13 (by decide +kernel), sieveEntry 8 41 41 triple_2_6_8_41 (by decide +kernel),
  sieveEntry 8 43 43 triple_2_6_8_43 (by decide +kernel), sieveEntry 8 45 5 triple_2_6_8_5 (by decide +kernel),
  sieveEntry 8 47 47 triple_2_6_8_47 (by decide +kernel), quarticEntry 8 49 11 quartic_2_6_8_49,
  sieveEntry 8 51 17 triple_2_6_8_17 (by decide +kernel), sieveEntry 8 53 53 triple_2_6_8_53 (by decide +kernel),
  sieveEntry 8 55 5 triple_2_6_8_5 (by decide +kernel), sieveEntry 8 57 19 triple_2_6_8_19 (by decide +kernel),
  sieveEntry 8 59 59 triple_2_6_8_59 (by decide +kernel), sieveEntry 8 61 61 triple_2_6_8_61 (by decide +kernel),
  quarticEntry 8 63 5 quartic_2_6_8_63, quarticEntry 9 9 11 quartic_2_6_9_9,
  quarticEntry 9 10 13 quartic_2_6_9_10, sieveEntry 9 11 11 triple_2_6_9_11 (by decide +kernel),
  quarticEntry 9 12 11 quartic_2_6_9_12, sieveEntry 9 13 13 triple_2_6_9_13 (by decide +kernel),
  quarticEntry 9 14 11 quartic_2_6_9_14, quarticEntry 9 15 11 quartic_2_6_9_15,
  quarticEntry 9 16 11 quartic_2_6_9_16, sieveEntry 9 17 17 triple_2_6_9_17 (by decide +kernel),
  quarticEntry 9 18 13 quartic_2_6_9_18, sieveEntry 9 19 19 triple_2_6_9_19 (by decide +kernel),
  quarticEntry 9 20 11 quartic_2_6_9_20, quarticEntry 9 21 13 quartic_2_6_9_21,
  sieveEntry 9 22 11 triple_2_6_9_11 (by decide +kernel), sieveEntry 9 23 23 triple_2_6_9_23 (by decide +kernel),
  quarticEntry 9 24 11 quartic_2_6_9_24, quarticEntry 9 25 11 quartic_2_6_9_25,
  sieveEntry 9 26 13 triple_2_6_9_13 (by decide +kernel), quarticEntry 9 27 11 quartic_2_6_9_27,
  quarticEntry 9 28 11 quartic_2_6_9_28, sieveEntry 9 29 29 triple_2_6_9_29 (by decide +kernel),
  quarticEntry 9 30 11 quartic_2_6_9_30, sieveEntry 9 31 31 triple_2_6_9_31 (by decide +kernel),
  quarticEntry 9 32 13 quartic_2_6_9_32, sieveEntry 9 33 11 triple_2_6_9_11 (by decide +kernel),
  sieveEntry 9 34 17 triple_2_6_9_17 (by decide +kernel), quarticEntry 9 35 11 quartic_2_6_9_35,
  quarticEntry 10 11 5 quartic_2_6_10_11, sieveEntry 10 13 13 triple_2_6_10_13 (by decide +kernel),
  sieveEntry 10 15 5 triple_2_6_10_5 (by decide +kernel), sieveEntry 10 17 17 triple_2_6_10_17 (by decide +kernel),
  sieveEntry 10 19 19 triple_2_6_10_19 (by decide +kernel), quarticEntry 10 21 5 quartic_2_6_10_21,
  sieveEntry 10 23 23 triple_2_6_10_23 (by decide +kernel), sieveEntry 10 25 5 triple_2_6_10_5 (by decide +kernel),
  sieveEntry 11 11 11 triple_2_6_11_11 (by decide +kernel), quarticEntry 11 12 11 quartic_2_6_11_12,
  sieveEntry 11 13 13 triple_2_6_11_13 (by decide +kernel), quarticEntry 11 14 11 quartic_2_6_11_14,
  sieveEntry 11 15 5 triple_2_6_11_5 (by decide +kernel), quarticEntry 11 16 5 quartic_2_6_11_16,
  sieveEntry 11 17 17 triple_2_6_11_17 (by decide +kernel), quarticEntry 11 18 5 quartic_2_6_11_18,
  quarticEntry 11 19 11 quartic_2_6_11_19, sieveEntry 11 20 5 triple_2_6_11_5 (by decide +kernel),
  quarticEntry 11 21 5 quartic_2_6_11_21, quarticEntry 12 13 11 quartic_2_6_12_13,
  quarticEntry 12 15 11 quartic_2_6_12_15, sieveEntry 12 17 17 triple_2_6_12_17 (by decide +kernel),
  sieveEntry 13 13 13 triple_2_6_13_13 (by decide +kernel), quarticEntry 13 14 11 quartic_2_6_13_14,
  sieveEntry 13 15 5 triple_2_6_13_5 (by decide +kernel), quarticEntry 13 16 5 quartic_2_6_13_16,
  quarticEntry 14 15 11 quartic_2_6_14_15]

def row_2_7 : List (Entry 2 7) := [
  sieveEntry 7 7 7 triple_2_7_7_7 (by decide +kernel), quarticEntry 7 8 7 quartic_2_7_7_8,
  quarticEntry 7 9 7 quartic_2_7_7_9, sieveEntry 7 10 5 triple_2_7_7_5 (by decide +kernel),
  sieveEntry 7 11 11 triple_2_7_7_11 (by decide +kernel), quarticEntry 7 12 5 quartic_2_7_7_12,
  quarticEntry 8 8 5 quartic_2_7_8_8, quarticEntry 8 9 7 quartic_2_7_8_9,
  quarticEntry 8 10 7 quartic_2_7_8_10, sieveEntry 8 11 11 triple_2_7_8_11 (by decide +kernel),
  quarticEntry 8 12 5 quartic_2_7_8_12, sieveEntry 8 13 13 triple_2_7_8_13 (by decide +kernel),
  sieveEntry 8 14 7 triple_2_7_8_7 (by decide +kernel), quarticEntry 8 15 7 quartic_2_7_8_15,
  quarticEntry 8 16 5 quartic_2_7_8_16, sieveEntry 8 17 17 triple_2_7_8_17 (by decide +kernel),
  quarticEntry 8 18 5 quartic_2_7_8_18, sieveEntry 8 19 19 triple_2_7_8_19 (by decide +kernel),
  quarticEntry 8 20 11 quartic_2_7_8_20, sieveEntry 8 21 7 triple_2_7_8_7 (by decide +kernel),
  sieveEntry 8 22 11 triple_2_7_8_11 (by decide +kernel), sieveEntry 8 23 23 triple_2_7_8_23 (by decide +kernel),
  quarticEntry 8 24 11 quartic_2_7_8_24, quarticEntry 8 25 7 quartic_2_7_8_25,
  sieveEntry 8 26 13 triple_2_7_8_13 (by decide +kernel), quarticEntry 8 27 11 quartic_2_7_8_27,
  quarticEntry 9 9 7 quartic_2_7_9_9, quarticEntry 9 10 13 quartic_2_7_9_10,
  sieveEntry 9 11 11 triple_2_7_9_11 (by decide +kernel), quarticEntry 9 12 7 quartic_2_7_9_12,
  sieveEntry 9 13 13 triple_2_7_9_13 (by decide +kernel), sieveEntry 9 14 7 triple_2_7_9_7 (by decide +kernel),
  quarticEntry 9 15 7 quartic_2_7_9_15, quarticEntry 9 16 7 quartic_2_7_9_16,
  sieveEntry 9 17 17 triple_2_7_9_17 (by decide +kernel), quarticEntry 9 18 7 quartic_2_7_9_18,
  sieveEntry 9 19 19 triple_2_7_9_19 (by decide +kernel), quarticEntry 9 20 11 quartic_2_7_9_20,
  sieveEntry 10 10 5 triple_2_7_10_5 (by decide +kernel), quarticEntry 10 11 5 quartic_2_7_10_11,
  quarticEntry 10 12 5 quartic_2_7_10_12, sieveEntry 10 13 13 triple_2_7_10_13 (by decide +kernel),
  quarticEntry 10 14 17 quartic_2_7_10_14, sieveEntry 10 15 5 triple_2_7_10_5 (by decide +kernel),
  quarticEntry 10 16 5 quartic_2_7_10_16, sieveEntry 11 11 11 triple_2_7_11_11 (by decide +kernel),
  quarticEntry 11 12 5 quartic_2_7_11_12, sieveEntry 11 13 13 triple_2_7_11_13 (by decide +kernel),
  sieveEntry 11 14 7 triple_2_7_11_7 (by decide +kernel), quarticEntry 12 12 5 quartic_2_7_12_12,
  quarticEntry 12 13 5 quartic_2_7_12_13]

def row_2_8 : List (Entry 2 8) := [
  quarticEntry 8 9 7 quartic_2_8_8_9, sieveEntry 8 11 11 triple_2_8_8_11 (by decide +kernel),
  quarticEntry 8 13 5 quartic_2_8_8_13, sieveEntry 8 15 5 triple_2_8_8_5 (by decide +kernel),
  sieveEntry 8 17 17 triple_2_8_8_17 (by decide +kernel), quarticEntry 9 9 7 quartic_2_8_9_9,
  quarticEntry 9 10 13 quartic_2_8_9_10, sieveEntry 9 11 11 triple_2_8_9_11 (by decide +kernel),
  quarticEntry 9 12 7 quartic_2_8_9_12, sieveEntry 9 13 13 triple_2_8_9_13 (by decide +kernel),
  sieveEntry 9 14 7 triple_2_8_9_7 (by decide +kernel), quarticEntry 9 15 7 quartic_2_8_9_15,
  quarticEntry 10 11 7 quartic_2_8_10_11, sieveEntry 11 11 11 triple_2_8_11_11 (by decide +kernel)]

def row_2_9 : List (Entry 2 9) := [
  quarticEntry 9 9 7 quartic_2_9_9_9, quarticEntry 9 10 13 quartic_2_9_9_10,
  sieveEntry 9 11 11 triple_2_9_9_11 (by decide +kernel), quarticEntry 9 12 7 quartic_2_9_9_12,
  quarticEntry 10 10 7 quartic_2_9_10_10, quarticEntry 10 11 13 quartic_2_9_10_11]

def row_3_3 : List (Entry 3 3) := [
  quarticEntry 3 4 7 quartic_3_3_3_4, sieveEntry 3 5 5 triple_3_3_3_5 (by decide +kernel),
  sieveEntry 3 7 7 triple_3_3_3_7 (by decide +kernel), quarticEntry 3 8 5 quartic_3_3_3_8,
  sieveEntry 3 10 5 triple_3_3_3_5 (by decide +kernel), sieveEntry 3 11 11 triple_3_3_3_11 (by decide +kernel),
  quarticEntry 4 4 3 quartic_3_3_4_4, quarticEntry 4 5 7 quartic_3_3_4_5,
  quarticEntry 4 6 11 quartic_3_3_4_6, sieveEntry 4 7 7 triple_3_3_4_7 (by decide +kernel),
  quarticEntry 4 8 7 quartic_3_3_4_8, quarticEntry 4 9 7 quartic_3_3_4_9,
  quarticEntry 4 10 3 quartic_3_3_4_10, sieveEntry 4 11 11 triple_3_3_4_11 (by decide +kernel),
  quarticEntry 4 12 7 quartic_3_3_4_12, sieveEntry 4 13 13 triple_3_3_4_13 (by decide +kernel),
  sieveEntry 4 14 7 triple_3_3_4_7 (by decide +kernel), sieveEntry 5 5 5 triple_3_3_5_5 (by decide +kernel),
  quarticEntry 5 6 11 quartic_3_3_5_6, sieveEntry 5 7 7 triple_3_3_5_7 (by decide +kernel),
  quarticEntry 5 8 5 quartic_3_3_5_8, quarticEntry 5 9 7 quartic_3_3_5_9,
  quarticEntry 6 7 11 quartic_3_3_6_7, quarticEntry 6 8 5 quartic_3_3_6_8,
  quarticEntry 6 10 13 quartic_3_3_6_10, quarticEntry 8 8 5 quartic_3_3_8_8,
  quarticEntry 8 9 11 quartic_3_3_8_9, quarticEntry 11 11 13 quartic_3_3_11_11,
  quarticEntry 11 12 5 quartic_3_3_11_12, quarticEntry 11 13 17 quartic_3_3_11_13,
  quarticEntry 11 14 11 quartic_3_3_11_14, quarticEntry 11 15 11 quartic_3_3_11_15,
  quarticEntry 11 16 7 quartic_3_3_11_16, quarticEntry 11 17 7 quartic_3_3_11_17,
  quarticEntry 11 18 5 quartic_3_3_11_18, sieveEntry 11 19 19 triple_3_3_11_19 (by decide +kernel),
  quarticEntry 11 20 11 quartic_3_3_11_20, quarticEntry 11 21 13 quartic_3_3_11_21,
  quarticEntry 11 22 5 quartic_3_3_11_22, sieveEntry 11 23 23 triple_3_3_11_23 (by decide +kernel),
  quarticEntry 11 24 7 quartic_3_3_11_24, quarticEntry 11 25 7 quartic_3_3_11_25,
  quarticEntry 11 26 7 quartic_3_3_11_26, quarticEntry 11 27 11 quartic_3_3_11_27,
  quarticEntry 11 28 5 quartic_3_3_11_28, sieveEntry 11 29 29 triple_3_3_11_29 (by decide +kernel),
  quarticEntry 11 30 7 quartic_3_3_11_30, sieveEntry 11 31 31 triple_3_3_11_31 (by decide +kernel),
  quarticEntry 11 32 5 quartic_3_3_11_32, quarticEntry 12 13 5 quartic_3_3_12_13,
  sieveEntry 12 14 7 triple_3_3_12_7 (by decide +kernel), quarticEntry 12 16 5 quartic_3_3_12_16,
  quarticEntry 12 17 5 quartic_3_3_12_17, sieveEntry 12 19 19 triple_3_3_12_19 (by decide +kernel),
  sieveEntry 12 20 5 triple_3_3_12_5 (by decide +kernel), quarticEntry 12 22 5 quartic_3_3_12_22,
  sieveEntry 12 23 23 triple_3_3_12_23 (by decide +kernel), sieveEntry 12 25 5 triple_3_3_12_5 (by decide +kernel),
  quarticEntry 12 26 5 quartic_3_3_12_26, sieveEntry 13 13 13 triple_3_3_13_13 (by decide +kernel),
  quarticEntry 13 14 11 quartic_3_3_13_14, sieveEntry 13 15 5 triple_3_3_13_5 (by decide +kernel),
  quarticEntry 13 16 11 quartic_3_3_13_16, sieveEntry 13 17 17 triple_3_3_13_17 (by decide +kernel),
  quarticEntry 13 18 5 quartic_3_3_13_18, sieveEntry 13 19 19 triple_3_3_13_19 (by decide +kernel),
  sieveEntry 13 20 5 triple_3_3_13_5 (by decide +kernel), quarticEntry 13 21 13 quartic_3_3_13_21,
  quarticEntry 13 22 5 quartic_3_3_13_22, sieveEntry 14 14 7 triple_3_3_14_7 (by decide +kernel),
  quarticEntry 14 15 11 quartic_3_3_14_15, quarticEntry 14 16 7 quartic_3_3_14_16,
  sieveEntry 14 17 17 triple_3_3_14_17 (by decide +kernel), quarticEntry 14 18 7 quartic_3_3_14_18,
  sieveEntry 14 19 19 triple_3_3_14_19 (by decide +kernel), quarticEntry 14 20 11 quartic_3_3_14_20,
  quarticEntry 15 16 7 quartic_3_3_15_16, sieveEntry 15 17 17 triple_3_3_15_17 (by decide +kernel),
  quarticEntry 16 16 3 quartic_3_3_16_16, quarticEntry 16 17 7 quartic_3_3_16_17]

def row_3_4 : List (Entry 3 4) := [
  quarticEntry 4 4 7 quartic_3_4_4_4, quarticEntry 4 5 11 quartic_3_4_4_5,
  sieveEntry 4 6 3 triple_3_4_4_3 (by decide +kernel), quarticEntry 4 7 3 quartic_3_4_4_7,
  quarticEntry 4 8 7 quartic_3_4_4_8, sieveEntry 4 9 3 triple_3_4_4_3 (by decide +kernel),
  quarticEntry 4 10 7 quartic_3_4_4_10, sieveEntry 4 11 11 triple_3_4_4_11 (by decide +kernel),
  quarticEntry 5 5 7 quartic_3_4_5_5, quarticEntry 5 6 11 quartic_3_4_5_6,
  sieveEntry 5 7 7 triple_3_4_5_7 (by decide +kernel), quarticEntry 5 8 7 quartic_3_4_5_8,
  quarticEntry 6 6 11 quartic_3_4_6_6, quarticEntry 6 7 11 quartic_3_4_6_7,
  quarticEntry 6 8 11 quartic_3_4_6_8, quarticEntry 6 9 11 quartic_3_4_6_9,
  quarticEntry 6 10 3 quartic_3_4_6_10, quarticEntry 6 11 17 quartic_3_4_6_11,
  quarticEntry 6 12 19 quartic_3_4_6_12, quarticEntry 6 13 17 quartic_3_4_6_13,
  quarticEntry 6 14 11 quartic_3_4_6_14, quarticEntry 6 15 11 quartic_3_4_6_15,
  quarticEntry 6 16 3 quartic_3_4_6_16, sieveEntry 6 17 17 triple_3_4_6_17 (by decide +kernel),
  quarticEntry 6 18 11 quartic_3_4_6_18, sieveEntry 6 19 19 triple_3_4_6_19 (by decide +kernel),
  quarticEntry 6 20 11 quartic_3_4_6_20, quarticEntry 6 21 17 quartic_3_4_6_21,
  quarticEntry 6 22 3 quartic_3_4_6_22, sieveEntry 6 23 23 triple_3_4_6_23 (by decide +kernel),
  quarticEntry 6 24 11 quartic_3_4_6_24, quarticEntry 6 25 17 quartic_3_4_6_25,
  quarticEntry 6 26 11 quartic_3_4_6_26, quarticEntry 6 27 11 quartic_3_4_6_27,
  quarticEntry 6 28 3 quartic_3_4_6_28, sieveEntry 6 29 29 triple_3_4_6_29 (by decide +kernel),
  quarticEntry 6 30 11 quartic_3_4_6_30, sieveEntry 6 31 31 triple_3_4_6_31 (by decide +kernel),
  quarticEntry 6 32 13 quartic_3_4_6_32, quarticEntry 6 33 19 quartic_3_4_6_33,
  sieveEntry 6 34 17 triple_3_4_6_17 (by decide +kernel), quarticEntry 6 35 17 quartic_3_4_6_35,
  sieveEntry 7 7 7 triple_3_4_7_7 (by decide +kernel), quarticEntry 7 8 7 quartic_3_4_7_8,
  quarticEntry 7 9 7 quartic_3_4_7_9, quarticEntry 7 10 3 quartic_3_4_7_10,
  sieveEntry 7 11 11 triple_3_4_7_11 (by decide +kernel), quarticEntry 7 12 7 quartic_3_4_7_12,
  sieveEntry 7 13 13 triple_3_4_7_13 (by decide +kernel), sieveEntry 7 14 7 triple_3_4_7_7 (by decide +kernel),
  quarticEntry 7 15 7 quartic_3_4_7_15, quarticEntry 7 16 3 quartic_3_4_7_16,
  sieveEntry 7 17 17 triple_3_4_7_17 (by decide +kernel), quarticEntry 7 18 11 quartic_3_4_7_18,
  quarticEntry 7 19 7 quartic_3_4_7_19, quarticEntry 7 20 13 quartic_3_4_7_20,
  quarticEntry 8 8 7 quartic_3_4_8_8, quarticEntry 8 9 7 quartic_3_4_8_9,
  quarticEntry 8 10 7 quartic_3_4_8_10, sieveEntry 8 11 11 triple_3_4_8_11 (by decide +kernel),
  quarticEntry 8 12 7 quartic_3_4_8_12, sieveEntry 8 13 13 triple_3_4_8_13 (by decide +kernel),
  sieveEntry 8 14 7 triple_3_4_8_7 (by decide +kernel), quarticEntry 8 15 7 quartic_3_4_8_15,
  quarticEntry 9 9 7 quartic_3_4_9_9, quarticEntry 9 10 3 quartic_3_4_9_10,
  sieveEntry 9 11 11 triple_3_4_9_11 (by decide +kernel), quarticEntry 9 12 7 quartic_3_4_9_12,
  quarticEntry 10 10 7 quartic_3_4_10_10, quarticEntry 10 11 7 quartic_3_4_10_11]

def row_3_5 : List (Entry 3 5) := [
  sieveEntry 5 5 5 triple_3_5_5_5 (by decide +kernel), quarticEntry 5 6 11 quartic_3_5_5_6,
  quarticEntry 5 7 5 quartic_3_5_5_7, quarticEntry 5 8 5 quartic_3_5_5_8,
  quarticEntry 5 9 11 quartic_3_5_5_9, sieveEntry 5 10 5 triple_3_5_5_5 (by decide +kernel),
  sieveEntry 5 11 11 triple_3_5_5_11 (by decide +kernel), quarticEntry 5 12 5 quartic_3_5_5_12,
  sieveEntry 5 13 13 triple_3_5_5_13 (by decide +kernel), quarticEntry 5 14 11 quartic_3_5_5_14,
  sieveEntry 5 15 5 triple_3_5_5_5 (by decide +kernel), quarticEntry 5 16 7 quartic_3_5_5_16,
  sieveEntry 5 17 17 triple_3_5_5_17 (by decide +kernel), quarticEntry 5 18 5 quartic_3_5_5_18,
  sieveEntry 5 19 19 triple_3_5_5_19 (by decide +kernel), sieveEntry 5 20 5 triple_3_5_5_5 (by decide +kernel),
  quarticEntry 5 21 17 quartic_3_5_5_21, sieveEntry 5 22 11 triple_3_5_5_11 (by decide +kernel),
  sieveEntry 5 23 23 triple_3_5_5_23 (by decide +kernel), quarticEntry 5 24 7 quartic_3_5_5_24,
  quarticEntry 6 6 5 quartic_3_5_6_6, quarticEntry 6 7 11 quartic_3_5_6_7,
  quarticEntry 6 8 5 quartic_3_5_6_8, quarticEntry 6 9 11 quartic_3_5_6_9,
  quarticEntry 6 10 13 quartic_3_5_6_10, sieveEntry 6 11 11 triple_3_5_6_11 (by decide +kernel),
  quarticEntry 6 12 5 quartic_3_5_6_12, sieveEntry 6 13 13 triple_3_5_6_13 (by decide +kernel),
  quarticEntry 6 14 11 quartic_3_5_6_14, sieveEntry 7 7 7 triple_3_5_7_7 (by decide +kernel),
  quarticEntry 7 8 5 quartic_3_5_7_8, quarticEntry 7 9 7 quartic_3_5_7_9,
  sieveEntry 7 10 5 triple_3_5_7_5 (by decide +kernel), quarticEntry 8 8 5 quartic_3_5_8_8,
  quarticEntry 8 9 11 quartic_3_5_8_9]

def row_3_6 : List (Entry 3 6) := [
  quarticEntry 6 7 5 quartic_3_6_6_7, quarticEntry 6 8 11 quartic_3_6_6_8,
  quarticEntry 7 7 11 quartic_3_6_7_7, quarticEntry 7 8 5 quartic_3_6_7_8]

def row_4_4 : List (Entry 4 4) := [
  quarticEntry 4 5 7 quartic_4_4_4_5, sieveEntry 4 7 7 triple_4_4_4_7 (by decide +kernel),
  quarticEntry 4 9 7 quartic_4_4_4_9, sieveEntry 4 11 11 triple_4_4_4_11 (by decide +kernel),
  sieveEntry 4 13 13 triple_4_4_4_13 (by decide +kernel), quarticEntry 4 15 7 quartic_4_4_4_15,
  sieveEntry 4 17 17 triple_4_4_4_17 (by decide +kernel), sieveEntry 4 19 19 triple_4_4_4_19 (by decide +kernel),
  sieveEntry 4 21 7 triple_4_4_4_7 (by decide +kernel), sieveEntry 4 23 23 triple_4_4_4_23 (by decide +kernel),
  quarticEntry 4 25 7 quartic_4_4_4_25, quarticEntry 4 27 11 quartic_4_4_4_27,
  sieveEntry 4 29 29 triple_4_4_4_29 (by decide +kernel), sieveEntry 4 31 31 triple_4_4_4_31 (by decide +kernel),
  sieveEntry 4 33 11 triple_4_4_4_11 (by decide +kernel), sieveEntry 4 35 7 triple_4_4_4_7 (by decide +kernel),
  sieveEntry 4 37 37 triple_4_4_4_37 (by decide +kernel), sieveEntry 4 39 13 triple_4_4_4_13 (by decide +kernel),
  sieveEntry 4 41 41 triple_4_4_4_41 (by decide +kernel), quarticEntry 5 5 11 quartic_4_4_5_5,
  quarticEntry 5 6 11 quartic_4_4_5_6, quarticEntry 5 7 11 quartic_4_4_5_7,
  quarticEntry 5 8 7 quartic_4_4_5_8, quarticEntry 5 9 11 quartic_4_4_5_9,
  quarticEntry 5 10 7 quartic_4_4_5_10, sieveEntry 5 11 11 triple_4_4_5_11 (by decide +kernel),
  quarticEntry 5 12 7 quartic_4_4_5_12, sieveEntry 5 13 13 triple_4_4_5_13 (by decide +kernel),
  quarticEntry 5 14 11 quartic_4_4_5_14, quarticEntry 5 15 11 quartic_4_4_5_15,
  quarticEntry 6 7 3 quartic_4_4_6_7, sieveEntry 6 9 3 triple_4_4_6_3 (by decide +kernel),
  quarticEntry 7 7 3 quartic_4_4_7_7, quarticEntry 7 8 7 quartic_4_4_7_8]

def row_4_5 : List (Entry 4 5) := [
  quarticEntry 5 5 7 quartic_4_5_5_5, quarticEntry 5 6 11 quartic_4_5_5_6,
  quarticEntry 5 7 11 quartic_4_5_5_7, quarticEntry 5 8 7 quartic_4_5_5_8,
  quarticEntry 5 9 7 quartic_4_5_5_9, quarticEntry 6 6 11 quartic_4_5_6_6,
  quarticEntry 6 7 11 quartic_4_5_6_7]

def row_5_5 : List (Entry 5 5) := [
  quarticEntry 5 6 11 quartic_5_5_5_6]


end D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate
