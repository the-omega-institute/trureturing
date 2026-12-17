/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateData/Rows3
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:kernel-checked-modular-coverage)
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
  quartic_2_5_6_6, quartic_2_5_6_7,
  quartic_2_5_6_8, quartic_2_5_6_9,
  quartic_2_5_7_7, quartic_2_5_12_12,
  quartic_2_5_12_13, triple_2_5_12_7 14 (by decide +kernel),
  triple_2_5_12_5 15 (by decide +kernel), quartic_2_5_12_16,
  triple_2_5_12_17 17 (by decide +kernel), quartic_2_5_12_18,
  triple_2_5_12_19 19 (by decide +kernel), triple_2_5_12_5 20 (by decide +kernel),
  triple_2_5_12_7 21 (by decide +kernel), triple_2_5_12_11 22 (by decide +kernel),
  triple_2_5_12_23 23 (by decide +kernel), quartic_2_5_12_24,
  triple_2_5_12_5 25 (by decide +kernel), quartic_2_5_12_26,
  quartic_2_5_12_27, triple_2_5_12_7 28 (by decide +kernel),
  triple_2_5_12_29 29 (by decide +kernel), triple_2_5_12_5 30 (by decide +kernel),
  triple_2_5_12_31 31 (by decide +kernel), quartic_2_5_12_32,
  triple_2_5_12_11 33 (by decide +kernel), triple_2_5_12_17 34 (by decide +kernel),
  triple_2_5_12_5 35 (by decide +kernel), quartic_2_5_12_36,
  triple_2_5_12_37 37 (by decide +kernel), triple_2_5_12_19 38 (by decide +kernel),
  quartic_2_5_12_39, triple_2_5_13_13 13 (by decide +kernel),
  quartic_2_5_13_14, triple_2_5_13_5 15 (by decide +kernel),
  quartic_2_5_13_16, triple_2_5_13_17 17 (by decide +kernel),
  quartic_2_5_13_18, triple_2_5_13_19 19 (by decide +kernel),
  triple_2_5_13_5 20 (by decide +kernel), quartic_2_5_13_21,
  triple_2_5_13_11 22 (by decide +kernel), triple_2_5_13_23 23 (by decide +kernel),
  quartic_2_5_13_24, triple_2_5_13_5 25 (by decide +kernel),
  triple_2_5_13_13 26 (by decide +kernel), quartic_2_5_13_27,
  quartic_2_5_13_28, triple_2_5_13_29 29 (by decide +kernel),
  triple_2_5_13_5 30 (by decide +kernel), triple_2_5_13_31 31 (by decide +kernel),
  quartic_2_5_14_14, quartic_2_5_14_15,
  quartic_2_5_14_16, triple_2_5_14_17 17 (by decide +kernel),
  quartic_2_5_14_18, triple_2_5_14_19 19 (by decide +kernel),
  quartic_2_5_14_20, quartic_2_5_14_21,
  quartic_2_5_14_22, triple_2_5_14_23 23 (by decide +kernel),
  quartic_2_5_14_24, quartic_2_5_14_25,
  triple_2_5_14_13 26 (by decide +kernel), quartic_2_5_14_27,
  triple_2_5_15_5 15 (by decide +kernel), quartic_2_5_15_16,
  triple_2_5_15_17 17 (by decide +kernel), quartic_2_5_15_18,
  triple_2_5_15_19 19 (by decide +kernel), triple_2_5_15_5 20 (by decide +kernel),
  triple_2_5_15_7 21 (by decide +kernel), triple_2_5_15_11 22 (by decide +kernel),
  triple_2_5_15_23 23 (by decide +kernel), quartic_2_5_15_24,
  quartic_2_5_16_16, quartic_2_5_16_17,
  quartic_2_5_16_18, triple_2_5_16_19 19 (by decide +kernel),
  triple_2_5_16_5 20 (by decide +kernel), quartic_2_5_16_21,
  triple_2_5_17_17 17 (by decide +kernel), quartic_2_5_17_18,
  triple_2_5_17_19 19 (by decide +kernel), triple_2_5_17_5 20 (by decide +kernel),
  quartic_2_5_18_18, quartic_2_5_18_19]

def row_2_6 : List (Entry 2 6) := [
  quartic_2_6_6_7, quartic_2_6_6_9,
  triple_2_6_6_11 11 (by decide +kernel), triple_2_6_6_13 13 (by decide +kernel),
  triple_2_6_6_5 15 (by decide +kernel), triple_2_6_6_17 17 (by decide +kernel),
  triple_2_6_6_19 19 (by decide +kernel), quartic_2_6_6_21,
  triple_2_6_6_23 23 (by decide +kernel), triple_2_6_6_5 25 (by decide +kernel),
  quartic_2_6_6_27, triple_2_6_6_29 29 (by decide +kernel),
  triple_2_6_6_31 31 (by decide +kernel), triple_2_6_6_11 33 (by decide +kernel),
  triple_2_6_6_5 35 (by decide +kernel), triple_2_6_6_37 37 (by decide +kernel),
  triple_2_6_6_13 39 (by decide +kernel), triple_2_6_6_41 41 (by decide +kernel),
  triple_2_6_6_43 43 (by decide +kernel), triple_2_6_6_5 45 (by decide +kernel),
  triple_2_6_6_47 47 (by decide +kernel), quartic_2_6_6_49,
  triple_2_6_6_17 51 (by decide +kernel), triple_2_6_6_53 53 (by decide +kernel),
  triple_2_6_6_5 55 (by decide +kernel), triple_2_6_6_19 57 (by decide +kernel),
  triple_2_6_6_59 59 (by decide +kernel), triple_2_6_6_61 61 (by decide +kernel),
  quartic_2_6_6_63, triple_2_6_6_5 65 (by decide +kernel),
  quartic_2_6_7_7, quartic_2_6_7_8,
  quartic_2_6_7_9, quartic_2_6_8_9,
  triple_2_6_8_11 11 (by decide +kernel), triple_2_6_8_13 13 (by decide +kernel),
  triple_2_6_8_5 15 (by decide +kernel), triple_2_6_8_17 17 (by decide +kernel),
  triple_2_6_8_19 19 (by decide +kernel), quartic_2_6_8_21,
  triple_2_6_8_23 23 (by decide +kernel), triple_2_6_8_5 25 (by decide +kernel),
  quartic_2_6_8_27, triple_2_6_8_29 29 (by decide +kernel),
  triple_2_6_8_31 31 (by decide +kernel), triple_2_6_8_11 33 (by decide +kernel),
  triple_2_6_8_5 35 (by decide +kernel), triple_2_6_8_37 37 (by decide +kernel),
  triple_2_6_8_13 39 (by decide +kernel), triple_2_6_8_41 41 (by decide +kernel),
  triple_2_6_8_43 43 (by decide +kernel), triple_2_6_8_5 45 (by decide +kernel),
  triple_2_6_8_47 47 (by decide +kernel), quartic_2_6_8_49,
  triple_2_6_8_17 51 (by decide +kernel), triple_2_6_8_53 53 (by decide +kernel),
  triple_2_6_8_5 55 (by decide +kernel), triple_2_6_8_19 57 (by decide +kernel),
  triple_2_6_8_59 59 (by decide +kernel), triple_2_6_8_61 61 (by decide +kernel),
  quartic_2_6_8_63, quartic_2_6_9_9,
  quartic_2_6_9_10, triple_2_6_9_11 11 (by decide +kernel),
  quartic_2_6_9_12, triple_2_6_9_13 13 (by decide +kernel),
  quartic_2_6_9_14, quartic_2_6_9_15,
  quartic_2_6_9_16, triple_2_6_9_17 17 (by decide +kernel),
  quartic_2_6_9_18, triple_2_6_9_19 19 (by decide +kernel),
  quartic_2_6_9_20, quartic_2_6_9_21,
  triple_2_6_9_11 22 (by decide +kernel), triple_2_6_9_23 23 (by decide +kernel),
  quartic_2_6_9_24, quartic_2_6_9_25,
  triple_2_6_9_13 26 (by decide +kernel), quartic_2_6_9_27,
  quartic_2_6_9_28, triple_2_6_9_29 29 (by decide +kernel),
  quartic_2_6_9_30, triple_2_6_9_31 31 (by decide +kernel),
  quartic_2_6_9_32, triple_2_6_9_11 33 (by decide +kernel),
  triple_2_6_9_17 34 (by decide +kernel), quartic_2_6_9_35,
  quartic_2_6_10_11, triple_2_6_10_13 13 (by decide +kernel),
  triple_2_6_10_5 15 (by decide +kernel), triple_2_6_10_17 17 (by decide +kernel),
  triple_2_6_10_19 19 (by decide +kernel), quartic_2_6_10_21,
  triple_2_6_10_23 23 (by decide +kernel), triple_2_6_10_5 25 (by decide +kernel),
  triple_2_6_11_11 11 (by decide +kernel), quartic_2_6_11_12,
  triple_2_6_11_13 13 (by decide +kernel), quartic_2_6_11_14,
  triple_2_6_11_5 15 (by decide +kernel), quartic_2_6_11_16,
  triple_2_6_11_17 17 (by decide +kernel), quartic_2_6_11_18,
  quartic_2_6_11_19, triple_2_6_11_5 20 (by decide +kernel),
  quartic_2_6_11_21, quartic_2_6_12_13,
  quartic_2_6_12_15, triple_2_6_12_17 17 (by decide +kernel),
  triple_2_6_13_13 13 (by decide +kernel), quartic_2_6_13_14,
  triple_2_6_13_5 15 (by decide +kernel), quartic_2_6_13_16,
  quartic_2_6_14_15]

def row_2_7 : List (Entry 2 7) := [
  triple_2_7_7_7 7 (by decide +kernel), quartic_2_7_7_8,
  quartic_2_7_7_9, triple_2_7_7_5 10 (by decide +kernel),
  triple_2_7_7_11 11 (by decide +kernel), quartic_2_7_7_12,
  quartic_2_7_8_8, quartic_2_7_8_9,
  quartic_2_7_8_10, triple_2_7_8_11 11 (by decide +kernel),
  quartic_2_7_8_12, triple_2_7_8_13 13 (by decide +kernel),
  triple_2_7_8_7 14 (by decide +kernel), quartic_2_7_8_15,
  quartic_2_7_8_16, triple_2_7_8_17 17 (by decide +kernel),
  quartic_2_7_8_18, triple_2_7_8_19 19 (by decide +kernel),
  quartic_2_7_8_20, triple_2_7_8_7 21 (by decide +kernel),
  triple_2_7_8_11 22 (by decide +kernel), triple_2_7_8_23 23 (by decide +kernel),
  quartic_2_7_8_24, quartic_2_7_8_25,
  triple_2_7_8_13 26 (by decide +kernel), quartic_2_7_8_27,
  quartic_2_7_9_9, quartic_2_7_9_10,
  triple_2_7_9_11 11 (by decide +kernel), quartic_2_7_9_12,
  triple_2_7_9_13 13 (by decide +kernel), triple_2_7_9_7 14 (by decide +kernel),
  quartic_2_7_9_15, quartic_2_7_9_16,
  triple_2_7_9_17 17 (by decide +kernel), quartic_2_7_9_18,
  triple_2_7_9_19 19 (by decide +kernel), quartic_2_7_9_20,
  triple_2_7_10_5 10 (by decide +kernel), quartic_2_7_10_11,
  quartic_2_7_10_12, triple_2_7_10_13 13 (by decide +kernel),
  quartic_2_7_10_14, triple_2_7_10_5 15 (by decide +kernel),
  quartic_2_7_10_16, triple_2_7_11_11 11 (by decide +kernel),
  quartic_2_7_11_12, triple_2_7_11_13 13 (by decide +kernel),
  triple_2_7_11_7 14 (by decide +kernel), quartic_2_7_12_12,
  quartic_2_7_12_13]

def row_2_8 : List (Entry 2 8) := [
  quartic_2_8_8_9, triple_2_8_8_11 11 (by decide +kernel),
  quartic_2_8_8_13, triple_2_8_8_5 15 (by decide +kernel),
  triple_2_8_8_17 17 (by decide +kernel), quartic_2_8_9_9,
  quartic_2_8_9_10, triple_2_8_9_11 11 (by decide +kernel),
  quartic_2_8_9_12, triple_2_8_9_13 13 (by decide +kernel),
  triple_2_8_9_7 14 (by decide +kernel), quartic_2_8_9_15,
  quartic_2_8_10_11, triple_2_8_11_11 11 (by decide +kernel)]

def row_2_9 : List (Entry 2 9) := [
  quartic_2_9_9_9, quartic_2_9_9_10,
  triple_2_9_9_11 11 (by decide +kernel), quartic_2_9_9_12,
  quartic_2_9_10_10, quartic_2_9_10_11]

def row_3_3 : List (Entry 3 3) := [
  quartic_3_3_3_4, triple_3_3_3_5 5 (by decide +kernel),
  triple_3_3_3_7 7 (by decide +kernel), quartic_3_3_3_8,
  triple_3_3_3_5 10 (by decide +kernel), triple_3_3_3_11 11 (by decide +kernel),
  quartic_3_3_4_4, quartic_3_3_4_5,
  quartic_3_3_4_6, triple_3_3_4_7 7 (by decide +kernel),
  quartic_3_3_4_8, quartic_3_3_4_9,
  quartic_3_3_4_10, triple_3_3_4_11 11 (by decide +kernel),
  quartic_3_3_4_12, triple_3_3_4_13 13 (by decide +kernel),
  triple_3_3_4_7 14 (by decide +kernel), triple_3_3_5_5 5 (by decide +kernel),
  quartic_3_3_5_6, triple_3_3_5_7 7 (by decide +kernel),
  quartic_3_3_5_8, quartic_3_3_5_9,
  quartic_3_3_6_7, quartic_3_3_6_8,
  quartic_3_3_6_10, quartic_3_3_8_8,
  quartic_3_3_8_9, quartic_3_3_11_11,
  quartic_3_3_11_12, quartic_3_3_11_13,
  quartic_3_3_11_14, quartic_3_3_11_15,
  quartic_3_3_11_16, quartic_3_3_11_17,
  quartic_3_3_11_18, triple_3_3_11_19 19 (by decide +kernel),
  quartic_3_3_11_20, quartic_3_3_11_21,
  quartic_3_3_11_22, triple_3_3_11_23 23 (by decide +kernel),
  quartic_3_3_11_24, quartic_3_3_11_25,
  quartic_3_3_11_26, quartic_3_3_11_27,
  quartic_3_3_11_28, triple_3_3_11_29 29 (by decide +kernel),
  quartic_3_3_11_30, triple_3_3_11_31 31 (by decide +kernel),
  quartic_3_3_11_32, quartic_3_3_12_13,
  triple_3_3_12_7 14 (by decide +kernel), quartic_3_3_12_16,
  quartic_3_3_12_17, triple_3_3_12_19 19 (by decide +kernel),
  triple_3_3_12_5 20 (by decide +kernel), quartic_3_3_12_22,
  triple_3_3_12_23 23 (by decide +kernel), triple_3_3_12_5 25 (by decide +kernel),
  quartic_3_3_12_26, triple_3_3_13_13 13 (by decide +kernel),
  quartic_3_3_13_14, triple_3_3_13_5 15 (by decide +kernel),
  quartic_3_3_13_16, triple_3_3_13_17 17 (by decide +kernel),
  quartic_3_3_13_18, triple_3_3_13_19 19 (by decide +kernel),
  triple_3_3_13_5 20 (by decide +kernel), quartic_3_3_13_21,
  quartic_3_3_13_22, triple_3_3_14_7 14 (by decide +kernel),
  quartic_3_3_14_15, quartic_3_3_14_16,
  triple_3_3_14_17 17 (by decide +kernel), quartic_3_3_14_18,
  triple_3_3_14_19 19 (by decide +kernel), quartic_3_3_14_20,
  quartic_3_3_15_16, triple_3_3_15_17 17 (by decide +kernel),
  quartic_3_3_16_16, quartic_3_3_16_17]

def row_3_4 : List (Entry 3 4) := [
  quartic_3_4_4_4, quartic_3_4_4_5,
  triple_3_4_4_3 6 (by decide +kernel), quartic_3_4_4_7,
  quartic_3_4_4_8, triple_3_4_4_3 9 (by decide +kernel),
  quartic_3_4_4_10, triple_3_4_4_11 11 (by decide +kernel),
  quartic_3_4_5_5, quartic_3_4_5_6,
  triple_3_4_5_7 7 (by decide +kernel), quartic_3_4_5_8,
  quartic_3_4_6_6, quartic_3_4_6_7,
  quartic_3_4_6_8, quartic_3_4_6_9,
  quartic_3_4_6_10, quartic_3_4_6_11,
  quartic_3_4_6_12, quartic_3_4_6_13,
  quartic_3_4_6_14, quartic_3_4_6_15,
  quartic_3_4_6_16, triple_3_4_6_17 17 (by decide +kernel),
  quartic_3_4_6_18, triple_3_4_6_19 19 (by decide +kernel),
  quartic_3_4_6_20, quartic_3_4_6_21,
  quartic_3_4_6_22, triple_3_4_6_23 23 (by decide +kernel),
  quartic_3_4_6_24, quartic_3_4_6_25,
  quartic_3_4_6_26, quartic_3_4_6_27,
  quartic_3_4_6_28, triple_3_4_6_29 29 (by decide +kernel),
  quartic_3_4_6_30, triple_3_4_6_31 31 (by decide +kernel),
  quartic_3_4_6_32, quartic_3_4_6_33,
  triple_3_4_6_17 34 (by decide +kernel), quartic_3_4_6_35,
  triple_3_4_7_7 7 (by decide +kernel), quartic_3_4_7_8,
  quartic_3_4_7_9, quartic_3_4_7_10,
  triple_3_4_7_11 11 (by decide +kernel), quartic_3_4_7_12,
  triple_3_4_7_13 13 (by decide +kernel), triple_3_4_7_7 14 (by decide +kernel),
  quartic_3_4_7_15, quartic_3_4_7_16,
  triple_3_4_7_17 17 (by decide +kernel), quartic_3_4_7_18,
  quartic_3_4_7_19, quartic_3_4_7_20,
  quartic_3_4_8_8, quartic_3_4_8_9,
  quartic_3_4_8_10, triple_3_4_8_11 11 (by decide +kernel),
  quartic_3_4_8_12, triple_3_4_8_13 13 (by decide +kernel),
  triple_3_4_8_7 14 (by decide +kernel), quartic_3_4_8_15,
  quartic_3_4_9_9, quartic_3_4_9_10,
  triple_3_4_9_11 11 (by decide +kernel), quartic_3_4_9_12,
  quartic_3_4_10_10, quartic_3_4_10_11]

def row_3_5 : List (Entry 3 5) := [
  triple_3_5_5_5 5 (by decide +kernel), quartic_3_5_5_6,
  quartic_3_5_5_7, quartic_3_5_5_8,
  quartic_3_5_5_9, triple_3_5_5_5 10 (by decide +kernel),
  triple_3_5_5_11 11 (by decide +kernel), quartic_3_5_5_12,
  triple_3_5_5_13 13 (by decide +kernel), quartic_3_5_5_14,
  triple_3_5_5_5 15 (by decide +kernel), quartic_3_5_5_16,
  triple_3_5_5_17 17 (by decide +kernel), quartic_3_5_5_18,
  triple_3_5_5_19 19 (by decide +kernel), triple_3_5_5_5 20 (by decide +kernel),
  quartic_3_5_5_21, triple_3_5_5_11 22 (by decide +kernel),
  triple_3_5_5_23 23 (by decide +kernel), quartic_3_5_5_24,
  quartic_3_5_6_6, quartic_3_5_6_7,
  quartic_3_5_6_8, quartic_3_5_6_9,
  quartic_3_5_6_10, triple_3_5_6_11 11 (by decide +kernel),
  quartic_3_5_6_12, triple_3_5_6_13 13 (by decide +kernel),
  quartic_3_5_6_14, triple_3_5_7_7 7 (by decide +kernel),
  quartic_3_5_7_8, quartic_3_5_7_9,
  triple_3_5_7_5 10 (by decide +kernel), quartic_3_5_8_8,
  quartic_3_5_8_9]

def row_3_6 : List (Entry 3 6) := [
  quartic_3_6_6_7, quartic_3_6_6_8,
  quartic_3_6_7_7, quartic_3_6_7_8]

def row_4_4 : List (Entry 4 4) := [
  quartic_4_4_4_5, triple_4_4_4_7 7 (by decide +kernel),
  quartic_4_4_4_9, triple_4_4_4_11 11 (by decide +kernel),
  triple_4_4_4_13 13 (by decide +kernel), quartic_4_4_4_15,
  triple_4_4_4_17 17 (by decide +kernel), triple_4_4_4_19 19 (by decide +kernel),
  triple_4_4_4_7 21 (by decide +kernel), triple_4_4_4_23 23 (by decide +kernel),
  quartic_4_4_4_25, quartic_4_4_4_27,
  triple_4_4_4_29 29 (by decide +kernel), triple_4_4_4_31 31 (by decide +kernel),
  triple_4_4_4_11 33 (by decide +kernel), triple_4_4_4_7 35 (by decide +kernel),
  triple_4_4_4_37 37 (by decide +kernel), triple_4_4_4_13 39 (by decide +kernel),
  triple_4_4_4_41 41 (by decide +kernel), quartic_4_4_5_5,
  quartic_4_4_5_6, quartic_4_4_5_7,
  quartic_4_4_5_8, quartic_4_4_5_9,
  quartic_4_4_5_10, triple_4_4_5_11 11 (by decide +kernel),
  quartic_4_4_5_12, triple_4_4_5_13 13 (by decide +kernel),
  quartic_4_4_5_14, quartic_4_4_5_15,
  quartic_4_4_6_7, triple_4_4_6_3 9 (by decide +kernel),
  quartic_4_4_7_7, quartic_4_4_7_8]

def row_4_5 : List (Entry 4 5) := [
  quartic_4_5_5_5, quartic_4_5_5_6,
  quartic_4_5_5_7, quartic_4_5_5_8,
  quartic_4_5_5_9, quartic_4_5_6_6,
  quartic_4_5_6_7]

def row_5_5 : List (Entry 5 5) := [
  quartic_5_5_5_6]


end D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate
