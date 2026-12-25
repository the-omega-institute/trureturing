/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/SearchBranches/Part3
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Classification.support_type; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/SearchBranches/Part3.checked22
   digest: Checked subtrees of the support search. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Search

/-! Checked subtrees of the support search. -/

namespace SevenCoupon

set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

def tree22 : SearchTree :=
  .force (.complete 22 24) (24, false) (
    .force (.complete 22 25) (25, false) (
      .split 8
        (.split 9
          (.split 20
            (.force (.complete 15 19) (15, false) (
              .force (.complete 18 19) (18, false) (
                .split 21
                  (.force (.complete 14 19) (14, false) (
                    .force (.complete 17 19) (17, false) (
                      .split 30
                        (.split 31
                          (.split 32
                            (.split 33
                              (.force (.complete 0 7) (34, true) (
                                .found ⟨3, ⟨#[0, 19, 34, 22, 7], rfl⟩⟩))
                              (.split 34
                                (.found ⟨3, ⟨#[0, 19, 33, 22, 7], rfl⟩⟩)
                                (.found ⟨6, ⟨#[0, 33, 34, 19, 7, 22], rfl⟩⟩)))
                            (.force (.complete 32 33) (33, false) (
                              .force (.complete 32 34) (34, false) (
                                .found ⟨3, ⟨#[0, 19, 32, 22, 7], rfl⟩⟩))))
                          (.force (.complete 31 33) (33, false) (
                            .force (.complete 31 34) (34, false) (
                              .split 32
                                (.found ⟨3, ⟨#[0, 19, 31, 22, 7], rfl⟩⟩)
                                (.found ⟨6, ⟨#[7, 31, 32, 22, 0, 19], rfl⟩⟩)))))
                        (.force (.complete 30 31) (31, false) (
                          .force (.complete 30 32) (32, false) (
                            .force (.complete 30 33) (33, false) (
                              .force (.complete 30 34) (34, false) (
                                .found ⟨5, ⟨#[19, 22, 30, 0, 7], rfl⟩⟩))))))))
                  (.force (.ban 0 5 7 19 21 32) (32, false) (
                    .force (.complete 21 30) (30, false) (
                      .split 14
                        (.force (.complete 21 34) (34, false) (
                          .split 31
                            (.force (.complete 0 7) (33, true) (
                              .force (.complete 7 21) (17, true) (
                                .found ⟨7, ⟨#[19, 0, 21, 22, 33, 17, 7], rfl⟩⟩)))
                            (.force (.complete 17 31) (17, false) (
                              .force (.complete 21 33) (33, false) (
                                .found ⟨6, ⟨#[19, 0, 21, 22, 31, 7], rfl⟩⟩)))))
                        (.force (.ban 1 6 0 21 14 33) (33, false) (
                          .force (.complete 0 14) (34, true) (
                            .force (.ban 1 6 0 21 17 34) (17, false) (
                              .force (.ban 1 4 14 19 31 34) (31, false) (
                                .found ⟨7, ⟨#[19, 0, 21, 22, 34, 14, 7], rfl⟩⟩)))))))))))
            (.force (.ban 0 5 7 19 20 31) (31, false) (
              .force (.complete 20 30) (30, false) (
                .split 15
                  (.force (.complete 17 20) (17, false) (
                    .force (.complete 20 34) (34, false) (
                      .force (.complete 0 14) (14, false) (
                        .force (.complete 7 21) (21, false) (
                          .split 32
                            (.force (.complete 0 7) (33, true) (
                              .force (.complete 7 20) (18, true) (
                                .found ⟨7, ⟨#[19, 0, 20, 22, 33, 18, 7], rfl⟩⟩)))
                            (.force (.complete 18 32) (18, false) (
                              .force (.complete 20 33) (33, false) (
                                .found ⟨6, ⟨#[19, 0, 20, 22, 32, 7], rfl⟩⟩))))))))
                  (.force (.ban 2 6 0 20 15 33) (33, false) (
                    .force (.complete 0 15) (34, true) (
                      .force (.ban 2 6 0 20 18 34) (18, false) (
                        .force (.ban 2 4 15 19 32 34) (32, false) (
                          .force (.complete 0 17) (17, false) (
                            .force (.complete 14 15) (14, false) (
                              .force (.complete 7 21) (21, false) (
                                .found ⟨7, ⟨#[19, 0, 20, 22, 34, 15, 7], rfl⟩⟩))))))))))))
          (.force (.ban 0 2 7 9 20 22) (20, false) (
            .force (.ban 2 5 9 19 22 31) (31, false) (
              .cut (.complete 7 9)))))
        (.force (.ban 0 1 7 8 21 22) (21, false) (
          .force (.ban 1 5 8 19 22 32) (32, false) (
            .cut (.complete 7 8))))))

theorem checked22 : tree22.check ⟨4718721#35, 1015102590#35⟩ = true := by
  decide +kernel

def tree23 : SearchTree :=
  .force (.ban 0 6 0 22 16 34) (34, false) (
    .force (.complete 0 14) (14, false) (
      .force (.complete 0 15) (15, false) (
        .force (.complete 16 30) (30, false) (
          .split 8
            (.split 9
              (.split 24
                (.force (.complete 16 18) (18, false) (
                  .force (.complete 16 21) (21, false) (
                    .force (.complete 16 32) (32, false) (
                      .force (.complete 7 20) (20, false) (
                        .force (.complete 17 19) (17, false) (
                          .split 31
                            (.force (.complete 0 7) (33, true) (
                              .force (.complete 7 25) (25, false) (
                                .found ⟨6, ⟨#[22, 7, 16, 19, 33, 0], rfl⟩⟩)))
                            (.force (.complete 16 31) (25, true) (
                              .force (.ban 1 3 22 25 31 33) (33, false) (
                                .found ⟨7, ⟨#[22, 7, 16, 19, 31, 25, 0], rfl⟩⟩)))))))))
                (.force (.ban 3 5 7 16 24 31) (31, false) (
                  .force (.ban 0 3 16 19 20 24) (20, false) (
                    .force (.ban 2 3 18 19 22 24) (18, false) (
                      .force (.complete 7 24) (32, true) (
                        .force (.ban 3 5 7 16 25 32) (25, false) (
                          .force (.ban 0 5 7 19 21 32) (21, false) (
                            .force (.ban 1 5 22 32 24 33) (33, false) (
                              .force (.complete 16 17) (17, false) (
                                .found ⟨7, ⟨#[22, 7, 16, 19, 32, 24, 0], rfl⟩⟩))))))))))
              (.force (.ban 0 2 7 9 16 18) (18, false) (
                .force (.ban 0 2 7 9 20 22) (20, false) (
                  .force (.ban 2 5 9 19 22 31) (31, false) (
                    .cut (.complete 7 9))))))
            (.force (.ban 0 1 7 8 16 17) (17, false) (
              .force (.ban 0 1 7 8 21 22) (21, false) (
                .force (.ban 1 5 8 19 22 32) (32, false) (
                  .cut (.complete 7 8)))))))))

theorem checked23 : tree23.check ⟨4784257#35, 1015037054#35⟩ = true := by
  decide +kernel

def tree24 : SearchTree :=
  .force (.ban 0 6 0 22 13 33) (33, false) (
    .force (.complete 13 30) (30, false) (
      .split 16
        (.force (.complete 22 24) (24, false) (
          .force (.complete 22 25) (25, false) (
            .force (.complete 0 17) (17, false) (
              .force (.complete 0 18) (18, false) (
                .split 8
                  (.split 9
                    (.split 27
                      (.force (.complete 13 15) (15, false) (
                        .force (.complete 13 21) (21, false) (
                          .force (.complete 13 32) (32, false) (
                            .force (.complete 7 20) (20, false) (
                              .force (.complete 14 19) (14, false) (
                                .split 31
                                  (.force (.complete 0 7) (34, true) (
                                    .force (.complete 7 28) (28, false) (
                                      .found ⟨6, ⟨#[22, 7, 13, 19, 34, 0], rfl⟩⟩)))
                                  (.force (.complete 13 31) (28, true) (
                                    .force (.ban 1 4 22 28 31 34) (34, false) (
                                      .found ⟨7, ⟨#[22, 7, 13, 19, 31, 28, 0], rfl⟩⟩)))))))))
                      (.force (.ban 4 5 7 13 27 31) (31, false) (
                        .force (.ban 0 4 13 19 20 27) (20, false) (
                          .force (.ban 2 4 15 19 22 27) (15, false) (
                            .force (.complete 7 27) (32, true) (
                              .force (.ban 4 5 7 13 28 32) (28, false) (
                                .force (.ban 0 5 7 19 21 32) (21, false) (
                                  .force (.ban 1 5 22 32 27 34) (34, false) (
                                    .force (.complete 13 14) (14, false) (
                                      .found ⟨7, ⟨#[22, 7, 13, 19, 32, 27, 0], rfl⟩⟩))))))))))
                    (.force (.ban 0 2 7 9 13 15) (15, false) (
                      .force (.ban 0 2 7 9 20 22) (20, false) (
                        .force (.ban 2 5 9 19 22 31) (31, false) (
                          .cut (.complete 7 9))))))
                  (.force (.ban 0 1 7 8 13 14) (14, false) (
                    .force (.ban 0 1 7 8 21 22) (21, false) (
                      .force (.ban 1 5 8 19 22 32) (32, false) (
                        .cut (.complete 7 8))))))))))
        (.force (.ban 0 6 0 22 16 34) (34, false) (
          .split 8
            (.split 9
              (.split 27
                (.force (.complete 0 13) (28, true) (
                  .force (.ban 4 5 7 13 28 32) (32, false) (
                    .force (.ban 3 4 13 16 25 28) (25, false) (
                      .force (.ban 0 4 13 19 21 28) (21, false) (
                        .force (.ban 1 4 14 19 22 28) (14, false) (
                          .force (.complete 0 7) (31, true) (
                            .force (.ban 3 5 7 16 24 31) (24, false) (
                              .force (.ban 0 5 7 19 20 31) (20, false) (
                                .cut (.complete 0 16))))))))))
                (.force (.ban 4 5 7 13 27 31) (31, false) (
                  .force (.ban 3 4 13 16 24 27) (24, false) (
                    .force (.ban 0 4 13 19 20 27) (20, false) (
                      .force (.ban 2 4 15 19 22 27) (15, false) (
                        .force (.complete 0 7) (32, true) (
                          .force (.ban 4 5 7 13 28 32) (28, false) (
                            .force (.ban 3 5 7 16 25 32) (25, false) (
                              .force (.ban 0 5 7 19 21 32) (21, false) (
                                .cut (.complete 0 16)))))))))))
              (.force (.ban 0 2 7 9 13 15) (15, false) (
                .force (.ban 0 2 7 9 16 18) (18, false) (
                  .force (.ban 0 2 7 9 20 22) (20, false) (
                    .force (.ban 2 5 9 19 22 31) (31, false) (
                      .force (.complete 0 7) (32, true) (
                        .force (.ban 4 5 7 13 28 32) (28, false) (
                          .force (.ban 3 5 7 16 25 32) (25, false) (
                            .force (.ban 0 5 7 19 21 32) (21, false) (
                              .force (.complete 0 13) (27, true) (
                                .force (.ban 3 4 13 16 24 27) (24, false) (
                                  .cut (.complete 0 16)))))))))))))
            (.force (.ban 0 1 7 8 13 14) (14, false) (
              .force (.ban 0 1 7 8 16 17) (17, false) (
                .force (.ban 0 1 7 8 21 22) (21, false) (
                  .force (.ban 1 5 8 19 22 32) (32, false) (
                    .force (.complete 0 7) (31, true) (
                      .force (.ban 4 5 7 13 27 31) (27, false) (
                        .force (.ban 3 5 7 16 24 31) (24, false) (
                          .force (.ban 0 5 7 19 20 31) (20, false) (
                            .force (.ban 2 5 9 19 22 31) (9, false) (
                              .force (.complete 0 13) (28, true) (
                                .force (.ban 3 4 13 16 25 28) (25, false) (
                                  .cut (.complete 0 16)))))))))))))))))

theorem checked24 : tree24.check ⟨4726913#35, 612375678#35⟩ = true := by
  decide +kernel

def tree25 : SearchTree :=
  .split 11
    (.split 23
      (.force (.complete 6 12) (12, false) (
        .force (.complete 6 17) (17, false) (
          .force (.complete 6 18) (18, false) (
            .force (.complete 6 34) (34, false) (
              .split 8
                (.split 9
                  (.split 29
                    (.split 20
                      (.split 21
                        (.split 26
                          (.force (.complete 6 19) (30, true) (
                            .found ⟨3, ⟨#[0, 19, 33, 30, 6], rfl⟩⟩))
                          (.force (.complete 26 30) (30, false) (
                            .found ⟨5, ⟨#[0, 33, 26, 19, 6], rfl⟩⟩)))
                        (.force (.complete 21 26) (26, false) (
                          .force (.complete 21 30) (30, false) (
                            .found ⟨3, ⟨#[0, 19, 33, 21, 6], rfl⟩⟩))))
                      (.force (.complete 20 26) (26, false) (
                        .force (.complete 20 30) (30, false) (
                          .split 21
                            (.found ⟨3, ⟨#[0, 19, 33, 20, 6], rfl⟩⟩)
                            (.found ⟨6, ⟨#[19, 20, 21, 0, 6, 33], rfl⟩⟩)))))
                    (.force (.complete 6 29) (30, true) (
                      .force (.ban 0 3 26 29 30 33) (26, false) (
                        .force (.complete 20 29) (20, false) (
                          .force (.complete 21 29) (21, false) (
                            .found ⟨6, ⟨#[0, 19, 29, 33, 30, 6], rfl⟩⟩))))))
                  (.force (.complete 6 9) (30, true) (
                    .force (.ban 2 5 9 19 21 30) (21, false) (
                      .force (.complete 9 19) (20, true) (
                        .force (.ban 2 6 0 20 9 29) (29, false) (
                          .force (.complete 9 26) (26, false) (
                            .found ⟨8, ⟨#[0, 19, 33, 30, 20, 9, 6], rfl⟩⟩)))))))
                (.force (.complete 6 8) (30, true) (
                  .force (.ban 1 5 8 19 20 30) (20, false) (
                    .force (.complete 8 19) (21, true) (
                      .force (.ban 1 6 0 21 8 29) (29, false) (
                        .force (.ban 2 5 9 19 21 30) (9, false) (
                          .force (.complete 8 26) (26, false) (
                            .found ⟨8, ⟨#[0, 19, 33, 30, 21, 8, 6], rfl⟩⟩))))))))))))
      (.force (.ban 0 4 0 6 23 29) (29, false) (
        .force (.ban 0 5 0 12 23 33) (12, false) (
          .force (.complete 23 26) (26, false) (
            .split 30
              (.force (.complete 6 8) (8, false) (
                .force (.complete 6 9) (9, false) (
                  .split 17
                    (.force (.complete 21 23) (21, false) (
                      .split 18
                        (.force (.complete 20 23) (20, false) (
                          .split 34
                            (.found ⟨3, ⟨#[0, 19, 33, 23, 6], rfl⟩⟩)
                            (.found ⟨6, ⟨#[0, 19, 34, 33, 23, 6], rfl⟩⟩)))
                        (.force (.complete 18 19) (20, true) (
                          .force (.ban 2 6 0 20 18 34) (34, false) (
                            .found ⟨8, ⟨#[0, 19, 33, 23, 20, 18, 6], rfl⟩⟩)))))
                    (.force (.ban 1 3 17 19 20 23) (20, false) (
                      .force (.complete 17 19) (21, true) (
                        .force (.ban 1 6 0 21 17 34) (34, false) (
                          .force (.ban 2 3 18 19 21 23) (18, false) (
                            .found ⟨8, ⟨#[0, 19, 33, 23, 21, 17, 6], rfl⟩⟩))))))))
              (.force (.ban 0 4 0 6 30 34) (34, false) (
                .split 8
                  (.force (.complete 18 30) (18, false) (
                    .force (.complete 20 23) (20, false) (
                      .force (.complete 9 19) (9, false) (
                        .force (.complete 17 30) (17, false) (
                          .force (.complete 21 23) (21, false) (
                            .found ⟨6, ⟨#[6, 23, 30, 33, 19, 0], rfl⟩⟩))))))
                  (.force (.ban 1 5 6 18 8 19) (18, false) (
                    .force (.ban 2 3 6 8 21 23) (21, false) (
                      .force (.ban 3 5 8 17 23 30) (17, false) (
                        .force (.ban 1 5 8 19 20 30) (20, false) (
                          .cut (.complete 8 19)))))))))))))
    (.force (.ban 0 4 0 6 11 18) (18, false) (
      .force (.ban 1 5 0 11 8 19) (8, false) (
        .force (.complete 0 11) (29, true) (
          .force (.ban 0 4 0 6 23 29) (23, false) (
            .force (.ban 4 5 6 12 29 33) (12, false) (
              .force (.ban 5 6 11 21 19 29) (21, false) (
                .force (.complete 6 17) (17, false) (
                  .force (.complete 6 34) (34, false) (
                    .force (.complete 9 29) (9, false) (
                      .force (.complete 11 19) (20, true) (
                        .force (.ban 1 5 0 11 20 30) (30, false) (
                          .force (.complete 11 26) (26, false) (
                            .found ⟨7, ⟨#[0, 19, 29, 33, 20, 11, 6], rfl⟩⟩)))))))))))))

theorem checked25 : tree25.check ⟨8590458945#35, 6899754174#35⟩ = true := by
  decide +kernel

def tree26 : SearchTree :=
  .force (.ban 0 4 0 6 10 17) (17, false) (
    .force (.ban 2 5 0 10 9 19) (9, false) (
      .force (.complete 0 10) (29, true) (
        .force (.ban 0 4 0 6 23 29) (23, false) (
          .force (.ban 4 5 6 12 29 33) (12, false) (
            .force (.ban 5 6 10 20 19 29) (20, false) (
              .force (.complete 6 18) (18, false) (
                .force (.complete 6 34) (34, false) (
                  .force (.complete 10 19) (21, true) (
                    .force (.ban 1 6 0 21 8 29) (8, false) (
                      .force (.ban 1 6 0 21 10 30) (30, false) (
                        .force (.ban 5 6 11 21 19 29) (11, false) (
                          .force (.complete 10 26) (26, false) (
                            .found ⟨7, ⟨#[0, 19, 29, 33, 21, 10, 6], rfl⟩⟩)))))))))))))

theorem checked26 : tree26.check ⟨8590459969#35, 6899753150#35⟩ = true := by
  decide +kernel

def tree27 : SearchTree :=
  .force (.complete 5 11) (11, false) (
    .force (.complete 5 16) (16, false) (
      .force (.complete 5 18) (18, false) (
        .force (.complete 5 30) (30, false) (
          .force (.complete 5 34) (34, false) (
            .split 6
              (.force (.complete 13 33) (13, false) (
                .force (.complete 23 33) (23, false) (
                  .split 7
                    (.split 9
                      (.split 29
                        (.split 20
                          (.split 22
                            (.split 27
                              (.force (.complete 5 19) (31, true) (
                                .found ⟨3, ⟨#[0, 19, 33, 31, 5], rfl⟩⟩))
                              (.force (.complete 27 31) (31, false) (
                                .found ⟨5, ⟨#[0, 33, 27, 19, 5], rfl⟩⟩)))
                            (.force (.complete 22 27) (27, false) (
                              .force (.complete 22 31) (31, false) (
                                .found ⟨3, ⟨#[0, 19, 33, 22, 5], rfl⟩⟩))))
                          (.force (.complete 20 27) (27, false) (
                            .force (.complete 20 31) (31, false) (
                              .split 22
                                (.found ⟨3, ⟨#[0, 19, 33, 20, 5], rfl⟩⟩)
                                (.found ⟨6, ⟨#[19, 20, 22, 0, 5, 33], rfl⟩⟩)))))
                        (.force (.complete 5 29) (31, true) (
                          .force (.ban 1 3 27 29 31 33) (27, false) (
                            .force (.complete 20 29) (20, false) (
                              .force (.complete 22 29) (22, false) (
                                .found ⟨6, ⟨#[0, 19, 29, 33, 31, 5], rfl⟩⟩))))))
                      (.force (.complete 5 9) (31, true) (
                        .force (.ban 2 5 9 19 22 31) (22, false) (
                          .force (.complete 9 19) (20, true) (
                            .force (.ban 2 6 0 20 9 29) (29, false) (
                              .force (.complete 9 27) (27, false) (
                                .found ⟨8, ⟨#[0, 19, 33, 31, 20, 9, 5], rfl⟩⟩)))))))
                    (.force (.complete 5 7) (31, true) (
                      .force (.ban 0 5 7 19 20 31) (20, false) (
                        .force (.complete 7 19) (22, true) (
                          .force (.ban 0 6 0 22 7 29) (29, false) (
                            .force (.ban 2 5 9 19 22 31) (9, false) (
                              .force (.complete 7 27) (27, false) (
                                .found ⟨8, ⟨#[0, 19, 33, 31, 22, 7, 5], rfl⟩⟩))))))))))
              (.force (.ban 0 4 0 6 13 19) (13, false) (
                .force (.ban 4 6 6 22 19 33) (22, false) (
                  .force (.complete 6 9) (9, false) (
                    .force (.complete 6 27) (27, false) (
                      .force (.complete 6 29) (29, false) (
                        .force (.complete 7 19) (7, false) (
                          .split 20
                            (.force (.complete 5 19) (31, true) (
                              .force (.complete 6 19) (23, true) (
                                .found ⟨7, ⟨#[33, 0, 5, 6, 19, 31, 23], rfl⟩⟩)))
                            (.force (.complete 20 23) (23, false) (
                              .force (.complete 6 31) (31, false) (
                                .found ⟨6, ⟨#[33, 5, 6, 0, 20, 19], rfl⟩⟩)))))))))))))))

theorem checked27 : tree27.check ⟨8590458913#35, 4683126046#35⟩ = true := by
  decide +kernel

def tree28 : SearchTree :=
  .force (.ban 1 4 0 5 24 29) (29, false) (
    .force (.ban 1 5 0 11 24 33) (11, false) (
      .force (.complete 24 27) (27, false) (
        .split 31
          (.force (.complete 5 7) (7, false) (
            .force (.complete 5 9) (9, false) (
              .force (.complete 5 23) (23, false) (
                .split 6
                  (.force (.complete 13 33) (13, false) (
                    .force (.complete 30 33) (30, false) (
                      .split 16
                        (.force (.complete 22 24) (22, false) (
                          .split 18
                            (.force (.complete 20 24) (20, false) (
                              .split 34
                                (.found ⟨3, ⟨#[0, 19, 33, 24, 5], rfl⟩⟩)
                                (.found ⟨6, ⟨#[0, 19, 34, 33, 24, 5], rfl⟩⟩)))
                            (.force (.complete 18 19) (20, true) (
                              .force (.ban 2 6 0 20 18 34) (34, false) (
                                .found ⟨8, ⟨#[0, 19, 33, 24, 20, 18, 5], rfl⟩⟩)))))
                        (.force (.ban 0 3 16 19 20 24) (20, false) (
                          .force (.complete 16 19) (22, true) (
                            .force (.ban 0 6 0 22 16 34) (34, false) (
                              .force (.ban 2 3 18 19 22 24) (18, false) (
                                .found ⟨8, ⟨#[0, 19, 33, 24, 22, 16, 5], rfl⟩⟩))))))))
                  (.force (.ban 0 4 0 6 13 19) (13, false) (
                    .force (.ban 1 5 6 18 24 33) (18, false) (
                      .force (.ban 4 6 6 22 19 33) (22, false) (
                        .force (.complete 6 34) (34, false) (
                          .force (.complete 16 19) (16, false) (
                            .force (.complete 6 24) (30, true) (
                              .force (.ban 0 3 20 24 30 33) (20, false) (
                                .found ⟨7, ⟨#[33, 0, 5, 6, 19, 24, 30], rfl⟩⟩))))))))))))
          (.force (.ban 1 4 0 5 31 34) (34, false) (
            .force (.complete 0 13) (13, false) (
              .split 6
                (.force (.complete 23 33) (23, false) (
                  .force (.complete 30 33) (30, false) (
                    .split 7
                      (.force (.complete 18 31) (18, false) (
                        .force (.complete 20 24) (20, false) (
                          .force (.complete 9 19) (9, false) (
                            .force (.complete 16 31) (16, false) (
                              .force (.complete 22 24) (22, false) (
                                .found ⟨6, ⟨#[5, 24, 31, 33, 19, 0], rfl⟩⟩))))))
                      (.force (.ban 0 5 5 18 7 19) (18, false) (
                        .force (.ban 2 3 5 7 22 24) (22, false) (
                          .force (.ban 3 5 7 16 24 31) (16, false) (
                            .force (.ban 0 5 7 19 20 31) (20, false) (
                              .cut (.complete 7 19)))))))))
                (.force (.ban 0 1 5 6 23 24) (23, false) (
                  .force (.ban 0 1 5 6 30 31) (30, false) (
                    .force (.ban 1 3 6 9 31 33) (9, false) (
                      .force (.ban 1 5 6 18 24 33) (18, false) (
                        .force (.ban 4 6 6 22 19 33) (22, false) (
                          .force (.complete 6 19) (20, true) (
                            .force (.ban 0 5 7 19 20 31) (7, false) (
                              .force (.ban 0 3 16 19 20 24) (16, false) (
                                .cut (.complete 6 24))))))))))))))))

theorem checked28 : tree28.check ⟨8607236129#35, 4666348830#35⟩ = true := by
  decide +kernel

def tree29 : SearchTree :=
  .force (.ban 0 5 0 12 5 18) (18, false) (
    .force (.ban 0 5 0 12 7 19) (7, false) (
      .force (.ban 0 5 0 12 23 33) (23, false) (
        .force (.complete 0 12) (29, true) (
          .force (.ban 1 4 0 5 24 29) (24, false) (
            .force (.ban 4 5 5 11 29 33) (11, false) (
              .force (.ban 4 5 6 12 29 33) (6, false) (
                .force (.ban 5 6 12 22 19 29) (22, false) (
                  .force (.complete 5 16) (16, false) (
                    .force (.complete 5 30) (30, false) (
                      .force (.complete 5 34) (34, false) (
                        .force (.complete 9 29) (9, false) (
                          .force (.complete 12 19) (20, true) (
                            .force (.ban 0 5 0 12 20 31) (31, false) (
                              .force (.complete 13 19) (13, false) (
                                .force (.complete 12 27) (27, false) (
                                  .found ⟨7, ⟨#[0, 19, 29, 33, 20, 12, 5], rfl⟩⟩))))))))))))))))

theorem checked29 : tree29.check ⟨8590463009#35, 4666344734#35⟩ = true := by
  decide +kernel

def tree30 : SearchTree :=
  .force (.ban 1 4 0 5 10 16) (16, false) (
    .force (.ban 2 5 0 10 9 19) (9, false) (
      .force (.complete 0 10) (29, true) (
        .force (.ban 1 4 0 5 24 29) (24, false) (
          .force (.ban 4 5 5 11 29 33) (11, false) (
            .force (.ban 5 6 10 20 19 29) (20, false) (
              .force (.complete 5 18) (18, false) (
                .force (.complete 5 30) (30, false) (
                  .force (.complete 5 34) (34, false) (
                    .force (.complete 10 13) (13, false) (
                      .force (.complete 10 19) (22, true) (
                        .force (.ban 0 6 0 22 7 29) (7, false) (
                          .force (.ban 0 6 0 22 10 31) (31, false) (
                            .force (.ban 4 6 6 22 19 33) (6, false) (
                              .force (.ban 5 6 12 22 19 29) (12, false) (
                                .force (.complete 10 27) (27, false) (
                                  .force (.complete 23 29) (23, false) (
                                    .found ⟨7, ⟨#[0, 19, 29, 33, 22, 10, 5], rfl⟩⟩)))))))))))))))))

theorem checked30 : tree30.check ⟨8590459937#35, 4666343710#35⟩ = true := by
  decide +kernel

def tree31 : SearchTree :=
  .force (.complete 4 10) (10, false) (
    .force (.complete 4 16) (16, false) (
      .force (.complete 4 17) (17, false) (
        .force (.complete 4 30) (30, false) (
          .force (.complete 4 31) (31, false) (
            .force (.complete 4 34) (34, false) (
              .split 5
                (.force (.complete 14 33) (14, false) (
                  .force (.complete 24 33) (24, false) (
                    .split 6
                      (.force (.complete 13 33) (13, false) (
                        .force (.complete 23 33) (23, false) (
                          .split 7
                            (.split 8
                              (.split 29
                                (.split 21
                                  (.split 22
                                    (.split 28
                                      (.force (.complete 4 19) (32, true) (
                                        .found ⟨3, ⟨#[0, 19, 33, 32, 4], rfl⟩⟩))
                                      (.force (.complete 28 32) (32, false) (
                                        .found ⟨5, ⟨#[0, 33, 28, 19, 4], rfl⟩⟩)))
                                    (.force (.complete 22 28) (28, false) (
                                      .force (.complete 22 32) (32, false) (
                                        .found ⟨3, ⟨#[0, 19, 33, 22, 4], rfl⟩⟩))))
                                  (.force (.complete 21 28) (28, false) (
                                    .force (.complete 21 32) (32, false) (
                                      .split 22
                                        (.found ⟨3, ⟨#[0, 19, 33, 21, 4], rfl⟩⟩)
                                        (.found ⟨6, ⟨#[19, 21, 22, 0, 4, 33], rfl⟩⟩)))))
                                (.force (.complete 4 29) (32, true) (
                                  .force (.ban 2 3 28 29 32 33) (28, false) (
                                    .force (.complete 21 29) (21, false) (
                                      .force (.complete 22 29) (22, false) (
                                        .found ⟨6, ⟨#[0, 19, 29, 33, 32, 4], rfl⟩⟩))))))
                              (.force (.complete 4 8) (32, true) (
                                .force (.ban 1 5 8 19 22 32) (22, false) (
                                  .force (.complete 8 19) (21, true) (
                                    .force (.ban 1 6 0 21 8 29) (29, false) (
                                      .force (.complete 8 28) (28, false) (
                                        .found ⟨8, ⟨#[0, 19, 33, 32, 21, 8, 4], rfl⟩⟩)))))))
                            (.force (.complete 4 7) (32, true) (
                              .force (.ban 0 5 7 19 21 32) (21, false) (
                                .force (.complete 7 19) (22, true) (
                                  .force (.ban 0 6 0 22 7 29) (29, false) (
                                    .force (.ban 1 5 8 19 22 32) (8, false) (
                                      .force (.complete 7 28) (28, false) (
                                        .found ⟨8, ⟨#[0, 19, 33, 32, 22, 7, 4], rfl⟩⟩))))))))))
                      (.force (.ban 0 4 0 6 13 19) (13, false) (
                        .force (.ban 4 6 6 22 19 33) (22, false) (
                          .force (.complete 6 8) (8, false) (
                            .force (.complete 6 28) (28, false) (
                              .force (.complete 6 29) (29, false) (
                                .force (.complete 7 19) (7, false) (
                                  .split 21
                                    (.force (.complete 4 19) (32, true) (
                                      .force (.complete 6 19) (23, true) (
                                        .found ⟨7, ⟨#[33, 0, 4, 6, 19, 32, 23], rfl⟩⟩)))
                                    (.force (.complete 21 23) (23, false) (
                                      .force (.complete 6 32) (32, false) (
                                        .found ⟨6, ⟨#[33, 4, 6, 0, 21, 19], rfl⟩⟩)))))))))))))
                (.force (.ban 1 4 0 5 14 19) (14, false) (
                  .force (.ban 4 6 5 21 19 33) (21, false) (
                    .force (.complete 5 7) (7, false) (
                      .force (.complete 5 23) (23, false) (
                        .force (.complete 5 28) (28, false) (
                          .force (.complete 5 29) (29, false) (
                            .force (.complete 0 13) (13, false) (
                              .force (.complete 6 19) (6, false) (
                                .force (.complete 8 19) (8, false) (
                                  .split 22
                                    (.force (.complete 4 19) (32, true) (
                                      .force (.complete 5 19) (24, true) (
                                        .found ⟨7, ⟨#[33, 0, 4, 5, 19, 32, 24], rfl⟩⟩)))
                                    (.force (.complete 22 24) (24, false) (
                                      .force (.complete 5 32) (32, false) (
                                        .found ⟨6, ⟨#[33, 4, 5, 0, 22, 19], rfl⟩⟩)))))))))))))))))))

theorem checked31 : tree31.check ⟨8590458897#35, 236231182#35⟩ = true := by
  decide +kernel

def tree32 : SearchTree :=
  .force (.ban 2 4 0 4 25 29) (29, false) (
    .force (.ban 2 5 0 10 25 33) (10, false) (
      .force (.complete 25 28) (28, false) (
        .split 32
          (.force (.complete 4 7) (7, false) (
            .force (.complete 4 8) (8, false) (
              .force (.complete 4 23) (23, false) (
                .force (.complete 4 24) (24, false) (
                  .split 5
                    (.force (.complete 14 33) (14, false) (
                      .force (.complete 31 33) (31, false) (
                        .split 6
                          (.force (.complete 13 33) (13, false) (
                            .force (.complete 30 33) (30, false) (
                              .split 16
                                (.force (.complete 22 25) (22, false) (
                                  .split 17
                                    (.force (.complete 21 25) (21, false) (
                                      .split 34
                                        (.found ⟨3, ⟨#[0, 19, 33, 25, 4], rfl⟩⟩)
                                        (.found ⟨6, ⟨#[0, 19, 34, 33, 25, 4], rfl⟩⟩)))
                                    (.force (.complete 17 19) (21, true) (
                                      .force (.ban 1 6 0 21 17 34) (34, false) (
                                        .found ⟨8, ⟨#[0, 19, 33, 25, 21, 17, 4], rfl⟩⟩)))))
                                (.force (.ban 0 3 16 19 21 25) (21, false) (
                                  .force (.complete 16 19) (22, true) (
                                    .force (.ban 0 6 0 22 16 34) (34, false) (
                                      .force (.ban 1 3 17 19 22 25) (17, false) (
                                        .found ⟨8, ⟨#[0, 19, 33, 25, 22, 16, 4], rfl⟩⟩))))))))
                          (.force (.ban 0 4 0 6 13 19) (13, false) (
                            .force (.ban 2 5 6 17 25 33) (17, false) (
                              .force (.ban 4 6 6 22 19 33) (22, false) (
                                .force (.complete 6 34) (34, false) (
                                  .force (.complete 16 19) (16, false) (
                                    .force (.complete 6 25) (30, true) (
                                      .force (.ban 0 3 21 25 30 33) (21, false) (
                                        .found ⟨7, ⟨#[33, 0, 4, 6, 19, 25, 30], rfl⟩⟩)))))))))))
                    (.force (.ban 1 4 0 5 14 19) (14, false) (
                      .force (.ban 2 5 5 16 25 33) (16, false) (
                        .force (.ban 4 6 5 21 19 33) (21, false) (
                          .force (.complete 5 30) (30, false) (
                            .force (.complete 5 34) (34, false) (
                              .force (.complete 0 13) (13, false) (
                                .force (.complete 6 19) (6, false) (
                                  .force (.complete 17 19) (17, false) (
                                    .force (.complete 5 25) (31, true) (
                                      .force (.ban 1 3 22 25 31 33) (22, false) (
                                        .found ⟨7, ⟨#[33, 0, 4, 5, 19, 25, 31], rfl⟩⟩))))))))))))))))
          (.force (.ban 2 4 0 4 32 34) (34, false) (
            .force (.complete 0 13) (13, false) (
              .force (.complete 0 14) (14, false) (
                .split 5
                  (.force (.complete 24 33) (24, false) (
                    .force (.complete 31 33) (31, false) (
                      .split 6
                        (.force (.complete 23 33) (23, false) (
                          .force (.complete 30 33) (30, false) (
                            .split 7
                              (.force (.complete 17 32) (17, false) (
                                .force (.complete 21 25) (21, false) (
                                  .force (.complete 8 19) (8, false) (
                                    .force (.complete 16 32) (16, false) (
                                      .force (.complete 22 25) (22, false) (
                                        .found ⟨6, ⟨#[4, 25, 32, 33, 19, 0], rfl⟩⟩))))))
                              (.force (.ban 0 5 4 17 7 19) (17, false) (
                                .force (.ban 1 3 4 7 22 25) (22, false) (
                                  .force (.ban 3 5 7 16 25 32) (16, false) (
                                    .force (.ban 0 5 7 19 21 32) (21, false) (
                                      .cut (.complete 7 19)))))))))
                        (.force (.ban 0 2 4 6 23 25) (23, false) (
                          .force (.ban 0 2 4 6 30 32) (30, false) (
                            .force (.ban 2 3 6 8 32 33) (8, false) (
                              .force (.ban 2 5 6 17 25 33) (17, false) (
                                .force (.ban 4 6 6 22 19 33) (22, false) (
                                  .force (.complete 6 19) (21, true) (
                                    .force (.ban 0 5 7 19 21 32) (7, false) (
                                      .force (.ban 0 3 16 19 21 25) (16, false) (
                                        .cut (.complete 6 25)))))))))))))
                  (.force (.ban 1 2 4 5 24 25) (24, false) (
                    .force (.ban 1 2 4 5 31 32) (31, false) (
                      .force (.ban 2 3 5 7 32 33) (7, false) (
                        .force (.ban 2 5 5 16 25 33) (16, false) (
                          .force (.ban 4 6 5 21 19 33) (21, false) (
                            .force (.complete 5 19) (22, true) (
                              .force (.ban 4 6 6 22 19 33) (6, false) (
                                .force (.ban 1 5 8 19 22 32) (8, false) (
                                  .force (.ban 1 3 17 19 22 25) (17, false) (
                                    .force (.complete 5 23) (23, false) (
                                      .cut (.complete 5 25)))))))))))))))))))

theorem checked32 : tree32.check ⟨8624013329#35, 202676750#35⟩ = true := by
  decide +kernel

def tree33 : SearchTree :=
  .force (.ban 0 5 0 12 4 17) (17, false) (
    .force (.ban 0 5 0 12 7 19) (7, false) (
      .force (.ban 0 5 0 12 23 33) (23, false) (
        .force (.complete 0 12) (29, true) (
          .force (.ban 2 4 0 4 25 29) (25, false) (
            .force (.ban 4 5 4 10 29 33) (10, false) (
              .force (.ban 4 5 6 12 29 33) (6, false) (
                .force (.ban 5 6 12 22 19 29) (22, false) (
                  .force (.complete 4 16) (16, false) (
                    .force (.complete 4 30) (30, false) (
                      .force (.complete 4 31) (31, false) (
                        .force (.complete 4 34) (34, false) (
                          .force (.complete 8 29) (8, false) (
                            .force (.complete 12 14) (14, false) (
                              .force (.complete 12 19) (21, true) (
                                .force (.ban 0 5 0 12 21 32) (32, false) (
                                  .force (.ban 4 6 5 21 19 33) (5, false) (
                                    .force (.complete 13 19) (13, false) (
                                      .force (.complete 12 28) (28, false) (
                                        .force (.complete 24 29) (24, false) (
                                          .found ⟨7, ⟨#[0, 19, 29, 33, 21, 12, 4], rfl⟩⟩))))))))))))))))))))

theorem checked33 : tree33.check ⟨8590462993#35, 202672654#35⟩ = true := by
  decide +kernel

def tree34 : SearchTree :=
  .force (.ban 1 5 0 11 4 16) (16, false) (
    .force (.ban 1 5 0 11 8 19) (8, false) (
      .force (.ban 1 5 0 11 24 33) (24, false) (
        .force (.complete 0 11) (29, true) (
          .force (.ban 2 4 0 4 25 29) (25, false) (
            .force (.ban 4 5 4 10 29 33) (10, false) (
              .force (.ban 4 5 5 11 29 33) (5, false) (
                .force (.ban 5 6 11 21 19 29) (21, false) (
                  .force (.complete 4 17) (17, false) (
                    .force (.complete 4 30) (30, false) (
                      .force (.complete 4 31) (31, false) (
                        .force (.complete 4 34) (34, false) (
                          .force (.complete 11 13) (13, false) (
                            .force (.complete 11 19) (22, true) (
                              .force (.ban 0 6 0 22 7 29) (7, false) (
                                .force (.ban 0 6 0 22 11 32) (32, false) (
                                  .force (.ban 4 6 6 22 19 33) (6, false) (
                                    .force (.ban 5 6 12 22 19 29) (12, false) (
                                      .force (.complete 14 19) (14, false) (
                                        .force (.complete 11 28) (28, false) (
                                          .force (.complete 23 29) (23, false) (
                                            .found ⟨7, ⟨#[0, 19, 29, 33, 22, 11, 4], rfl⟩⟩)))))))))))))))))))))

theorem checked34 : tree34.check ⟨8590460945#35, 202670606#35⟩ = true := by
  decide +kernel

end SevenCoupon
