/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/SearchBranches/Part2
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Classification.support_type; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/SearchBranches/Part2.checked12
   digest: Checked subtrees of the support search. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Search

/-! Checked subtrees of the support search. -/

namespace SevenCoupon

set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

def tree12 : SearchTree :=
  .force (.complete 0 12) (29, true) (
    .force (.ban 5 6 12 22 19 29) (22, false) (
      .force (.complete 12 31) (31, false) (
        .force (.complete 12 32) (32, false) (
          .force (.complete 13 19) (13, false) (
            .force (.complete 16 19) (16, false) (
              .force (.complete 24 29) (24, false) (
                .force (.complete 25 29) (25, false) (
                  .force (.complete 27 29) (27, false) (
                    .force (.complete 28 29) (28, false) (
                      .split 23
                        (.force (.complete 12 17) (17, false) (
                          .force (.complete 12 18) (18, false) (
                            .force (.complete 12 34) (34, false) (
                              .split 14
                                (.split 15
                                  (.split 26
                                    (.force (.complete 12 33) (33, false) (
                                      .split 20
                                        (.split 21
                                          (.force (.complete 12 19) (30, true) (
                                            .found ⟨5, ⟨#[0, 29, 30, 19, 12], rfl⟩⟩))
                                          (.force (.complete 21 30) (30, false) (
                                            .found ⟨3, ⟨#[0, 19, 29, 21, 12], rfl⟩⟩)))
                                        (.force (.complete 20 30) (30, false) (
                                          .split 21
                                            (.found ⟨3, ⟨#[0, 19, 29, 20, 12], rfl⟩⟩)
                                            (.found ⟨6, ⟨#[19, 20, 21, 0, 12, 29], rfl⟩⟩)))))
                                    (.force (.complete 20 26) (20, false) (
                                      .force (.complete 21 26) (21, false) (
                                        .force (.complete 26 30) (30, false) (
                                          .split 33
                                            (.found ⟨3, ⟨#[0, 19, 29, 26, 12], rfl⟩⟩)
                                            (.found ⟨6, ⟨#[0, 19, 33, 29, 26, 12], rfl⟩⟩))))))
                                  (.force (.complete 12 15) (26, true) (
                                    .force (.ban 2 4 15 19 21 26) (21, false) (
                                      .force (.complete 15 19) (20, true) (
                                        .force (.ban 2 6 0 20 15 33) (33, false) (
                                          .force (.complete 15 30) (30, false) (
                                            .found ⟨8, ⟨#[0, 19, 29, 26, 20, 15, 12], rfl⟩⟩)))))))
                                (.force (.complete 12 14) (26, true) (
                                  .force (.ban 1 4 14 19 20 26) (20, false) (
                                    .force (.complete 14 19) (21, true) (
                                      .force (.ban 1 6 0 21 14 33) (33, false) (
                                        .force (.ban 2 4 15 19 21 26) (15, false) (
                                          .force (.complete 14 30) (30, false) (
                                            .found ⟨8, ⟨#[0, 19, 29, 26, 21, 14, 12], rfl⟩⟩)))))))))))
                        (.force (.ban 0 5 0 12 23 33) (33, false) (
                          .force (.complete 23 30) (30, false) (
                            .split 26
                              (.force (.complete 12 14) (14, false) (
                                .force (.complete 12 15) (15, false) (
                                  .split 17
                                    (.force (.complete 21 23) (21, false) (
                                      .split 18
                                        (.force (.complete 20 23) (20, false) (
                                          .split 34
                                            (.found ⟨3, ⟨#[0, 19, 29, 23, 12], rfl⟩⟩)
                                            (.found ⟨6, ⟨#[0, 19, 34, 29, 23, 12], rfl⟩⟩)))
                                        (.force (.complete 18 19) (20, true) (
                                          .force (.ban 2 6 0 20 18 34) (34, false) (
                                            .found ⟨8, ⟨#[0, 19, 29, 23, 20, 18, 12], rfl⟩⟩)))))
                                    (.force (.ban 1 3 17 19 20 23) (20, false) (
                                      .force (.complete 17 19) (21, true) (
                                        .force (.ban 1 6 0 21 17 34) (34, false) (
                                          .force (.ban 2 3 18 19 21 23) (18, false) (
                                            .found ⟨8, ⟨#[0, 19, 29, 23, 21, 17, 12], rfl⟩⟩))))))))
                              (.force (.ban 0 5 0 12 26 34) (34, false) (
                                .split 14
                                  (.force (.complete 18 26) (18, false) (
                                    .force (.complete 20 23) (20, false) (
                                      .force (.complete 15 19) (15, false) (
                                        .force (.complete 17 26) (17, false) (
                                          .force (.complete 21 23) (21, false) (
                                            .found ⟨6, ⟨#[12, 23, 26, 29, 19, 0], rfl⟩⟩))))))
                                  (.force (.ban 1 4 12 18 14 19) (18, false) (
                                    .force (.ban 2 3 12 14 21 23) (21, false) (
                                      .force (.ban 3 4 14 17 23 26) (17, false) (
                                        .force (.ban 1 4 14 19 20 26) (20, false) (
                                          .cut (.complete 14 19)))))))))))))))))))))

theorem checked12 : tree12.check ⟨528385#35, 4094#35⟩ = true := by
  decide +kernel

def tree13 : SearchTree :=
  .force (.complete 11 16) (16, false) (
    .force (.complete 11 18) (18, false) (
      .force (.complete 11 26) (26, false) (
        .force (.complete 11 34) (34, false) (
          .split 12
            (.force (.complete 23 29) (23, false) (
              .split 13
                (.split 15
                  (.split 27
                    (.force (.complete 11 33) (33, false) (
                      .split 20
                        (.split 22
                          (.force (.complete 11 19) (31, true) (
                            .found ⟨5, ⟨#[0, 29, 31, 19, 11], rfl⟩⟩))
                          (.force (.complete 22 31) (31, false) (
                            .found ⟨3, ⟨#[0, 19, 29, 22, 11], rfl⟩⟩)))
                        (.force (.complete 20 31) (31, false) (
                          .split 22
                            (.found ⟨3, ⟨#[0, 19, 29, 20, 11], rfl⟩⟩)
                            (.found ⟨6, ⟨#[19, 20, 22, 0, 11, 29], rfl⟩⟩)))))
                    (.force (.complete 20 27) (20, false) (
                      .force (.complete 22 27) (22, false) (
                        .force (.complete 27 31) (31, false) (
                          .split 33
                            (.found ⟨3, ⟨#[0, 19, 29, 27, 11], rfl⟩⟩)
                            (.found ⟨6, ⟨#[0, 19, 33, 29, 27, 11], rfl⟩⟩))))))
                  (.force (.complete 11 15) (27, true) (
                    .force (.ban 2 4 15 19 22 27) (22, false) (
                      .force (.complete 15 19) (20, true) (
                        .force (.ban 2 6 0 20 15 33) (33, false) (
                          .force (.complete 15 31) (31, false) (
                            .found ⟨8, ⟨#[0, 19, 29, 27, 20, 15, 11], rfl⟩⟩)))))))
                (.force (.complete 11 13) (27, true) (
                  .force (.ban 0 4 13 19 20 27) (20, false) (
                    .force (.complete 13 19) (22, true) (
                      .force (.ban 0 6 0 22 13 33) (33, false) (
                        .force (.ban 2 4 15 19 22 27) (15, false) (
                          .force (.complete 13 31) (31, false) (
                            .found ⟨8, ⟨#[0, 19, 29, 27, 22, 13, 11], rfl⟩⟩)))))))))
            (.force (.ban 5 6 12 22 19 29) (22, false) (
              .force (.complete 12 15) (15, false) (
                .force (.complete 12 31) (31, false) (
                  .force (.complete 12 33) (33, false) (
                    .force (.complete 13 19) (13, false) (
                      .split 20
                        (.force (.complete 11 19) (27, true) (
                          .force (.complete 12 19) (23, true) (
                            .found ⟨7, ⟨#[29, 0, 11, 12, 19, 27, 23], rfl⟩⟩)))
                        (.force (.complete 20 23) (23, false) (
                          .force (.complete 12 27) (27, false) (
                            .found ⟨6, ⟨#[29, 11, 12, 0, 20, 19], rfl⟩⟩)))))))))))))

theorem checked13 : tree13.check ⟨537397249#35, 5689722878#35⟩ = true := by
  decide +kernel

def tree14 : SearchTree :=
  .force (.ban 1 5 0 11 24 33) (33, false) (
    .force (.complete 24 31) (31, false) (
      .split 27
        (.force (.complete 11 13) (13, false) (
          .force (.complete 11 15) (15, false) (
            .force (.complete 11 23) (23, false) (
              .split 12
                (.force (.complete 26 29) (26, false) (
                  .split 16
                    (.force (.complete 22 24) (22, false) (
                      .split 18
                        (.force (.complete 20 24) (20, false) (
                          .split 34
                            (.found ⟨3, ⟨#[0, 19, 29, 24, 11], rfl⟩⟩)
                            (.found ⟨6, ⟨#[0, 19, 34, 29, 24, 11], rfl⟩⟩)))
                        (.force (.complete 18 19) (20, true) (
                          .force (.ban 2 6 0 20 18 34) (34, false) (
                            .found ⟨8, ⟨#[0, 19, 29, 24, 20, 18, 11], rfl⟩⟩)))))
                    (.force (.ban 0 3 16 19 20 24) (20, false) (
                      .force (.complete 16 19) (22, true) (
                        .force (.ban 0 6 0 22 16 34) (34, false) (
                          .force (.ban 2 3 18 19 22 24) (18, false) (
                            .found ⟨8, ⟨#[0, 19, 29, 24, 22, 16, 11], rfl⟩⟩)))))))
                (.force (.ban 1 4 12 18 24 29) (18, false) (
                  .force (.ban 5 6 12 22 19 29) (22, false) (
                    .force (.complete 12 34) (34, false) (
                      .force (.complete 16 19) (16, false) (
                        .force (.complete 12 24) (26, true) (
                          .force (.ban 0 3 20 24 26 29) (20, false) (
                            .found ⟨7, ⟨#[29, 0, 11, 12, 19, 24, 26], rfl⟩⟩)))))))))))
        (.force (.ban 1 5 0 11 27 34) (34, false) (
          .split 12
            (.force (.complete 23 29) (23, false) (
              .force (.complete 26 29) (26, false) (
                .split 13
                  (.force (.complete 18 27) (18, false) (
                    .force (.complete 20 24) (20, false) (
                      .force (.complete 15 19) (15, false) (
                        .force (.complete 16 27) (16, false) (
                          .force (.complete 22 24) (22, false) (
                            .found ⟨6, ⟨#[11, 24, 27, 29, 19, 0], rfl⟩⟩))))))
                  (.force (.ban 0 4 11 18 13 19) (18, false) (
                    .force (.ban 2 3 11 13 22 24) (22, false) (
                      .force (.ban 3 4 13 16 24 27) (16, false) (
                        .force (.ban 0 4 13 19 20 27) (20, false) (
                          .cut (.complete 13 19)))))))))
            (.force (.ban 0 1 11 12 23 24) (23, false) (
              .force (.ban 0 1 11 12 26 27) (26, false) (
                .force (.ban 1 3 12 15 27 29) (15, false) (
                  .force (.ban 1 4 12 18 24 29) (18, false) (
                    .force (.ban 5 6 12 22 19 29) (22, false) (
                      .force (.complete 12 19) (20, true) (
                        .force (.ban 0 4 13 19 20 27) (13, false) (
                          .force (.ban 0 3 16 19 20 24) (16, false) (
                            .cut (.complete 12 24))))))))))))))

theorem checked14 : tree14.check ⟨554174465#35, 5672945662#35⟩ = true := by
  decide +kernel

def tree15 : SearchTree :=
  .force (.complete 10 16) (16, false) (
    .force (.complete 10 17) (17, false) (
      .force (.complete 10 26) (26, false) (
        .force (.complete 10 27) (27, false) (
          .force (.complete 10 34) (34, false) (
            .split 11
              (.force (.complete 24 29) (24, false) (
                .split 12
                  (.force (.complete 23 29) (23, false) (
                    .split 13
                      (.split 14
                        (.split 28
                          (.force (.complete 10 33) (33, false) (
                            .split 21
                              (.split 22
                                (.force (.complete 10 19) (32, true) (
                                  .found ⟨5, ⟨#[0, 29, 32, 19, 10], rfl⟩⟩))
                                (.force (.complete 22 32) (32, false) (
                                  .found ⟨3, ⟨#[0, 19, 29, 22, 10], rfl⟩⟩)))
                              (.force (.complete 21 32) (32, false) (
                                .split 22
                                  (.found ⟨3, ⟨#[0, 19, 29, 21, 10], rfl⟩⟩)
                                  (.found ⟨6, ⟨#[19, 21, 22, 0, 10, 29], rfl⟩⟩)))))
                          (.force (.complete 21 28) (21, false) (
                            .force (.complete 22 28) (22, false) (
                              .force (.complete 28 32) (32, false) (
                                .split 33
                                  (.found ⟨3, ⟨#[0, 19, 29, 28, 10], rfl⟩⟩)
                                  (.found ⟨6, ⟨#[0, 19, 33, 29, 28, 10], rfl⟩⟩))))))
                        (.force (.complete 10 14) (28, true) (
                          .force (.ban 1 4 14 19 22 28) (22, false) (
                            .force (.complete 14 19) (21, true) (
                              .force (.ban 1 6 0 21 14 33) (33, false) (
                                .force (.complete 14 32) (32, false) (
                                  .found ⟨8, ⟨#[0, 19, 29, 28, 21, 14, 10], rfl⟩⟩)))))))
                      (.force (.complete 10 13) (28, true) (
                        .force (.ban 0 4 13 19 21 28) (21, false) (
                          .force (.complete 13 19) (22, true) (
                            .force (.ban 0 6 0 22 13 33) (33, false) (
                              .force (.ban 1 4 14 19 22 28) (14, false) (
                                .force (.complete 13 32) (32, false) (
                                  .found ⟨8, ⟨#[0, 19, 29, 28, 22, 13, 10], rfl⟩⟩)))))))))
                  (.force (.ban 5 6 12 22 19 29) (22, false) (
                    .force (.complete 12 14) (14, false) (
                      .force (.complete 12 32) (32, false) (
                        .force (.complete 12 33) (33, false) (
                          .force (.complete 13 19) (13, false) (
                            .split 21
                              (.force (.complete 10 19) (28, true) (
                                .force (.complete 12 19) (23, true) (
                                  .found ⟨7, ⟨#[29, 0, 10, 12, 19, 28, 23], rfl⟩⟩)))
                              (.force (.complete 21 23) (23, false) (
                                .force (.complete 12 28) (28, false) (
                                  .found ⟨6, ⟨#[29, 10, 12, 0, 21, 19], rfl⟩⟩)))))))))))
              (.force (.ban 5 6 11 21 19 29) (21, false) (
                .force (.complete 11 13) (13, false) (
                  .force (.complete 11 23) (23, false) (
                    .force (.complete 11 32) (32, false) (
                      .force (.complete 11 33) (33, false) (
                        .force (.complete 12 19) (12, false) (
                          .force (.complete 14 19) (14, false) (
                            .split 22
                              (.force (.complete 10 19) (28, true) (
                                .force (.complete 11 19) (24, true) (
                                  .found ⟨7, ⟨#[29, 0, 10, 11, 19, 28, 24], rfl⟩⟩)))
                              (.force (.complete 22 24) (24, false) (
                                .force (.complete 11 28) (28, false) (
                                  .found ⟨6, ⟨#[29, 10, 11, 0, 22, 19], rfl⟩⟩))))))))))))))))

theorem checked15 : tree15.check ⟨537396225#35, 3256124414#35⟩ = true := by
  decide +kernel

def tree16 : SearchTree :=
  .force (.ban 2 5 0 10 25 33) (33, false) (
    .force (.complete 25 32) (32, false) (
      .split 28
        (.force (.complete 10 13) (13, false) (
          .force (.complete 10 14) (14, false) (
            .force (.complete 10 23) (23, false) (
              .force (.complete 10 24) (24, false) (
                .split 11
                  (.force (.complete 27 29) (27, false) (
                    .split 12
                      (.force (.complete 26 29) (26, false) (
                        .split 16
                          (.force (.complete 22 25) (22, false) (
                            .split 17
                              (.force (.complete 21 25) (21, false) (
                                .split 34
                                  (.found ⟨3, ⟨#[0, 19, 29, 25, 10], rfl⟩⟩)
                                  (.found ⟨6, ⟨#[0, 19, 34, 29, 25, 10], rfl⟩⟩)))
                              (.force (.complete 17 19) (21, true) (
                                .force (.ban 1 6 0 21 17 34) (34, false) (
                                  .found ⟨8, ⟨#[0, 19, 29, 25, 21, 17, 10], rfl⟩⟩)))))
                          (.force (.ban 0 3 16 19 21 25) (21, false) (
                            .force (.complete 16 19) (22, true) (
                              .force (.ban 0 6 0 22 16 34) (34, false) (
                                .force (.ban 1 3 17 19 22 25) (17, false) (
                                  .found ⟨8, ⟨#[0, 19, 29, 25, 22, 16, 10], rfl⟩⟩)))))))
                      (.force (.ban 2 4 12 17 25 29) (17, false) (
                        .force (.ban 5 6 12 22 19 29) (22, false) (
                          .force (.complete 12 34) (34, false) (
                            .force (.complete 16 19) (16, false) (
                              .force (.complete 12 25) (26, true) (
                                .force (.ban 0 3 21 25 26 29) (21, false) (
                                  .found ⟨7, ⟨#[29, 0, 10, 12, 19, 25, 26], rfl⟩⟩)))))))))
                  (.force (.ban 2 4 11 16 25 29) (16, false) (
                    .force (.ban 5 6 11 21 19 29) (21, false) (
                      .force (.complete 11 26) (26, false) (
                        .force (.complete 11 34) (34, false) (
                          .force (.complete 12 19) (12, false) (
                            .force (.complete 17 19) (17, false) (
                              .force (.complete 11 25) (27, true) (
                                .force (.ban 1 3 22 25 27 29) (22, false) (
                                  .found ⟨7, ⟨#[29, 0, 10, 11, 19, 25, 27], rfl⟩⟩))))))))))))))
        (.force (.ban 2 5 0 10 28 34) (34, false) (
          .split 11
            (.force (.complete 24 29) (24, false) (
              .force (.complete 27 29) (27, false) (
                .split 12
                  (.force (.complete 23 29) (23, false) (
                    .force (.complete 26 29) (26, false) (
                      .split 13
                        (.force (.complete 17 28) (17, false) (
                          .force (.complete 21 25) (21, false) (
                            .force (.complete 14 19) (14, false) (
                              .force (.complete 16 28) (16, false) (
                                .force (.complete 22 25) (22, false) (
                                  .found ⟨6, ⟨#[10, 25, 28, 29, 19, 0], rfl⟩⟩))))))
                        (.force (.ban 0 4 10 17 13 19) (17, false) (
                          .force (.ban 1 3 10 13 22 25) (22, false) (
                            .force (.ban 3 4 13 16 25 28) (16, false) (
                              .force (.ban 0 4 13 19 21 28) (21, false) (
                                .cut (.complete 13 19)))))))))
                  (.force (.ban 0 2 10 12 23 25) (23, false) (
                    .force (.ban 0 2 10 12 26 28) (26, false) (
                      .force (.ban 2 3 12 14 28 29) (14, false) (
                        .force (.ban 2 4 12 17 25 29) (17, false) (
                          .force (.ban 5 6 12 22 19 29) (22, false) (
                            .force (.complete 12 19) (21, true) (
                              .force (.ban 0 4 13 19 21 28) (13, false) (
                                .force (.ban 0 3 16 19 21 25) (16, false) (
                                  .cut (.complete 12 25)))))))))))))
            (.force (.ban 1 2 10 11 24 25) (24, false) (
              .force (.ban 1 2 10 11 27 28) (27, false) (
                .force (.ban 2 3 11 13 28 29) (13, false) (
                  .force (.ban 2 4 11 16 25 29) (16, false) (
                    .force (.ban 5 6 11 21 19 29) (21, false) (
                      .force (.complete 11 19) (22, true) (
                        .force (.ban 5 6 12 22 19 29) (12, false) (
                          .force (.ban 1 4 14 19 22 28) (14, false) (
                            .force (.ban 1 3 17 19 22 25) (17, false) (
                              .force (.complete 11 23) (23, false) (
                                .cut (.complete 11 25))))))))))))))))

theorem checked16 : tree16.check ⟨570950657#35, 3222569982#35⟩ = true := by
  decide +kernel

def tree17 : SearchTree :=
  .split 18
    (.force (.complete 20 23) (23, false) (
      .force (.complete 20 24) (24, false) (
        .split 21
          (.force (.complete 14 19) (14, false) (
            .force (.complete 17 19) (17, false) (
              .split 22
                (.force (.complete 13 19) (13, false) (
                  .force (.complete 16 19) (16, false) (
                    .split 30
                      (.split 31
                        (.split 32
                          (.split 33
                            (.force (.complete 0 9) (34, true) (
                              .found ⟨3, ⟨#[0, 19, 34, 20, 9], rfl⟩⟩))
                            (.split 34
                              (.found ⟨3, ⟨#[0, 19, 33, 20, 9], rfl⟩⟩)
                              (.found ⟨6, ⟨#[0, 33, 34, 19, 9, 20], rfl⟩⟩)))
                          (.force (.complete 32 33) (33, false) (
                            .force (.complete 32 34) (34, false) (
                              .found ⟨5, ⟨#[19, 20, 32, 0, 9], rfl⟩⟩))))
                        (.force (.complete 31 32) (32, false) (
                          .force (.complete 31 33) (33, false) (
                            .force (.complete 31 34) (34, false) (
                              .found ⟨3, ⟨#[0, 19, 31, 20, 9], rfl⟩⟩)))))
                      (.force (.complete 30 32) (32, false) (
                        .force (.complete 30 33) (33, false) (
                          .force (.complete 30 34) (34, false) (
                            .split 31
                              (.found ⟨3, ⟨#[0, 19, 30, 20, 9], rfl⟩⟩)
                              (.found ⟨6, ⟨#[9, 30, 31, 20, 0, 19], rfl⟩⟩))))))))
                (.force (.ban 2 5 9 19 22 31) (31, false) (
                  .force (.complete 22 32) (32, false) (
                    .split 13
                      (.force (.complete 22 34) (34, false) (
                        .split 30
                          (.force (.complete 0 9) (33, true) (
                            .force (.complete 9 22) (16, true) (
                              .found ⟨7, ⟨#[19, 0, 20, 22, 33, 9, 16], rfl⟩⟩)))
                          (.force (.complete 16 30) (16, false) (
                            .force (.complete 22 33) (33, false) (
                              .found ⟨6, ⟨#[19, 0, 22, 20, 30, 9], rfl⟩⟩)))))
                      (.force (.ban 0 6 0 22 13 33) (33, false) (
                        .force (.complete 0 13) (34, true) (
                          .force (.ban 0 6 0 22 16 34) (16, false) (
                            .force (.ban 0 4 13 19 30 34) (30, false) (
                              .found ⟨7, ⟨#[19, 0, 20, 22, 34, 9, 13], rfl⟩⟩)))))))))))
          (.force (.ban 2 5 9 19 21 30) (30, false) (
            .force (.complete 21 32) (32, false) (
              .split 14
                (.force (.complete 16 21) (16, false) (
                  .force (.complete 21 34) (34, false) (
                    .force (.complete 0 13) (13, false) (
                      .force (.complete 9 22) (22, false) (
                        .split 31
                          (.force (.complete 0 9) (33, true) (
                            .force (.complete 9 21) (17, true) (
                              .found ⟨7, ⟨#[19, 0, 20, 21, 33, 9, 17], rfl⟩⟩)))
                          (.force (.complete 17 31) (17, false) (
                            .force (.complete 21 33) (33, false) (
                              .found ⟨6, ⟨#[19, 0, 21, 20, 31, 9], rfl⟩⟩))))))))
                (.force (.ban 1 6 0 21 14 33) (33, false) (
                  .force (.complete 0 14) (34, true) (
                    .force (.ban 1 6 0 21 17 34) (17, false) (
                      .force (.ban 1 4 14 19 31 34) (31, false) (
                        .force (.complete 0 16) (16, false) (
                          .force (.complete 13 14) (13, false) (
                            .force (.complete 9 22) (22, false) (
                              .found ⟨7, ⟨#[19, 0, 20, 21, 34, 9, 14], rfl⟩⟩))))))))))))))
    (.force (.ban 2 6 0 20 18 34) (34, false) (
      .force (.complete 0 13) (13, false) (
        .force (.complete 0 14) (14, false) (
          .force (.complete 18 32) (32, false) (
            .split 23
              (.force (.complete 17 18) (17, false) (
                .force (.complete 18 22) (22, false) (
                  .force (.complete 16 19) (16, false) (
                    .force (.complete 18 31) (31, false) (
                      .force (.complete 9 21) (21, false) (
                        .split 30
                          (.force (.complete 0 9) (33, true) (
                            .force (.complete 9 24) (24, false) (
                              .found ⟨6, ⟨#[20, 9, 18, 19, 33, 0], rfl⟩⟩)))
                          (.force (.complete 18 30) (24, true) (
                            .force (.ban 0 3 20 24 30 33) (33, false) (
                              .found ⟨7, ⟨#[20, 9, 18, 19, 30, 24, 0], rfl⟩⟩)))))))))
              (.force (.ban 3 5 9 18 23 30) (30, false) (
                .force (.ban 1 3 17 19 20 23) (17, false) (
                  .force (.ban 2 3 18 19 21 23) (21, false) (
                    .force (.complete 9 23) (31, true) (
                      .force (.ban 3 5 9 18 24 31) (24, false) (
                        .force (.ban 2 5 9 19 22 31) (22, false) (
                          .force (.ban 0 5 20 31 23 33) (33, false) (
                            .force (.complete 16 18) (16, false) (
                              .found ⟨7, ⟨#[20, 9, 18, 19, 31, 23, 0], rfl⟩⟩))))))))))))))

theorem checked17 : tree17.check ⟨1573377#35, 1040227838#35⟩ = true := by
  decide +kernel

def tree18 : SearchTree :=
  .force (.ban 2 6 0 20 15 33) (33, false) (
    .force (.complete 15 32) (32, false) (
      .split 18
        (.force (.complete 20 23) (23, false) (
          .force (.complete 20 24) (24, false) (
            .force (.complete 0 16) (16, false) (
              .force (.complete 0 17) (17, false) (
                .split 26
                  (.force (.complete 14 15) (14, false) (
                    .force (.complete 15 22) (22, false) (
                      .force (.complete 13 19) (13, false) (
                        .force (.complete 15 31) (31, false) (
                          .force (.complete 9 21) (21, false) (
                            .split 30
                              (.force (.complete 0 9) (34, true) (
                                .force (.complete 9 27) (27, false) (
                                  .found ⟨6, ⟨#[20, 9, 15, 19, 34, 0], rfl⟩⟩)))
                              (.force (.complete 15 30) (27, true) (
                                .force (.ban 0 4 20 27 30 34) (34, false) (
                                  .found ⟨7, ⟨#[20, 9, 15, 19, 30, 27, 0], rfl⟩⟩)))))))))
                  (.force (.ban 4 5 9 15 26 30) (30, false) (
                    .force (.ban 1 4 14 19 20 26) (14, false) (
                      .force (.ban 2 4 15 19 21 26) (21, false) (
                        .force (.complete 9 26) (31, true) (
                          .force (.ban 4 5 9 15 27 31) (27, false) (
                            .force (.ban 2 5 9 19 22 31) (22, false) (
                              .force (.ban 0 5 20 31 26 34) (34, false) (
                                .force (.complete 13 15) (13, false) (
                                  .found ⟨7, ⟨#[20, 9, 15, 19, 31, 26, 0], rfl⟩⟩))))))))))))))
        (.force (.ban 2 6 0 20 18 34) (34, false) (
          .split 26
            (.force (.complete 0 15) (27, true) (
              .force (.ban 4 5 9 15 27 31) (31, false) (
                .force (.ban 0 4 13 19 20 27) (13, false) (
                  .force (.ban 3 4 15 18 24 27) (24, false) (
                    .force (.ban 2 4 15 19 22 27) (22, false) (
                      .force (.complete 0 9) (30, true) (
                        .force (.ban 3 5 9 18 23 30) (23, false) (
                          .force (.ban 2 5 9 19 21 30) (21, false) (
                            .force (.complete 0 16) (16, false) (
                              .force (.complete 0 17) (17, false) (
                                .cut (.complete 0 18))))))))))))
            (.force (.ban 4 5 9 15 26 30) (30, false) (
              .force (.ban 1 4 14 19 20 26) (14, false) (
                .force (.ban 3 4 15 18 23 26) (23, false) (
                  .force (.ban 2 4 15 19 21 26) (21, false) (
                    .force (.complete 0 9) (31, true) (
                      .force (.ban 4 5 9 15 27 31) (27, false) (
                        .force (.ban 3 5 9 18 24 31) (24, false) (
                          .force (.ban 2 5 9 19 22 31) (22, false) (
                            .force (.complete 0 16) (16, false) (
                              .force (.complete 0 17) (17, false) (
                                .cut (.complete 0 18))))))))))))))))

theorem checked18 : tree18.check ⟨1606145#35, 838868478#35⟩ = true := by
  decide +kernel

def tree19 : SearchTree :=
  .force (.complete 21 23) (23, false) (
    .force (.complete 21 25) (25, false) (
      .split 9
        (.split 20
          (.force (.complete 15 19) (15, false) (
            .force (.complete 18 19) (18, false) (
              .split 22
                (.force (.complete 13 19) (13, false) (
                  .force (.complete 16 19) (16, false) (
                    .split 30
                      (.split 31
                        (.split 32
                          (.split 33
                            (.force (.complete 0 8) (34, true) (
                              .found ⟨3, ⟨#[0, 19, 34, 21, 8], rfl⟩⟩))
                            (.split 34
                              (.found ⟨3, ⟨#[0, 19, 33, 21, 8], rfl⟩⟩)
                              (.found ⟨6, ⟨#[0, 33, 34, 19, 8, 21], rfl⟩⟩)))
                          (.force (.complete 32 33) (33, false) (
                            .force (.complete 32 34) (34, false) (
                              .found ⟨3, ⟨#[0, 19, 32, 21, 8], rfl⟩⟩))))
                        (.force (.complete 31 32) (32, false) (
                          .force (.complete 31 33) (33, false) (
                            .force (.complete 31 34) (34, false) (
                              .found ⟨5, ⟨#[19, 21, 31, 0, 8], rfl⟩⟩)))))
                      (.force (.complete 30 31) (31, false) (
                        .force (.complete 30 33) (33, false) (
                          .force (.complete 30 34) (34, false) (
                            .split 32
                              (.found ⟨3, ⟨#[0, 19, 30, 21, 8], rfl⟩⟩)
                              (.found ⟨6, ⟨#[8, 30, 32, 21, 0, 19], rfl⟩⟩))))))))
                (.force (.ban 1 5 8 19 22 32) (32, false) (
                  .force (.complete 22 31) (31, false) (
                    .split 13
                      (.force (.complete 22 34) (34, false) (
                        .split 30
                          (.force (.complete 0 8) (33, true) (
                            .force (.complete 8 22) (16, true) (
                              .found ⟨7, ⟨#[19, 0, 21, 22, 33, 8, 16], rfl⟩⟩)))
                          (.force (.complete 16 30) (16, false) (
                            .force (.complete 22 33) (33, false) (
                              .found ⟨6, ⟨#[19, 0, 22, 21, 30, 8], rfl⟩⟩)))))
                      (.force (.ban 0 6 0 22 13 33) (33, false) (
                        .force (.complete 0 13) (34, true) (
                          .force (.ban 0 6 0 22 16 34) (16, false) (
                            .force (.ban 0 4 13 19 30 34) (30, false) (
                              .found ⟨7, ⟨#[19, 0, 21, 22, 34, 8, 13], rfl⟩⟩)))))))))))
          (.force (.ban 1 5 8 19 20 30) (30, false) (
            .force (.complete 20 31) (31, false) (
              .split 15
                (.force (.complete 16 20) (16, false) (
                  .force (.complete 20 34) (34, false) (
                    .force (.complete 0 13) (13, false) (
                      .force (.complete 8 22) (22, false) (
                        .split 32
                          (.force (.complete 0 8) (33, true) (
                            .force (.complete 8 20) (18, true) (
                              .found ⟨7, ⟨#[19, 0, 20, 21, 33, 18, 8], rfl⟩⟩)))
                          (.force (.complete 18 32) (18, false) (
                            .force (.complete 20 33) (33, false) (
                              .found ⟨6, ⟨#[19, 0, 20, 21, 32, 8], rfl⟩⟩))))))))
                (.force (.ban 2 6 0 20 15 33) (33, false) (
                  .force (.complete 0 15) (34, true) (
                    .force (.ban 2 6 0 20 18 34) (18, false) (
                      .force (.ban 2 4 15 19 32 34) (32, false) (
                        .force (.complete 0 16) (16, false) (
                          .force (.complete 13 15) (13, false) (
                            .force (.complete 8 22) (22, false) (
                              .found ⟨7, ⟨#[19, 0, 20, 21, 34, 15, 8], rfl⟩⟩))))))))))))
        (.force (.ban 1 2 8 9 20 21) (20, false) (
          .force (.ban 2 5 9 19 21 30) (30, false) (
            .cut (.complete 8 9))))))

theorem checked19 : tree19.check ⟨2621697#35, 1023565054#35⟩ = true := by
  decide +kernel

def tree20 : SearchTree :=
  .force (.ban 1 6 0 21 17 34) (34, false) (
    .force (.complete 0 13) (13, false) (
      .force (.complete 0 15) (15, false) (
        .force (.complete 17 31) (31, false) (
          .split 9
            (.split 23
              (.force (.complete 17 18) (18, false) (
                .force (.complete 17 22) (22, false) (
                  .force (.complete 16 19) (16, false) (
                    .force (.complete 17 32) (32, false) (
                      .force (.complete 8 20) (20, false) (
                        .split 30
                          (.force (.complete 0 8) (33, true) (
                            .force (.complete 8 25) (25, false) (
                              .found ⟨6, ⟨#[21, 8, 17, 19, 33, 0], rfl⟩⟩)))
                          (.force (.complete 17 30) (25, true) (
                            .force (.ban 0 3 21 25 30 33) (33, false) (
                              .found ⟨7, ⟨#[21, 8, 17, 19, 30, 25, 0], rfl⟩⟩)))))))))
              (.force (.ban 3 5 8 17 23 30) (30, false) (
                .force (.ban 1 3 17 19 20 23) (20, false) (
                  .force (.ban 2 3 18 19 21 23) (18, false) (
                    .force (.complete 8 23) (32, true) (
                      .force (.ban 3 5 8 17 25 32) (25, false) (
                        .force (.ban 1 5 8 19 22 32) (22, false) (
                          .force (.ban 0 5 21 32 23 33) (33, false) (
                            .force (.complete 16 17) (16, false) (
                              .found ⟨7, ⟨#[21, 8, 17, 19, 32, 23, 0], rfl⟩⟩))))))))))
            (.force (.ban 1 2 8 9 17 18) (18, false) (
              .force (.ban 1 2 8 9 20 21) (20, false) (
                .force (.ban 2 5 9 19 21 30) (30, false) (
                  .cut (.complete 8 9)))))))))

theorem checked20 : tree20.check ⟨2752769#35, 1023433982#35⟩ = true := by
  decide +kernel

def tree21 : SearchTree :=
  .force (.ban 1 6 0 21 14 33) (33, false) (
    .force (.complete 14 31) (31, false) (
      .split 17
        (.force (.complete 21 23) (23, false) (
          .force (.complete 21 25) (25, false) (
            .force (.complete 0 16) (16, false) (
              .force (.complete 0 18) (18, false) (
                .split 9
                  (.split 26
                    (.force (.complete 14 15) (15, false) (
                      .force (.complete 14 22) (22, false) (
                        .force (.complete 13 19) (13, false) (
                          .force (.complete 14 32) (32, false) (
                            .force (.complete 8 20) (20, false) (
                              .split 30
                                (.force (.complete 0 8) (34, true) (
                                  .force (.complete 8 28) (28, false) (
                                    .found ⟨6, ⟨#[21, 8, 14, 19, 34, 0], rfl⟩⟩)))
                                (.force (.complete 14 30) (28, true) (
                                  .force (.ban 0 4 21 28 30 34) (34, false) (
                                    .found ⟨7, ⟨#[21, 8, 14, 19, 30, 28, 0], rfl⟩⟩)))))))))
                    (.force (.ban 4 5 8 14 26 30) (30, false) (
                      .force (.ban 1 4 14 19 20 26) (20, false) (
                        .force (.ban 2 4 15 19 21 26) (15, false) (
                          .force (.complete 8 26) (32, true) (
                            .force (.ban 4 5 8 14 28 32) (28, false) (
                              .force (.ban 1 5 8 19 22 32) (22, false) (
                                .force (.ban 0 5 21 32 26 34) (34, false) (
                                  .force (.complete 13 14) (13, false) (
                                    .found ⟨7, ⟨#[21, 8, 14, 19, 32, 26, 0], rfl⟩⟩))))))))))
                  (.force (.ban 1 2 8 9 14 15) (15, false) (
                    .force (.ban 1 2 8 9 20 21) (20, false) (
                      .force (.ban 2 5 9 19 21 30) (30, false) (
                        .cut (.complete 8 9))))))))))
        (.force (.ban 1 6 0 21 17 34) (34, false) (
          .split 9
            (.split 26
              (.force (.complete 0 14) (28, true) (
                .force (.ban 4 5 8 14 28 32) (32, false) (
                  .force (.ban 0 4 13 19 21 28) (13, false) (
                    .force (.ban 3 4 14 17 25 28) (25, false) (
                      .force (.ban 1 4 14 19 22 28) (22, false) (
                        .force (.complete 0 8) (30, true) (
                          .force (.ban 3 5 8 17 23 30) (23, false) (
                            .force (.ban 1 5 8 19 20 30) (20, false) (
                              .force (.complete 0 16) (16, false) (
                                .cut (.complete 0 17)))))))))))
              (.force (.ban 4 5 8 14 26 30) (30, false) (
                .force (.ban 3 4 14 17 23 26) (23, false) (
                  .force (.ban 1 4 14 19 20 26) (20, false) (
                    .force (.ban 2 4 15 19 21 26) (15, false) (
                      .force (.complete 0 8) (32, true) (
                        .force (.ban 4 5 8 14 28 32) (28, false) (
                          .force (.ban 3 5 8 17 25 32) (25, false) (
                            .force (.ban 1 5 8 19 22 32) (22, false) (
                              .force (.complete 0 16) (16, false) (
                                .cut (.complete 0 17))))))))))))
            (.force (.ban 1 2 8 9 14 15) (15, false) (
              .force (.ban 1 2 8 9 17 18) (18, false) (
                .force (.ban 1 2 8 9 20 21) (20, false) (
                  .force (.ban 2 5 9 19 21 30) (30, false) (
                    .force (.complete 0 8) (32, true) (
                      .force (.ban 4 5 8 14 28 32) (28, false) (
                        .force (.ban 3 5 8 17 25 32) (25, false) (
                          .force (.ban 1 5 8 19 22 32) (22, false) (
                            .force (.complete 0 14) (26, true) (
                              .force (.ban 3 4 14 17 23 26) (23, false) (
                                .force (.complete 0 16) (16, false) (
                                  .cut (.complete 0 17)))))))))))))))))

theorem checked21 : tree21.check ⟨2638081#35, 687873278#35⟩ = true := by
  decide +kernel

end SevenCoupon
