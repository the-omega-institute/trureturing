/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/SearchBranches/Part4
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Classification.support_type; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/SearchBranches/Part4.checked35
   digest: Checked subtrees of the support search. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Search

/-! Checked subtrees of the support search. -/

namespace SevenCoupon

set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

def tree35 : SearchTree :=
  .split 11
    (.split 26
      (.force (.complete 3 12) (12, false) (
        .force (.complete 3 14) (14, false) (
          .force (.complete 3 15) (15, false) (
            .force (.complete 3 33) (33, false) (
              .force (.complete 0 6) (6, false) (
                .split 8
                  (.split 9
                    (.split 29
                      (.split 20
                        (.split 21
                          (.split 23
                            (.force (.complete 3 19) (30, true) (
                              .found ⟨3, ⟨#[0, 19, 34, 30, 3], rfl⟩⟩))
                            (.force (.complete 23 30) (30, false) (
                              .found ⟨5, ⟨#[0, 34, 23, 19, 3], rfl⟩⟩)))
                          (.force (.complete 21 23) (23, false) (
                            .force (.complete 21 30) (30, false) (
                              .found ⟨3, ⟨#[0, 19, 34, 21, 3], rfl⟩⟩))))
                        (.force (.complete 20 23) (23, false) (
                          .force (.complete 20 30) (30, false) (
                            .split 21
                              (.found ⟨3, ⟨#[0, 19, 34, 20, 3], rfl⟩⟩)
                              (.found ⟨6, ⟨#[19, 20, 21, 0, 3, 34], rfl⟩⟩)))))
                      (.force (.complete 3 29) (30, true) (
                        .force (.ban 0 4 23 29 30 34) (23, false) (
                          .force (.complete 20 29) (20, false) (
                            .force (.complete 21 29) (21, false) (
                              .found ⟨6, ⟨#[0, 19, 29, 34, 30, 3], rfl⟩⟩))))))
                    (.force (.complete 3 9) (30, true) (
                      .force (.ban 2 5 9 19 21 30) (21, false) (
                        .force (.complete 9 19) (20, true) (
                          .force (.ban 2 6 0 20 9 29) (29, false) (
                            .force (.complete 9 23) (23, false) (
                              .found ⟨8, ⟨#[0, 19, 34, 30, 20, 9, 3], rfl⟩⟩)))))))
                  (.force (.complete 3 8) (30, true) (
                    .force (.ban 1 5 8 19 20 30) (20, false) (
                      .force (.complete 8 19) (21, true) (
                        .force (.ban 1 6 0 21 8 29) (29, false) (
                          .force (.ban 2 5 9 19 21 30) (9, false) (
                            .force (.complete 8 23) (23, false) (
                              .found ⟨8, ⟨#[0, 19, 34, 30, 21, 8, 3], rfl⟩⟩)))))))))))))
      (.force (.ban 0 3 0 3 26 29) (29, false) (
        .force (.ban 0 5 0 12 26 34) (12, false) (
          .force (.complete 23 26) (23, false) (
            .force (.complete 6 34) (6, false) (
              .split 30
                (.force (.complete 3 8) (8, false) (
                  .force (.complete 3 9) (9, false) (
                    .split 14
                      (.force (.complete 21 26) (21, false) (
                        .split 15
                          (.force (.complete 20 26) (20, false) (
                            .split 33
                              (.found ⟨3, ⟨#[0, 19, 34, 26, 3], rfl⟩⟩)
                              (.found ⟨6, ⟨#[0, 19, 33, 34, 26, 3], rfl⟩⟩)))
                          (.force (.complete 15 19) (20, true) (
                            .force (.ban 2 6 0 20 15 33) (33, false) (
                              .found ⟨8, ⟨#[0, 19, 34, 26, 20, 15, 3], rfl⟩⟩)))))
                      (.force (.ban 1 4 14 19 20 26) (20, false) (
                        .force (.complete 14 19) (21, true) (
                          .force (.ban 1 6 0 21 14 33) (33, false) (
                            .force (.ban 2 4 15 19 21 26) (15, false) (
                              .found ⟨8, ⟨#[0, 19, 34, 26, 21, 14, 3], rfl⟩⟩))))))))
                (.force (.ban 0 3 0 3 30 33) (33, false) (
                  .split 8
                    (.force (.complete 15 30) (15, false) (
                      .force (.complete 20 26) (20, false) (
                        .force (.complete 9 19) (9, false) (
                          .force (.complete 14 30) (14, false) (
                            .force (.complete 21 26) (21, false) (
                              .found ⟨6, ⟨#[3, 26, 30, 34, 19, 0], rfl⟩⟩))))))
                    (.force (.ban 1 5 3 15 8 19) (15, false) (
                      .force (.ban 2 4 3 8 21 26) (21, false) (
                        .force (.ban 4 5 8 14 26 30) (14, false) (
                          .force (.ban 1 5 8 19 20 30) (20, false) (
                            .cut (.complete 8 19))))))))))))))
    (.force (.ban 0 3 0 3 11 15) (15, false) (
      .force (.ban 1 5 0 11 8 19) (8, false) (
        .force (.complete 0 11) (29, true) (
          .force (.ban 0 3 0 3 26 29) (26, false) (
            .force (.ban 3 5 3 12 29 34) (12, false) (
              .force (.ban 5 6 11 21 19 29) (21, false) (
                .force (.complete 3 14) (14, false) (
                  .force (.complete 3 33) (33, false) (
                    .force (.complete 0 6) (6, false) (
                      .force (.complete 9 29) (9, false) (
                        .force (.complete 11 19) (20, true) (
                          .force (.ban 1 5 0 11 20 30) (30, false) (
                            .force (.complete 11 23) (23, false) (
                              .found ⟨7, ⟨#[0, 19, 29, 34, 20, 11, 3], rfl⟩⟩))))))))))))))

theorem checked35 : tree35.check ⟨17180393481#35, 6900098230#35⟩ = true := by
  decide +kernel

def tree36 : SearchTree :=
  .force (.ban 0 3 0 3 10 14) (14, false) (
    .force (.ban 2 5 0 10 9 19) (9, false) (
      .force (.complete 0 10) (29, true) (
        .force (.ban 0 3 0 3 26 29) (26, false) (
          .force (.ban 3 5 3 12 29 34) (12, false) (
            .force (.ban 5 6 10 20 19 29) (20, false) (
              .force (.complete 3 15) (15, false) (
                .force (.complete 3 33) (33, false) (
                  .force (.complete 0 6) (6, false) (
                    .force (.complete 10 19) (21, true) (
                      .force (.ban 1 6 0 21 8 29) (8, false) (
                        .force (.ban 1 6 0 21 10 30) (30, false) (
                          .force (.ban 5 6 11 21 19 29) (11, false) (
                            .force (.complete 10 23) (23, false) (
                              .found ⟨7, ⟨#[0, 19, 29, 34, 21, 10, 3], rfl⟩⟩))))))))))))))

theorem checked36 : tree36.check ⟨17180394505#35, 6900097206#35⟩ = true := by
  decide +kernel

def tree37 : SearchTree :=
  .force (.ban 0 3 0 3 5 9) (9, false) (
    .force (.ban 1 4 0 5 14 19) (14, false) (
      .force (.complete 0 5) (33, true) (
        .force (.ban 0 3 0 3 30 33) (30, false) (
          .force (.ban 3 4 3 6 33 34) (6, false) (
            .force (.ban 4 6 5 21 19 33) (21, false) (
              .force (.complete 3 8) (8, false) (
                .force (.complete 5 11) (11, false) (
                  .force (.complete 5 19) (20, true) (
                    .force (.ban 1 4 0 5 20 26) (26, false) (
                      .force (.ban 2 6 0 20 15 33) (15, false) (
                        .force (.complete 3 12) (12, false) (
                          .force (.complete 10 19) (10, false) (
                            .force (.complete 3 29) (29, false) (
                              .force (.complete 5 23) (23, false) (
                                .found ⟨7, ⟨#[0, 19, 33, 34, 20, 5, 3], rfl⟩⟩)))))))))))))))

theorem checked37 : tree37.check ⟨17180393513#35, 6900097174#35⟩ = true := by
  decide +kernel

def tree38 : SearchTree :=
  .force (.ban 0 3 0 3 4 8) (8, false) (
    .force (.ban 2 4 0 4 15 19) (15, false) (
      .force (.complete 0 4) (33, true) (
        .force (.ban 0 3 0 3 30 33) (30, false) (
          .force (.ban 3 4 3 6 33 34) (6, false) (
            .force (.ban 4 6 4 20 19 33) (20, false) (
              .force (.complete 3 9) (9, false) (
                .force (.complete 4 10) (10, false) (
                  .force (.complete 4 19) (21, true) (
                    .force (.ban 1 6 0 21 4 26) (26, false) (
                      .force (.ban 1 6 0 21 14 33) (14, false) (
                        .force (.ban 4 6 5 21 19 33) (5, false) (
                          .force (.complete 3 12) (12, false) (
                            .force (.complete 11 19) (11, false) (
                              .force (.complete 3 29) (29, false) (
                                .force (.complete 4 23) (23, false) (
                                  .found ⟨7, ⟨#[0, 19, 33, 34, 21, 4, 3], rfl⟩⟩))))))))))))))))

theorem checked38 : tree38.check ⟨17180393497#35, 6900097158#35⟩ = true := by
  decide +kernel

def tree39 : SearchTree :=
  .force (.complete 2 11) (11, false) (
    .force (.complete 2 13) (13, false) (
      .force (.complete 2 15) (15, false) (
        .force (.complete 2 30) (30, false) (
          .force (.complete 2 33) (33, false) (
            .force (.complete 0 5) (5, false) (
              .split 3
                (.force (.complete 16 34) (16, false) (
                  .force (.complete 26 34) (26, false) (
                    .split 7
                      (.split 9
                        (.split 29
                          (.split 20
                            (.split 22
                              (.split 24
                                (.force (.complete 2 19) (31, true) (
                                  .found ⟨3, ⟨#[0, 19, 34, 31, 2], rfl⟩⟩))
                                (.force (.complete 24 31) (31, false) (
                                  .found ⟨5, ⟨#[0, 34, 24, 19, 2], rfl⟩⟩)))
                              (.force (.complete 22 24) (24, false) (
                                .force (.complete 22 31) (31, false) (
                                  .found ⟨3, ⟨#[0, 19, 34, 22, 2], rfl⟩⟩))))
                            (.force (.complete 20 24) (24, false) (
                              .force (.complete 20 31) (31, false) (
                                .split 22
                                  (.found ⟨3, ⟨#[0, 19, 34, 20, 2], rfl⟩⟩)
                                  (.found ⟨6, ⟨#[19, 20, 22, 0, 2, 34], rfl⟩⟩)))))
                          (.force (.complete 2 29) (31, true) (
                            .force (.ban 1 4 24 29 31 34) (24, false) (
                              .force (.complete 20 29) (20, false) (
                                .force (.complete 22 29) (22, false) (
                                  .found ⟨6, ⟨#[0, 19, 29, 34, 31, 2], rfl⟩⟩))))))
                        (.force (.complete 2 9) (31, true) (
                          .force (.ban 2 5 9 19 22 31) (22, false) (
                            .force (.complete 9 19) (20, true) (
                              .force (.ban 2 6 0 20 9 29) (29, false) (
                                .force (.complete 9 24) (24, false) (
                                  .found ⟨8, ⟨#[0, 19, 34, 31, 20, 9, 2], rfl⟩⟩)))))))
                      (.force (.complete 2 7) (31, true) (
                        .force (.ban 0 5 7 19 20 31) (20, false) (
                          .force (.complete 7 19) (22, true) (
                            .force (.ban 0 6 0 22 7 29) (29, false) (
                              .force (.ban 2 5 9 19 22 31) (9, false) (
                                .force (.complete 7 24) (24, false) (
                                  .found ⟨8, ⟨#[0, 19, 34, 31, 22, 7, 2], rfl⟩⟩))))))))))
                (.force (.ban 0 3 0 3 16 19) (16, false) (
                  .force (.ban 3 6 3 22 19 34) (22, false) (
                    .force (.complete 3 9) (9, false) (
                      .force (.complete 3 24) (24, false) (
                        .force (.complete 3 29) (29, false) (
                          .force (.complete 7 19) (7, false) (
                            .split 20
                              (.force (.complete 2 19) (31, true) (
                                .force (.complete 3 19) (26, true) (
                                  .found ⟨7, ⟨#[34, 0, 2, 3, 19, 31, 26], rfl⟩⟩)))
                              (.force (.complete 20 26) (26, false) (
                                .force (.complete 3 31) (31, false) (
                                  .found ⟨6, ⟨#[34, 2, 3, 0, 20, 19], rfl⟩⟩))))))))))))))))

theorem checked39 : tree39.check ⟨17180393477#35, 4742075730#35⟩ = true := by
  decide +kernel

def tree40 : SearchTree :=
  .force (.ban 1 3 0 2 27 29) (29, false) (
    .force (.ban 1 5 0 11 27 34) (11, false) (
      .force (.complete 24 27) (24, false) (
        .split 31
          (.force (.complete 2 5) (5, false) (
            .force (.complete 2 7) (7, false) (
              .force (.complete 2 9) (9, false) (
                .force (.complete 2 26) (26, false) (
                  .split 3
                    (.force (.complete 16 34) (16, false) (
                      .force (.complete 30 34) (30, false) (
                        .split 13
                          (.force (.complete 22 27) (22, false) (
                            .split 15
                              (.force (.complete 20 27) (20, false) (
                                .split 33
                                  (.found ⟨3, ⟨#[0, 19, 34, 27, 2], rfl⟩⟩)
                                  (.found ⟨6, ⟨#[0, 19, 33, 34, 27, 2], rfl⟩⟩)))
                              (.force (.complete 15 19) (20, true) (
                                .force (.ban 2 6 0 20 15 33) (33, false) (
                                  .found ⟨8, ⟨#[0, 19, 34, 27, 20, 15, 2], rfl⟩⟩)))))
                          (.force (.ban 0 4 13 19 20 27) (20, false) (
                            .force (.complete 13 19) (22, true) (
                              .force (.ban 0 6 0 22 13 33) (33, false) (
                                .force (.ban 2 4 15 19 22 27) (15, false) (
                                  .found ⟨8, ⟨#[0, 19, 34, 27, 22, 13, 2], rfl⟩⟩))))))))
                    (.force (.ban 0 3 0 3 16 19) (16, false) (
                      .force (.ban 1 5 3 15 27 34) (15, false) (
                        .force (.ban 3 6 3 22 19 34) (22, false) (
                          .force (.complete 3 33) (33, false) (
                            .force (.complete 13 19) (13, false) (
                              .force (.complete 3 27) (30, true) (
                                .force (.ban 0 4 20 27 30 34) (20, false) (
                                  .found ⟨7, ⟨#[34, 0, 2, 3, 19, 27, 30], rfl⟩⟩)))))))))))))
          (.force (.ban 1 3 0 2 31 33) (33, false) (
            .force (.ban 1 4 0 5 31 34) (5, false) (
              .force (.complete 0 16) (16, false) (
                .split 3
                  (.force (.complete 26 34) (26, false) (
                    .force (.complete 30 34) (30, false) (
                      .split 7
                        (.force (.complete 15 31) (15, false) (
                          .force (.complete 20 27) (20, false) (
                            .force (.complete 9 19) (9, false) (
                              .force (.complete 13 31) (13, false) (
                                .force (.complete 22 27) (22, false) (
                                  .found ⟨6, ⟨#[2, 27, 31, 34, 19, 0], rfl⟩⟩))))))
                        (.force (.ban 0 5 2 15 7 19) (15, false) (
                          .force (.ban 2 4 2 7 22 27) (22, false) (
                            .force (.ban 4 5 7 13 27 31) (13, false) (
                              .force (.ban 0 5 7 19 20 31) (20, false) (
                                .cut (.complete 7 19)))))))))
                  (.force (.ban 0 1 2 3 26 27) (26, false) (
                    .force (.ban 0 1 2 3 30 31) (30, false) (
                      .force (.ban 1 4 3 9 31 34) (9, false) (
                        .force (.ban 1 5 3 15 27 34) (15, false) (
                          .force (.ban 3 6 3 22 19 34) (22, false) (
                            .force (.complete 3 19) (20, true) (
                              .force (.ban 0 5 7 19 20 31) (7, false) (
                                .force (.ban 0 4 13 19 20 27) (13, false) (
                                  .cut (.complete 3 27)))))))))))))))))

theorem checked40 : tree40.check ⟨17314611205#35, 4607858002#35⟩ = true := by
  decide +kernel

def tree41 : SearchTree :=
  .force (.ban 0 5 0 12 2 15) (15, false) (
    .force (.ban 0 5 0 12 7 19) (7, false) (
      .force (.ban 0 5 0 12 26 34) (26, false) (
        .force (.complete 0 12) (29, true) (
          .force (.ban 1 3 0 2 27 29) (27, false) (
            .force (.ban 3 5 2 11 29 34) (11, false) (
              .force (.ban 3 5 3 12 29 34) (3, false) (
                .force (.ban 5 6 12 22 19 29) (22, false) (
                  .force (.complete 2 13) (13, false) (
                    .force (.complete 2 30) (30, false) (
                      .force (.complete 2 33) (33, false) (
                        .force (.complete 0 5) (5, false) (
                          .force (.complete 9 29) (9, false) (
                            .force (.complete 12 19) (20, true) (
                              .force (.ban 0 5 0 12 20 31) (31, false) (
                                .force (.complete 16 19) (16, false) (
                                  .force (.complete 12 24) (24, false) (
                                    .found ⟨7, ⟨#[0, 19, 29, 34, 20, 12, 2], rfl⟩⟩)))))))))))))))))

theorem checked41 : tree41.check ⟨17180397573#35, 4607853906#35⟩ = true := by
  decide +kernel

def tree42 : SearchTree :=
  .force (.ban 1 3 0 2 10 13) (13, false) (
    .force (.ban 2 5 0 10 9 19) (9, false) (
      .force (.complete 0 10) (29, true) (
        .force (.ban 1 3 0 2 27 29) (27, false) (
          .force (.ban 3 5 2 11 29 34) (11, false) (
            .force (.ban 5 6 10 20 19 29) (20, false) (
              .force (.complete 2 15) (15, false) (
                .force (.complete 2 30) (30, false) (
                  .force (.complete 2 33) (33, false) (
                    .force (.complete 0 5) (5, false) (
                      .force (.complete 10 16) (16, false) (
                        .force (.complete 10 19) (22, true) (
                          .force (.ban 0 6 0 22 7 29) (7, false) (
                            .force (.ban 0 6 0 22 10 31) (31, false) (
                              .force (.ban 3 6 3 22 19 34) (3, false) (
                                .force (.ban 5 6 12 22 19 29) (12, false) (
                                  .force (.complete 10 24) (24, false) (
                                    .force (.complete 26 29) (26, false) (
                                      .found ⟨7, ⟨#[0, 19, 29, 34, 22, 10, 2], rfl⟩⟩))))))))))))))))))

theorem checked42 : tree42.check ⟨17180394501#35, 4607852882#35⟩ = true := by
  decide +kernel

def tree43 : SearchTree :=
  .force (.ban 0 4 0 6 2 9) (9, false) (
    .force (.ban 0 4 0 6 13 19) (13, false) (
      .force (.ban 0 4 0 6 30 34) (30, false) (
        .force (.complete 0 6) (33, true) (
          .force (.ban 1 3 0 2 31 33) (31, false) (
            .force (.ban 3 4 2 5 33 34) (5, false) (
              .force (.ban 3 4 3 6 33 34) (3, false) (
                .force (.ban 4 6 6 22 19 33) (22, false) (
                  .force (.complete 2 7) (7, false) (
                    .force (.complete 6 12) (12, false) (
                      .force (.complete 6 27) (27, false) (
                        .force (.complete 2 11) (11, false) (
                          .force (.complete 2 15) (15, false) (
                            .force (.complete 10 19) (10, false) (
                              .force (.complete 2 26) (26, false) (
                                .force (.complete 2 29) (29, false) (
                                  .force (.complete 6 19) (20, true) (
                                    .force (.complete 16 19) (16, false) (
                                      .force (.complete 6 24) (24, false) (
                                        .found ⟨7, ⟨#[0, 19, 33, 34, 20, 6, 2], rfl⟩⟩)))))))))))))))))))

theorem checked43 : tree43.check ⟨17180393541#35, 4607852818#35⟩ = true := by
  decide +kernel

def tree44 : SearchTree :=
  .force (.ban 1 3 0 2 4 7) (7, false) (
    .force (.ban 2 4 0 4 15 19) (15, false) (
      .force (.complete 0 4) (33, true) (
        .force (.ban 1 3 0 2 31 33) (31, false) (
          .force (.ban 3 4 2 5 33 34) (5, false) (
            .force (.ban 4 6 4 20 19 33) (20, false) (
              .force (.complete 2 9) (9, false) (
                .force (.complete 4 10) (10, false) (
                  .force (.complete 4 16) (16, false) (
                    .force (.complete 4 19) (22, true) (
                      .force (.ban 0 6 0 22 4 27) (27, false) (
                        .force (.ban 0 6 0 22 13 33) (13, false) (
                          .force (.ban 3 6 3 22 19 34) (3, false) (
                            .force (.ban 4 6 6 22 19 33) (6, false) (
                              .force (.complete 2 11) (11, false) (
                                .force (.complete 4 26) (26, false) (
                                  .force (.complete 12 22) (12, false) (
                                    .force (.complete 2 29) (29, false) (
                                      .force (.complete 4 24) (24, false) (
                                        .force (.complete 30 33) (30, false) (
                                          .found ⟨7, ⟨#[0, 19, 33, 34, 22, 4, 2], rfl⟩⟩))))))))))))))))))))

theorem checked44 : tree44.check ⟨17180393493#35, 4607852802#35⟩ = true := by
  decide +kernel

def tree45 : SearchTree :=
  .force (.complete 1 10) (10, false) (
    .force (.complete 1 13) (13, false) (
      .force (.complete 1 14) (14, false) (
        .force (.complete 1 30) (30, false) (
          .force (.complete 1 31) (31, false) (
            .force (.complete 1 33) (33, false) (
              .force (.complete 0 4) (4, false) (
                .split 2
                  (.force (.complete 17 34) (17, false) (
                    .force (.complete 27 34) (27, false) (
                      .split 3
                        (.force (.complete 16 34) (16, false) (
                          .force (.complete 26 34) (26, false) (
                            .split 7
                              (.split 8
                                (.split 29
                                  (.split 21
                                    (.split 22
                                      (.split 25
                                        (.force (.complete 1 19) (32, true) (
                                          .found ⟨3, ⟨#[0, 19, 34, 32, 1], rfl⟩⟩))
                                        (.force (.complete 25 32) (32, false) (
                                          .found ⟨5, ⟨#[0, 34, 25, 19, 1], rfl⟩⟩)))
                                      (.force (.complete 22 25) (25, false) (
                                        .force (.complete 22 32) (32, false) (
                                          .found ⟨3, ⟨#[0, 19, 34, 22, 1], rfl⟩⟩))))
                                    (.force (.complete 21 25) (25, false) (
                                      .force (.complete 21 32) (32, false) (
                                        .split 22
                                          (.found ⟨3, ⟨#[0, 19, 34, 21, 1], rfl⟩⟩)
                                          (.found ⟨6, ⟨#[19, 21, 22, 0, 1, 34], rfl⟩⟩)))))
                                  (.force (.complete 1 29) (32, true) (
                                    .force (.ban 2 4 25 29 32 34) (25, false) (
                                      .force (.complete 21 29) (21, false) (
                                        .force (.complete 22 29) (22, false) (
                                          .found ⟨6, ⟨#[0, 19, 29, 34, 32, 1], rfl⟩⟩))))))
                                (.force (.complete 1 8) (32, true) (
                                  .force (.ban 1 5 8 19 22 32) (22, false) (
                                    .force (.complete 8 19) (21, true) (
                                      .force (.ban 1 6 0 21 8 29) (29, false) (
                                        .force (.complete 8 25) (25, false) (
                                          .found ⟨8, ⟨#[0, 19, 34, 32, 21, 8, 1], rfl⟩⟩)))))))
                              (.force (.complete 1 7) (32, true) (
                                .force (.ban 0 5 7 19 21 32) (21, false) (
                                  .force (.complete 7 19) (22, true) (
                                    .force (.ban 0 6 0 22 7 29) (29, false) (
                                      .force (.ban 1 5 8 19 22 32) (8, false) (
                                        .force (.complete 7 25) (25, false) (
                                          .found ⟨8, ⟨#[0, 19, 34, 32, 22, 7, 1], rfl⟩⟩))))))))))
                        (.force (.ban 0 3 0 3 16 19) (16, false) (
                          .force (.ban 3 6 3 22 19 34) (22, false) (
                            .force (.complete 3 8) (8, false) (
                              .force (.complete 3 25) (25, false) (
                                .force (.complete 3 29) (29, false) (
                                  .force (.complete 7 19) (7, false) (
                                    .split 21
                                      (.force (.complete 1 19) (32, true) (
                                        .force (.complete 3 19) (26, true) (
                                          .found ⟨7, ⟨#[34, 0, 1, 3, 19, 32, 26], rfl⟩⟩)))
                                      (.force (.complete 21 26) (26, false) (
                                        .force (.complete 3 32) (32, false) (
                                          .found ⟨6, ⟨#[34, 1, 3, 0, 21, 19], rfl⟩⟩)))))))))))))
                  (.force (.ban 1 3 0 2 17 19) (17, false) (
                    .force (.ban 3 6 2 21 19 34) (21, false) (
                      .force (.complete 2 7) (7, false) (
                        .force (.complete 2 25) (25, false) (
                          .force (.complete 2 26) (26, false) (
                            .force (.complete 2 29) (29, false) (
                              .force (.complete 0 16) (16, false) (
                                .force (.complete 3 19) (3, false) (
                                  .force (.complete 8 19) (8, false) (
                                    .split 22
                                      (.force (.complete 1 19) (32, true) (
                                        .force (.complete 2 19) (27, true) (
                                          .found ⟨7, ⟨#[34, 0, 1, 2, 19, 32, 27], rfl⟩⟩)))
                                      (.force (.complete 22 27) (27, false) (
                                        .force (.complete 2 32) (32, false) (
                                          .found ⟨6, ⟨#[34, 1, 2, 0, 22, 19], rfl⟩⟩))))))))))))))))))))

theorem checked45 : tree45.check ⟨17180393475#35, 294951520#35⟩ = true := by
  decide +kernel

def tree46 : SearchTree :=
  .force (.ban 2 3 0 1 28 29) (29, false) (
    .force (.ban 2 5 0 10 28 34) (10, false) (
      .force (.complete 25 28) (25, false) (
        .split 32
          (.force (.complete 1 4) (4, false) (
            .force (.complete 1 7) (7, false) (
              .force (.complete 1 8) (8, false) (
                .force (.complete 1 26) (26, false) (
                  .force (.complete 1 27) (27, false) (
                    .split 2
                      (.force (.complete 17 34) (17, false) (
                        .force (.complete 31 34) (31, false) (
                          .split 3
                            (.force (.complete 16 34) (16, false) (
                              .force (.complete 30 34) (30, false) (
                                .split 13
                                  (.force (.complete 22 28) (22, false) (
                                    .split 14
                                      (.force (.complete 21 28) (21, false) (
                                        .split 33
                                          (.found ⟨3, ⟨#[0, 19, 34, 28, 1], rfl⟩⟩)
                                          (.found ⟨6, ⟨#[0, 19, 33, 34, 28, 1], rfl⟩⟩)))
                                      (.force (.complete 14 19) (21, true) (
                                        .force (.ban 1 6 0 21 14 33) (33, false) (
                                          .found ⟨8, ⟨#[0, 19, 34, 28, 21, 14, 1], rfl⟩⟩)))))
                                  (.force (.ban 0 4 13 19 21 28) (21, false) (
                                    .force (.complete 13 19) (22, true) (
                                      .force (.ban 0 6 0 22 13 33) (33, false) (
                                        .force (.ban 1 4 14 19 22 28) (14, false) (
                                          .found ⟨8, ⟨#[0, 19, 34, 28, 22, 13, 1], rfl⟩⟩))))))))
                            (.force (.ban 0 3 0 3 16 19) (16, false) (
                              .force (.ban 2 5 3 14 28 34) (14, false) (
                                .force (.ban 3 6 3 22 19 34) (22, false) (
                                  .force (.complete 3 33) (33, false) (
                                    .force (.complete 13 19) (13, false) (
                                      .force (.complete 3 28) (30, true) (
                                        .force (.ban 0 4 21 28 30 34) (21, false) (
                                          .found ⟨7, ⟨#[34, 0, 1, 3, 19, 28, 30], rfl⟩⟩)))))))))))
                      (.force (.ban 1 3 0 2 17 19) (17, false) (
                        .force (.ban 2 5 2 13 28 34) (13, false) (
                          .force (.ban 3 6 2 21 19 34) (21, false) (
                            .force (.complete 2 30) (30, false) (
                              .force (.complete 2 33) (33, false) (
                                .force (.complete 0 16) (16, false) (
                                  .force (.complete 3 19) (3, false) (
                                    .force (.complete 14 19) (14, false) (
                                      .force (.complete 2 28) (31, true) (
                                        .force (.ban 1 4 22 28 31 34) (22, false) (
                                          .found ⟨7, ⟨#[34, 0, 1, 2, 19, 28, 31], rfl⟩⟩)))))))))))))))))
          (.force (.ban 2 3 0 1 32 33) (33, false) (
            .force (.ban 2 4 0 4 32 34) (4, false) (
              .force (.complete 0 16) (16, false) (
                .force (.complete 0 17) (17, false) (
                  .split 2
                    (.force (.complete 27 34) (27, false) (
                      .force (.complete 31 34) (31, false) (
                        .split 3
                          (.force (.complete 26 34) (26, false) (
                            .force (.complete 30 34) (30, false) (
                              .split 7
                                (.force (.complete 14 32) (14, false) (
                                  .force (.complete 21 28) (21, false) (
                                    .force (.complete 8 19) (8, false) (
                                      .force (.complete 13 32) (13, false) (
                                        .force (.complete 22 28) (22, false) (
                                          .found ⟨6, ⟨#[1, 28, 32, 34, 19, 0], rfl⟩⟩))))))
                                (.force (.ban 0 5 1 14 7 19) (14, false) (
                                  .force (.ban 1 4 1 7 22 28) (22, false) (
                                    .force (.ban 4 5 7 13 28 32) (13, false) (
                                      .force (.ban 0 5 7 19 21 32) (21, false) (
                                        .cut (.complete 7 19)))))))))
                          (.force (.ban 0 2 1 3 26 28) (26, false) (
                            .force (.ban 0 2 1 3 30 32) (30, false) (
                              .force (.ban 2 4 3 8 32 34) (8, false) (
                                .force (.ban 2 5 3 14 28 34) (14, false) (
                                  .force (.ban 3 6 3 22 19 34) (22, false) (
                                    .force (.complete 3 19) (21, true) (
                                      .force (.ban 0 5 7 19 21 32) (7, false) (
                                        .force (.ban 0 4 13 19 21 28) (13, false) (
                                          .cut (.complete 3 28)))))))))))))
                    (.force (.ban 1 2 1 2 27 28) (27, false) (
                      .force (.ban 1 2 1 2 31 32) (31, false) (
                        .force (.ban 2 4 2 7 32 34) (7, false) (
                          .force (.ban 2 5 2 13 28 34) (13, false) (
                            .force (.ban 3 6 2 21 19 34) (21, false) (
                              .force (.complete 2 19) (22, true) (
                                .force (.ban 3 6 3 22 19 34) (3, false) (
                                  .force (.ban 1 5 8 19 22 32) (8, false) (
                                    .force (.ban 1 4 14 19 22 28) (14, false) (
                                      .force (.complete 2 26) (26, false) (
                                        .cut (.complete 2 28))))))))))))))))))))

theorem checked46 : tree46.check ⟨17448828931#35, 26516064#35⟩ = true := by
  decide +kernel

def tree47 : SearchTree :=
  .force (.ban 0 5 0 12 1 14) (14, false) (
    .force (.ban 0 5 0 12 7 19) (7, false) (
      .force (.ban 0 5 0 12 26 34) (26, false) (
        .force (.complete 0 12) (29, true) (
          .force (.ban 2 3 0 1 28 29) (28, false) (
            .force (.ban 3 5 1 10 29 34) (10, false) (
              .force (.ban 3 5 3 12 29 34) (3, false) (
                .force (.ban 5 6 12 22 19 29) (22, false) (
                  .force (.complete 1 13) (13, false) (
                    .force (.complete 1 30) (30, false) (
                      .force (.complete 1 31) (31, false) (
                        .force (.complete 1 33) (33, false) (
                          .force (.complete 0 4) (4, false) (
                            .force (.complete 8 29) (8, false) (
                              .force (.complete 12 17) (17, false) (
                                .force (.complete 12 19) (21, true) (
                                  .force (.ban 0 5 0 12 21 32) (32, false) (
                                    .force (.ban 3 6 2 21 19 34) (2, false) (
                                      .force (.complete 16 19) (16, false) (
                                        .force (.complete 12 25) (25, false) (
                                          .force (.complete 27 29) (27, false) (
                                            .found ⟨7, ⟨#[0, 19, 29, 34, 21, 12, 1], rfl⟩⟩)))))))))))))))))))))

theorem checked47 : tree47.check ⟨17180397571#35, 26511968#35⟩ = true := by
  decide +kernel

def tree48 : SearchTree :=
  .force (.ban 1 5 0 11 1 13) (13, false) (
    .force (.ban 1 5 0 11 8 19) (8, false) (
      .force (.ban 1 5 0 11 27 34) (27, false) (
        .force (.complete 0 11) (29, true) (
          .force (.ban 2 3 0 1 28 29) (28, false) (
            .force (.ban 3 5 1 10 29 34) (10, false) (
              .force (.ban 3 5 2 11 29 34) (2, false) (
                .force (.ban 5 6 11 21 19 29) (21, false) (
                  .force (.complete 1 14) (14, false) (
                    .force (.complete 1 30) (30, false) (
                      .force (.complete 1 31) (31, false) (
                        .force (.complete 1 33) (33, false) (
                          .force (.complete 0 4) (4, false) (
                            .force (.complete 11 16) (16, false) (
                              .force (.complete 11 19) (22, true) (
                                .force (.ban 0 6 0 22 7 29) (7, false) (
                                  .force (.ban 0 6 0 22 11 32) (32, false) (
                                    .force (.ban 3 6 3 22 19 34) (3, false) (
                                      .force (.ban 5 6 12 22 19 29) (12, false) (
                                        .force (.complete 17 19) (17, false) (
                                          .force (.complete 11 25) (25, false) (
                                            .force (.complete 26 29) (26, false) (
                                              .found ⟨7, ⟨#[0, 19, 29, 34, 22, 11, 1], rfl⟩⟩))))))))))))))))))))))

theorem checked48 : tree48.check ⟨17180395523#35, 26509920#35⟩ = true := by
  decide +kernel

def tree49 : SearchTree :=
  .force (.ban 0 4 0 6 1 8) (8, false) (
    .force (.ban 0 4 0 6 13 19) (13, false) (
      .force (.ban 0 4 0 6 30 34) (30, false) (
        .force (.complete 0 6) (33, true) (
          .force (.ban 2 3 0 1 32 33) (32, false) (
            .force (.ban 3 4 1 4 33 34) (4, false) (
              .force (.ban 3 4 3 6 33 34) (3, false) (
                .force (.ban 4 6 6 22 19 33) (22, false) (
                  .force (.complete 1 7) (7, false) (
                    .force (.complete 6 12) (12, false) (
                      .force (.complete 6 17) (17, false) (
                        .force (.complete 6 27) (27, false) (
                          .force (.complete 6 28) (28, false) (
                            .force (.complete 1 10) (10, false) (
                              .force (.complete 1 14) (14, false) (
                                .force (.complete 16 19) (16, false) (
                                  .force (.complete 25 33) (25, false) (
                                    .force (.complete 1 19) (21, true) (
                                      .force (.ban 3 6 2 21 19 34) (2, false) (
                                        .force (.complete 11 21) (11, false) (
                                          .force (.complete 1 26) (26, false) (
                                            .force (.complete 1 29) (29, false) (
                                              .force (.complete 31 33) (31, false) (
                                                .found ⟨7, ⟨#[0, 19, 33, 34, 21, 6, 1], rfl⟩⟩)))))))))))))))))))))))

theorem checked49 : tree49.check ⟨17180393539#35, 26509856#35⟩ = true := by
  decide +kernel

def tree50 : SearchTree :=
  .force (.ban 1 4 0 5 1 7) (7, false) (
    .force (.ban 1 4 0 5 14 19) (14, false) (
      .force (.ban 1 4 0 5 31 34) (31, false) (
        .force (.complete 0 5) (33, true) (
          .force (.ban 2 3 0 1 32 33) (32, false) (
            .force (.ban 3 4 1 4 33 34) (4, false) (
              .force (.ban 3 4 2 5 33 34) (2, false) (
                .force (.ban 4 6 5 21 19 33) (21, false) (
                  .force (.complete 1 8) (8, false) (
                    .force (.complete 5 11) (11, false) (
                      .force (.complete 5 16) (16, false) (
                        .force (.complete 5 26) (26, false) (
                          .force (.complete 5 28) (28, false) (
                            .force (.complete 1 10) (10, false) (
                              .force (.complete 1 13) (13, false) (
                                .force (.complete 17 19) (17, false) (
                                  .force (.complete 25 33) (25, false) (
                                    .force (.complete 1 19) (22, true) (
                                      .force (.ban 3 6 3 22 19 34) (3, false) (
                                        .force (.ban 4 6 6 22 19 33) (6, false) (
                                          .force (.complete 12 22) (12, false) (
                                            .force (.complete 1 27) (27, false) (
                                              .force (.complete 1 29) (29, false) (
                                                .force (.complete 30 33) (30, false) (
                                                  .found ⟨7, ⟨#[0, 19, 33, 34, 22, 5, 1], rfl⟩⟩))))))))))))))))))))))))

theorem checked50 : tree50.check ⟨17180393507#35, 26509824#35⟩ = true := by
  decide +kernel

end SevenCoupon
