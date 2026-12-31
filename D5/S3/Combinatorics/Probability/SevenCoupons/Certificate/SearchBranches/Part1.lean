/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/SearchBranches/Part1
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Classification.support_type; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/SearchBranches/Part1.checked0
   digest: Checked subtrees of the support search. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Search

/-! Checked subtrees of the support search. -/

namespace SevenCoupon

set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

def tree0 : SearchTree :=
  .split 25
    (.split 26
      (.split 27
        (.split 28
          (.split 30
            (.split 31
              (.split 32
                (.split 29
                  (.split 33
                    (.force (.complete 0 19) (34, true) (
                      .found ⟨0, ⟨#[0, 19, 34], rfl⟩⟩))
                    (.split 34
                      (.found ⟨0, ⟨#[0, 19, 33], rfl⟩⟩)
                      (.found ⟨1, ⟨#[0, 19, 33, 34], rfl⟩⟩)))
                  (.split 33
                    (.split 34
                      (.found ⟨0, ⟨#[0, 19, 29], rfl⟩⟩)
                      (.found ⟨1, ⟨#[0, 19, 29, 34], rfl⟩⟩))
                    (.split 34
                      (.found ⟨1, ⟨#[0, 19, 29, 33], rfl⟩⟩)
                      (.found ⟨4, ⟨#[0, 19, 29, 33, 34], rfl⟩⟩))))
                (.force (.complete 32 33) (33, false) (
                  .force (.complete 32 34) (34, false) (
                    .split 29
                      (.found ⟨0, ⟨#[0, 19, 32], rfl⟩⟩)
                      (.found ⟨1, ⟨#[0, 19, 29, 32], rfl⟩⟩)))))
              (.force (.complete 31 32) (32, false) (
                .force (.complete 31 33) (33, false) (
                  .force (.complete 31 34) (34, false) (
                    .split 29
                      (.found ⟨0, ⟨#[0, 19, 31], rfl⟩⟩)
                      (.found ⟨1, ⟨#[0, 19, 29, 31], rfl⟩⟩))))))
            (.force (.complete 30 31) (31, false) (
              .force (.complete 30 32) (32, false) (
                .force (.complete 30 33) (33, false) (
                  .force (.complete 30 34) (34, false) (
                    .split 29
                      (.found ⟨0, ⟨#[0, 19, 30], rfl⟩⟩)
                      (.found ⟨1, ⟨#[0, 19, 29, 30], rfl⟩⟩)))))))
          (.force (.complete 28 29) (29, false) (
            .force (.complete 28 30) (30, false) (
              .force (.complete 28 31) (31, false) (
                .force (.complete 28 32) (32, false) (
                  .force (.complete 28 34) (34, false) (
                    .split 33
                      (.found ⟨0, ⟨#[0, 19, 28], rfl⟩⟩)
                      (.found ⟨1, ⟨#[0, 19, 28, 33], rfl⟩⟩))))))))
        (.force (.complete 27 28) (28, false) (
          .force (.complete 27 29) (29, false) (
            .force (.complete 27 30) (30, false) (
              .force (.complete 27 31) (31, false) (
                .force (.complete 27 32) (32, false) (
                  .force (.complete 27 34) (34, false) (
                    .split 33
                      (.found ⟨0, ⟨#[0, 19, 27], rfl⟩⟩)
                      (.found ⟨1, ⟨#[0, 19, 27, 33], rfl⟩⟩)))))))))
      (.force (.complete 26 27) (27, false) (
        .force (.complete 26 28) (28, false) (
          .force (.complete 26 29) (29, false) (
            .force (.complete 26 30) (30, false) (
              .force (.complete 26 31) (31, false) (
                .force (.complete 26 32) (32, false) (
                  .force (.complete 26 34) (34, false) (
                    .split 33
                      (.found ⟨0, ⟨#[0, 19, 26], rfl⟩⟩)
                      (.found ⟨1, ⟨#[0, 19, 26, 33], rfl⟩⟩))))))))))
    (.force (.complete 25 28) (28, false) (
      .force (.complete 25 29) (29, false) (
        .force (.complete 25 32) (32, false) (
          .force (.complete 25 33) (33, false) (
            .split 26
              (.force (.complete 25 31) (31, false) (
                .split 27
                  (.force (.complete 25 30) (30, false) (
                    .split 34
                      (.found ⟨0, ⟨#[0, 19, 25], rfl⟩⟩)
                      (.found ⟨1, ⟨#[0, 19, 25, 34], rfl⟩⟩)))
                  (.force (.complete 25 27) (30, true) (
                    .force (.complete 27 34) (34, false) (
                      .found ⟨2, ⟨#[0, 19, 25, 27, 30], rfl⟩⟩)))))
              (.force (.complete 25 26) (31, true) (
                .force (.complete 26 27) (27, false) (
                  .force (.complete 25 30) (30, false) (
                    .force (.complete 26 34) (34, false) (
                      .found ⟨2, ⟨#[0, 19, 25, 26, 31], rfl⟩⟩))))))))))

theorem checked0 : tree0.check ⟨524289#35, 33030142#35⟩ = true := by
  decide +kernel

def tree1 : SearchTree :=
  .force (.complete 24 25) (25, false) (
    .force (.complete 24 27) (27, false) (
      .force (.complete 24 29) (29, false) (
        .force (.complete 24 31) (31, false) (
          .force (.complete 24 33) (33, false) (
            .split 26
              (.force (.complete 24 32) (32, false) (
                .split 28
                  (.force (.complete 24 30) (30, false) (
                    .split 34
                      (.found ⟨0, ⟨#[0, 19, 24], rfl⟩⟩)
                      (.found ⟨1, ⟨#[0, 19, 24, 34], rfl⟩⟩)))
                  (.force (.complete 24 28) (30, true) (
                    .force (.complete 28 34) (34, false) (
                      .found ⟨2, ⟨#[0, 19, 24, 28, 30], rfl⟩⟩)))))
              (.force (.complete 24 26) (32, true) (
                .force (.complete 26 28) (28, false) (
                  .force (.complete 24 30) (30, false) (
                    .force (.complete 26 34) (34, false) (
                      .found ⟨2, ⟨#[0, 19, 24, 26, 32], rfl⟩⟩))))))))))

theorem checked1 : tree1.check ⟨17301505#35, 16252926#35⟩ = true := by
  decide +kernel

def tree2 : SearchTree :=
  .force (.complete 23 24) (24, false) (
    .force (.complete 23 25) (25, false) (
      .force (.complete 23 26) (26, false) (
        .force (.complete 23 29) (29, false) (
          .force (.complete 23 30) (30, false) (
            .force (.complete 23 33) (33, false) (
              .split 27
                (.force (.complete 23 32) (32, false) (
                  .split 28
                    (.force (.complete 23 31) (31, false) (
                      .split 34
                        (.found ⟨0, ⟨#[0, 19, 23], rfl⟩⟩)
                        (.found ⟨1, ⟨#[0, 19, 23, 34], rfl⟩⟩)))
                    (.force (.complete 23 28) (31, true) (
                      .force (.complete 28 34) (34, false) (
                        .found ⟨2, ⟨#[0, 19, 23, 28, 31], rfl⟩⟩)))))
                (.force (.complete 23 27) (32, true) (
                  .force (.complete 27 28) (28, false) (
                    .force (.complete 23 31) (31, false) (
                      .force (.complete 27 34) (34, false) (
                        .found ⟨2, ⟨#[0, 19, 23, 27, 32], rfl⟩⟩)))))))))))

theorem checked2 : tree2.check ⟨8912897#35, 7864318#35⟩ = true := by
  decide +kernel

def tree3 : SearchTree :=
  .force (.complete 22 24) (24, false) (
    .force (.complete 22 25) (25, false) (
      .force (.complete 22 27) (27, false) (
        .force (.complete 22 28) (28, false) (
          .force (.complete 22 31) (31, false) (
            .force (.complete 22 32) (32, false) (
              .split 29
                (.split 26
                  (.force (.complete 22 33) (33, false) (
                    .split 23
                      (.force (.complete 22 34) (34, false) (
                        .split 30
                          (.found ⟨0, ⟨#[0, 19, 22], rfl⟩⟩)
                          (.found ⟨1, ⟨#[19, 0, 22, 30], rfl⟩⟩)))
                      (.force (.complete 23 30) (30, false) (
                        .split 34
                          (.found ⟨1, ⟨#[19, 0, 22, 23], rfl⟩⟩)
                          (.found ⟨5, ⟨#[0, 19, 23, 34, 22], rfl⟩⟩)))))
                  (.force (.complete 23 26) (23, false) (
                    .force (.complete 22 34) (34, false) (
                      .force (.complete 26 30) (30, false) (
                        .split 33
                          (.found ⟨1, ⟨#[19, 0, 22, 26], rfl⟩⟩)
                          (.found ⟨5, ⟨#[0, 19, 26, 33, 22], rfl⟩⟩))))))
                (.force (.complete 22 29) (30, true) (
                  .force (.complete 23 29) (23, false) (
                    .force (.complete 22 34) (34, false) (
                      .force (.complete 26 29) (26, false) (
                        .force (.complete 22 33) (33, false) (
                          .found ⟨5, ⟨#[0, 19, 30, 29, 22], rfl⟩⟩))))))))))))

theorem checked3 : tree3.check ⟨4718593#35, 3670014#35⟩ = true := by
  decide +kernel

def tree4 : SearchTree :=
  .force (.complete 21 23) (23, false) (
    .force (.complete 21 25) (25, false) (
      .force (.complete 21 26) (26, false) (
        .force (.complete 21 28) (28, false) (
          .force (.complete 21 30) (30, false) (
            .force (.complete 21 32) (32, false) (
              .split 29
                (.split 27
                  (.force (.complete 21 33) (33, false) (
                    .split 24
                      (.force (.complete 21 34) (34, false) (
                        .split 22
                          (.split 31
                            (.found ⟨0, ⟨#[0, 19, 21], rfl⟩⟩)
                            (.found ⟨1, ⟨#[19, 0, 21, 31], rfl⟩⟩))
                          (.force (.complete 22 31) (31, false) (
                            .found ⟨1, ⟨#[19, 0, 21, 22], rfl⟩⟩))))
                      (.force (.complete 22 24) (22, false) (
                        .force (.complete 24 31) (31, false) (
                          .split 34
                            (.found ⟨1, ⟨#[19, 0, 21, 24], rfl⟩⟩)
                            (.found ⟨5, ⟨#[0, 19, 24, 34, 21], rfl⟩⟩))))))
                  (.force (.complete 22 27) (22, false) (
                    .force (.complete 24 27) (24, false) (
                      .force (.complete 21 34) (34, false) (
                        .force (.complete 27 31) (31, false) (
                          .split 33
                            (.found ⟨1, ⟨#[19, 0, 21, 27], rfl⟩⟩)
                            (.found ⟨5, ⟨#[0, 19, 27, 33, 21], rfl⟩⟩)))))))
                (.force (.complete 21 29) (31, true) (
                  .force (.complete 22 29) (22, false) (
                    .force (.complete 24 29) (24, false) (
                      .force (.complete 21 34) (34, false) (
                        .force (.complete 27 29) (27, false) (
                          .force (.complete 21 33) (33, false) (
                            .found ⟨5, ⟨#[0, 19, 31, 29, 21], rfl⟩⟩)))))))))))))

theorem checked4 : tree4.check ⟨2621441#35, 1572862#35⟩ = true := by
  decide +kernel

def tree5 : SearchTree :=
  .force (.complete 20 23) (23, false) (
    .force (.complete 20 24) (24, false) (
      .force (.complete 20 26) (26, false) (
        .force (.complete 20 27) (27, false) (
          .force (.complete 20 30) (30, false) (
            .force (.complete 20 31) (31, false) (
              .split 29
                (.split 28
                  (.force (.complete 20 33) (33, false) (
                    .split 25
                      (.force (.complete 20 34) (34, false) (
                        .split 21
                          (.split 22
                            (.split 32
                              (.found ⟨0, ⟨#[0, 19, 20], rfl⟩⟩)
                              (.found ⟨1, ⟨#[19, 0, 20, 32], rfl⟩⟩))
                            (.force (.complete 22 32) (32, false) (
                              .found ⟨1, ⟨#[19, 0, 20, 22], rfl⟩⟩)))
                          (.force (.complete 21 32) (32, false) (
                            .split 22
                              (.found ⟨1, ⟨#[19, 0, 20, 21], rfl⟩⟩)
                              (.found ⟨4, ⟨#[19, 0, 20, 21, 22], rfl⟩⟩)))))
                      (.force (.complete 21 25) (21, false) (
                        .force (.complete 22 25) (22, false) (
                          .force (.complete 25 32) (32, false) (
                            .split 34
                              (.found ⟨1, ⟨#[19, 0, 20, 25], rfl⟩⟩)
                              (.found ⟨5, ⟨#[0, 19, 25, 34, 20], rfl⟩⟩)))))))
                  (.force (.complete 21 28) (21, false) (
                    .force (.complete 22 28) (22, false) (
                      .force (.complete 25 28) (25, false) (
                        .force (.complete 20 34) (34, false) (
                          .force (.complete 28 32) (32, false) (
                            .split 33
                              (.found ⟨1, ⟨#[19, 0, 20, 28], rfl⟩⟩)
                              (.found ⟨5, ⟨#[0, 19, 28, 33, 20], rfl⟩⟩))))))))
                (.force (.complete 20 29) (32, true) (
                  .force (.complete 21 29) (21, false) (
                    .force (.complete 22 29) (22, false) (
                      .force (.complete 25 29) (25, false) (
                        .force (.complete 20 34) (34, false) (
                          .force (.complete 28 29) (28, false) (
                            .force (.complete 20 33) (33, false) (
                              .found ⟨5, ⟨#[0, 19, 32, 29, 20], rfl⟩⟩))))))))))))))

theorem checked5 : tree5.check ⟨1572865#35, 524286#35⟩ = true := by
  decide +kernel

def tree6 : SearchTree :=
  .force (.complete 18 19) (20, true) (
    .force (.ban 2 6 0 20 18 34) (34, false) (
      .force (.complete 18 28) (28, false) (
        .force (.complete 18 32) (32, false) (
          .force (.complete 20 26) (26, false) (
            .force (.complete 20 27) (27, false) (
              .force (.complete 20 30) (30, false) (
                .force (.complete 20 31) (31, false) (
                  .split 21
                    (.split 22
                      (.split 23
                        (.split 24
                          (.split 25
                            (.split 29
                              (.force (.complete 0 18) (33, true) (
                                .found ⟨3, ⟨#[0, 19, 33, 20, 18], rfl⟩⟩))
                              (.split 33
                                (.found ⟨3, ⟨#[0, 19, 29, 20, 18], rfl⟩⟩)
                                (.found ⟨6, ⟨#[0, 29, 33, 19, 18, 20], rfl⟩⟩)))
                            (.force (.complete 25 29) (29, false) (
                              .force (.complete 25 33) (33, false) (
                                .found ⟨5, ⟨#[19, 20, 25, 0, 18], rfl⟩⟩))))
                          (.force (.complete 24 25) (25, false) (
                            .force (.complete 24 29) (29, false) (
                              .force (.complete 24 33) (33, false) (
                                .found ⟨3, ⟨#[0, 19, 24, 20, 18], rfl⟩⟩)))))
                        (.force (.complete 23 25) (25, false) (
                          .force (.complete 23 29) (29, false) (
                            .force (.complete 23 33) (33, false) (
                              .split 24
                                (.found ⟨3, ⟨#[0, 19, 23, 20, 18], rfl⟩⟩)
                                (.found ⟨6, ⟨#[18, 23, 24, 20, 0, 19], rfl⟩⟩))))))
                      (.force (.ban 2 3 18 19 22 24) (24, false) (
                        .force (.complete 18 22) (23, true) (
                          .force (.ban 0 2 20 22 23 25) (25, false) (
                            .force (.complete 22 29) (29, false) (
                              .force (.complete 22 33) (33, false) (
                                .found ⟨6, ⟨#[19, 0, 22, 20, 23, 18], rfl⟩⟩)))))))
                    (.force (.ban 2 3 18 19 21 23) (23, false) (
                      .force (.complete 18 21) (24, true) (
                        .force (.ban 2 3 18 19 22 24) (22, false) (
                          .force (.ban 0 3 20 24 21 25) (25, false) (
                            .force (.complete 21 29) (29, false) (
                              .force (.complete 21 33) (33, false) (
                                .found ⟨6, ⟨#[19, 0, 21, 20, 24, 18], rfl⟩⟩)))))))))))))))

theorem checked6 : tree6.check ⟨786433#35, 262142#35⟩ = true := by
  decide +kernel

def tree7 : SearchTree :=
  .force (.complete 17 19) (21, true) (
    .force (.ban 1 6 0 21 17 34) (34, false) (
      .force (.complete 17 27) (27, false) (
        .force (.complete 17 31) (31, false) (
          .force (.complete 21 26) (26, false) (
            .force (.complete 21 28) (28, false) (
              .force (.complete 21 30) (30, false) (
                .force (.complete 21 32) (32, false) (
                  .split 18
                    (.split 20
                      (.split 22
                        (.split 23
                          (.split 24
                            (.split 25
                              (.split 29
                                (.force (.complete 0 17) (33, true) (
                                  .found ⟨3, ⟨#[0, 19, 33, 21, 17], rfl⟩⟩))
                                (.split 33
                                  (.found ⟨3, ⟨#[0, 19, 29, 21, 17], rfl⟩⟩)
                                  (.found ⟨6, ⟨#[0, 29, 33, 19, 17, 21], rfl⟩⟩)))
                              (.force (.complete 25 29) (29, false) (
                                .force (.complete 25 33) (33, false) (
                                  .found ⟨3, ⟨#[0, 19, 25, 21, 17], rfl⟩⟩))))
                            (.force (.complete 24 25) (25, false) (
                              .force (.complete 24 29) (29, false) (
                                .force (.complete 24 33) (33, false) (
                                  .found ⟨5, ⟨#[19, 21, 24, 0, 17], rfl⟩⟩)))))
                          (.force (.complete 23 24) (24, false) (
                            .force (.complete 23 29) (29, false) (
                              .force (.complete 23 33) (33, false) (
                                .split 25
                                  (.found ⟨3, ⟨#[0, 19, 23, 21, 17], rfl⟩⟩)
                                  (.found ⟨6, ⟨#[17, 23, 25, 21, 0, 19], rfl⟩⟩))))))
                        (.force (.ban 1 3 17 19 22 25) (25, false) (
                          .force (.complete 17 22) (23, true) (
                            .force (.ban 0 1 21 22 23 24) (24, false) (
                              .force (.complete 22 29) (29, false) (
                                .force (.complete 22 33) (33, false) (
                                  .found ⟨6, ⟨#[19, 0, 22, 21, 23, 17], rfl⟩⟩)))))))
                      (.force (.ban 1 3 17 19 20 23) (23, false) (
                        .force (.complete 17 20) (25, true) (
                          .force (.ban 1 3 17 19 22 25) (22, false) (
                            .force (.ban 0 3 20 24 21 25) (24, false) (
                              .force (.complete 20 29) (29, false) (
                                .force (.complete 20 33) (33, false) (
                                  .found ⟨6, ⟨#[19, 0, 20, 21, 25, 17], rfl⟩⟩))))))))
                    (.force (.ban 1 2 17 18 20 21) (20, false) (
                      .force (.ban 2 3 18 19 21 23) (23, false) (
                        .cut (.complete 17 18))))))))))))

theorem checked7 : tree7.check ⟨655361#35, 131070#35⟩ = true := by
  decide +kernel

def tree8 : SearchTree :=
  .force (.complete 16 19) (22, true) (
    .force (.ban 0 6 0 22 16 34) (34, false) (
      .force (.complete 16 26) (26, false) (
        .force (.complete 16 30) (30, false) (
          .force (.complete 22 27) (27, false) (
            .force (.complete 22 28) (28, false) (
              .force (.complete 22 31) (31, false) (
                .force (.complete 22 32) (32, false) (
                  .split 17
                    (.split 18
                      (.split 20
                        (.split 21
                          (.split 23
                            (.split 24
                              (.split 25
                                (.split 29
                                  (.force (.complete 0 16) (33, true) (
                                    .found ⟨3, ⟨#[0, 19, 33, 22, 16], rfl⟩⟩))
                                  (.split 33
                                    (.found ⟨3, ⟨#[0, 19, 29, 22, 16], rfl⟩⟩)
                                    (.found ⟨6, ⟨#[0, 29, 33, 19, 16, 22], rfl⟩⟩)))
                                (.force (.complete 25 29) (29, false) (
                                  .force (.complete 25 33) (33, false) (
                                    .found ⟨3, ⟨#[0, 19, 25, 22, 16], rfl⟩⟩))))
                              (.force (.complete 24 29) (29, false) (
                                .force (.complete 24 33) (33, false) (
                                  .split 25
                                    (.found ⟨3, ⟨#[0, 19, 24, 22, 16], rfl⟩⟩)
                                    (.found ⟨6, ⟨#[16, 24, 25, 22, 0, 19], rfl⟩⟩)))))
                            (.force (.complete 23 24) (24, false) (
                              .force (.complete 23 25) (25, false) (
                                .force (.complete 23 29) (29, false) (
                                  .force (.complete 23 33) (33, false) (
                                    .found ⟨5, ⟨#[19, 22, 23, 0, 16], rfl⟩⟩))))))
                          (.force (.ban 0 3 16 19 21 25) (25, false) (
                            .force (.complete 16 21) (24, true) (
                              .force (.ban 0 1 21 22 23 24) (23, false) (
                                .force (.complete 21 29) (29, false) (
                                  .force (.complete 21 33) (33, false) (
                                    .found ⟨6, ⟨#[19, 0, 21, 22, 24, 16], rfl⟩⟩)))))))
                        (.force (.ban 0 3 16 19 20 24) (24, false) (
                          .force (.complete 16 20) (25, true) (
                            .force (.ban 0 3 16 19 21 25) (21, false) (
                              .force (.ban 0 2 20 22 23 25) (23, false) (
                                .force (.complete 20 29) (29, false) (
                                  .force (.complete 20 33) (33, false) (
                                    .found ⟨6, ⟨#[19, 0, 20, 22, 25, 16], rfl⟩⟩))))))))
                      (.force (.ban 0 2 16 18 20 22) (20, false) (
                        .force (.ban 2 3 18 19 22 24) (24, false) (
                          .cut (.complete 16 18)))))
                    (.force (.ban 0 1 16 17 21 22) (21, false) (
                      .force (.ban 1 3 17 19 22 25) (25, false) (
                        .cut (.complete 16 17))))))))))))

theorem checked8 : tree8.check ⟨589825#35, 65534#35⟩ = true := by
  decide +kernel

def tree9 : SearchTree :=
  .force (.complete 15 19) (20, true) (
    .force (.ban 2 6 0 20 15 33) (33, false) (
      .force (.complete 15 25) (25, false) (
        .force (.complete 15 32) (32, false) (
          .force (.complete 20 30) (30, false) (
            .force (.complete 20 31) (31, false) (
              .split 18
                (.force (.complete 20 23) (23, false) (
                  .force (.complete 20 24) (24, false) (
                    .split 21
                      (.force (.complete 17 19) (17, false) (
                        .split 22
                          (.force (.complete 16 19) (16, false) (
                            .split 26
                              (.split 27
                                (.split 28
                                  (.split 29
                                    (.force (.complete 0 15) (34, true) (
                                      .found ⟨3, ⟨#[0, 19, 34, 20, 15], rfl⟩⟩))
                                    (.split 34
                                      (.found ⟨3, ⟨#[0, 19, 29, 20, 15], rfl⟩⟩)
                                      (.found ⟨6, ⟨#[0, 29, 34, 19, 15, 20], rfl⟩⟩)))
                                  (.force (.complete 28 29) (29, false) (
                                    .force (.complete 28 34) (34, false) (
                                      .found ⟨5, ⟨#[19, 20, 28, 0, 15], rfl⟩⟩))))
                                (.force (.complete 27 28) (28, false) (
                                  .force (.complete 27 29) (29, false) (
                                    .force (.complete 27 34) (34, false) (
                                      .found ⟨3, ⟨#[0, 19, 27, 20, 15], rfl⟩⟩)))))
                              (.force (.complete 26 28) (28, false) (
                                .force (.complete 26 29) (29, false) (
                                  .force (.complete 26 34) (34, false) (
                                    .split 27
                                      (.found ⟨3, ⟨#[0, 19, 26, 20, 15], rfl⟩⟩)
                                      (.found ⟨6, ⟨#[15, 26, 27, 20, 0, 19], rfl⟩⟩)))))))
                          (.force (.ban 2 4 15 19 22 27) (27, false) (
                            .force (.complete 22 28) (28, false) (
                              .force (.complete 22 34) (34, false) (
                                .split 26
                                  (.force (.complete 0 15) (29, true) (
                                    .force (.complete 15 22) (16, true) (
                                      .found ⟨7, ⟨#[19, 0, 20, 22, 29, 15, 16], rfl⟩⟩)))
                                  (.force (.complete 16 26) (16, false) (
                                    .force (.complete 22 29) (29, false) (
                                      .found ⟨6, ⟨#[19, 0, 22, 20, 26, 15], rfl⟩⟩)))))))))
                      (.force (.ban 2 4 15 19 21 26) (26, false) (
                        .force (.complete 16 21) (16, false) (
                          .force (.complete 15 22) (22, false) (
                            .force (.complete 21 28) (28, false) (
                              .force (.complete 21 34) (34, false) (
                                .split 27
                                  (.force (.complete 0 15) (29, true) (
                                    .force (.complete 15 21) (17, true) (
                                      .found ⟨7, ⟨#[19, 0, 20, 21, 29, 15, 17], rfl⟩⟩)))
                                  (.force (.complete 17 27) (17, false) (
                                    .force (.complete 21 29) (29, false) (
                                      .found ⟨6, ⟨#[19, 0, 21, 20, 27, 15], rfl⟩⟩))))))))))))
                (.force (.ban 2 6 0 20 18 34) (34, false) (
                  .force (.complete 18 28) (28, false) (
                    .split 23
                      (.force (.complete 17 18) (17, false) (
                        .force (.complete 18 22) (22, false) (
                          .force (.complete 16 19) (16, false) (
                            .force (.complete 18 27) (27, false) (
                              .force (.complete 15 21) (21, false) (
                                .split 26
                                  (.force (.complete 0 15) (29, true) (
                                    .force (.complete 15 24) (24, false) (
                                      .found ⟨6, ⟨#[20, 15, 18, 19, 29, 0], rfl⟩⟩)))
                                  (.force (.complete 18 26) (24, true) (
                                    .force (.ban 0 3 20 24 26 29) (29, false) (
                                      .found ⟨7, ⟨#[20, 15, 18, 19, 26, 24, 0], rfl⟩⟩)))))))))
                      (.force (.ban 3 4 15 18 23 26) (26, false) (
                        .force (.ban 1 3 17 19 20 23) (17, false) (
                          .force (.ban 2 3 18 19 21 23) (21, false) (
                            .force (.complete 15 23) (27, true) (
                              .force (.ban 3 4 15 18 24 27) (24, false) (
                                .force (.ban 2 4 15 19 22 27) (22, false) (
                                  .force (.ban 0 4 20 27 23 29) (29, false) (
                                    .force (.complete 16 18) (16, false) (
                                      .found ⟨7, ⟨#[20, 15, 18, 19, 27, 23, 0], rfl⟩⟩))))))))))))))))))

theorem checked9 : tree9.check ⟨557057#35, 32766#35⟩ = true := by
  decide +kernel

def tree10 : SearchTree :=
  .force (.complete 14 19) (21, true) (
    .force (.ban 1 6 0 21 14 33) (33, false) (
      .force (.complete 14 24) (24, false) (
        .force (.complete 14 31) (31, false) (
          .force (.complete 21 30) (30, false) (
            .force (.complete 21 32) (32, false) (
              .split 17
                (.force (.complete 21 23) (23, false) (
                  .force (.complete 21 25) (25, false) (
                    .split 15
                      (.split 20
                        (.force (.complete 18 19) (18, false) (
                          .split 22
                            (.force (.complete 16 19) (16, false) (
                              .split 26
                                (.split 27
                                  (.split 28
                                    (.split 29
                                      (.force (.complete 0 14) (34, true) (
                                        .found ⟨3, ⟨#[0, 19, 34, 21, 14], rfl⟩⟩))
                                      (.split 34
                                        (.found ⟨3, ⟨#[0, 19, 29, 21, 14], rfl⟩⟩)
                                        (.found ⟨6, ⟨#[0, 29, 34, 19, 14, 21], rfl⟩⟩)))
                                    (.force (.complete 28 29) (29, false) (
                                      .force (.complete 28 34) (34, false) (
                                        .found ⟨3, ⟨#[0, 19, 28, 21, 14], rfl⟩⟩))))
                                  (.force (.complete 27 28) (28, false) (
                                    .force (.complete 27 29) (29, false) (
                                      .force (.complete 27 34) (34, false) (
                                        .found ⟨5, ⟨#[19, 21, 27, 0, 14], rfl⟩⟩)))))
                                (.force (.complete 26 27) (27, false) (
                                  .force (.complete 26 29) (29, false) (
                                    .force (.complete 26 34) (34, false) (
                                      .split 28
                                        (.found ⟨3, ⟨#[0, 19, 26, 21, 14], rfl⟩⟩)
                                        (.found ⟨6, ⟨#[14, 26, 28, 21, 0, 19], rfl⟩⟩)))))))
                            (.force (.ban 1 4 14 19 22 28) (28, false) (
                              .force (.complete 22 27) (27, false) (
                                .force (.complete 22 34) (34, false) (
                                  .split 26
                                    (.force (.complete 0 14) (29, true) (
                                      .force (.complete 14 22) (16, true) (
                                        .found ⟨7, ⟨#[19, 0, 21, 22, 29, 14, 16], rfl⟩⟩)))
                                    (.force (.complete 16 26) (16, false) (
                                      .force (.complete 22 29) (29, false) (
                                        .found ⟨6, ⟨#[19, 0, 22, 21, 26, 14], rfl⟩⟩)))))))))
                        (.force (.ban 1 4 14 19 20 26) (26, false) (
                          .force (.complete 16 20) (16, false) (
                            .force (.complete 14 22) (22, false) (
                              .force (.complete 20 27) (27, false) (
                                .force (.complete 20 34) (34, false) (
                                  .split 28
                                    (.force (.complete 0 14) (29, true) (
                                      .force (.complete 14 20) (18, true) (
                                        .found ⟨7, ⟨#[19, 0, 20, 21, 29, 18, 14], rfl⟩⟩)))
                                    (.force (.complete 18 28) (18, false) (
                                      .force (.complete 20 29) (29, false) (
                                        .found ⟨6, ⟨#[19, 0, 20, 21, 28, 14], rfl⟩⟩))))))))))
                      (.force (.ban 1 2 14 15 20 21) (20, false) (
                        .force (.ban 2 4 15 19 21 26) (26, false) (
                          .cut (.complete 14 15)))))))
                (.force (.ban 1 6 0 21 17 34) (34, false) (
                  .force (.complete 17 27) (27, false) (
                    .split 15
                      (.split 23
                        (.force (.complete 17 18) (18, false) (
                          .force (.complete 17 22) (22, false) (
                            .force (.complete 16 19) (16, false) (
                              .force (.complete 17 28) (28, false) (
                                .force (.complete 14 20) (20, false) (
                                  .split 26
                                    (.force (.complete 0 14) (29, true) (
                                      .force (.complete 14 25) (25, false) (
                                        .found ⟨6, ⟨#[21, 14, 17, 19, 29, 0], rfl⟩⟩)))
                                    (.force (.complete 17 26) (25, true) (
                                      .force (.ban 0 3 21 25 26 29) (29, false) (
                                        .found ⟨7, ⟨#[21, 14, 17, 19, 26, 25, 0], rfl⟩⟩)))))))))
                        (.force (.ban 3 4 14 17 23 26) (26, false) (
                          .force (.ban 1 3 17 19 20 23) (20, false) (
                            .force (.ban 2 3 18 19 21 23) (18, false) (
                              .force (.complete 14 23) (28, true) (
                                .force (.ban 3 4 14 17 25 28) (25, false) (
                                  .force (.ban 1 4 14 19 22 28) (22, false) (
                                    .force (.ban 0 4 21 28 23 29) (29, false) (
                                      .force (.complete 16 17) (16, false) (
                                        .found ⟨7, ⟨#[21, 14, 17, 19, 28, 23, 0], rfl⟩⟩))))))))))
                      (.force (.ban 1 2 14 15 17 18) (18, false) (
                        .force (.ban 1 2 14 15 20 21) (20, false) (
                          .force (.ban 2 4 15 19 21 26) (26, false) (
                            .cut (.complete 14 15))))))))))))))

theorem checked10 : tree10.check ⟨540673#35, 16382#35⟩ = true := by
  decide +kernel

def tree11 : SearchTree :=
  .force (.complete 22 31) (31, false) (
    .force (.complete 22 32) (32, false) (
      .split 16
        (.force (.complete 22 24) (24, false) (
          .force (.complete 22 25) (25, false) (
            .split 14
              (.split 15
                (.split 20
                  (.force (.complete 18 19) (18, false) (
                    .split 21
                      (.force (.complete 17 19) (17, false) (
                        .split 26
                          (.split 27
                            (.split 28
                              (.split 29
                                (.force (.complete 0 13) (34, true) (
                                  .found ⟨3, ⟨#[0, 19, 34, 22, 13], rfl⟩⟩))
                                (.split 34
                                  (.found ⟨3, ⟨#[0, 19, 29, 22, 13], rfl⟩⟩)
                                  (.found ⟨6, ⟨#[0, 29, 34, 19, 13, 22], rfl⟩⟩)))
                              (.force (.complete 28 29) (29, false) (
                                .force (.complete 28 34) (34, false) (
                                  .found ⟨3, ⟨#[0, 19, 28, 22, 13], rfl⟩⟩))))
                            (.force (.complete 27 29) (29, false) (
                              .force (.complete 27 34) (34, false) (
                                .split 28
                                  (.found ⟨3, ⟨#[0, 19, 27, 22, 13], rfl⟩⟩)
                                  (.found ⟨6, ⟨#[13, 27, 28, 22, 0, 19], rfl⟩⟩)))))
                          (.force (.complete 26 27) (27, false) (
                            .force (.complete 26 28) (28, false) (
                              .force (.complete 26 29) (29, false) (
                                .force (.complete 26 34) (34, false) (
                                  .found ⟨5, ⟨#[19, 22, 26, 0, 13], rfl⟩⟩)))))))
                      (.force (.ban 0 4 13 19 21 28) (28, false) (
                        .force (.complete 21 26) (26, false) (
                          .force (.complete 21 34) (34, false) (
                            .split 27
                              (.force (.complete 0 13) (29, true) (
                                .force (.complete 13 21) (17, true) (
                                  .found ⟨7, ⟨#[19, 0, 21, 22, 29, 17, 13], rfl⟩⟩)))
                              (.force (.complete 17 27) (17, false) (
                                .force (.complete 21 29) (29, false) (
                                  .found ⟨6, ⟨#[19, 0, 21, 22, 27, 13], rfl⟩⟩)))))))))
                  (.force (.ban 0 4 13 19 20 27) (27, false) (
                    .force (.complete 17 20) (17, false) (
                      .force (.complete 13 21) (21, false) (
                        .force (.complete 20 26) (26, false) (
                          .force (.complete 20 34) (34, false) (
                            .split 28
                              (.force (.complete 0 13) (29, true) (
                                .force (.complete 13 20) (18, true) (
                                  .found ⟨7, ⟨#[19, 0, 20, 22, 29, 18, 13], rfl⟩⟩)))
                              (.force (.complete 18 28) (18, false) (
                                .force (.complete 20 29) (29, false) (
                                  .found ⟨6, ⟨#[19, 0, 20, 22, 28, 13], rfl⟩⟩))))))))))
                (.force (.ban 0 2 13 15 20 22) (20, false) (
                  .force (.ban 2 4 15 19 22 27) (27, false) (
                    .cut (.complete 13 15)))))
              (.force (.ban 0 1 13 14 21 22) (21, false) (
                .force (.ban 1 4 14 19 22 28) (28, false) (
                  .cut (.complete 13 14)))))))
        (.force (.ban 0 6 0 22 16 34) (34, false) (
          .force (.complete 16 26) (26, false) (
            .split 14
              (.split 15
                (.split 24
                  (.force (.complete 16 18) (18, false) (
                    .force (.complete 16 21) (21, false) (
                      .force (.complete 16 28) (28, false) (
                        .force (.complete 13 20) (20, false) (
                          .force (.complete 17 19) (17, false) (
                            .split 27
                              (.force (.complete 0 13) (29, true) (
                                .force (.complete 13 25) (25, false) (
                                  .found ⟨6, ⟨#[22, 13, 16, 19, 29, 0], rfl⟩⟩)))
                              (.force (.complete 16 27) (25, true) (
                                .force (.ban 1 3 22 25 27 29) (29, false) (
                                  .found ⟨7, ⟨#[22, 13, 16, 19, 27, 25, 0], rfl⟩⟩)))))))))
                  (.force (.ban 3 4 13 16 24 27) (27, false) (
                    .force (.ban 0 3 16 19 20 24) (20, false) (
                      .force (.ban 2 3 18 19 22 24) (18, false) (
                        .force (.complete 13 24) (28, true) (
                          .force (.ban 3 4 13 16 25 28) (25, false) (
                            .force (.ban 0 4 13 19 21 28) (21, false) (
                              .force (.ban 1 4 22 28 24 29) (29, false) (
                                .force (.complete 16 17) (17, false) (
                                  .found ⟨7, ⟨#[22, 13, 16, 19, 28, 24, 0], rfl⟩⟩))))))))))
                (.force (.ban 0 2 13 15 16 18) (18, false) (
                  .force (.ban 0 2 13 15 20 22) (20, false) (
                    .force (.ban 2 4 15 19 22 27) (27, false) (
                      .cut (.complete 13 15))))))
              (.force (.ban 0 1 13 14 16 17) (17, false) (
                .force (.ban 0 1 13 14 21 22) (21, false) (
                  .force (.ban 1 4 14 19 22 28) (28, false) (
                    .cut (.complete 13 14))))))))))

theorem checked11 : tree11.check ⟨4726785#35, 9672073214#35⟩ = true := by
  decide +kernel

end SevenCoupon
