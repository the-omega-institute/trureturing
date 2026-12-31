/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Classification
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Question8.seven_coupon_three_draw_maximum; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Classification.support_type
   digest: Classification of admissible supports containing a fixed disjoint pair. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.SearchBranches.Part1
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.SearchBranches.Part2
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.SearchBranches.Part3
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.SearchBranches.Part4

namespace SevenCoupon

/-! Proof-producing DPLL computation. The kernel checks every local clause, branch,
and relabeling through `SearchTree.check`. -/

set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

private def tree : SearchTree :=
  .split 1
    (.split 2
      (.split 3
        (.split 4
          (.split 5
            (.split 6
              (.split 7
                (.split 8
                  (.split 9
                    (.split 10
                      (.split 11
                        (.split 12
                          (.split 13
                            (.split 14
                              (.split 15
                                (.split 16
                                  (.split 17
                                    (.split 18
                                      (.split 20
                                        (.split 21
                                          (.split 22
                                            (.split 23
                                              (.split 24
                                                (tree0)
                                                (tree1))
                                              (tree2))
                                            (tree3))
                                          (tree4))
                                        (tree5))
                                      (tree6))
                                    (tree7))
                                  (tree8))
                                (tree9))
                              (tree10))
                            (.force (.complete 13 19) (22, true) (
                              .force (.ban 0 6 0 22 13 33) (33, false) (
                                .force (.complete 13 23) (23, false) (
                                  .force (.complete 13 30) (30, false) (
                                    tree11))))))
                          (tree12))
                        (.force (.complete 0 11) (29, true) (
                          .force (.ban 5 6 11 21 19 29) (21, false) (
                            .force (.complete 11 30) (30, false) (
                              .force (.complete 11 32) (32, false) (
                                .force (.complete 14 19) (14, false) (
                                  .force (.complete 17 19) (17, false) (
                                    .force (.complete 25 29) (25, false) (
                                      .force (.complete 28 29) (28, false) (
                                        .split 24
                                          (tree13)
                                          (tree14)))))))))))
                      (.force (.complete 0 10) (29, true) (
                        .force (.ban 5 6 10 20 19 29) (20, false) (
                          .force (.complete 10 30) (30, false) (
                            .force (.complete 10 31) (31, false) (
                              .force (.complete 15 19) (15, false) (
                                .force (.complete 18 19) (18, false) (
                                  .split 25
                                    (tree15)
                                    (tree16)))))))))
                    (.force (.ban 2 5 0 10 9 19) (10, false) (
                      .force (.complete 9 19) (20, true) (
                        .force (.ban 2 6 0 20 9 29) (29, false) (
                          .force (.complete 0 11) (11, false) (
                            .force (.complete 0 12) (12, false) (
                              .force (.complete 9 25) (25, false) (
                                .force (.complete 9 28) (28, false) (
                                  .split 15
                                    (.force (.complete 20 26) (26, false) (
                                      .force (.complete 20 27) (27, false) (
                                        tree17)))
                                    (tree18))))))))))
                  (.force (.ban 1 5 0 11 8 19) (11, false) (
                    .force (.complete 8 19) (21, true) (
                      .force (.ban 1 6 0 21 8 29) (29, false) (
                        .force (.complete 0 10) (10, false) (
                          .force (.complete 0 12) (12, false) (
                            .force (.complete 8 24) (24, false) (
                              .force (.complete 8 27) (27, false) (
                                .split 14
                                  (.force (.complete 21 26) (26, false) (
                                    .force (.complete 21 28) (28, false) (
                                      .split 17
                                        (tree19)
                                        (tree20))))
                                  (tree21))))))))))
                (.force (.ban 0 5 0 12 7 19) (12, false) (
                  .force (.complete 7 19) (22, true) (
                    .force (.ban 0 6 0 22 7 29) (29, false) (
                      .force (.complete 0 10) (10, false) (
                        .force (.complete 0 11) (11, false) (
                          .force (.complete 7 23) (23, false) (
                            .force (.complete 7 26) (26, false) (
                              .split 13
                                (.force (.complete 22 27) (27, false) (
                                  .force (.complete 22 28) (28, false) (
                                    .split 16
                                      (tree22)
                                      (tree23))))
                                (tree24))))))))))
              (.force (.ban 0 4 0 6 13 19) (13, false) (
                .force (.complete 0 6) (33, true) (
                  .force (.ban 4 6 6 22 19 33) (22, false) (
                    .force (.complete 6 27) (27, false) (
                      .force (.complete 6 28) (28, false) (
                        .force (.complete 7 19) (7, false) (
                          .force (.complete 14 33) (14, false) (
                            .force (.complete 15 33) (15, false) (
                              .force (.complete 16 19) (16, false) (
                                .force (.complete 24 33) (24, false) (
                                  .force (.complete 25 33) (25, false) (
                                    .force (.complete 31 33) (31, false) (
                                      .force (.complete 32 33) (32, false) (
                                        .split 10
                                          (tree25)
                                          (tree26))))))))))))))))
            (.force (.ban 1 4 0 5 14 19) (14, false) (
              .force (.complete 0 5) (33, true) (
                .force (.ban 4 6 5 21 19 33) (21, false) (
                  .force (.complete 5 26) (26, false) (
                    .force (.complete 5 28) (28, false) (
                      .force (.complete 8 19) (8, false) (
                        .force (.complete 15 33) (15, false) (
                          .force (.complete 17 19) (17, false) (
                            .force (.complete 25 33) (25, false) (
                              .force (.complete 32 33) (32, false) (
                                .split 10
                                  (.split 12
                                    (.split 24
                                      (tree27)
                                      (tree28))
                                    (tree29))
                                  (tree30)))))))))))))
          (.force (.ban 2 4 0 4 15 19) (15, false) (
            .force (.complete 0 4) (33, true) (
              .force (.ban 4 6 4 20 19 33) (20, false) (
                .force (.complete 4 26) (26, false) (
                  .force (.complete 4 27) (27, false) (
                    .force (.complete 9 19) (9, false) (
                      .force (.complete 18 19) (18, false) (
                        .split 11
                          (.split 12
                            (.split 25
                              (tree31)
                              (tree32))
                            (tree33))
                          (tree34))))))))))
        (.force (.ban 0 3 0 3 16 19) (16, false) (
          .force (.complete 0 3) (34, true) (
            .force (.ban 3 6 3 22 19 34) (22, false) (
              .force (.complete 3 24) (24, false) (
                .force (.complete 3 25) (25, false) (
                  .force (.complete 7 19) (7, false) (
                    .force (.complete 13 19) (13, false) (
                      .force (.complete 17 34) (17, false) (
                        .force (.complete 18 34) (18, false) (
                          .force (.complete 27 34) (27, false) (
                            .force (.complete 28 34) (28, false) (
                              .force (.complete 31 34) (31, false) (
                                .force (.complete 32 34) (32, false) (
                                  .split 4
                                    (.split 5
                                      (.split 10
                                        (tree35)
                                        (tree36))
                                      (tree37))
                                    (tree38))))))))))))))))
      (.force (.ban 1 3 0 2 17 19) (17, false) (
        .force (.complete 0 2) (34, true) (
          .force (.ban 3 6 2 21 19 34) (21, false) (
            .force (.complete 2 23) (23, false) (
              .force (.complete 2 25) (25, false) (
                .force (.complete 8 19) (8, false) (
                  .force (.complete 14 19) (14, false) (
                    .force (.complete 18 34) (18, false) (
                      .force (.complete 28 34) (28, false) (
                        .force (.complete 32 34) (32, false) (
                          .split 4
                            (.split 6
                              (.split 10
                                (.split 12
                                  (.split 27
                                    (tree39)
                                    (tree40))
                                  (tree41))
                                (tree42))
                              (tree43))
                            (tree44)))))))))))))
    (.force (.ban 2 3 0 1 18 19) (18, false) (
      .force (.complete 0 1) (34, true) (
        .force (.ban 3 6 1 20 19 34) (20, false) (
          .force (.complete 1 23) (23, false) (
            .force (.complete 1 24) (24, false) (
              .force (.complete 9 19) (9, false) (
                .force (.complete 15 19) (15, false) (
                  .split 5
                    (.split 6
                      (.split 11
                        (.split 12
                          (.split 28
                            (tree45)
                            (tree46))
                          (tree47))
                        (tree48))
                      (tree49))
                    (tree50)))))))))

private theorem checked : tree.check ⟨524289#35, 0#35⟩ = true := by
  unfold tree
  apply Bool.and_eq_true_iff.mpr
  constructor
  ·
    apply Bool.and_eq_true_iff.mpr
    constructor
    ·
      apply Bool.and_eq_true_iff.mpr
      constructor
      ·
        apply Bool.and_eq_true_iff.mpr
        constructor
        ·
          apply Bool.and_eq_true_iff.mpr
          constructor
          ·
            apply Bool.and_eq_true_iff.mpr
            constructor
            ·
              apply Bool.and_eq_true_iff.mpr
              constructor
              ·
                apply Bool.and_eq_true_iff.mpr
                constructor
                ·
                  apply Bool.and_eq_true_iff.mpr
                  constructor
                  ·
                    apply Bool.and_eq_true_iff.mpr
                    constructor
                    ·
                      apply Bool.and_eq_true_iff.mpr
                      constructor
                      ·
                        apply Bool.and_eq_true_iff.mpr
                        constructor
                        ·
                          apply Bool.and_eq_true_iff.mpr
                          constructor
                          ·
                            apply Bool.and_eq_true_iff.mpr
                            constructor
                            ·
                              apply Bool.and_eq_true_iff.mpr
                              constructor
                              ·
                                apply Bool.and_eq_true_iff.mpr
                                constructor
                                ·
                                  apply Bool.and_eq_true_iff.mpr
                                  constructor
                                  ·
                                    apply Bool.and_eq_true_iff.mpr
                                    constructor
                                    ·
                                      apply Bool.and_eq_true_iff.mpr
                                      constructor
                                      ·
                                        apply Bool.and_eq_true_iff.mpr
                                        constructor
                                        ·
                                          apply Bool.and_eq_true_iff.mpr
                                          constructor
                                          ·
                                            apply Bool.and_eq_true_iff.mpr
                                            constructor
                                            ·
                                              apply Bool.and_eq_true_iff.mpr
                                              constructor
                                              ·
                                                exact checked0
                                              ·
                                                exact checked1
                                            ·
                                              exact checked2
                                          ·
                                            exact checked3
                                        ·
                                          exact checked4
                                      ·
                                        exact checked5
                                    ·
                                      exact checked6
                                  ·
                                    exact checked7
                                ·
                                  exact checked8
                              ·
                                exact checked9
                            ·
                              exact checked10
                          ·
                            apply Bool.and_eq_true_iff.mpr
                            constructor
                            · decide +kernel
                            ·
                              apply Bool.and_eq_true_iff.mpr
                              constructor
                              · decide +kernel
                              ·
                                apply Bool.and_eq_true_iff.mpr
                                constructor
                                · decide +kernel
                                ·
                                  apply Bool.and_eq_true_iff.mpr
                                  constructor
                                  · decide +kernel
                                  ·
                                    exact checked11
                        ·
                          exact checked12
                      ·
                        apply Bool.and_eq_true_iff.mpr
                        constructor
                        · decide +kernel
                        ·
                          apply Bool.and_eq_true_iff.mpr
                          constructor
                          · decide +kernel
                          ·
                            apply Bool.and_eq_true_iff.mpr
                            constructor
                            · decide +kernel
                            ·
                              apply Bool.and_eq_true_iff.mpr
                              constructor
                              · decide +kernel
                              ·
                                apply Bool.and_eq_true_iff.mpr
                                constructor
                                · decide +kernel
                                ·
                                  apply Bool.and_eq_true_iff.mpr
                                  constructor
                                  · decide +kernel
                                  ·
                                    apply Bool.and_eq_true_iff.mpr
                                    constructor
                                    · decide +kernel
                                    ·
                                      apply Bool.and_eq_true_iff.mpr
                                      constructor
                                      · decide +kernel
                                      ·
                                        apply Bool.and_eq_true_iff.mpr
                                        constructor
                                        ·
                                          exact checked13
                                        ·
                                          exact checked14
                    ·
                      apply Bool.and_eq_true_iff.mpr
                      constructor
                      · decide +kernel
                      ·
                        apply Bool.and_eq_true_iff.mpr
                        constructor
                        · decide +kernel
                        ·
                          apply Bool.and_eq_true_iff.mpr
                          constructor
                          · decide +kernel
                          ·
                            apply Bool.and_eq_true_iff.mpr
                            constructor
                            · decide +kernel
                            ·
                              apply Bool.and_eq_true_iff.mpr
                              constructor
                              · decide +kernel
                              ·
                                apply Bool.and_eq_true_iff.mpr
                                constructor
                                · decide +kernel
                                ·
                                  apply Bool.and_eq_true_iff.mpr
                                  constructor
                                  ·
                                    exact checked15
                                  ·
                                    exact checked16
                  ·
                    apply Bool.and_eq_true_iff.mpr
                    constructor
                    · decide +kernel
                    ·
                      apply Bool.and_eq_true_iff.mpr
                      constructor
                      · decide +kernel
                      ·
                        apply Bool.and_eq_true_iff.mpr
                        constructor
                        · decide +kernel
                        ·
                          apply Bool.and_eq_true_iff.mpr
                          constructor
                          · decide +kernel
                          ·
                            apply Bool.and_eq_true_iff.mpr
                            constructor
                            · decide +kernel
                            ·
                              apply Bool.and_eq_true_iff.mpr
                              constructor
                              · decide +kernel
                              ·
                                apply Bool.and_eq_true_iff.mpr
                                constructor
                                · decide +kernel
                                ·
                                  apply Bool.and_eq_true_iff.mpr
                                  constructor
                                  ·
                                    apply Bool.and_eq_true_iff.mpr
                                    constructor
                                    · decide +kernel
                                    ·
                                      apply Bool.and_eq_true_iff.mpr
                                      constructor
                                      · decide +kernel
                                      ·
                                        exact checked17
                                  ·
                                    exact checked18
                ·
                  apply Bool.and_eq_true_iff.mpr
                  constructor
                  · decide +kernel
                  ·
                    apply Bool.and_eq_true_iff.mpr
                    constructor
                    · decide +kernel
                    ·
                      apply Bool.and_eq_true_iff.mpr
                      constructor
                      · decide +kernel
                      ·
                        apply Bool.and_eq_true_iff.mpr
                        constructor
                        · decide +kernel
                        ·
                          apply Bool.and_eq_true_iff.mpr
                          constructor
                          · decide +kernel
                          ·
                            apply Bool.and_eq_true_iff.mpr
                            constructor
                            · decide +kernel
                            ·
                              apply Bool.and_eq_true_iff.mpr
                              constructor
                              · decide +kernel
                              ·
                                apply Bool.and_eq_true_iff.mpr
                                constructor
                                ·
                                  apply Bool.and_eq_true_iff.mpr
                                  constructor
                                  · decide +kernel
                                  ·
                                    apply Bool.and_eq_true_iff.mpr
                                    constructor
                                    · decide +kernel
                                    ·
                                      apply Bool.and_eq_true_iff.mpr
                                      constructor
                                      ·
                                        exact checked19
                                      ·
                                        exact checked20
                                ·
                                  exact checked21
              ·
                apply Bool.and_eq_true_iff.mpr
                constructor
                · decide +kernel
                ·
                  apply Bool.and_eq_true_iff.mpr
                  constructor
                  · decide +kernel
                  ·
                    apply Bool.and_eq_true_iff.mpr
                    constructor
                    · decide +kernel
                    ·
                      apply Bool.and_eq_true_iff.mpr
                      constructor
                      · decide +kernel
                      ·
                        apply Bool.and_eq_true_iff.mpr
                        constructor
                        · decide +kernel
                        ·
                          apply Bool.and_eq_true_iff.mpr
                          constructor
                          · decide +kernel
                          ·
                            apply Bool.and_eq_true_iff.mpr
                            constructor
                            · decide +kernel
                            ·
                              apply Bool.and_eq_true_iff.mpr
                              constructor
                              ·
                                apply Bool.and_eq_true_iff.mpr
                                constructor
                                · decide +kernel
                                ·
                                  apply Bool.and_eq_true_iff.mpr
                                  constructor
                                  · decide +kernel
                                  ·
                                    apply Bool.and_eq_true_iff.mpr
                                    constructor
                                    ·
                                      exact checked22
                                    ·
                                      exact checked23
                              ·
                                exact checked24
            ·
              apply Bool.and_eq_true_iff.mpr
              constructor
              · decide +kernel
              ·
                apply Bool.and_eq_true_iff.mpr
                constructor
                · decide +kernel
                ·
                  apply Bool.and_eq_true_iff.mpr
                  constructor
                  · decide +kernel
                  ·
                    apply Bool.and_eq_true_iff.mpr
                    constructor
                    · decide +kernel
                    ·
                      apply Bool.and_eq_true_iff.mpr
                      constructor
                      · decide +kernel
                      ·
                        apply Bool.and_eq_true_iff.mpr
                        constructor
                        · decide +kernel
                        ·
                          apply Bool.and_eq_true_iff.mpr
                          constructor
                          · decide +kernel
                          ·
                            apply Bool.and_eq_true_iff.mpr
                            constructor
                            · decide +kernel
                            ·
                              apply Bool.and_eq_true_iff.mpr
                              constructor
                              · decide +kernel
                              ·
                                apply Bool.and_eq_true_iff.mpr
                                constructor
                                · decide +kernel
                                ·
                                  apply Bool.and_eq_true_iff.mpr
                                  constructor
                                  · decide +kernel
                                  ·
                                    apply Bool.and_eq_true_iff.mpr
                                    constructor
                                    · decide +kernel
                                    ·
                                      apply Bool.and_eq_true_iff.mpr
                                      constructor
                                      · decide +kernel
                                      ·
                                        apply Bool.and_eq_true_iff.mpr
                                        constructor
                                        ·
                                          exact checked25
                                        ·
                                          exact checked26
          ·
            apply Bool.and_eq_true_iff.mpr
            constructor
            · decide +kernel
            ·
              apply Bool.and_eq_true_iff.mpr
              constructor
              · decide +kernel
              ·
                apply Bool.and_eq_true_iff.mpr
                constructor
                · decide +kernel
                ·
                  apply Bool.and_eq_true_iff.mpr
                  constructor
                  · decide +kernel
                  ·
                    apply Bool.and_eq_true_iff.mpr
                    constructor
                    · decide +kernel
                    ·
                      apply Bool.and_eq_true_iff.mpr
                      constructor
                      · decide +kernel
                      ·
                        apply Bool.and_eq_true_iff.mpr
                        constructor
                        · decide +kernel
                        ·
                          apply Bool.and_eq_true_iff.mpr
                          constructor
                          · decide +kernel
                          ·
                            apply Bool.and_eq_true_iff.mpr
                            constructor
                            · decide +kernel
                            ·
                              apply Bool.and_eq_true_iff.mpr
                              constructor
                              · decide +kernel
                              ·
                                apply Bool.and_eq_true_iff.mpr
                                constructor
                                ·
                                  apply Bool.and_eq_true_iff.mpr
                                  constructor
                                  ·
                                    apply Bool.and_eq_true_iff.mpr
                                    constructor
                                    ·
                                      exact checked27
                                    ·
                                      exact checked28
                                  ·
                                    exact checked29
                                ·
                                  exact checked30
        ·
          apply Bool.and_eq_true_iff.mpr
          constructor
          · decide +kernel
          ·
            apply Bool.and_eq_true_iff.mpr
            constructor
            · decide +kernel
            ·
              apply Bool.and_eq_true_iff.mpr
              constructor
              · decide +kernel
              ·
                apply Bool.and_eq_true_iff.mpr
                constructor
                · decide +kernel
                ·
                  apply Bool.and_eq_true_iff.mpr
                  constructor
                  · decide +kernel
                  ·
                    apply Bool.and_eq_true_iff.mpr
                    constructor
                    · decide +kernel
                    ·
                      apply Bool.and_eq_true_iff.mpr
                      constructor
                      · decide +kernel
                      ·
                        apply Bool.and_eq_true_iff.mpr
                        constructor
                        ·
                          apply Bool.and_eq_true_iff.mpr
                          constructor
                          ·
                            apply Bool.and_eq_true_iff.mpr
                            constructor
                            ·
                              exact checked31
                            ·
                              exact checked32
                          ·
                            exact checked33
                        ·
                          exact checked34
      ·
        apply Bool.and_eq_true_iff.mpr
        constructor
        · decide +kernel
        ·
          apply Bool.and_eq_true_iff.mpr
          constructor
          · decide +kernel
          ·
            apply Bool.and_eq_true_iff.mpr
            constructor
            · decide +kernel
            ·
              apply Bool.and_eq_true_iff.mpr
              constructor
              · decide +kernel
              ·
                apply Bool.and_eq_true_iff.mpr
                constructor
                · decide +kernel
                ·
                  apply Bool.and_eq_true_iff.mpr
                  constructor
                  · decide +kernel
                  ·
                    apply Bool.and_eq_true_iff.mpr
                    constructor
                    · decide +kernel
                    ·
                      apply Bool.and_eq_true_iff.mpr
                      constructor
                      · decide +kernel
                      ·
                        apply Bool.and_eq_true_iff.mpr
                        constructor
                        · decide +kernel
                        ·
                          apply Bool.and_eq_true_iff.mpr
                          constructor
                          · decide +kernel
                          ·
                            apply Bool.and_eq_true_iff.mpr
                            constructor
                            · decide +kernel
                            ·
                              apply Bool.and_eq_true_iff.mpr
                              constructor
                              · decide +kernel
                              ·
                                apply Bool.and_eq_true_iff.mpr
                                constructor
                                · decide +kernel
                                ·
                                  apply Bool.and_eq_true_iff.mpr
                                  constructor
                                  ·
                                    apply Bool.and_eq_true_iff.mpr
                                    constructor
                                    ·
                                      apply Bool.and_eq_true_iff.mpr
                                      constructor
                                      ·
                                        exact checked35
                                      ·
                                        exact checked36
                                    ·
                                      exact checked37
                                  ·
                                    exact checked38
    ·
      apply Bool.and_eq_true_iff.mpr
      constructor
      · decide +kernel
      ·
        apply Bool.and_eq_true_iff.mpr
        constructor
        · decide +kernel
        ·
          apply Bool.and_eq_true_iff.mpr
          constructor
          · decide +kernel
          ·
            apply Bool.and_eq_true_iff.mpr
            constructor
            · decide +kernel
            ·
              apply Bool.and_eq_true_iff.mpr
              constructor
              · decide +kernel
              ·
                apply Bool.and_eq_true_iff.mpr
                constructor
                · decide +kernel
                ·
                  apply Bool.and_eq_true_iff.mpr
                  constructor
                  · decide +kernel
                  ·
                    apply Bool.and_eq_true_iff.mpr
                    constructor
                    · decide +kernel
                    ·
                      apply Bool.and_eq_true_iff.mpr
                      constructor
                      · decide +kernel
                      ·
                        apply Bool.and_eq_true_iff.mpr
                        constructor
                        · decide +kernel
                        ·
                          apply Bool.and_eq_true_iff.mpr
                          constructor
                          ·
                            apply Bool.and_eq_true_iff.mpr
                            constructor
                            ·
                              apply Bool.and_eq_true_iff.mpr
                              constructor
                              ·
                                apply Bool.and_eq_true_iff.mpr
                                constructor
                                ·
                                  apply Bool.and_eq_true_iff.mpr
                                  constructor
                                  ·
                                    exact checked39
                                  ·
                                    exact checked40
                                ·
                                  exact checked41
                              ·
                                exact checked42
                            ·
                              exact checked43
                          ·
                            exact checked44
  ·
    apply Bool.and_eq_true_iff.mpr
    constructor
    · decide +kernel
    ·
      apply Bool.and_eq_true_iff.mpr
      constructor
      · decide +kernel
      ·
        apply Bool.and_eq_true_iff.mpr
        constructor
        · decide +kernel
        ·
          apply Bool.and_eq_true_iff.mpr
          constructor
          · decide +kernel
          ·
            apply Bool.and_eq_true_iff.mpr
            constructor
            · decide +kernel
            ·
              apply Bool.and_eq_true_iff.mpr
              constructor
              · decide +kernel
              ·
                apply Bool.and_eq_true_iff.mpr
                constructor
                · decide +kernel
                ·
                  apply Bool.and_eq_true_iff.mpr
                  constructor
                  ·
                    apply Bool.and_eq_true_iff.mpr
                    constructor
                    ·
                      apply Bool.and_eq_true_iff.mpr
                      constructor
                      ·
                        apply Bool.and_eq_true_iff.mpr
                        constructor
                        ·
                          apply Bool.and_eq_true_iff.mpr
                          constructor
                          ·
                            exact checked45
                          ·
                            exact checked46
                        ·
                          exact checked47
                      ·
                        exact checked48
                    ·
                      exact checked49
                  ·
                    exact checked50

/-- The fixed disjoint pair suffices to reduce the support to the nine explicit types. -/
theorem support_type {s : Pack → Bool} (hs : Admissible s)
    (h0 : s 0 = true) (h19 : s 19 = true) : ∃ w : TypeWitness, w.sound s := by
  have hf : (⟨524289#35, 0#35⟩ : Cube).agrees s := by
    intro a
    constructor
    · have bit : ∀ a : Pack, (524289#35 : Mask).getLsbD a.val = true →
          a = 0 ∨ a = 19 := by decide +kernel
      intro ha
      rcases bit a ha with h | h
      · simpa [h] using h0
      · simpa [h] using h19
    · simp
  exact tree.sound checked hf hs

end SevenCoupon
