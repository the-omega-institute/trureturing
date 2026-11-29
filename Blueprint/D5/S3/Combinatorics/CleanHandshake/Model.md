# Clean handshake schedules

The exact finite model has one schedule slot for each prescribed edge, and `Schedule.covers` records a unique slot for every edge. A move is a one-glove or two-glove choice of oriented sides. Directly touched sides gain the touching player's label, the two-glove outside sides exchange their union, and untouched sides retain their labels. A clean trace starts with empty labels and requires every direct touch to meet a singleton contamination condition. The used-glove cost counts each physical glove once.

The source equations are implemented by `D5.S3.Combinatorics.CleanHandshake.Move.Transition`, and direct-touch persistence and uniqueness are proved by `D5.S3.Combinatorics.CleanHandshake.Schedule.CleanTrace.touch_unique`.

Source: Byrne, Sherwood and Wilmarth, *Clean handshake sequences*, arXiv:2610.17602v2, Definition 1.
