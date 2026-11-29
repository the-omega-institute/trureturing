# Byrne–Sherwood–Wilmarth Conjecture 2

For every positive natural number `n`, `complete_glove_number n` states that the least used-glove cost of an exact clean handshake schedule for the complete graph on `n` players is `n - 1`.

The lower bound uses the endpoint graph on players and a dummy vertex. A first-contact marking in one component and a last-contact marking in another leave two unmarked players when fewer than `n - 1` gloves are used. Their handshake cannot be one-glove, and a two-glove handshake transfers a persistent label across the components through the exact union transition. The upper construction uses one glove on each of the first `n - 1` players, schedules all handshakes among those players first, and then schedules their one-glove handshakes with the last player. The `n = 1` schedule is empty and has cost zero.

Source: Byrne, Sherwood and Wilmarth, *Clean handshake sequences*, arXiv:2610.17602v2, Conjecture 2 and Section 3.3.2.
