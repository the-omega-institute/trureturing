using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Digit;

internal sealed class ThueMorseShiftStateCountDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Digit/ThueMorseShiftStateCount.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Digit/moradi2026linearsubsequences");

    public DocumentDefinition Create() =>
        DocumentDefinition.Create(ScribeNode.Create(
            "The exact minimum state count for every binary Thue–Morse shift.",
            H("Minimum state counts of binary Thue–Morse shifts"),
            Blocks(
                Paragraph(Text(
                    "Let t(n) be the number of ones in the binary expansion of the natural number n, modulo two, "
                    + "with t(0) = 0. Write W for the set of all finite words over {0, 1}. For w = w₁…wₖ, "
                    + "let [w]₂ be the most-significant-digit-first value w₁ 2^(k−1) + … + wₖ. "
                    + "The empty word has value zero, and any number of leading zeros is allowed. "
                    + "At shift c the required output on w is t([w]₂ + c).")),
                Describe.Lean(
                    DescribeId.Create("thue-morse-shift-state-count-formula"),
                    DeclarationHandle.Create(Prefix + "stateCount"),
                    H("Finite carry-parity formula"),
                    StatementSource.FromAuthor(CountFormula()),
                    AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text(
                            "For c ∈ ℕ let L be its binary bit length, with L = 0 at c = 0, and put M = 2^L. "
                            + "The offset set S(c) is the union of {floor(c / 2^k), ceil(c / 2^k)} "
                            + "over all integers k from 0 through L. In particular, 0 and c belong to S(c).")),
                        Paragraph(Text(
                            "For each integer 0 ≤ r < M take e = 0, and also take e = 1 when r + c ≥ M. "
                            + "The Boolean row B_c(r,e) has entry t((r + s) mod M) ⊕ t(r) ⊕ (e · 1_{r+s≥M}) "
                            + "at each s ∈ S(c), where ⊕ is XOR and 1_{r+s≥M} is the carry indicator. "
                            + "Rows are identified by equality at every offset. The offset-zero entry is zero, "
                            + "and the sole row at c = 0 gives stateCount(0) = 2."))),
                    DescribeRole.Definition),
                Describe.Lean(
                    DescribeId.Create("thue-morse-shift-state-count-residual"),
                    DeclarationHandle.Create(Prefix + "residual_eq_iff_profile_eq"),
                    H("All-word residual equivalence"),
                    StatementSource.FromAuthor(ResidualFormula()),
                    AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text(
                            "For c,n ∈ ℕ and w ∈ W, R(c,n,w) = t(n · 2^|w| + [w]₂ + c) is the shifted parity "
                            + "after a prefix of value n followed by w. The equivalence compares all suffixes "
                            + "in W and all offsets in S(c), for each c,n,m ∈ ℕ.")),
                        Paragraph(Text(
                            "For a suffix of length k and value v its offset is floor((c + v) / 2^k). "
                            + "Dyadic splitting XORs the same low-bit parity t((c + v) mod 2^k) on both sides. "
                            + "Every offset has a fixed-width witness with v = 0 or v = 2^k − 1 and k ≤ L. "
                            + "Widths greater than L give offset zero or one, with one possible only for c > 0."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("thue-morse-shift-state-count-exact"),
                    DeclarationHandle.Create(Prefix + "exact_state_count"),
                    H("Attainment and universal lower bound"),
                    StatementSource.FromAuthor(ExactFormula()),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(
                        Paragraph(Text(
                            "Section 4.2, Open Problem 2 of the acknowledged preprint asks for the exact minimum. "
                            + "The formula and proof are derived in this repository.")),
                        Paragraph(Text(
                            "For every c ∈ ℕ, let A_c be the constructed deterministic finite automaton with Boolean "
                            + "output (DFAO), with state set Q_c. DFAO(Q) denotes all deterministic automata "
                            + "on the finite state type Q with binary input and Boolean output. Q may be in any "
                            + "universe. For a machine A, run(A,w) is the state reached from its initial state "
                            + "after reading w, and out(A,w) is the output at that state.")),
                        Paragraph(Text(
                            "The machine stores a pair consisting of the parity t(n) at offset zero and the row "
                            + "s ↦ t(n + s) ⊕ t(n), where n is the prefix value. Writing n = uM + r yields "
                            + "B_c(r,e) with e the XOR of t(u) and t(u + 1) when r + c ≥ M. When r + c < M, "
                            + "all s ∈ S(c) satisfy r + s < M, so every such tuple can use e = 0 even when "
                            + "the high XOR is 1. The adjacent parity pairs at u = 0, 1, 2, 5 realize all four "
                            + "pairs, so each allowed row is attained with both parities at offset zero.")),
                        Paragraph(Text(
                            "The initial state represents n = 0. For each input bit b ∈ {0, 1}, "
                            + "the new full profile at s reads the old profile at floor((s + b) / 2) and XORs "
                            + "(s + b) mod 2. The new profile represents 2n + b. The output reads offset c. "
                            + "A suffix witnessing a differing offset distinguishes the corresponding prefixes "
                            + "in every correct machine."))),
                    DescribeRole.Theorem,
                    openProblemResolutionClaim: new OpenProblemResolutionClaim(
                        ProblemSlugRef.Create("moradi-rampersad-shallit-2026-binary-thue-morse-shift"),
                        ResolutionKind.Proved))),
            [
                DocumentEdge.Dependency.Create(GidRef.Create("D5/S0/Automata/DFAOStateLowerBound")),
                DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Words/ThueMorseDyadic"))
            ]));

    private static Formula CountFormula()
    {
        var c = F.Id("c");
        var r = F.Id("r");
        var e = F.Id("e");
        var modulus = F.Id("M");
        return F.Disp(F.Seq(
            Call("stateCount", c), F.Eq, F.D(2), F.Cdot, F.Lvert,
            F.OpenBrace, F.Id("B"), F.Underscore, F.Grp(c), F.Open, r, F.Comma, e, F.Close,
            F.Mid, F.D(0), F.Le, F.Sp, r, F.Lt, modulus, F.Comma, F.Sp,
            e, F.InMacro, F.OpenBrace, F.D(0), F.Comma, F.D(1), F.CloseBrace, F.Comma, F.Sp,
            F.Open, e, F.Eq, F.D(0), F.Lor, F.Sp, r, F.Plus, c, F.Ge, F.Sp, modulus, F.Close,
            F.CloseBrace, F.Rvert));
    }

    private static Formula ResidualFormula()
    {
        var c = F.Id("c");
        var n = F.Id("n");
        var m = F.Id("m");
        var w = F.Id("w");
        var s = F.Id("s");
        return F.Disp(F.Seq(
            F.Forall, F.Sp, c, F.Comma, n, F.Comma, m, F.InMacro, F.Mathbb, F.Grp(F.Id("N")), F.Comma, F.Quad,
            F.Open, F.Forall, F.Sp, w, F.InMacro, F.Sp, F.Id("W"), F.Comma, F.Sp,
            Call("R", c, n, w), F.Eq, Call("R", c, m, w), F.Close, F.Iff,
            F.Open, F.Forall, F.Sp, s, F.InMacro, F.Sp, Call("S", c), F.Comma, F.Sp,
            Call("t", Add(n, s)), F.Eq, Call("t", Add(m, s)), F.Close));
    }

    private static Formula ExactFormula()
    {
        var c = F.Id("c");
        var w = F.Id("w");
        var q = F.Id("q");
        var states = F.Id("Q");
        var competitor = F.Id("A");
        var words = F.Id("W");
        var constructed = F.Seq(competitor, F.Underscore, F.Grp(c));
        var constructedStates = F.Seq(states, F.Underscore, F.Grp(c));
        var count = Call("stateCount", c);
        var target = Call("t", F.Seq(F.OpenBracket, w, F.CloseBracket, F.Underscore, F.D(2), F.Plus, c));
        return F.Disp(new Formula.Aligned([
            F.Seq(F.Amp, F.Forall, F.Sp, c, F.InMacro, F.Mathbb, F.Grp(F.Id("N")), F.Comma, F.Quad, F.Open),
            F.Seq(F.Amp, F.Lvert, F.Sp, constructedStates, F.Rvert, F.Eq, count),
            F.Seq(F.Amp, F.Land, F.Sp, F.Open, F.Forall, F.Sp, w, F.InMacro, F.Sp, words, F.Comma, F.Sp,
                Call("out", constructed, w), F.Eq, target, F.Close),
            F.Seq(F.Amp, F.Land, F.Sp, F.Open, F.Forall, F.Sp, q, F.InMacro, F.Sp, constructedStates,
                F.Comma, F.Sp, F.Exists, F.Sp, w, F.InMacro, F.Sp, words, F.Comma, F.Sp,
                Call("run", constructed, w), F.Eq, q, F.Close),
            F.Seq(F.Amp, F.Land, F.Sp, F.Open, F.Forall, F.Sp, states, F.Thin, F.Text, F.Grp(F.Id("finite")),
                F.Comma, F.Sp, F.Forall, F.Sp, competitor, F.InMacro, F.Sp, Call("DFAO", states), F.Comma),
            F.Seq(F.Amp, F.Quad, F.Open, F.Forall, F.Sp, w, F.InMacro, F.Sp, words, F.Comma, F.Sp,
                Call("out", competitor, w), F.Eq, target, F.Close, F.Implies, F.Sp,
                count, F.Le, F.Lvert, F.Sp, states, F.Rvert, F.Close, F.Close),
        ]));
    }
}
