using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks;

internal sealed class Q61IncHaltLossCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate";
    private const string Digest =
        "Independent exact checker and attaining words for guarded increment-halt returns.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Loss certificates for short guarded increment–halt returns"),
        Blocks(
            Paragraph(Text("In the increment–halt instance for Meyerovitch and Young's Question 6.1, a "
                + "guarded return starts at P, follows compiler branches through Cleanup, and ends with one "
                + "closing mark. Each edge counts toward the duration, including the mark. The initial "
                + "Bob score is (min(v+y,v), v+y, v) with v real and y in [−2,2]. Gain throughout this "
                + "module means nine times the change in the unrewarded physical mean score. "
                + "https://arxiv.org/html/2603.21449v1#S6.Thmlemma1 "
                + "https://github.com/the-omega-institute/trureturing-source-theories/pull/63")),
            Describe.Lean(
                DescribeId.Create("envelope-maximum"),
                DeclarationHandle.Create(Module + ".Pair.rawMaximum"),
                H("Two triples bound the gain over the input interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a pair of triples A and B, the envelope in column j is "
                        + "min(Y + 6 + Aⱼ, Bⱼ), with Y = 3y. The checker first evaluates this envelope "
                        + "at −6 and 6 to get normalized readouts L and U. These readouts reconstruct the "
                        + "same envelope on the entire interval, even for arbitrary supplied triples.")),
                    Paragraph(Text("Subtracting the input sum (Y + min(Y,0)) from the sum of the "
                        + "three envelope coordinates gives a piecewise affine gain. The checker "
                        + "takes its exact maximum over −6, 0, 6 and the three kinks Uⱼ − Lⱼ − 6 "
                        + "using ℤ[√2] arithmetic."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("phase-and-length-cutoff"),
                DeclarationHandle.Create(Module + ".remaining"),
                H("The current phase gives a lower bound on final length"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The lower bounds on edges still needed, including the closing mark, "
                        + "are 9, 8, 7, 6, 5, 4, 3, 2 and 1 for P, X, Y, Seed, Q0, Left, Right, Halt "
                        + "and Cleanup, respectively. After n edges at phase p, every completion has "
                        + "total length at least n + remaining(p). That bound never decreases along an "
                        + "unmarked guarded edge. Every guarded return has length at least 9.")),
                    Paragraph(Text("Each unrewarded edge has nonpositive diagonal sum, so appending an "
                        + "edge cannot increase the raw mean. The gain targets are nondecreasing with "
                        + "length. A prefix whose gain is strictly below the target for n + remaining(p) "
                        + "stays below the target at any eligible final length."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("independent-layer-check"),
                DeclarationHandle.Create(Module + ".checkLayer"),
                H("The checker recomputes every successor"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every supplied pair in each phase bucket at elapsed length n, "
                        + "the checker enumerates all guarded compiler branches from that phase and "
                        + "advances both triples by the exact min-plus update. It checks every closing "
                        + "branch against the target at length n + 1.")),
                    Paragraph(Text("An unmarked successor with earliest possible finish after 18 can be "
                        + "discarded. Otherwise, an absent hint requires a strict gain cutoff at its "
                        + "earliest possible finish. An index hint must resolve in the destination phase "
                        + "bucket at layer n + 1, and the indexed pair must dominate the successor in "
                        + "all six coordinates. Each comparison is recomputed from the supplied data."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("checked-frontier-invariant"),
                DeclarationHandle.Create(Module + ".frontier_invariant"),
                H("Accepted layers cover every eligible guarded prefix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any accepted frontiers and hints, every actual prefix with "
                    + "n + remaining(p) at most 18 is strictly below its cutoff on the full physical input "
                    + "interval, or has its two exact endpoint triples dominated by a pair in its "
                    + "own phase and length bucket. The proof starts from the exact empty-word pair at P. "
                    + "Min-plus monotonicity preserves the dominance under each legal step."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("guarded-return-upper-bound"),
                DeclarationHandle.Create(Module + ".shortReturn_gain_le"),
                H("Accepted layers bound each guarded short return"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A graph walk from P to Cleanup consisting of unmarked guarded "
                    + "edges, followed by any compiler closing branch, is a ShortReturn. If the layers "
                    + "are accepted, every such return of length n at most 18 has gain at most target(n) "
                    + "for every real v and every y in [−2,2]. The checker treats the closing mark "
                    + "as terminal."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("literal-attaining-words"),
                DeclarationHandle.Create(Module + ".target_attained"),
                H("A literal word reaches the target at each duration"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Each operation is followed by its zero-based compiler branch index "
                        + "in brackets. The kernel checks word length, legality, the input interval, "
                        + "every score checkpoint and equality to the target. The common offset v is zero "
                        + "in these traces.")),
                    Paragraph(Text("9 edges, y = 0. prelude[4], afterX[4], seed[1], startMachine[5], "
                        + "incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], close[0].")),
                    Paragraph(Text("10 edges, y = 2 − √2. advanceX[1], prelude[4], afterX[10], seed[1], "
                        + "startMachine[5], incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], "
                        + "close[0].")),
                    Paragraph(Text("11 edges, y = 0. advanceX[1], prelude[4], clearX[4], afterX[4], seed[1], "
                        + "startMachine[5], incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], "
                        + "close[0].")),
                    Paragraph(Text("12 edges, y = 0. prelude[4], afterX[4], seed[1], startMachine[5], "
                        + "incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], cleanup[1], cleanup[5], "
                        + "cleanup[1], close[2].")),
                    Paragraph(Text("13 edges, y = 2 − √2. advanceX[1], prelude[4], afterX[10], seed[1], "
                        + "startMachine[5], incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], "
                        + "cleanup[1], cleanup[5], cleanup[1], close[2].")),
                    Paragraph(Text("14 edges, y = 0. prelude[4], afterX[4], seed[1], startMachine[5], "
                        + "incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], cleanup[1], cleanup[5], "
                        + "cleanup[1], cleanup[5], cleanup[5], close[0].")),
                    Paragraph(Text("15 edges, y = 2 − √2. advanceX[1], prelude[4], afterX[10], seed[1], "
                        + "startMachine[5], incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], "
                        + "cleanup[1], cleanup[5], cleanup[1], cleanup[5], cleanup[5], close[0].")),
                    Paragraph(Text("16 edges, y = 0. advanceX[1], prelude[4], clearX[4], afterX[4], seed[1], "
                        + "startMachine[5], incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], "
                        + "cleanup[1], cleanup[5], cleanup[1], cleanup[5], cleanup[5], close[0].")),
                    Paragraph(Text("17 edges, y = 5 − 3√2. advanceX[4], advanceX[1], advanceX[1], "
                        + "prelude[4], afterX[10], seed[1], startMachine[5], incEntry[5], incFirstExit[1], "
                        + "incSecondExit[5], halt[5], cleanup[1], cleanup[5], cleanup[1], cleanup[5], "
                        + "cleanup[5], close[0].")),
                    Paragraph(Text("18 edges, y = 0. prelude[4], afterX[4], seed[1], seedLoop[1], "
                        + "startMachine[5], incEntry[5], incBulk[2], incBulk[0], incBulk[2], incBulk[0], "
                        + "incBulk[2], incBulk[2], incFirstExit[1], incTransfer[1], incTransfer[1], "
                        + "incSecondExit[5], halt[5], close[2].")),
                    Paragraph(Text("In gain units the attained targets are 42 − 30√2 for lengths 9–11, "
                        + "−30 + 21√2 for 12–13, 21 − 15√2 for 14–17, and 195 − 138√2 for 18."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-upper-check"),
                DeclarationHandle.Create(Module + ".FiniteUpperCheck"),
                H("The concrete upper certificate remains a hypothesis"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("FiniteUpperCheck asks for frontiers and hints whose layer zero "
                    + "equals the prescribed start frontier and whose checks all return true for "
                    + "elapsed layers 0 through 17. The start frontier has the two endpoint triples "
                    + "(−6,−6,0) and (0,6,0) as one pair at P and empty buckets at the other phases. "
                    + "Existence of data passing all eighteen checks remains to be proved."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("conditional-short-return-table"),
                DeclarationHandle.Create(Module + ".shortReturn_table"),
                H("The finite upper check suffices for exact maxima"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given FiniteUpperCheck, the target at each length from 9 through "
                    + "18 is an upper bound for all guarded returns and all allowed inputs. At each "
                    + "length the attaining word and input difference work for every common offset v. "
                    + "The corresponding minimum unrewarded physical mean loss is the negative of the "
                    + "target divided by nine, under the same hypothesis."))),
                DescribeRole.Theorem))));
}
