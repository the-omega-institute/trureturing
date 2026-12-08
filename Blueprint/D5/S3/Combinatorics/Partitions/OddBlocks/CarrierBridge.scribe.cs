using static StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.OddBlocks;

internal sealed class CarrierBridgeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/ehrenborghapphedmarkhettle2017boxpolynomials");

    private static readonly LibraryNoteRef CentralDifferences =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/carlitzriordan1963centraldifferences");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "The odd-partition bijection supplies the decorated fixed pairs of Corollary 4.7.",
            "unbounded-symbolic-proof"),
        H("Odd partitions and decorated fixed pairs"),
        Blocks(
            Entry("minimumParity_iff", "Minimum parity is preserved by relabeling",
                "Relabel each block by the natural value of its finite labels. The minimum and the number of preceding blocks are preserved.",
                DescribeRole.Theorem),
            Entry("literal_q94_false", "The printed target fails at one excess label",
                "Source(m, r) partitions the zero-based ground set of size m + 2r into 2r odd blocks. LiteralTarget(m, r) partitions the zero-based ground set of size m + r into r blocks whose minima have the parity of their indices in increasing order of minima. At m = r = 1, the paper’s target is the single block {1, 2} in one-based labels. Two odd blocks cannot cover three labels, so this fiber has size zero and the requested size is two.",
                DescribeRole.Theorem),
            Entry("literal_q94_iff", "Exact domain of the printed fiber statement",
                "The literal uniform fiber property holds exactly when m is even or r is zero. For odd m and positive r, use r − 1 initial singleton blocks and one final block containing all remaining labels.",
                DescribeRole.Theorem),
            Entry("oddBlocksEquiv", "Odd partitions and decorated corrected targets",
                "Relabel to natural labels, apply the Q9.4 bijection, and relabel the corrected target back. The two relabelings preserve the partition, its ordered minima, and the parity of its final segment.",
                DescribeRole.Definition),
            Entry("oddBlocksFixedPairEquiv", "Odd partitions and decorated actual fixed pairs",
                "Compose the corrected bijection with the inverse fixed-point equivalence. Every one of the m bits remains free and the pair lies on the actual signed partition carrier.",
                DescribeRole.Definition),
            Entry("corollary_4_7", "Corollary 4.7 by sign reversal",
                "Every moved pair cancels. Every fixed pair contributes one and has 2^m decorations. Carlitz and Riordan's equation (18), printed page 97, gives the normalized signed convolution by generating functions for even m and r ≥ 1. The involution and the odd-block bijection give the combinatorial proof on the actual carriers for all natural m and r.",
                DescribeRole.Theorem, CentralDifferences)
        ), []));

    private static DocumentBlock Entry(string name, string title, string prose, DescribeRole role,
        LibraryNoteRef? additionalSource = null) =>
        Describe.Lean(DescribeId.Create("odd-blocks-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title), Statement(name),
            additionalSource is null
                ? AssessedProvenance.FromRepo(Source)
                : AssessedProvenance.FromRepo(Source, additionalSource),
            Blocks(Paragraph(Text(prose))), role);

    private static StatementSource Statement(string name)
    {
        var m = V("m");
        var r = V("r");
        var k = V("k");
        var parameters = Seq(Forall, Sp, m, Comma, Sp, r, Colon, Sp, Mathbb, Grp(V("N")), Comma, Sp);
        var bits = Seq(Open, Call("Fin", m), Sp, To, Sp, V("Bool"), Close);
        Formula? formula = name switch
        {
            "literal_q94_false" => Seq(Neg, Sp, Open, parameters, LiteralUniformFibers(m, r), Close),
            "literal_q94_iff" => Seq(Open, LiteralUniformFibers(m, r), Close, Sp, Iff, Sp,
                Open, Call("Even", m), Sp, Lor, Sp, Equal(r, D(0)), Close),
            "oddBlocksEquiv" => Seq(Call("OddPartitions", r, m), Sp, Equiv, Sp, bits, Sp, Times, Sp, Call("EvenMinimumPartition", r, m)),
            "oddBlocksFixedPairEquiv" => Seq(Call("OddPartitions", r, m), Sp, Equiv, Sp, bits, Sp, Times, Sp, Call("FixedPairs", r, m)),
            "corollary_4_7" => Equal(Call("card", Call("OddPartitions", r, m)), Seq(new Formula.Power(D(2), m), Sp, new Formula.Subscript(Sum, Seq(D(0), Sp, Leq, Sp, k, Sp, Leq, Sp, m)), Sp, new Formula.Power(Seq(Open, Minus, D(1), Close), k), Sp, Call("S", Add(k, r), r), Sp, Call("S", Add(Subtract(m, k), r), r))),
            _ => null
        };
        if (formula is null)
            return StatementSource.WithoutFormula();
        return StatementSource.FromAuthor(Disp(name == "literal_q94_false" ? formula : Seq(parameters, formula)));
    }

    private static Formula LiteralUniformFibers(Formula m, Formula r)
    {
        var f = V("f");
        var p = V("P");
        var q = V("Q");
        var source = Call("Source", m, r);
        var target = Call("LiteralTarget", m, r);
        var fiber = Seq(OpenBrace, q, Colon, Sp, source, Sp, Mid, Sp, Equal(Call("f", q), p), CloseBrace);
        return Seq(Exists, Sp, f, Colon, Sp, source, Sp, To, Sp, target, Comma, Sp,
            Forall, Sp, p, Colon, Sp, target, Comma, Sp,
            Equal(Call("card", fiber), new Formula.Power(D(2), m)));
    }

    private static Formula V(string name) => StrataLint.Scribe.FormulaDsl.Id(name);
}
