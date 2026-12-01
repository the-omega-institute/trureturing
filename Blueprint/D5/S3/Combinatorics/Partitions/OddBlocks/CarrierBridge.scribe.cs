using static StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.OddBlocks;

internal sealed class CarrierBridgeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/ehrenborghapphedmarkhettle2017boxpolynomials");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "The odd-partition bijection supplies the decorated fixed pairs of Corollary 4.7.",
            "external-open-problem-resolution"),
        H("Odd partitions and decorated fixed pairs"),
        Blocks(
            Entry("minimumParity_iff", "Minimum parity is preserved by relabeling",
                "Relabel each block by the natural value of its finite labels. The minimum and the number of preceding blocks are preserved.",
                DescribeRole.Theorem),
            Entry("literal_q94_false", "The printed target fails at one excess label",
                "At m = r = 1, the paper’s target is the single block {1, 2}. Two odd blocks cannot cover three labels, so this fiber has size zero and the requested size is two.",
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
                "Every moved pair cancels. Every fixed pair contributes one and has 2^m decorations. Carlitz and Riordan give the normalized signed convolution for even m in equation (18) by generating functions. The involution and the odd-block bijection provide the combinatorial proof. <https://doi.org/10.4153/CJM-1963-010-8>",
                DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Entry(string name, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("odd-blocks-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title), Statement(name),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);

    private static StatementSource Statement(string name)
    {
        var m = V("m");
        var r = V("r");
        var k = V("k");
        var bits = Seq(Open, Call("Fin", m), Sp, To, Sp, V("Bool"), Close);
        Formula? formula = name switch
        {
            "literal_q94_false" => Seq(Neg, Sp, V("literalClaim")),
            "literal_q94_iff" => Seq(Call("LiteralUniformFibers", m, r), Sp, Iff, Sp, Call("Even", m), Sp, Lor, Sp, Equal(r, D(0))),
            "oddBlocksEquiv" => Seq(Call("OddPartitions", r, m), Sp, Equiv, Sp, bits, Sp, Times, Sp, Call("EvenMinimumPartition", r, m)),
            "oddBlocksFixedPairEquiv" => Seq(Call("OddPartitions", r, m), Sp, Equiv, Sp, bits, Sp, Times, Sp, Call("FixedPairs", r, m)),
            "corollary_4_7" => Equal(Call("card", Call("OddPartitions", r, m)), Seq(new Formula.Power(D(2), m), Sp, new Formula.Subscript(Sum, Seq(D(0), Sp, Leq, Sp, k, Sp, Leq, Sp, m)), Sp, new Formula.Power(Seq(Open, Minus, D(1), Close), k), Sp, Call("S", Add(k, r), r), Sp, Call("S", Add(Subtract(m, k), r), r))),
            _ => null
        };
        return formula is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(Disp(formula));
    }

    private static Formula V(string name) => StrataLint.Scribe.FormulaDsl.Id(name);
}
