using static StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.OddBlocks;

internal sealed class PartitionInvolutionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/OddBlocks/PartitionInvolution";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/ehrenborghapphedmarkhettle2017boxpolynomials");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Transport of the first paired cut gives an involution on actual partition pairs.",
            "external-open-problem-resolution"),
        H("Sign reversal on actual Stirling partition pairs"),
        Blocks(
            Entry("partitionInvolute", "The partition-pair involution",
                "The carrier contains pairs of r-block partitions of ground sets of sizes r + k and r + m − k, indexed by 0 ≤ k ≤ m. Encode both partitions by restricted-growth words, move the first paired cut, then recover each partition by equality of labels.",
                DescribeRole.Definition),
            Entry("partitionInvolute_involutive", "The map restores each pair on reapplication",
                "The word encoding and the partition decoding are inverse. Moving the same cut back recovers both original partitions.",
                DescribeRole.Theorem),
            Entry("partitionInvolute_sign_flip", "The sign reverses on every moved pair",
                "The cut moves by one in either direction, so the parity of k changes and the sign (−1)^k is negated.",
                DescribeRole.Theorem),
            Entry("partitionInvolute_fixed_sign", "All survivors have positive sign",
                "The cuts are terminal and their lengths even, so k = m is even. The second partition is discrete. This includes the empty pair at m = r = 0.",
                DescribeRole.Theorem),
            Entry("partitionFixedEquiv", "The fixed pairs and the corrected target",
                "The first partition retains all letters in the surviving segments. Their even lengths are equivalent to minima parity together with even total excess, including the final segment.",
                DescribeRole.Definition)
        ), []));

    private static DocumentBlock Entry(string name, string title, string prose, DescribeRole role,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("odd-blocks-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title), Statement(name),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role,
            openProblemResolutionClaim: resolution);

    private static StatementSource Statement(string name)
    {
        var m = V("m");
        var r = V("r");
        var p = V("p");
        var pairs = Call("PartitionPairs", r, m);
        var i = Call("partitionInvolute", p);
        var forEachPair = Seq(Forall, Sp, p, Colon, Sp, pairs, Comma, Sp);
        Formula? formula = name switch
        {
            "partitionInvolute" => Seq(pairs, Sp, To, Sp, pairs),
            "partitionInvolute_involutive" => Seq(forEachPair, Equal(Call("partitionInvolute", i), p)),
            "partitionInvolute_sign_flip" => Seq(forEachPair, NotEqual(i, p), Sp, To, Sp,
                Equal(Call("sign", i), Seq(Minus, Call("sign", p)))),
            "partitionInvolute_fixed_sign" => Seq(forEachPair, Equal(i, p), Sp, To, Sp,
                Equal(Call("sign", p), D(1))),
            "partitionFixedEquiv" => Seq(Call("FixedPairs", r, m), Sp, Equiv, Sp, Call("EvenMinimumPartition", r, m)),
            _ => null
        };
        return formula is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(
            Disp(Seq(Forall, Sp, r, Comma, Sp, m, Colon, Sp, Mathbb, Grp(V("N")), Comma, Sp, formula)));
    }

    private static Formula V(string name) => StrataLint.Scribe.FormulaDsl.Id(name);
}
