using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class HaslegraveBipartiteInequalitiesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/EdgeLabeling/HaslegraveBipartiteInequalities.";
    private static readonly LibraryNoteRef Harrington =
        LibraryNoteRef.Create("D5/L/GraphInvariants/harringtonetal2021indices");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bipartite sign change and an odd-center fold bound the two graph indices.",
        H("Bounds for the two indices of a bipartite graph"),
        Blocks(
            Describe.Lean(DescribeId.Create("sumindex-le-twice-diffindex"),
                DeclarationHandle.Create(Prefix + "sumIndex_le_twice_diffIndex"),
                H("At most two sums for each difference"),
                StatementSource.FromAuthor(Disp(Seq(Seq(Operatorname, Grp(F.Id("Bipartite"))), Open,
                    F.Id("G"), Close, Sp, Implies, Sp, Sp, Seq(Operatorname, Grp(F.Id("sum"))), Open,
                    F.Id("G"), Close, Sp, Leq, Sp, Sp, D(2), Times, Sp, Seq(Operatorname,
                    Grp(F.Id("dif"))), Open, F.Id("G"), Close))),
                AssessedProvenance.FromLiterature(Harrington),
                Blocks(Paragraph(Text("Translate a difference-minimizing labeling into the positive integers and "
                    + "negate the labels on one part. Each sum in the new injection is one of the two "
                    + "signed versions of an old absolute difference. This is the bound in Harrington "
                    + "et al., Theorem 3.3."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diffindex-le-sumindex-sub-one"),
                DeclarationHandle.Create(Prefix + "diffIndex_le_sumIndex_sub_one"),
                H("At least two sums permit one collision"),
                StatementSource.FromAuthor(Disp(Seq(Open, Seq(Operatorname, Grp(F.Id("Bipartite"))), Open,
                    F.Id("G"), Close, Sp, Land, Sp, Sp, D(2), Leq, Sp, Seq(Operatorname,
                    Grp(F.Id("sum"))), Open, F.Id("G"), Close, Close, Sp, Implies, Sp, Sp,
                    Seq(Operatorname, Grp(F.Id("dif"))), Open, F.Id("G"), Close, Sp, Leq, Sp, Sp,
                    Seq(Operatorname, Grp(F.Id("sum"))), Open, F.Id("G"), Close, Minus, D(1)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Shift the sums by a chosen sum and divide by their positive gcd. The "
                    + "normalized set contains zero and an odd element t. Reflected labels have "
                    + "quotients relative to a representative in each component. Double the quotients "
                    + "and add t on one side to separate the parts by parity. Translate the "
                    + "components to obtain a global injection. Its absolute differences are the "
                    + "folded values |2z−t|, with zero and t giving the same value."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diffindex-eq-one-of-sumindex-eq-one"),
                DeclarationHandle.Create(Prefix + "diffIndex_eq_one_of_sumIndex_eq_one"),
                H("A sum index of one forces a difference index of one"),
                StatementSource.FromAuthor(Disp(Seq(Seq(Operatorname, Grp(F.Id("sum"))), Open, F.Id("G"),
                    Close, Eq, D(1), Sp, Implies, Sp, Sp, Seq(Operatorname, Grp(F.Id("dif"))), Open,
                    F.Id("G"), Close, Eq, D(1)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A sum-minimizing labeling gives at most one neighbor at each vertex. The graph "
                    + "is a nonempty matching together with isolated vertices. Label edge endpoints "
                    + "by disjoint consecutive pairs of integers."))), DescribeRole.Theorem))));
}
