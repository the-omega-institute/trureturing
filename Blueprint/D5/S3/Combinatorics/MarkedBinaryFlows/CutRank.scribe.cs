using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MarkedBinaryFlows;

internal sealed class CutRankDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rational rank of the decoded two-replica character matrix.",
        H("A normal form for signed cut matrices"),
        Blocks(
            Paragraph(Text("Take finite binary vector spaces D, U and V and a bilinear pairing "
                + "B on U times V. A row decodes to two interface values in D and two local values "
                + "in U. Each column decodes in the same way with local values in V. A failed "
                + "decode or mismatched interface gives a zero entry. Otherwise the entry is the "
                + "binary character of the two crossed pairings, multiplied by the row and column signs.")),
            Describe.Lean(DescribeId.Create("raw-cut-normal-form-rank"),
                DeclarationHandle.Create("D5/S3/Combinatorics/MarkedBinaryFlows/CutRank.rank_rawFourState"),
                H("Exact rational rank with zero padding and signed copies"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("RationalRank", F.Id("rawFourState")), Eq,
                    Call("Pow", Num(4), Call("Add", Call("BinaryDimension", F.Id("D")),
                        Call("BinaryRank", F.Id("B"))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume every model row and column has a preimage under its "
                    + "respective decoder. Row and column signs can be arbitrary. The rank is four "
                    + "to the sum of the binary dimension of D and the rank of B. For each pair of "
                    + "interface labels the independent rows are distinct orthogonal characters. "
                    + "To apply the formula to a code one must construct the decoders and recover "
                    + "the entries of its original cut matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("systematic-cut-rank"),
                DeclarationHandle.Create("D5/S3/Combinatorics/MarkedBinaryFlows/CutRank.systematic_cut_rank"),
                H("Cut rank in systematic coordinates"),
                StatementSource.FromAuthor(Disp(Seq(Call("Rank", F.Id("Block")), Eq,
                    Call("Add", Call("InterfaceDimension", F.Id("M"), F.Id("P")),
                        Call("Rank", Call("RestrictedPairing", F.Id("A"), F.Id("M"), F.Id("P"))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let M and P be the parity maps from opposite information "
                    + "coordinates to the parity coordinates across the cut. Over any field, "
                    + "put A in the upper left block, the dual of P in the upper right, M in "
                    + "the lower left and zero in the lower right. The rank equals the total "
                    + "information dimension minus the two kernel dimensions, plus the rank of "
                    + "A as a pairing restricted to ker M and ker P."))),
                DescribeRole.Theorem))));
}
