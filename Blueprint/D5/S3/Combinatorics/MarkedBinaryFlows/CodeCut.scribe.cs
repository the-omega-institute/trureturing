using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MarkedBinaryFlows;

internal sealed class CodeCutDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact rational rank of the two-replica cut matrix of a binary code.",
        H("The raw four-state cut matrix"),
        Blocks(
            Paragraph(Text("Let L be a binary linear code in a product of finite binary spaces A "
                + "and C, and Q a symmetric bilinear form on L. Rows specify two left coordinates "
                + "and columns two right coordinates. An entry is zero unless both coordinate pairs "
                + "are in L. For a legal pair p,q it is the sign of Q(p,p)+Q(q,q)+Q(p,q).")),
            Describe.Lean(DescribeId.Create("raw-code-cut-rank"),
                DeclarationHandle.Create("D5/S3/Combinatorics/MarkedBinaryFlows/CodeCut.rank_rawMatrix"),
                H("Rational rank of the original table"),
                StatementSource.FromAuthor(Disp(Seq(Call("RationalRank", F.Id("rawMatrix")), Eq,
                    Call("Pow", Num(4), Call("Add", F.Id("interfaceDimension"),
                        F.Id("crossPairingRank")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The interface dimension is the dimension of L minus the "
                    + "dimensions of its left-supported and right-supported subcodes. The cross "
                    + "rank is the binary rank of Q pairing the two supported subcodes. A section "
                    + "of their common quotient constructs the decoders and their representatives. "
                    + "Within each block two one-sided signs leave the crossed character pairing."))),
                DescribeRole.Theorem))));
}
