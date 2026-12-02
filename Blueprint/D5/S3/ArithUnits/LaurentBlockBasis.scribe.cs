using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ArithUnits;

internal sealed class LaurentBlockBasisDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ArithUnits/LaurentBlockBasis.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/nhan2026infinitelowertriangular");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An ordered Laurent basis propagates a triangular first block to all columns.",
        H("An ordered basis of six-element Laurent blocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("block-vectors"),
                DeclarationHandle.Create(Prefix + "blockVector"),
                H("The six vectors of the first block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For a field F and d in F, write x = t², u = x + d, and f = ut + u − 1. "
                    + "In the two Laurent coordinates relative to (1,t), blockVector gives "
                    + "the ordered vectors (1,t,t²,f,tf,t²f). Its indices run from zero to five."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ordered-basis"),
                DeclarationHandle.Create(Prefix + "exists_ordered_basis"),
                H("From the first block to the whole matrix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Let w be a monic cubic over F with nonzero constant coefficient and put h = w(x)/x. "
                    + "For each d in F there is a basis B indexed by natural numbers whose vector at "
                    + "6k + i is hᵏ times blockVector at i. The relation w(x) − hx = 0 presents the "
                    + "Laurent ring as a rank-three free module over F[h]. Two copies give rank six. "
                    + "A triangular basis change gives the ordered block vectors. "
                    + "For every Laurent-linear endomorphism M and every lower triangular six-by-six "
                    + "matrix c over F, assume that M applied to block vector j equals the combination "
                    + "with coefficients cᵢⱼ up to a vector divisible by w. Then the full matrix in B "
                    + "is lower triangular and has period six. At every diagonal position 6k + i "
                    + "its coefficient is cᵢᵢ."))),
                DescribeRole.Theorem))));
}
