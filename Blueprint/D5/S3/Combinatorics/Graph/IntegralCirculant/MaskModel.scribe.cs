using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.IntegralCirculant;

internal sealed class MaskModelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/IntegralCirculant/MaskModel.";
    private static readonly LibraryNoteRef So = LibraryNoteRef.Create("D5/L/Fourier/so2006integralcirculant");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four weighted moments of a prime-grid spectrum are determined by its ordinary multiset.",
        H("Prime-grid rows and weighted moments"), Blocks(
            Describe.Lean(DescribeId.Create("key-of-multiset-eq"), DeclarationHandle.Create(Prefix + "key_of_multiset_eq"),
                H("Moments of the expanded multiset"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(So),
                Blocks(Paragraph(Text("For arbitrary natural numbers p, q, r and mask indices a, b, equality of the expanded integer multisets from rows(p,q,r,a) and rows(p,q,r,b) implies equality of the key vectors. Each key consists of the spectral power sums of degrees 2, 3, 4 and 5, with each row value repeated according to its row weight."))), DescribeRole.Theorem)), []));

}
