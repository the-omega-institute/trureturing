using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.Triangular;

internal sealed class TriangleRampZetaDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/Mertens/IntegratedExplicit/Triangular/Principal.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The triangular principal Mangoldt sum", H("The principal arithmetic term"), Blocks(
            Describe.Lean(DescribeId.Create("triangle-mangoldt-sum"),
                DeclarationHandle.Create(Prefix + "smoothedMangoldt"),
                H("The strict triangular Mangoldt sum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The natural range ends at ceil(x)-1, exactly the natural numbers n<x. " +
                    "Lambda is the actual von Mangoldt function and Lambda(0)=Lambda(1)=0. " +
                    "At integer endpoints the entering term has weight zero. " +
                    "For x<=0 the range is empty."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("triangle-principal-equality"),
                DeclarationHandle.Create(Prefix + "principal_smoothedCharacterSum_eq"),
                H("The full principal Mangoldt sum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For a prime modulus p, the real principal character sum equals " +
                    "smoothedMangoldt(p). Every nonzero n<p is a unit modulo p and " +
                    "the principal character is one there; Lambda(0)=0 removes the " +
                    "zero term. This identity needs no zero hypothesis and retains " +
                    "prime powers. PrincipalTriangleLower uses it for its unconditional " +
                    "Chebyshev lower bound."))), DescribeRole.Theorem))));
}
