using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class CentralCharacterRingPointsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.";
    private const string Digest = "The central-character construction realizes the finite group over point rings.";

    private static DocumentBlock Statement(string declaration, string title, string explanation,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest, H("Ring points of the central-character construction"),
        Blocks(
            Paragraph(Text("Let H be a finite group with central subgroup C identified by a character with the scalar roots of X^(m−1)−1 over a field. Assume m ≥ 2 and a finite listing of distinct roots that factors the polynomial.")),
            Statement("pointProduct", "The weighted product over the point ring",
                "Transport the central-character edge weights to the point ring and form the paired multilinear product on the quotient subdivision.", DescribeRole.Definition),
            Statement("pointsEquiv", "The prescribed group over every algebra of points",
                "Every graph permutation of the quotient subdivision lifts to H, the central character supplies the scalar lifts, and the action is faithful. The automorphisms of the transported product are the complete idempotent partitions indexed by H.", DescribeRole.Definition))));
}
