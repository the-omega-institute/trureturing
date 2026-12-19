using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class SymmetricBernsteinDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The symmetric double-swap residual is nonzero",
        H("The symmetric double-swap residual is nonzero"), Blocks(
            Describe.Lean(DescribeId.Create("symmetric-double-swap-bernstein-nonzero"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein.symmetric_residual_not_identically_zero"),
                H("No identity-zero exception for equal within-pair overlaps"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The physical symmetric source overlap region is sent to the open unit square. If the compatibility quadratic vanished identically, exact coefficient clearing gives two polynomial equations. An explicit bilinear combination of their normalized coefficients has positive Bernstein coefficients on the entire closed square, so they cannot both vanish. This does not settle existence of a positive twist, oriented source matching, or stationarity."))), DescribeRole.Theorem))));
}
