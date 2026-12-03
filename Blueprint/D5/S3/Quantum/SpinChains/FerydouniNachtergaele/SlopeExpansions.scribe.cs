using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.SpinChains.FerydouniNachtergaele;

internal sealed class SlopeExpansionsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One-sided slopes of the tracked spacing",
        H("One-sided slopes of the tracked spacing"),
        Blocks(Describe.Lean(
            DescribeId.Create("slopeexpansions-result"),
            DeclarationHandle.Create("D5/S3/Quantum/SpinChains/FerydouniNachtergaele/SlopeExpansions.source_signed_gap_slopes"),
            H("One-sided slopes of the tracked spacing"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The quotient uses the two increasing ordered eigenvalues at the ground degeneracy boundary. The right derivative is minus the maximal first-excited triplet compression eigenvalue. The left derivative is the maximal ground triplet compression eigenvalue minus the minimal first-excited triplet compression eigenvalue."))),
            DescribeRole.Theorem))));
}
