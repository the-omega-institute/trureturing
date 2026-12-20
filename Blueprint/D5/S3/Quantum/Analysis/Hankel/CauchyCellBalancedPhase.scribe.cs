using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CauchyCellBalancedPhaseDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CauchyCellBalancedPhase";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A recurring balanced phase of the cell field", H("A recurring balanced phase of the cell field"), Blocks(
            Describe.Lean(DescribeId.Create("cauchy-balanced-phase"),
                DeclarationHandle.Create(Owner + ".exists_interior_balanced_eigenvalue"), H("A nonzero field with zero localized traces"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("At the interior phase of unit alias mass, every measurable localization has zero trace pairing. The signed operator has a nonzero eigenvalue."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cauchy-balanced-repeats"),
                DeclarationHandle.Create(Owner + ".exists_repeated_balanced_phase_times"), H("Repeat the balanced phase at continuity points"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("From each output phase, the balanced incoming phase occurs at positive times spaced by one phase period."))),
                DescribeRole.Theorem))));
}
