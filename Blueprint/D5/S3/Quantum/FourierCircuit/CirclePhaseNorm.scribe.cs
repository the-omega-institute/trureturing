using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class CirclePhaseNormDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact elimination of three coupled circle orientations",
        H("Exact elimination of three coupled circle orientations"), Blocks(
            Describe.Lean(DescribeId.Create("three-row-circle-phase-elimination"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/CirclePhaseNorm.threeRows_phase_elimination"),
                H("A squared-scale polynomial decides the three complex cyclic residuals with a common orientation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum the squares of the real and imaginary residuals over all three edges first. The resulting energy is linear in the three pairwise sign products plus a constant. Its product over the four simultaneous-conjugation classes cancels the odd scale powers and vanishes exactly when one class solves every row. This includes zero-area sectors. In the common-C3 3+1 chart, after identical complex spokes and valid circle Grams have been obtained, the squared scales depend only on squared overlaps. The chart-to-coefficients identification, complementary spinors and full frame constraints are separate physical obligations."))),
                DescribeRole.Theorem))));
}
