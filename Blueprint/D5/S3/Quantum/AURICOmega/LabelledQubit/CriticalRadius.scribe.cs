using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class CriticalRadiusDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed nonzero signed Bloch preparation has almost-sure radius extremes zero and one, and mean single-sheet purity one quarter.",
        H("Single-sheet radius and purity at critical retention"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("bloch-orbit"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius.blochOrbit"),
                H("Signed Bloch trajectory"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a stream of acting rows J and an initial signed real vector v on the three axes, the trajectory starts " +
                        "at v. Its state at time n + 1 applies the critical signed Bloch beat with row J(n) to the state at time n."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("bloch-radius"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius.blochRadius"),
                H("Bloch radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every signed real vector on the three axes, its radius is the square root of the sum of its three " +
                        "squared coordinates."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("critical-bloch-radius-and-purity"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius.critical_bloch_radius_and_purity"),
                H("Almost-sure radius and purity limits"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a prescribed previous row p and a signed initial vector v with v ≠ 0 and squared radius at most one. " +
                        "The first acting row is sampled under the row law following p. For almost every acting-row path, let R(n) " +
                        "be the Bloch radius and let P(n) = (1 + R(n)²)/4 be the single-sheet purity at time n. The upper and lower " +
                        "limits of R are 1 and 0, and the Cesàro mean of R² tends to 0. The upper and lower limits of P are 1/2 and " +
                        "1/4, and the Cesàro mean of P tends to 1/4.")),
                    Paragraph(Text("Squaring the signed orbit intertwines its update with the population orbit. Uniform row frequencies " +
                        "control the normalization and give the vanishing mean of R². Recurrence supplies arbitrarily late " +
                        "positive-band visits, and constant words on those visits push the orbit arbitrarily close to a pole. The " +
                        "square-root radius and affine purity then give the stated limits."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("center-fixed"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius.center_fixed"),
                H("The center is fixed on every path"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every acting-row stream and every natural time, the signed trajectory starting at the zero vector is " +
                        "the zero vector, its radius is zero, and its single-sheet purity is one quarter."))),
                DescribeRole.Theorem))));
}
