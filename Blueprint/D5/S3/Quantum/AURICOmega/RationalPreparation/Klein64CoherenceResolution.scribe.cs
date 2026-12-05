using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalPreparation;

internal sealed class Klein64CoherenceResolutionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The horizontal coherence of a reachable rational two-sheet output cannot survive below matrix resolution eight.",
        H("Resolution of physical Klein64 coherence"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("klein64-physical-coherence-resolution"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64CoherenceResolution.physical_output_resolution"),
                H("Zero coherence and horizontal boundary tips"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("After n+1 steps put m = r^(n+1) and assume m is positive. " +
                        "Suppose a positive integer M clears all entries of a reachable trace-one output and M is at most H. " +
                        "When Hm is below eight its horizontal coordinate X is zero. At Hm equal to eight, " +
                        "every nonzero X equals m or −m, the vertical coordinate is zero, and the output lies on the ellipse boundary. The clearing multiplier then equals H, and eight divides H.")),
                    Paragraph(Text("An actual off-diagonal entry is X/8, so the integer MX/8 has absolute value at least one whenever X is nonzero. " +
                        "Reachability gives (X/m)²+Z² at most one. Equality throughout the bounds " +
                        "8 ≤ M|X| ≤ Mm ≤ Hm forces a horizontal tip and M = H. Its diagonal entry 1/8 forces eight to divide H. A positive multiplier is essential, since zero clears every matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-physical-coherence-sharp-tips"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64CoherenceResolution.physical_horizontal_tips_sharp"),
                H("Attainment at both signs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At retention m = 1/q for any positive natural q, both one-step outputs (1/q,0) and (−1/q,0) are reachable. " +
                        "Their least positive matrix-entry clearing multiplier is 8q, so its product with m is eight.")),
                    Paragraph(Text("The closed-ellipse reachability criterion includes both tips. " +
                        "Their primitive triples (1,0,q) and (−1,0,q) have even vertical numerator, " +
                        "so the exact matrix-denominator theorem gives 8q in both cases."))),
                DescribeRole.Theorem))));
}
