using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class CriticalDriftDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The corrected three-row noise yields a negative logarithmic drift with an explicit reciprocal-square margin.",
        H("Quantitative critical logarithmic drift"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("free-log-unit"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalDrift.freeLogUnit"),
                H("Free critical log multiplier"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For axis i and acting row j, the free amplitude log multiplier in units of log 2 is 1 if i = j and −1/2 " +
                        "otherwise."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("corrected-noise"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalDrift.correctedNoise"),
                H("Corrected row noise"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For axis i, previous row p and next row j, the corrected noise is the free log unit of (i,p) minus four " +
                        "times the free log unit of (i,j), divided by three."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("corrected-log-drift"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalDrift.corrected_log_drift"),
                H("Negative drift with a bounded correction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix any axis i and previous row p. For real a > 0 and y ≥ 4a, let the real correction u satisfy 0 ≤ u(j) ≤ " +
                        "a²/(48y) for every next row j. The row-weighted average of log(y + a ξ(i,p,j) + u(j)), with ξ the " +
                        "corrected noise, is at most log y − a²/(24y²).")),
                    Paragraph(Text("The finite row moment bounds control the second-order term of the logarithm. The lower bound on y keeps " +
                        "its arguments positive and bounds the effect of the corrections."))),
                DescribeRole.Theorem))));
}
