using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class CriticalMeanDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For each prescribed previous row, one full-measure event gives the critical time averages and lower limits for every physical population.",
        H("Almost-sure critical means and lower limits"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("critical-mean-and-lower-limit"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalMean.critical_mean_and_lower_limit"),
                H("A common event for every physical preparation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a prescribed previous row. For almost every acting-row stream under its row law, the following " +
                        "assertions hold for every preparation q with nonnegative coordinates and total population at most one, " +
                        "including the center. The Cesàro mean of the squared radius tends to zero, the lower limit of the squared " +
                        "radius is zero, the lower limit of the single-sheet purity is one quarter, and the Cesàro mean of the " +
                        "purity tends to one quarter.")),
                    Paragraph(Text("The full-measure event records all three limiting row frequencies. The deterministic occupation estimate " +
                        "and purity limit theorem then apply on that event to every physical q."))),
                DescribeRole.Theorem))));
}
