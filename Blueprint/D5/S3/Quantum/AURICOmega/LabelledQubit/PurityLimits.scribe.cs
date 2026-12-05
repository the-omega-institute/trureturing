using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class PurityLimitsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A deterministic zero mean squared radius gives both lower limits and the mean single-sheet purity.",
        H("Purity consequences of vanishing squared-radius mean"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("limits-of-cesaro-radius-sq"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/PurityLimits.limits_of_cesaro_radiusSq"),
                H("Lower limits and mean purity on a fixed path"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take any acting-row stream and a physical initial population. Assume the Cesàro mean of the squared radius " +
                        "along its orbit tends to zero. Then the lower limit of the squared radius is zero, the lower limit of the " +
                        "single-sheet purity is one quarter, and the Cesàro mean of the purity tends to one quarter.")),
                    Paragraph(Text("Nonnegativity and the vanishing mean force arbitrarily late squared radii below each positive threshold. " +
                        "Purity is the affine function (1 + radius squared)/4, which gives both of its conclusions."))),
                DescribeRole.Theorem))));
}
