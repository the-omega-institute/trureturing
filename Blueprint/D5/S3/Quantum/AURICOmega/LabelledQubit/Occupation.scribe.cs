using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class OccupationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform empirical frequencies along a row word force the Cesàro mean of squared radius to tend to zero.",
        H("Pathwise occupation at critical retention"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tendsto-cesaro-radius-sq-of-row-frequencies"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/Occupation.tendsto_cesaro_radiusSq_of_row_frequencies"),
                H("Uniform frequencies force zero mean squared radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take any acting-row stream and a physical initial population q, meaning its coordinates are nonnegative " +
                        "and their sum is at most one. Assume that for each of the three rows the average of its indicator over the " +
                        "first n acting rows tends to one third. Then the average of the squared radii at orbit times 0 through n − " +
                        "1 tends to zero.")),
                    Paragraph(Text("The free squared multiplier has log 2 times 3 times the retained-row indicator minus log 2. Its cumulative " +
                        "logarithm therefore grows sublinearly. The squared normalizer multiplies at each beat by (1 + b)², where b " +
                        "is the damped squared radius. It exactly converts the evolving population to the free population. Bounding " +
                        "each free population by the maximum amplification to date makes the log of the squared normalizer " +
                        "sublinear as well. The cumulative squared radius is bounded above by eight times that log."))),
                DescribeRole.Theorem))));
}
