using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class WeightedTransportVariationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A quantitative first variation of a weighted transported test with L1 perturbations.",
        H("Weighted transport variation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-transport-first-variation"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/WeightedTransportVariation.weighted_transport_first_variation"),
                H("First variation of a transported testing integral"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On a finite measure space, consider a measurable base coordinate z, a measurable test and its supplied tangent, and a bounded initial density m. At a nonzero scale, displace z by the scale times a bounded shift and perturb m by the scale times a bounded density increment. Assume an almost-everywhere first-order Taylor error bounded by the absolute scale times a scalar remainder.")),
                    Paragraph(Text("For each scale the difference quotient of the actual transported testing integral differs from the integral of the two limiting linear terms by an explicit bound. It consists of the measure mass times the Taylor and mixed displacement-density errors, and the two L1 errors weighted by the bounds on density, test and tangent. If the scales and Taylor remainders tend to zero and the scaled shifts and density increments converge in L1, the difference quotient converges along the given filter.")),
                    Paragraph(Text("For the periodic area clock, the coordinate z is the lifted Eulerian coordinate, the scaled shift has limiting value minus the initial Eulerian velocity divided by the initial clock rate, and the density increment has the initial normal expansion contribution. The theorem supplies the smooth-test variation. The physical BV argument gives the upgrade to a signed measure on the material circle. [Material volume first variation](https://github.com/the-omega-institute/trureturing-experiments/issues/2842)"))),
                DescribeRole.Theorem)
        ), []));
}
