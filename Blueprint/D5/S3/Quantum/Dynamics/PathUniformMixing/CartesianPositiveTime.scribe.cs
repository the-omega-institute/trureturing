using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class CartesianPositiveTimeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A dense common positive-time orbit realizes the two marginal means and every cross product exactly.",
        H("Product barycenters on a common positive-time orbit"),
        Blocks(
            Describe.Lean(DescribeId.Create("full-support-from-stretch"),
                DeclarationHandle.Create(Prefix + "exists_full_support_of_stretched_finite_law"),
                H("Full-support probability from a stretched law"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On a compact space, let a full-support probability measure give zero mean to a continuous finite-dimensional real moment map. Suppose a finite probability law gives mean λ times a target, with λ > 1. Mix the finite law with weight 1/λ and the zero-mean law with weight 1−1/λ. The result has the prescribed target mean and positive mass on every nonempty open set."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cartesian-moment-coordinates"),
                DeclarationHandle.Create(Prefix + "coordinates"),
                H("Marginal and cross coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For coordinate sets I and J, concatenate the two marginal vectors and the I × J vector of all coordinate products."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("product-barycenter-positive-time-law"),
                DeclarationHandle.Create(Prefix + "product_barycenter_positive_time_law"),
                H("An exact law at finitely many common positive times"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let a curve indexed by real time have dense strictly positive image in a product of two compact spaces with full-support Borel probabilities. For continuous real coordinate maps with finite coordinate sets I and J, take the product probability. Its barycenter in the concatenated coordinates consists of the two marginal means and all products of these means.")),
                    Paragraph(Text("Center the moment map at that barycenter. The full support of the product probability puts zero in the intrinsic interior of the closed convex hull. Density and invariance of intrinsic interior under convex closure put the barycenter in the convex hull of strictly positive-time values.")),
                    Paragraph(Text("An affinely independent positive convex representation uses at most |I|+|J|+|I||J|+1 = (|I|+1)(|J|+1) points. Choose a positive time for each point. Distinct moment points force distinct times."))),
                DescribeRole.Theorem))));
}
