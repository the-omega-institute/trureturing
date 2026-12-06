using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Holonomy;

internal sealed class OctantAdaptiveReadoutDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Terminal trace readings distinguish proper signed rotations of the three tangent axes.",
        H("Fixed and adaptive readings of an octant transport"),
        Blocks(
            Describe.Lean(DescribeId.Create("physical-class-readout"), DeclarationHandle.Create(Prefix + "physical_class_readout"),
                H("Signed axes and body diagonals"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each of the 24 proper signed axis actions induces a distinct permutation of the four "
                    + "unoriented body diagonals. This identification preserves composition. Trace is recovered "
                    + "from the cycle type, and the positive quarter turns give the prescribed three permutations. "
                    + "The inverse reverses each diagonal permutation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("full-class-readout"), DeclarationHandle.Create(Prefix + "full_class_readout"),
                H("Conjugacy readout"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two diagonal permutations have the same readout exactly when a conjugating permutation exists."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-readout-counts"), DeclarationHandle.Create(Prefix + "finite_readout_counts"),
                H("Fixed traces and single-axis ambiguity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The unknown rotation and the reference use the same known oriented axes. The exact reading "
                    + "is the trace or the conjugacy class of the product with the reference on the left. "
                    + "Identity, the first and second quarter turns, and their product give 24 distinct trace strings. "
                    + "Using identity and the six single-axis references yields 18 singleton fibers and three two-element "
                    + "fibers for either trace or conjugacy class. After the identity reading, the five conjugacy "
                    + "classes admit 1, 5, 3, 6 and 5 occupied leaves in two further readings. The class order is "
                    + "identity, edge-axis half turn, coordinate-axis half turn, third turn and quarter turn."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("maximum-leaves"), DeclarationHandle.Create(Prefix + "maximum_leaves"),
                H("Optimal decision tree recurrence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For first reference R, group candidates g by the conjugacy class of the product Rg. The continuation "
                    + "is chosen independently for each observed class, so the maximum sums the optimal occupied leaves of "
                    + "the children and takes the largest sum over all references."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("three-query-optimum"), DeclarationHandle.Create(Prefix + "three_query_optimum"),
                H("Exactly twenty occupied leaves in three readings"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Left multiplication by the first reference relabels the unknown rotations and reindexes "
                    + "the later reference choices. Thus every first reference gives the same optimum. A three-reading "
                    + "strategy can occupy at most twenty leaves, and one attains twenty. Under a uniform prior, "
                    + "choosing one rotation at each occupied leaf gives success probability twenty out of twenty-four."))),
                DescribeRole.Theorem)),
        []));
}
