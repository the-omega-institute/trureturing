using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class InvariantTrajectoryDimensionsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/InvariantTrajectoryDimensions";
    private const string Digest = "Successive trajectory constraints have nonincreasing dimension losses.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Dimensions of subspace trajectories"),
        Blocks(
            Paragraph(Text("An invertible linear map e acts on vectors by iteration. The n-th trajectory space "
                + "contains the vectors whose iterates from time zero through time n lie in U.")),
            Describe.Lean(
                DescribeId.Create("trajectory-finrank-convex"),
                DeclarationHandle.Create(Module + ".trajectory_finrank_convex"),
                H("Successive dimension losses"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A trajectory space and its image under e lie in the preceding space. "
                    + "Their intersection is the image of the following space. Applying the dimension formula "
                    + "bounds each dimension loss by the previous one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("trajectory-finrank-of-initial-drop-one"),
                DeclarationHandle.Create(Module + ".trajectory_finrank_of_initial_drop_one"),
                H("Dimension after a first loss of one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("If U contains no nonzero e-invariant subspace, each nonzero trajectory space "
                        + "strictly decreases at the following step. A first loss of one therefore forces a loss "
                        + "of one at every step until the trajectory space vanishes.")),
                    Paragraph(Text("For a seven-space in a degree-fifteen finite field extension, take e to be "
                        + "multiplication by a scalar of degree fifteen. Any nonzero invariant space would be "
                        + "a vector space over the extension field. A six-dimensional scalar intersection "
                        + "therefore forces the trajectory dimensions 7, 6, 5, 4, 3, 2, 1, 0."))),
                DescribeRole.Theorem))));
}
