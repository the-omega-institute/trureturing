using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class AlternatingResidualBandsDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/AlternatingResidualBands";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One signed extremum per bounded band and the first endpoint certify the uniform residual bound.",
        H("A finite test for residuals with alternating signs"),
        Blocks(Describe.Lean(
            DescribeId.Create("alternating-bands-uniform-iff"),
            DeclarationHandle.Create(Gid + ".alternating_bands_uniform_iff"),
            H("The alternating-band tolerance criterion"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let Q be carried by the positive ray starting at the first cut and let g "
                    + "be Q-integrable. The residual at t integrates g(w) times the positive "
                    + "part of 1 − t/w. Take a finite nondecreasing sequence of cuts. The "
                    + "density has a prescribed weak sign almost everywhere in each open band "
                    + "and on the last open ray. Signs alternate between neighboring bands.")),
                Paragraph(Text(
                    "On every closed bounded band the residual is continuous and is convex "
                    + "for a nonnegative density or concave for a nonpositive density. The "
                    + "hinge at a cut is zero or affine on each band, so atoms at cuts have "
                    + "no sign constraint. Choose a minimizer for each nonnegative band and "
                    + "a maximizer for each nonpositive band, using the prescribed sign.")),
                Paragraph(Text(
                    "For every nonnegative tolerance, the absolute residual bound from the "
                    + "first cut onward is equivalent to the absolute test at the first cut, "
                    + "the negative of each chosen minimum bounded by the tolerance, and "
                    + "each chosen maximum bounded by the tolerance. The neighboring bands "
                    + "give opposite bounds at their shared cut. On the final ray the residual "
                    + "lies between zero and its value at the final cut."))),
            DescribeRole.Theorem))));
}
