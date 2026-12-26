using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FiveRowSharpnessDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FiveRowSharpness";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A radius-five rectangle attains the seven-thirds rounding loss and disproves the proposed two-unit bound.",
        H("Attaining the Five-Row Rounding Bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rectangle-loss-attained"),
                DeclarationHandle.Create(Module + ".rectangle_loss_attained"),
                H("A rectangle attaining the loss"),
                StatementSource.FromAuthor(Attainment()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take five axes with left margins all one, right margins (2,2,2,3,4), "
                        + "distance ten and radius five. The weights (1,1,1,2,3) have demand five. "
                        + "The five minimal positive sets are all three leaves with the weight-two axis, "
                        + "each pair of leaves with the weight-three axis, and the two heavier axes.")),
                    Paragraph(Text(
                        "Write s for the sum of the leaves, d for the weight-two coordinate and "
                        + "e for the weight-three coordinate. The first and last scores sum to 2d. "
                        + "The three pair scores and the last score sum to 4e minus 2d. "
                        + "The leaves at five thirds and the heavier coordinates at ten thirds "
                        + "and five make every row score ten thirds, attaining the upper bound.")),
                    Paragraph(Text(
                        "The compressed grid has nonnegative odd coordinates. A score at least three forces d to equal "
                        + "three and s to equal e. Each leaf must then be at most e minus three. "
                        + "Only e equal to five could allow a positive leaf, and then every odd "
                        + "leaf must equal one, contradicting s equal to five. The grid point "
                        + "with leaves three and both heavier coordinates five attains one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("refutes-two-unit-bound"),
                DeclarationHandle.Create(Module + ".refutes_two_unit_bound"),
                H("The all-radius two-unit bound is false"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, F.Id("claim")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The proposed bound quantifies over all natural distances and radii and over nonempty "
                    + "inclusion covers of at most five feasible positive sets. Its application to the "
                    + "radius-five rectangle would bound ten thirds minus one by two."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowSharpRounding"))
        ]));

    private static Formula Attainment()
    {
        var u = F.Id("U");
        var p = F.Id("P");
        return Disp(Seq(u, Eq, new Formula.Fraction(D(1, 0), D(3)), Sp,
            Land, Sp, p, Eq, D(1)));
    }
}
