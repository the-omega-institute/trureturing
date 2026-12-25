using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FiveRowSharpRoundingDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FiveRowSharpRounding";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Seven thirds bounds the rectangular score loss at every radius for a cover of at most five rows.",
        H("Sharp Five-Row Rounding Loss"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rectangle-sharp-loss"),
                DeclarationHandle.Create(Module + ".rectangle_sharp_loss"),
                H("The original-grid loss at every radius"),
                StatementSource.FromAuthor(Bound()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let D and r be the natural distance and radius of a rectangle. A cover M consists "
                        + "of one to five feasible positive sets, and each feasible positive set contains a "
                        + "member of M. Reachable means the original sign family is nonempty. MaxVertex "
                        + "means an extreme point maximizing the score in the real mixed-group box. "
                        + "U is the score there and P is the best original-grid score.")),
                    Paragraph(Text(
                        "Translate every mixed coordinate by its lower endpoint and translate the score by "
                        + "the reference row score at that corner. Divide each by two. Each transformed "
                        + "coordinate has integer endpoints. The original row scores at the lower corner "
                        + "have common parity, so the transformed row offsets are integers. A common "
                        + "denominator at most three before normalization gives denominator two, four or "
                        + "six for the fractional parts afterward.")),
                    Paragraph(Text(
                        "At most four coordinates can be fractional. Nearest rounding suffices when the sum "
                        + "of the nearest integer distances is at most one. With three fractional coordinates "
                        + "and a greater sum, each row has one opposite corner to avoid. The available "
                        + "corners give a simultaneous normalized loss below one.")),
                    Paragraph(Text(
                        "With four fractional coordinates all five rows are tight. Orient the coordinates "
                        + "from their nearest integers toward the fractional point. The signed sums of their fractional numerators have "
                        + "a common residue. For each corner record the rows that would lose more than "
                        + "seven sixths. An exact finite check rules out a selection of at most five rows that "
                        + "meets every one of those forbidden sets. A surviving corner therefore reaches "
                        + "the common normalized score threshold. Doubling and restoring the fixed "
                        + "groups transfers a score within seven thirds of U to the original grid."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowEvenRadius")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowVertex")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourRowEvenRadius")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "MembershipParityFill"))
        ]));

    private static Formula Apply(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Bound()
    {
        var m = F.Id("M");
        var d = F.Id("D");
        var r = F.Id("r");
        var x = F.Id("x");
        var u = F.Id("U");
        var p = F.Id("P");
        return Disp(new Formula.Aligned([
            Seq(Apply("Cover", m, d), Sp, Land, Sp, Apply("Radius", r), Sp, Rightarrow, Sp,
                Apply("Reachable", d), Sp, Land, Sp, Exists, Sp, x, Comma, Sp, Apply("MaxVertex", x)),
            Seq(Land, Sp, u, Eq, Apply("Score", x), Sp, Land, Sp,
                D(0), Sp, Le, Sp, u, Minus, p, Sp, Le, Sp, new Formula.Fraction(D(7), D(3)))
        ]));
    }
}
