using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FiveRowEvenRadiusDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FiveRowEvenRadius";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At even radius, the best rectangular grid score for a cover of at most five rows is the even floor of the real optimum.",
        H("Five-Row Rounding at Even Radius"),
        Blocks(Describe.Lean(
            DescribeId.Create("rectangle-even-floor"),
            DeclarationHandle.Create(Module + ".rectangle_even_floor"),
            H("Exact score on the original grid"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Take a rectangle at natural distance D and even natural radius r. Number its bilateral "
                    + "axes by a finite index set. Cover means that M consists of one to five feasible positive "
                    + "sets, and every feasible positive set contains a member of M.")),
                Paragraph(Text(
                    "Use the occupied mixed membership patterns as coordinates, with aggregate box endpoints, "
                    + "signed row coefficients and the contribution from fixed unanimous patterns. Reachable "
                    + "means the original sign family is nonempty. MaxVertex means that x is an extreme point "
                    + "maximizing the score in the mixed box. U is its real score and P is the best score on "
                    + "the original parity grid. LossValues means that the difference is zero, two thirds, "
                    + "one or four thirds.")),
                Paragraph(Text(
                    "At even radius the mixed endpoints and the common unanimous contribution are even. "
                    + "Subtract that contribution from the score and halve the score and mixed coordinates. "
                    + "The new box has integer endpoints and signed rows of zero offset. Every normalized "
                    + "vertex has a common denominator at most three.")),
                Paragraph(Text(
                    "Orient each fractional coordinate so its scaled residue is one. A tight row now gives "
                    + "a congruence on its signs, and differences between tight rows act injectively on the "
                    + "fractional coordinates. Thirds require four fractional coordinates and five tight "
                    + "rows. Their two sign residues give two adjacent corner choices.")),
                Paragraph(Text(
                    "For three half-integral coordinates there are eight adjacent corners. Each row excludes "
                    + "at most the corner opposite its own signs, including a possible slack fifth row. "
                    + "For four half-integral coordinates every row is tight, and the common parity restricts "
                    + "the forbidden corners to a counting argument within a single parity class. The chosen "
                    + "corner gives a score at least the floor of the normalized optimum in every row. "
                    + "An integral vertex already gives that lower bound.")),
                Paragraph(Text(
                    "Doubling the selected corner and restoring the fixed coordinates gives legal aggregate "
                    + "parities. The exact rectangle threshold test transfers the resulting score to the "
                    + "original grid. Every grid score is even and at most U, so the score equals the even "
                    + "floor. The denominator bound gives the four possible losses. The even-radius "
                    + "assumption supplies the integer normalized endpoints and the common even grid scores."))),
            DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowVertex")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourRowEvenRadius")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourRowParityFill")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourRowVertex")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "MembershipParityFill"))
        ]));

    private static Formula Apply(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Statement()
    {
        var m = F.Id("M");
        var d = F.Id("D");
        var r = F.Id("r");
        var x = F.Id("x");
        var u = F.Id("U");
        var p = F.Id("P");
        var floor = new Formula.Floor(new Formula.Fraction(u, D(2)));
        return Disp(new Formula.Aligned([
            Seq(Apply("Cover", m, d), Sp, Land, Sp, Apply("Even", r), Sp, Rightarrow, Sp,
                Apply("Reachable", d), Sp, Land, Sp, Exists, Sp, x, Comma, Sp,
                Apply("MaxVertex", x)),
            Seq(Land, Sp, u, Eq, Apply("Score", x), Sp, Land, Sp, p, Eq, D(2), floor, Sp,
                Land, Sp, Apply("LossValues", Seq(u, Minus, p)))
        ]));
    }
}
