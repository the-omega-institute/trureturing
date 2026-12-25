using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FourRowEvenRadiusDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FourRowEvenRadius";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At even radius the loss for a rectangular score with at most four covering rows is zero or one.",
        H("Four-Row Rounding at Even Radius"),
        Blocks(Describe.Lean(
            DescribeId.Create("rectangle-even-radius"),
            DeclarationHandle.Create(Module + ".rectangle_even_radius"),
            H("Exact even-radius alternatives"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Take a rectangle at natural distance D and even natural radius r. Number its bilateral "
                    + "axes by a finite index set. A cover M consists of one to four feasible positive sets, "
                    + "and every feasible positive set contains one of them. Each mixed pattern is a nonempty "
                    + "proper subset of the cover, so at most fourteen can occur with four rows.")),
                Paragraph(Text(
                    "Use one coordinate for each mixed pattern, with the aggregate coordinate bounds, "
                    + "the membership signs and the unanimous endpoint contributions. Reachable says "
                    + "the original sign family is nonempty. MaxVertex says x is an extreme point maximizing "
                    + "the score in this real polyhedron. Its score is Score(x), P is the original grid optimum "
                    + "and Coordinates(x,z) identifies the mixed coordinates with an integer vector z.")),
                Paragraph(Text(
                    "AllEven means all entries of z are even. ThreeOddInterior means exactly three "
                    + "coordinates are strictly interior and all three are odd, with every remaining coordinate "
                    + "at an even endpoint. One of these alternatives holds at each maximizing vertex.")),
                Paragraph(Text(
                    "Subtract the common unanimous offset from the score and halve the score and "
                    + "mixed coordinates. The transformed box has integer endpoints, signed rows and zero offsets. "
                    + "The half-integral vertex result gives an integral branch and an odd-half branch. "
                    + "Doubling back makes the first branch a legal even grid vector. Exact membership "
                    + "compression extends it to the original grid, so the loss is zero.")),
                Paragraph(Text(
                    "In the odd-half branch, the real optimum minus the unanimous offset is odd. The offset "
                    + "is even. The original grid optimum is even because the exact integer threshold test "
                    + "expresses it using even aggregate coordinates and signed rows. The four-row bound "
                    + "puts their nonnegative difference at most two, and odd parity forces one."))),
            DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourRowVertex")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourRowParityFill")),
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
        var z = F.Id("z");
        var p = F.Id("P");
        return Disp(new Formula.Aligned([
            Seq(Apply("Cover", m, d), Sp, Land, Sp, Apply("Even", r), Sp, Rightarrow, Sp,
                Apply("Reachable", d), Sp, Land, Sp, Open, Exists, Sp, x, Comma, Sp,
                Apply("MaxVertex", x), Close),
            Seq(Land, Sp, Open, Forall, Sp, x, Comma, Sp, Apply("MaxVertex", x), Sp, Rightarrow, Sp,
                Exists, Sp, z, Comma, Sp, Apply("Coordinates", x, z), Sp, Land, Sp, Open,
                Open, Apply("Score", x), Eq, p, Sp, Land, Sp, Apply("AllEven", z), Close),
            Seq(Lor, Sp, Open, Apply("Score", x), Eq, p, Plus, D(1), Sp, Land, Sp,
                Apply("ThreeOddInterior", x, z), Close, Close, Close)
        ]));
    }
}
