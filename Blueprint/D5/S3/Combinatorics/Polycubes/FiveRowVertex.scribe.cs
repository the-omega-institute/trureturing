using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FiveRowVertexDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FiveRowVertex";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common denominator of at most three for every vertex of a signed score box with at most five rows.",
        H("Denominators of Five-Row Signed Box Vertices"),
        Blocks(Describe.Lean(
            DescribeId.Create("common-denominator-vertex"),
            DeclarationHandle.Create(Module + ".common_denominator_vertex"),
            H("A common vertex denominator of at most three"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Take integer lower and upper endpoints on a finite set of coordinates. There are at most "
                    + "five affine rows, with coefficients in {-1, 1} and integer offsets of common parity. "
                    + "The score coordinate is bounded above by every row. SignedBoxVertex(x) means an "
                    + "extreme point of this score polyhedron, with both its box and score coordinates.")),
                Paragraph(Text(
                    "The single natural multiplier d clears the score and every box coordinate. "
                    + "IntegerScale(d,x,z) says z is an integer vector on the same index set and d x = z.")),
                Paragraph(Text(
                    "Fix the endpoint coordinates. Subtract a tight reference row from the other tight "
                    + "rows to eliminate the score. Division by two and column orientation give a zero-one "
                    + "system on at most four strictly interior coordinates. The common offset parity and "
                    + "integer endpoints make the right-hand side integral. The active differences are injective.")),
                Paragraph(Text(
                    "Full column rank gives a nonsingular square row minor. Identity padding reduces its "
                    + "determinant bound to order four. Border the corresponding sign matrix by a row and "
                    + "column of ones. The bordered determinant is sixteen times the binary determinant. "
                    + "The Gram determinant equals the square of the bordered determinant. Hadamard's inequality "
                    + "bounds it by five to the fifth power, smaller than the square of sixty-four. "
                    + "The binary determinant magnitude is therefore at most three.")),
                Paragraph(Text(
                    "The adjugate identity clears the interior coordinates by that determinant magnitude. "
                    + "The endpoint coordinates are integral. Substituting in the reference equality "
                    + "clears the score by the same multiplier.")),
                Paragraph(Text(
                    "In a rectangle with a nonempty cover by at most five feasible positive sets, the "
                    + "mixed groups give integer endpoints and the unanimous groups give a common row offset. "
                    + "Hence the bound applies to that mixed-group score box for every integral radius. "
                    + "A common denominator describes the real vertices. The original grid loss also depends "
                    + "on which parity-grid points achieve the best score."))),
            DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourRowVertex")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "EffectiveFillPeriod")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ParityScoreRounding")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Arith/AbsoluteValues/Heights/Hadamard"))
        ]));

    private static Formula Apply(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Statement()
    {
        var d = F.Id("d");
        var x = F.Id("x");
        var z = F.Id("z");
        return Disp(Seq(Apply("SignedBoxVertex", x), Sp, Rightarrow, Sp,
            Exists, Sp, d, Comma, Sp, Exists, Sp, z, Comma, Sp,
            Apply("PositiveAtMostThree", d), Sp, Land, Sp, Apply("IntegerScale", d, x, z)));
    }
}
