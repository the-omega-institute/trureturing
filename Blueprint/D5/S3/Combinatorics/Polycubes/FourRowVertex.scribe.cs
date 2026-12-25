using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FourRowVertexDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FourRowVertex";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quantize all extreme points of a signed affine score box with at most four rows.",
        H("Half-integral vertices of signed score boxes"),
        Blocks(Describe.Lean(
            DescribeId.Create("half-grid-vertex"),
            DeclarationHandle.Create(Module + ".half_grid_vertex"),
            H("Half-integral vertices of signed score boxes"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Take a finite set of coordinates with integer lower and upper endpoints. "
                    + "There are between one and four rows, each with coefficients in {-1, 1}. "
                    + "The integer row offsets have common parity. A signed box vertex x is an extreme point "
                    + "of the set in which the score is bounded above by every affine row.")),
                Paragraph(Text(
                    "The integer witnesses z and t are the doubles of the box coordinates and score. "
                    + "Integral means t and all entries of z are even. "
                    + "ThreeOddHalves means t is odd and there are exactly three strictly interior "
                    + "coordinates, all with odd entries of z. Every other coordinate is an interval endpoint.")),
                Paragraph(Text(
                    "A displacement preserving the tight rows and the endpoint coordinates must vanish. "
                    + "Subtract a tight row to eliminate the score, then divide by two and orient each column "
                    + "to obtain an injective zero-one system on at most three coordinates. The right-hand side is integral. "
                    + "A nonsingular square minor has determinant of magnitude one or two. "
                    + "In the determinant-two case, a nonzero kernel vector modulo two has three odd entries. "
                    + "The adjugate identity gives z, and substitution in a tight row gives the parity of t."))),
            DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ParityScoreRounding")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "EffectiveFillPeriod")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Observer/Separation/FixedSkeletonWeightedInclusion/RowCertificates"))
        ]));

    private static Formula Apply(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Statement()
    {
        var x = F.Id("x");
        var z = F.Id("z");
        var t = F.Id("t");
        return Disp(Seq(Apply("SignedBoxVertex", x), Sp, Rightarrow, Sp,
            Exists, Sp, z, Comma, Sp, t, Comma, Sp,
            Apply("IntegerDoubles", x, z, t), Sp, Land, Sp, Open,
            Apply("Integral", z, t), Sp, Lor, Sp, Apply("ThreeOddHalves", x, z, t), Close));
    }
}
