using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Convex;

internal sealed class MonochromaticEmptyTrianglesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Convex/MonochromaticEmptyTriangles";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/aichholzer2008monochromaticemptytriangles");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An explicit five-fourths lower bound for monochromatic empty triangles.",
        H("Monochromatic empty triangles"),
        Blocks(Describe.Lean(
            DescribeId.Create("monochromatic-empty-triangles-five-fourths"),
            DeclarationHandle.Create(Module + ".monochromatic_empty_triangles_five_fourths"),
            H("The five-fourths lower bound"),
            StatementSource.FromAuthor(Disp(Seq(Forall, Sp, F.Id("X"), Comma, F.Id("f"), Comma, Sp,
                new Formula.FunctionCall(FormulaIdentifier.Create("G"), [F.Id("X"), F.Id("f")]),
                Sp, Implies, Sp, new Formula.Fraction(
                    Seq(new Formula.FunctionCall(FormulaIdentifier.Create("card"), [F.Id("X")]),
                        Caret, Grp(new Formula.Fraction(D(5), D(4)))), Seq(D(9), D(6))), Sp, Le, Sp,
                new Formula.FunctionCall(FormulaIdentifier.Create("M"), [F.Id("X"), F.Id("f")])))),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "The hypothesis G(X,f) says that X is a finite set of at least 65536 points in the real "
                    + "plane with no three collinear and that f assigns one of two colors to each point. M(X,f) counts "
                    + "unordered triples in X whose three colors are equal and whose closed convex "
                    + "hull contains exactly those three points of X.")),
                Paragraph(Text(
                    "In a single-color convex hull, sort the extreme points by their rays from the "
                    + "leftmost extreme point. The fan divides the hull into triangles. In each "
                    + "triangle, two interior points are comparable in at least two of the three "
                    + "orders given by containment of their triangles over an edge. A rank argument "
                    + "produces a chain of length at least the square root of the number of interior "
                    + "points. Inserting the chain yields two new cells per point while keeping an "
                    + "original extreme vertex in each cell.")),
                Paragraph(Text(
                    "An opposite-color point can block at most one triangle in each anchored fan. "
                    + "Combine the resulting discrepancy estimate with the triangles that meet an "
                    + "extreme vertex at each convex peeling step. The bound here keeps the explicit "
                    + "constants from the credited Lean layer-counting reduction. Theorem 4 of the "
                    + "paper states the asymptotic lower bound."))),
            DescribeRole.Theorem))));
}
