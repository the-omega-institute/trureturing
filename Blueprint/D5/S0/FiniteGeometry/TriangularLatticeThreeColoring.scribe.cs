using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class TriangularLatticeThreeColoringDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/TriangularLatticeThreeColoring";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/brouwerjoenoblenoble2024triangularlattice");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every coloring of the nine-row triangular patch with three colors contains a monochromatic equilateral triangle.",
        H("Three colors on the nine-row triangular lattice"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("nine-row-lattice-points"),
                DeclarationHandle.Create(Module + ".Point"),
                H("The nine-row triangular patch"),
                StatementSource.FromAuthor(Disp(PointFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The coordinate pair (i,j) has a natural entry for each lattice direction. The bound on the sum selects all nine rows, including the boundary."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("nine-row-lattice-embedding"),
                DeclarationHandle.Create(Module + ".embed"),
                H("Euclidean coordinates"),
                StatementSource.FromAuthor(Disp(EmbeddingFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The two unit lattice directions meet at 60 degrees. The target of embed is the real Euclidean plane with its ordinary metric."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("nine-row-lattice-three-color-obstruction"),
                DeclarationHandle.Create(Module + ".result"),
                H("A monochromatic equilateral triangle"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("This is Question 2 of Brouwer, Joe, Noble, and Noble. The color map ranges over all assignments of the three labels, including assignments that omit labels. The points are pairwise distinct. The three distances are Euclidean and equal, with every orientation and side length allowed.")),
                    Paragraph(Text("The squared distance for signed lattice differences a and b is a squared plus a times b plus b squared. Ordering the distinct indices of the 45 points gives a finite formula with a no-monochromatic clause for each color at each equilateral triple, and an at-least-one-color clause at each point.")),
                    Paragraph(Text("Permute the color labels to give (3,2) color zero. If (4,2) then has color two, swap colors one and two, fixing zero. This imposes two unit clauses while retaining a representative of every coloring up to color relabeling.")),
                    Paragraph(Text("Any coloring avoiding the target triangles would satisfy the formula under the valuation that marks its chosen color at each point. The kernel checks an LRAT derivation of the empty clause for those exact clauses, so that valuation cannot exist. Section 2 of the source supplies the matching four-color upper bound."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("brouwer-joe-noble-noble-2024-triangular-lattice-question-2"),
                    ResolutionKind.Proved)))));

    private static Formula Point => Named("Point");

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Call(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula PointFormula()
    {
        Formula i = F.Id("i"), j = F.Id("j");
        return Seq(Point, Sp, Eq, Sp, OpenBrace, Open, i, Comma, Sp, j, Close, Sp,
            InMacro, Sp, Mathbb, Grp(F.Id("N")), Caret, Grp(D(2)), Sp, Mid, Sp,
            i, Sp, Plus, Sp, j, Sp, Leq, Sp, D(8), CloseBrace);
    }

    private static Formula EmbeddingFormula()
    {
        Formula i = F.Id("i"), j = F.Id("j");
        return Seq(Forall, Sp, Open, i, Comma, Sp, j, Close, Sp, InMacro, Sp, Point, Comma, Sp,
            Call(Named("embed"), i, j), Sp, Eq, Sp, Open, i, Sp, Plus, Sp,
            new Formula.Fraction(j, D(2)), Comma, Sp,
            new Formula.Fraction(Seq(Sqrt, Grp(D(3)), j), D(2)), Close);
    }

    private static Formula ResultFormula()
    {
        Formula c = F.Id("c"), p = F.Id("p"), q = F.Id("q"), r = F.Id("r");
        Formula Distance(Formula x, Formula y) =>
            Call(Named("dist"), Call(Named("embed"), x), Call(Named("embed"), y));
        return new Formula.Aligned([
            Seq(Forall, Sp, c, Colon, Sp, Point, Sp, To, Sp, Call(Named("Fin"), D(3)), Comma, Sp,
                Exists, Sp, p, Comma, Sp, q, Comma, Sp, r, Colon, Sp, Point, Comma),
            Seq(p, Sp, Neq, Sp, q, Sp, Land, Sp, p, Sp, Neq, Sp, r, Sp, Land, Sp,
                q, Sp, Neq, Sp, r, Sp, Land),
            Seq(Call(c, p), Sp, Eq, Sp, Call(c, q), Sp, Land, Sp,
                Call(c, p), Sp, Eq, Sp, Call(c, r), Sp, Land),
            Seq(Distance(p, q), Sp, Eq, Sp, Distance(p, r), Sp, Land),
            Seq(Distance(p, q), Sp, Eq, Sp, Distance(q, r)),
        ]);
    }
}
