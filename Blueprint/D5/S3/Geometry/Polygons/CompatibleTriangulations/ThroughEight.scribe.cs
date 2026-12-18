using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons.CompatibleTriangulations;

internal sealed class CompatibleTriangulationsThroughEightDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compatible triangulations for general-position point sets through eight points.",
        H("Compatible triangulations through eight points"),
        Blocks(Describe.Lean(
            DescribeId.Create("compatible-triangulations-through-eight"),
            DeclarationHandle.Create(
                "D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight"),
            H("Equal hull sizes permit a common set of triangular faces"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromLiterature(
                LibraryNoteRef.Create("D5/L/Convexity/aichholzeraurenhammerhurtadokrasser2003compatible")),
            Blocks(
                Paragraph(Text(
                    "Point families p and q assign a planar point to each label in Fin(n). "
                    + "General(p) means that p is injective and no three points with distinct labels "
                    + "are collinear. Hull(p) consists of the labels at which a nonzero linear "
                    + "functional attains its maximum. HullSize(p) is the cardinality of Hull(p). "
                    + "The same definitions apply to q.")),
                Paragraph(Text(
                    "Perm(n) is the set of bijections on Fin(n). The family q after e assigns "
                    + "q(e(i)) to label i. Compatible(p,q,e) means that p and q after e have "
                    + "injective point assignments and the same family of triples as faces. Each triple gives a nondegenerate "
                    + "triangle, all labels occur, and the triangles cover the full convex hull. "
                    + "Within each mesh, two triangles intersect in exactly the convex hull of "
                    + "the points assigned to their shared labels.")),
                Paragraph(Text(
                    "A shear gives distinct horizontal coordinates while preserving the "
                    + "triangulation conditions. In horizontal order, sort the other labels by "
                    + "slope from the leftmost point. Projecting through that point gives a "
                    + "valid sign table with each triple at the pivot positive. The finite search "
                    + "enumerates all such sign tables and checks a relabelling and reflection "
                    + "for each one. There are 24,698 tables at size eight.")),
                Paragraph(Text(
                    "For each representative sign table, a face family is obtained by "
                    + "starting with a triangle, adding a hull ear or splitting a triangle, "
                    + "and then flipping diagonals of convex quadrilaterals. The determinant "
                    + "checks certify the geometric conditions for each move. When the hull "
                    + "sizes agree, the two lists of face families contain a common member. "
                    + "Undoing the label changes, reflections and shears gives the required "
                    + "compatible triangulations."))))),
        []));

    private static Formula Statement()
    {
        var n = F.Id("n");
        var p = F.Id("p");
        var q = F.Id("q");
        var e = F.Id("e");
        var finiteLabels = Call("Fin", n);
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var point = new Formula.Power(reals, D(2));
        var family = new Formula.TypeArrow(finiteLabels, point);
        Formula body = new Formula.Bind(
            FormulaQuantifier.Exists, FormulaIdentifier.Create("e"), Call("Perm", n),
            Call("Compatible", p, q, e));
        body = Implies(new Formula.Relation(n, FormulaRelationOperator.LessThanOrEqual, D(8)), body);
        body = Implies(new Formula.Relation(Call("HullSize", p), FormulaRelationOperator.Equal,
            Call("HullSize", q)), body);
        body = Implies(Call("General", q), body);
        body = Implies(Call("General", p), body);
        body = Implies(new Formula.Relation(D(3), FormulaRelationOperator.LessThanOrEqual, n), body);
        return All("n", Seq(Mathbb, Grp(F.Id("N"))), All("p", family, All("q", family, body)));
    }

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Implies(Formula hypothesis, Formula conclusion) =>
        new Formula.Logic(hypothesis, FormulaLogicOperator.Implies, conclusion);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
}
