using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGSparsest25Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest25.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum arc count of a connected DDMOG on twenty-five vertices is 38.",
        H("Minimum arc count of a connected DDMOG at order 25"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ddmog-connected-minimum-order-25"),
                DeclarationHandle.Create(Prefix + "connectedArcCounts25_isLeast"),
                H("The connected minimum at order 25 is 38"),
                StatementSource.FromAuthor(Disp(Minimum())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Question 1.15 of Aceska, Lort, Ripperger and Wilcher asks for the "
                        + "connected minimum at each order and when it differs from MS(n). "
                        + "Theorem 1.14 and Table 2 give MS(25) = 38 for DDMOGs with no isolated "
                        + "vertices. The connected minimum agrees with that value.")),
                    Paragraph(Text("The underlying graph U(D) is Digraph.toSimpleGraphInclusive. "
                        + "Asymmetry excludes loops and opposite arcs. The labels are the integers "
                        + "1 through 25, each used once. The weight is the incoming label sum minus "
                        + "the outgoing label sum. Connectedness gives positive degree at every "
                        + "vertex, so the degree-sum bound gives 75 at most twice the arc count. "
                        + "An integer arc count is therefore at least 38.")),
                    Paragraph(Text("Label index i by i + 1 for i from 0 through 24. "
                        + "Use these arcs in index coordinates.")),
                    Paragraph(Text("(0,22), (1,8), (1,15), (2,4), (2,9), (3,0), (3,9), (4,17), (5,19), (6,12), "
                        + "(6,13), (7,5), (7,14), (8,23), (9,6), (10,3), (10,17), (11,5), (11,12), "
                        + "(12,18), (13,23), (14,2), (14,4), (15,19), (16,6), (16,13), (17,15), (18,0), "
                        + "(18,11), (19,21), (20,7), (20,16), (21,8), (21,10), (22,24), (23,22), (24,1), "
                        + "(24,20).")),
                    Paragraph(Text("The pairs are distinct and have no loops or opposite arcs. "
                        + "The incoming and outgoing sums both equal "
                        + "23, 25, 15, 11, 18, 20, 27, 21, 24, 7, 22, 19, 19, 24, 8, 20, 21, 16, 13, 22, "
                        + "25, 20, 25, 23, 23 in index order. Starting at "
                        + "index 0, each underlying edge below reaches a new vertex.")),
                    Paragraph(Text("(0,3), (0,18), (0,22), (3,9), (3,10), (18,11), (18,12), (22,23), (22,24), "
                        + "(9,2), (9,6), (10,17), (10,21), (11,5), (23,8), (23,13), (24,1), (24,20), "
                        + "(2,4), (2,14), (6,16), (17,15), (21,19), (5,7). "
                        + "These 24 edges reach all 25 vertices. The certificate gives feasibility "
                        + "at 38, and the degree-sum bound gives leastness."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-ddmog-order-25"),
                    ResolutionKind.Proved)))));

    private static Formula Minimum()
    {
        var v = Call("Fin", D(2, 5));
        var graph = F.Id("D");
        var count = F.Id("m");
        var condition = Some("D", Call("Digraph", v),
            Some("f", new Formula.TypeArrow(v, F.Id("Int")),
                And(Call("Asymm", Call("Adj", graph)),
                    And(Call("Connected", Call("U", graph)),
                        And(Call("IsDDMLabeling", graph, F.Id("f")),
                            Equal(Call("edgeCount", graph), count))))));
        var counts = Seq(OpenBrace, count, Sp, Colon, Sp, F.Id("Nat"), Sp, Bar, Sp, condition, CloseBrace);
        return Call("IsLeast", counts, D(3, 8));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
}
