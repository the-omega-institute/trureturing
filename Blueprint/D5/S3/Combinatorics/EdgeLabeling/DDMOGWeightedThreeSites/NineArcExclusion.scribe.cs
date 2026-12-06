using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites;

internal sealed class NineArcExclusionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "No successor permutation of the nine active labels satisfies the three site conditions.",
        H("Nine-arc successor permutation exclusion"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-weighted-three-sites-nine-arc-exclusion"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/NineArcExclusion.noNineArcSuccessor"),
            H("Exhaustive finite obstruction"),
            StatementSource.FromAuthor(Disp(new Formula.Not(Seq(Open, Claim(), Close)))),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("The nine indices carry labels (4, 5, 6, 7, 8, 9, 12, 13, 14) "
                    + "in order. The weight w(p, v) is the label of the predecessor minus "
                    + "that of the successor of v. The quantity S(p, a) sums the actual labels "
                    + "of vertices with weight a. Labels 10 and 11 are isolated in the graph application.")),
                Paragraph(Text("The search assigns one successor at a time and removes the assigned "
                    + "target from the available list. It rejects fixed points and checks the weight "
                    + "of every newly completed two-arc path. A complete assignment must occupy "
                    + "each magnitude and balance its two signed label sums. Lean proves that every "
                    + "eligible permutation survives the partial checks and verifies each of the nine "
                    + "initial successor cases by kernel reduction."))),
            DescribeRole.Theorem))));

    private static Formula Claim()
    {
        var p = F.Id("p");
        var v = F.Id("v");
        var a = F.Id("a");
        var vertices = Call("Fin", D(9));
        var pv = new Formula.Apply(p, [v]);
        var second = new Formula.Apply(p, [pv]);
        var magnitude = new Formula.Absolute(Call("w", p, v));
        return Bind(FormulaQuantifier.Exists, "p", Call("Perm", vertices),
            And(All("v", vertices, Ne(pv, v)),
                And(All("v", vertices, Ne(second, v)),
                    And(All("v", vertices, And(Le(D(1), magnitude), Le(magnitude, D(3)))),
                        And(AtSite(a, Bind(FormulaQuantifier.Exists, "v", vertices, EqTo(magnitude, a))),
                            AtSite(a, EqTo(Call("S", p, a), Call("S", p, new Formula.Negate(a)))))))));
    }

    private static Formula AtSite(Formula a, Formula body) =>
        All("a", F.Id("Int"), Implies(Le(D(1), a), Implies(Le(a, D(3)), body)));
    private static Formula All(string name, Formula type, Formula body) =>
        Bind(FormulaQuantifier.ForAll, name, type, body);
    private static Formula Bind(FormulaQuantifier q, string name, Formula type, Formula body) =>
        new Formula.Bind(q, FormulaIdentifier.Create(name), type, body);
    private static Formula EqTo(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Ne(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
