using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BalancedDoubleStars;

internal sealed class ChuetSplitDomaticDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/SetFamilies/chuet2026domatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An explicit minimum-degree domatic bound for split graphs excluding an induced balanced double star.",
        H("Domatic bounds for split graphs excluding a balanced double star"),
        Blocks(
            Describe.Lean(DescribeId.Create("closed-neighborhood-colors"),
                DeclarationHandle.Create(Owner + "IsDomatic"), H("Domatic coloring"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("IsDomatic", F.Id("G"), F.Id("color"))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A coloring is domatic when every color occurs at a vertex of every "
                    + "closed neighborhood. The closed neighborhood contains the vertex itself and all its neighbors."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("split-graph-domatic-binding-function"),
                DeclarationHandle.Create(Owner + "binding"), H("Binding function"),
                StatementSource.FromAuthor(Disp(Seq(Call("binding", F.Id("r"), DeltaLower), Sp, Eq, Sp,
                    Call("min", Seq(DeltaLower, Plus, D(1)),
                        Seq(new Formula.Floor(new Formula.Fraction(Seq(DeltaLower, Plus, D(1)), F.Id("r"))), Plus, D(1)))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The parameter r is the positive number of leaves at each center. "
                    + "The input delta is the minimum degree. Division is natural-number division."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("chuet-problem-three"),
                DeclarationHandle.Create(Owner + "result"), H("Split graphs excluding the induced double star are DOM-bounded"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(
                    Seq(Le(Seq(F.Id("k"), Minus, D(1)), DeltaLower), Sp, Land, Sp,
                        Le(Seq(F.Id("r"), Parens(Seq(F.Id("k"), Minus, D(1)))),
                            Seq(DeltaLower, Plus, D(1)))),
                    FormulaLogicOperator.Implies, Call("HasDomaticColoring", F.Id("G"), F.Id("k"))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Fix r at least one and a nonempty finite simple graph whose vertices are the "
                        + "disjoint union of a clique C and an independent set I. Exclude every induced double star "
                        + "with adjacent centers and exactly r leaves on each center. Under the displayed inequalities, "
                        + "every positive palette size k admits a domatic coloring.")),
                    Paragraph(Text("For k greater than one and nonempty I, a clique vertex is eligible if it "
                        + "has a neighbor in I. Give distinct colors to the top k minus one eligible clique vertices "
                        + "by their number of neighbors in I. For a missing vertex–color pair in I, use "
                        + "its unchosen clique neighbors as candidates. Two opposing neighborhood differences of size "
                        + "at least r would give the induced double star. The ordering thus bounds each candidate's "
                        + "incidence with missing colors. Each list has at least as many entries as the maximum "
                        + "incidence, with a positive common bound. Double counting and Hall give a different "
                        + "representative for every pair.")),
                    Paragraph(Text("Give each matched representative the missing color of its pair, then give "
                        + "every unassigned vertex the final color. A clique vertex sees that color at an independent neighbor, "
                        + "or at itself if it has no such neighbor. A one-color palette is immediate, and when I is "
                        + "empty the clique can use every color directly.")),
                    Paragraph(Text("For every r at least one, binding is positive everywhere and eventually at "
                        + "least any prescribed natural number. Every graph in the class admits a domatic coloring "
                        + "with exactly binding(r, delta) colors. This answers Problem 3 in Section 8.3."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chuet-split-graphs-balanced-double-star-domatic"),
                    ResolutionKind.Proved))),
        [DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette"))]));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Parens(Formula body) => Seq(Open, body, Close);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
}
