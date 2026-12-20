using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness;

internal sealed class MostafaSpearmanDocument : IScribeDocumentDefinition
{
    private const string Slug = "mostafa-2026-spearman-positivity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict positivity of Spearman's degree–betweenness correlation.",
        H("Mostafa Open Problem 1"),
        Blocks(Describe.Lean(
            DescribeId.Create("spearman-pos"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearman.spearman_pos"),
            H("Spearman positivity for trees and nonregular unicyclic graphs"),
            StatementSource.FromAuthor(Disp(Result())),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic")),
            Blocks(Paragraph(Text(
                "The quantification is over every finite vertex type and every connected simple graph on it. "
                + "The scores d and b are native degree and unnormalized geodesic betweenness. "
                + "Both centered midrank sums of squares are positive, so the Pearson denominator is positive. "
                + "Combined with Mostafa's Theorem 1.1, this gives a common positive sign with Kendall's tau-b."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(ProblemSlugRef.Create(Slug), ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. args]);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) =>
        new Formula.Relation(a, op, b);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) =>
        new Formula.Logic(a, op, b);
    private static Formula And(Formula a, Formula b) => Logic(a, FormulaLogicOperator.And, b);
    private static Formula Pos(Formula a) => Rel(D(0), FormulaRelationOperator.LessThan, a);

    private static Formula Result()
    {
        Formula n = F.Id("n"), m = F.Id("m"), g = F.Id("G"), b = F.Id("b"), d = F.Id("d");
        Formula hTree = And(Call("IsTree", g), Rel(D(3), FormulaRelationOperator.LessThanOrEqual, n));
        Formula nonregular = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("u"),
            F.Id("V"), new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("v"),
                F.Id("V"), Rel(Call("d", F.Id("u")), FormulaRelationOperator.NotEqual, Call("d", F.Id("v")))));
        Formula hUnicyclic = And(Rel(D(4), FormulaRelationOperator.LessThanOrEqual, n),
            And(Rel(m, FormulaRelationOperator.Equal, n), nonregular));
        Formula positive = And(Pos(Call("rankDot", d, d)),
            And(Pos(Call("rankDot", b, b)), Pos(Call("Spearman", d, b))));
        return Logic(And(Call("Connected", g), Logic(hTree, FormulaLogicOperator.Or, hUnicyclic)),
            FormulaLogicOperator.Implies, positive);
    }
}
