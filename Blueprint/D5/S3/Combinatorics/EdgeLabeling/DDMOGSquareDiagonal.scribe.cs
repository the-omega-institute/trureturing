using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGSquareDiagonalDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Square ornaments and the minimum cycle length when the counts are equal.",
        H("Square ornaments and equal cycle and attachment counts"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-square-ornaments-and-diagonal"),
            DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGSquareDiagonal.square_ornaments_and_diagonal"),
            H("Square ornaments and the equal-count minimum"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("For Question 1.9 at length four, the minimum number of cycles is s. "
                    + "For Question 1.10 with p = s, the minimum common length is four. "
                    + "The base is finite and oriented and has a specified consecutive DDM labeling. "
                    + "The ornament consists of p disjoint directed cycles labeled consecutively after the base. "
                    + "The unshifted weighted sum must be oriented and DDM, with exactly s distinct "
                    + "base vertices incident to cross arcs. "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem9> "
                    + "<https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>")),
                Paragraph(Text("The internal weight is the predecessor label minus the successor label. "
                    + "At each active magnitude the positive and negative sides have equal label sums. "
                    + "The labels are positive and distinct, so every active class has at least three vertices. "
                    + "Opposite square positions reverse the weight and give equal sign counts. "
                    + "Each square class therefore needs at least four vertices, giving s at most p.")),
                Paragraph(Text("For the first s rows use the cyclic offsets (i, i + 2s, j, j + 2s), "
                    + "where i runs from 1 through s and j = 2s + 1 - i. The four columns cover "
                    + "disjoint intervals, reversing the order in the last two columns. "
                    + "Each row has signed weights (a, -a, -a, a) with a = j - i, and its two sign sums agree. "
                    + "The active magnitudes are the odd numbers from 1 through 2s - 1. "
                    + "Append consecutive four-offset blocks in cyclic order (t + 1, t + 3, t + 2, t + 4). "
                    + "These blocks are balanced and contribute only magnitude one. Adding the base order "
                    + "to all offsets preserves the row balances. Every base of order at least 2s - 1 "
                    + "works, including the consecutively labeled edgeless base of that order.")),
                Paragraph(Text("With s triangles and s attachment vertices, the 3s labels must split "
                    + "into s balanced triples. In each triple the singleton sign side has the sum of the "
                    + "two labels on the other side. The sum of all labels therefore equals twice the sum "
                    + "of the s distinct singleton labels. That is impossible even with the s largest "
                    + "labels, since the base order is at least s."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-square-diagonal"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var s = F.Id("s");
        var p = F.Id("p");
        var v = F.Id("V");
        var g = F.Id("g");
        var graph = F.Id("G");
        var length = F.Id("L");
        var nat = F.Id("Nat");
        var graphType = Apply(Name("Digraph"), v);
        var labelType = new Formula.TypeArrow(v, F.Id("Int"));
        var finite = Apply(Name("Fintype"), v);
        var oriented = Apply(Qualified("Std", "Asymm"), Apply(Qualified("Digraph", "Adj"), graph));
        var ddm = Apply(Name("IsDDMLabeling"), graph, g);
        var someBase = Exists("V", F.Id("Type"), Exists("inst", finite,
            Exists("G", graphType, Exists("g", labelType,
                And(oriented, And(ddm, Attachment(s, p, D(4))))))));
        var classification = All("p", nat,
            new Formula.Logic(someBase, FormulaLogicOperator.Iff, Le(s, p)));

        var bound = new Formula.Binary(new Formula.Binary(D(2), FormulaBinaryOperator.Multiply, s),
            FormulaBinaryOperator.Subtract, D(1));
        var order = Apply(Qualified("Fintype", "card"), v);
        var attainment = All("p", nat,
            Implies(Le(s, p), Implies(Le(bound, order), Attachment(s, p, D(4)))));
        var feasible = And(Le(D(3), length), Attachment(s, s, length));
        var lower = All("L", nat, Implies(feasible, Le(D(4), length)));
        var allBases = All("V", F.Id("Type"), Seq(OpenBracket, finite, CloseBracket, Sp,
            All("G", graphType, All("g", labelType,
                Implies(oriented, Implies(ddm, And(attainment, lower)))))));
        var positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, s);
        return All("s", nat, Implies(positive, And(classification, allBases)));
    }

    private static Formula Attachment(Formula s, Formula p, Formula length)
    {
        var positions = Apply(Qualified("WeightedSum", "Positions"), p, length);
        var cycles = Apply(Qualified("WeightedSum", "cycles"), p, length);
        return Exists("h", new Formula.TypeArrow(positions, F.Id("Int")),
            Apply(Qualified("WeightedSum", "UnshiftedAttachment"), s, F.Id("G"), F.Id("g"), cycles, F.Id("h")));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Exists(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Qualified(string qualifier, string name) => Seq(Name(qualifier), Dot, Name(name));
    private static Formula Apply(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
}
