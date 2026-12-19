using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Tournaments;

internal sealed class OsayeAverageEccentricityRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Tournaments/OsayeAverageEccentricityRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/DirectedGraphs/osaye2026tournamentseccentricity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An eight-vertex 2-connected tournament has average outward eccentricity 22/8. The equal-layer tournament has average 21/8.",
        H("Osaye's average eccentricity conjecture for tournaments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("osaye-average-eccentricity-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Conjecture 4.1"), StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("The relation R encodes a tournament on Fin n, with exactly one directed arc between each distinct pair and no loops. The predicate vertexConnected requires strong connectivity on the vertices outside every set of cardinality less than k. It includes deletion of the empty set.")),
                    Paragraph(Text("The outward eccentricity of u is the maximum shortest directed distance from u over all destinations. Removing a closed segment from any walk with a repeated vertex gives the equivalence of the shortest-walk and shortest-path conventions. The distance is infinity for an unreachable destination. The input tournament is strong, so the average uses finite eccentricities. The comparison has layers of size k with arcs to the next layer and back to layers at least two earlier. Within each layer, arcs point from lower to higher vertex labels. The formula uses rational arithmetic on these distances and cardinalities."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("osaye-average-eccentricity-result"), DeclarationHandle.Create(Prefix + "result"),
                H("An eight-vertex counterexample"), StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use five successive layers of sizes 1, 2, 2, 2, 1 with the same arc rule. For each deletion of at most one vertex, every ordered pair of survivors has a directed walk of length at most four in the induced tournament.")),
                    Paragraph(Text("In each of the two tournaments, the proposed distance from a fixed source starts at zero and increases by at most one along each arc. Thus it is a lower bound on every directed walk length to that destination. Bounded walks of the proposed lengths give the upper bounds. The resulting row maxima in increasing vertex order are (4, 3, 3, 2, 3, 2, 3, 2) for the five layers and (3, 3, 2, 3, 2, 3, 2, 3) for the four equal layers.")),
                    Paragraph(Text("The conjecture applies at k = 2 and n = 8. It would require 22/8 to be at most 21/8, the mean of the equal-layer tournament."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("osaye-2026-tournament-average-eccentricity-conjecture-41"),
                    ResolutionKind.Refuted)))));

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Named(name), [.. args]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Rel(Formula left, FormulaRelationOperator op, Formula right) =>
        new Formula.Relation(left, op, right);
    private static Formula Bin(Formula left, FormulaBinaryOperator op, Formula right) =>
        new Formula.Binary(left, op, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(Seq(Open, left, Close), FormulaLogicOperator.Implies, right);

    private static Formula ClaimFormula()
    {
        var k = F.Id("k");
        var n = F.Id("n");
        var r = F.Id("R");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var vertices = Call("Fin", n);
        var relations = Seq(vertices, Sp, To, Sp, vertices, Sp, To, Sp, Named("Prop"));
        var numericalBound = Bin(
            Bin(new Formula.Fraction(n, Bin(D(2), FormulaBinaryOperator.Multiply, k)),
                FormulaBinaryOperator.Subtract, new Formula.Fraction(D(1), D(2))),
            FormulaBinaryOperator.Add,
            new Formula.Fraction(Bin(Bin(D(6), FormulaBinaryOperator.Multiply, k),
                FormulaBinaryOperator.Subtract, D(3)), n));
        var comparatorAverage = Call("averageEccentricity", Call("comparison", n, k));
        var conclusion = And(
            Rel(Call("averageEccentricity", r), FormulaRelationOperator.LessThanOrEqual, comparatorAverage),
            Rel(comparatorAverage, FormulaRelationOperator.Equal, numericalBound));
        var graphDomain = And(Call("IsTournament", r), Call("vertexConnected", k, r));
        var orderDomain = And(Rel(D(1), FormulaRelationOperator.LessThanOrEqual, k),
            And(Rel(k, FormulaRelationOperator.Divides, n),
                Rel(Bin(D(3), FormulaBinaryOperator.Multiply, k), FormulaRelationOperator.LessThanOrEqual, n)));
        var body = All("k", naturals, All("n", naturals,
            Implies(orderDomain, All("R", relations, Implies(graphDomain, conclusion)))));
        return Disp(new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff, Seq(Open, body, Close)));
    }
}
