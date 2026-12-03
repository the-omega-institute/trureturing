using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpectralBounds;

internal sealed class SchmidtTuraThresholdInertiaDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/schmidttura2026thresholdinertia");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fifteen signatures in Conjecture 8.3 characterize two or more positive distance eigenvalues for every two-level threshold graph.",
        H("Positive distance eigenvalues of two-level threshold graphs"),
        Blocks(
            Definition("vertex", "Vertices in creation order", "Vertex",
                "The vertex type is the disjoint union of four ordered cells of sizes a, b, c and d. "
                + "The first and third cells add isolated vertices, and the second and fourth add dominating vertices."),
            Definition("distance", "Graph distance matrix", "distanceMatrix",
                "The entry is the ordinary graph distance between the two indexed vertices, cast to the reals. "
                + "The last cell is nonempty for every signature in the theorem so the graph is connected."),
            Definition("positive", "Two positive eigenvalues", "TwoPositive",
                "Two distinct indices of the Hermitian eigenvalue family have strictly positive eigenvalues. "
                + "The indices count multiplicity."),
            Definition("listed", "Entrywise domination", "Listed",
                "The four sizes dominate one of the fifteen patterns of Conjecture 8.3. "
                + "The comparison with one in a coordinate follows from positivity. "
                + "The patterns are (1,1,1,9), (1,1,2,4), (1,1,3,3), (1,2,1,7), (1,3,1,6), "
                + "(1,5,1,5), (2,1,1,5), (3,1,1,3), (3,3,1,1), (4,2,1,1), "
                + "(5,1,1,2), (5,1,5,1), (6,1,3,1), (7,1,2,1), and (9,1,1,1)."),
            Describe.Lean(DescribeId.Create("schmidt-tura-conjecture-8-3"),
                DeclarationHandle.Create(Prefix + "two_positive_iff_listed"),
                H("The complete two-level classification"),
                StatementSource.FromAuthor(Disp(TheoremFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take the sums in the four vertex cells and then their cumulative sums. "
                        + "The zero-sum directions within each cell contribute a negative quadratic form. "
                        + "The reduced form has diagonal signs 1, −1, 1, 1 and subtracts four squared consecutive differences "
                        + "with coefficients 2/a, 1/b, 2/c and 1/d.")),
                    Paragraph(Text(
                        "The reduced form is pointwise nondecreasing in each cell size. Eleven coordinate boxes cover "
                        + "the signatures outside the upward closure of the fifteen listed patterns. "
                        + "For an unbounded coordinate, set its reciprocal to zero in the upper comparison form. "
                        + "For each upper comparison form, the square decomposition gives a hyperplane on which "
                        + "the form is nonpositive. Every two-dimensional plane meets that hyperplane in a nonzero vector. "
                        + "At each listed pattern, the proof exhibits a plane on which the form is strictly positive "
                        + "away from zero. The cellwise constant lift realizes the reduced form in the distance quadratic form."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("schmidt-tura-threshold-distance-inertia"),
                    ResolutionKind.Proved))), []));

    private static DocumentBlock Definition(string id, string title, string name, string prose) =>
        Describe.Lean(DescribeId.Create("threshold-" + id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.FromAuthor(Disp(Call(name))), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula Call(string name) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))),
            [F.Id("a"), F.Id("b"), F.Id("c"), F.Id("d")]);

    private static Formula TheoremFormula()
    {
        Formula result = new Formula.Logic(Call("TwoPositive"), FormulaLogicOperator.Iff, Call("Listed"));
        foreach (var name in new[] { "d", "c", "b", "a" })
        {
            var variable = F.Id(name);
            result = new Formula.Logic(
                new Formula.Relation(D(0), FormulaRelationOperator.LessThan, variable),
                FormulaLogicOperator.Implies, result);
        }
        foreach (var name in new[] { "d", "c", "b", "a" })
        {
            result = Seq(Forall, Sp, Open, F.Id(name), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")),
                Close, Comma, Sp, result);
        }
        return result;
    }
}
