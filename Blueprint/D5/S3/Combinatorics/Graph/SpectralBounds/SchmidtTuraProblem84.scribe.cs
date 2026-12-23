using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpectralBounds;

internal sealed class SchmidtTuraProblem84Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/schmidttura2026thresholdinertia");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The order of a connected threshold graph bounds its number of positive distance eigenvalues.",
        H("Schmidt–Tura Problem 8.4"),
        Blocks(
            Describe.Lean(DescribeId.Create("connected-threshold-cells"),
                DeclarationHandle.Create(Prefix + "IsThreshold"), H("Connected threshold graphs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("The predicate allows a subsingleton vertex set. Its other branch uses a surjection onto an even positive number of cells indexed from zero. Two distinct vertices are adjacent exactly when the larger of their cell indices is odd.")),
                    Paragraph(Text("For a creation sequence starting with zero and ending with one, assign each vertex the index of its maximal constant run. All runs are nonempty, their parity agrees with the sequence bit, and the later vertex belongs to the larger index or to the same run. Conversely, list the vertices of each cell in any order, then concatenate the lists in increasing cell order. Add an isolated vertex at every even cell and a dominating vertex at every odd cell. Surjectivity makes these cells exactly the maximal runs. The last cell is dominating, so the resulting graph is connected and has the prescribed adjacency."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("real-graph-distance"),
                DeclarationHandle.Create(Prefix + "graphDistance"), H("Real distance matrix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Each matrix entry is the natural shortest-path distance cast to the reals. A connected graph in the paper has a finite distance for every ordered vertex pair."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("positive-eigenvalue-count"),
                DeclarationHandle.Create(Prefix + "positiveCount"), H("Strictly positive eigenvalues"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Filter the Hermitian matrix's indexed real eigenvalues by strict positivity. The index set carries the multiplicities."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("distance-hermitian"),
                DeclarationHandle.Create(Prefix + "graphDistance_hermitian"), H("Distance matrix symmetry"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Shortest-path distance in a simple undirected graph is symmetric."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("schmidt-tura-problem-84"),
                DeclarationHandle.Create(Prefix + "problem84"), H("The order bound"),
                StatementSource.FromAuthor(OrderBound()), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every finite simple graph in any carrier universe satisfying the connected threshold cell predicate, the number of strictly positive distance eigenvalues is at most the natural-number quotient of the vertex count plus four by six. This quotient is the floor in Problem 8.4. The subsingleton branch has zero positive eigenvalues.")),
                    Paragraph(Text("The cell representation gives the distance quadratic form on cell sums and the complementary negative directions. Completing squares and rescaling gives the positive part of Theorem 6.1(a) at zero directly. With k pairs of cells, the positive count of the dual tridiagonal form is the distance positive count plus k minus one. The dual diagonal consists of the cell sizes with two subtracted from each end, and its consecutive coupling is square root of two.")),
                    Paragraph(Text("Write n for the vertex count and r for the number of nonpositive eigenvalues of the dual. Its diagonal has length 2k and sum n minus four, so its deficit is 6k minus n plus four. The tridiagonal bound gives at most 6r plus two. The positive-count identity gives r = k plus one minus the distance positive count. Combining these gives six times the distance positive count at most n plus four."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("schmidt-tura-2026-problem-84"),
                    ResolutionKind.Proved)))));

    private static Formula OrderBound()
    {
        Formula distance = new Formula.Apply(StrataLint.Scribe.FormulaDsl.Id("D"), [StrataLint.Scribe.FormulaDsl.Id("G")]);
        Formula positive = new Formula.Apply(new Formula.Subscript(StrataLint.Scribe.FormulaDsl.Id("i"), Plus), [distance]);
        Formula numerator = new Formula.Binary(StrataLint.Scribe.FormulaDsl.Id("n"), FormulaBinaryOperator.Add, Num(4));
        return Disp(new Formula.Relation(positive, FormulaRelationOperator.LessThanOrEqual,
            Seq(Lfloor, new Formula.Fraction(numerator, Num(6)), Rfloor)));
    }
}
