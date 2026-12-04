using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpectralBounds;

internal sealed class ThresholdDualDeficitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Separated nonpositive directions bound the diagonal deficit of a tridiagonal matrix.",
        H("A tridiagonal spectral deficit bound"),
        Blocks(
            Entry("diagonal-deficit", "deficit", "Diagonal deficit",
                "The deficit of an integer diagonal is the sum of 3 minus each entry.",
                DescribeRole.Definition),
            Entry("diagonal-boundary", "RightBoundary", "Right boundary",
                "The empty tail is allowed. A nonempty tail has positive entries before its last entry, which is at least minus one.",
                DescribeRole.Definition),
            Entry("deficit-append", "deficit_append", "Deficit of a concatenation",
                "The deficits of two lists add under concatenation.",
                DescribeRole.Theorem),
            Entry("tridiagonal-matrix", "tridiagonal", "Symmetric tridiagonal matrix",
                "The input list supplies the diagonal. Consecutive indices have the given real coupling, and all other off-diagonal entries are zero.",
                DescribeRole.Definition),
            Entry("tridiagonal-symmetry", "tridiagonal_hermitian", "Hermitian symmetry",
                "The tridiagonal matrix is Hermitian for every real coupling and integer diagonal.",
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("concrete-spectral-deficit"),
                DeclarationHandle.Create(Prefix + "concrete_spectral_deficit"),
                H("Deficit controlled by nonpositive eigenvalues"),
                StatementSource.FromAuthor(DeficitBound()), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Every diagonal entry is at least minus one. Applying the right-boundary condition to the tail makes every interior entry positive. Write W(d) for the diagonal deficit and r for the number of nonpositive eigenvalues at coupling square root of two, counted with multiplicity.")),
                    Paragraph(Text("Along a positive-pivot prefix the accumulated deficit is at most two. At deficit two the last pivot is at most one, and at deficit one it is at most two. Cut the prefix at the first nonpositive pivot and skip the next coordinate before restarting. This produces nonpositive directions with disjoint, nonadjacent supports. The accounting charges at most six per cut, with a single allowance of two covering the terminal positive prefix or the extra cost of skipping the right endpoint.")),
                    Paragraph(Text("The retained directions span a nonpositive subspace. Its dimension is at most the number of nonpositive eigenvalues because a larger subspace would intersect the positive eigenspace nontrivially."))),
                DescribeRole.Theorem))));

    private static DocumentBlock.Describe Entry(string id, string name, string title, string text, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), role);

    private static Formula DeficitBound()
    {
        Formula deficit = new Formula.Apply(StrataLint.Scribe.FormulaDsl.Id("W"), [StrataLint.Scribe.FormulaDsl.Id("d")]);
        Formula cost = new Formula.Binary(Num(6), FormulaBinaryOperator.Multiply, StrataLint.Scribe.FormulaDsl.Id("r"));
        return Disp(new Formula.Relation(deficit, FormulaRelationOperator.LessThanOrEqual,
            new Formula.Binary(cost, FormulaBinaryOperator.Add, Num(2))));
    }
}
