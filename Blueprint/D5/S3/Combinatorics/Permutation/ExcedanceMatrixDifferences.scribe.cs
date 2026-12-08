using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation;

internal sealed class ExcedanceMatrixDifferencesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutation/ExcedanceMatrixDifferences.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/Algebra/ehrenborghapphedmarkhettle2017boxpolynomials");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two unit forward differences compute the entries of the integral excedance matrix.",
        H("Finite differences for the excedance matrix"),
        Blocks(
            Describe.Lean(DescribeId.Create("excedance-matrix"),
                DeclarationHandle.Create(Prefix + "excedanceMatrix"), H("The integral excedance matrix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Paper),
                Blocks(Paragraph(Text("In equation (8.1), the integral free algebra on a and b is "
                    + "quotiented by ba = ab + a + b. For natural m and n, sum each word having m "
                    + "copies of a and n copies of b once. Definition 8.1 takes the coefficient of "
                    + "a to the power i times b to the power j in the ordered basis expansion of "
                    + "this sum. The row i runs from zero to m and the column j from zero to n."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("difference-entry"),
                DeclarationHandle.Create(Prefix + "differenceEntry"), H("The iterated difference coefficient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("Use rational polynomials in the ordered symbols X and Y "
                    + "with central weights s and t. Let each forward difference shift its named "
                    + "symbol by one and subtract the original polynomial. One operator step sends "
                    + "f to (sX + tY)f plus (X + Y) times (s times the Y difference of f plus t times "
                    + "the X difference of f) divided by two. Apply m + n steps to one, then extract "
                    + "the coefficient with exponents (m,n) in (s,t) and (i,j) in (X,Y)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matrix-entry"),
                DeclarationHandle.Create(Prefix + "matrix_entry"), H("Every matrix entry by two differences"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("For all natural m and n, every entry of the integral excedance "
                        + "matrix, cast to the rationals, equals the corresponding iterated difference "
                        + "coefficient. This gives the two-difference characterization asked for in "
                        + "Question 9.10 of Ehrenborg, Happ, Hedmark and Hettle.")),
                    Paragraph(Text("A polynomial action and its ordered-word inverse identify the "
                        + "quotient with the module of polynomials in X and Y. The two "
                        + "nontrivial generator actions follow by induction from the defining "
                        + "relation. Left and right multiplication by sa + tb coincide on each "
                        + "power of sa + tb. Their average therefore transports these powers to "
                        + "the iterates of the difference operator. The weight coefficient selects "
                        + "exactly the words with the prescribed counts."))),
                DescribeRole.Theorem)
        ), []));
}
