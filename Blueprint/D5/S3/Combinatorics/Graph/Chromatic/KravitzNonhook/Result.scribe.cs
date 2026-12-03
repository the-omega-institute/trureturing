using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook;

internal sealed class ResultDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Result";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/kravitz2026epositive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Kravitz’s nonhook question",
        H("Kravitz’s nonhook question"),
        Blocks(
            Describe.Lean(DescribeId.Create("result"),
                DeclarationHandle.Create(Owner + ".result"),
                H("Every nonhook partition has a negative chromatic Schur coefficient"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural n and every partition of n whose decreasing parts have second entry at least two, there are k, the tuple λ on Fin (k + 2) listing those parts, endpoints l < r, and a positive weakly decreasing shore-size vector on the same index set. The vector is obtained from λ by adding one at l and subtracting one at r. The complete multipartite graph has n vertices and is connected. The interval is a maximal constant block of parts at least two, or l and r are the first and second rows with distinct parts and no part of size at least two is repeated.")),
                    Paragraph(Text("For every natural number of extra colors, use the proper-coloring polynomial of this same graph in k + 2 plus that many variables, and pad λ by that many zeros. There is a finite set of weakly decreasing nonnegative tuples containing the padded tuple such that the polynomial in the fraction ring is the sum of the corresponding Schur determinant quotients weighted by their integral Schur coefficients.")),
                    Paragraph(Text("At the padded tuple, that coefficient is −(r − l) times the product of the factorials of the shore-size multiplicities and is strictly negative. At the shore count the signed contributions are the adjacent transpositions in the transferred interval. Zero specialization proves equality at every larger finite palette.")),
                    Paragraph(Text("In the ordinary chromatic symmetric function, setting all but the first m variables to zero retains exactly the proper colorings in those m colors. Schur functions with more than m parts vanish under that specialization. The others become the Schur determinant quotients at their zero-padded indices. Injectivity of the polynomial embedding and extraction at the staircase-shifted index identify the requested ordinary coefficient with the finite coefficient. The Lean statements use finite polynomials and their fraction fields."))),
                DescribeRole.Theorem))));
}
