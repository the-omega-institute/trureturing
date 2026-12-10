using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds;

internal sealed class Section6Question2Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Section6Question2.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/jadavmallikpantsingh2026laplacianclique");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Section6Question2",
            "The strict clique-bound chain holds with high probability for each fixed interior p.",
            "external-open-problem-resolution"),
        H("Laplacian clique bounds at every fixed interior edge probability"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("section-six-comparison-event"),
                DeclarationHandle.Create(Prefix + "section6Question2Event"),
                H("The comparison event on labeled simple graphs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("On Fin n with positive n, read the largest adjacency eigenvalue and the positive adjacency square sum. For the Laplacian D minus A, sum the squared gaps below the average degree, which is twice the edge count divided by n. Eigenvalues are real and counted with multiplicity. Each quotient has numerator n and denominator n minus the corresponding largest eigenvalue or square root.")),
                    Paragraph(Text("The event requires all three denominators to be positive. The Wilf quotient is strictly smaller than the Elphick–Wocjan quotient, which is strictly smaller than the Laplacian quotient, which is strictly smaller than the graph's clique number. The event is empty at n equal to zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("section-six-question-two"),
                DeclarationHandle.Create(Prefix + "section6_question2"),
                H("The comparison holds for every fixed interior p"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every fixed real p with 0 < p and p < 1, the extended nonnegative real probability of this event under SimpleGraph.binomialRandom (Fin n) p tends to one as n tends to infinity. The parameter p is embedded in the unit interval using the two inequalities. The preprint's Theorem 4.6 treats p equal to one half with a weak inequality at the clique number.")),
                    Paragraph(Text("Explicit edge-word counts yield the adjacency and Laplacian expectation limits (0, 1, 0, 2) and (0, 2, 0, 9) in orders one through four. Covariance cancellation and connected support yield the inverse-order variance bounds. Chebyshev gives concentration under the same graph laws. The spectral estimates separate the squared energies and bound the Laplacian quotient. Independent fixed-size vertex blocks yield a clique strictly above that quotient with probability tending to one.")),
                    Paragraph(Text("The statement uses each interior p fixed before the limit over graph size."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("jadav-et-al-2026-laplacian-clique-bound-question-6-2"),
                    ResolutionKind.Proved)))));
}
