using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten;

internal sealed class ProchnoStrzeleckiConjectureDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/ProchnoStrzeleckiConjecture";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/prochnostrzelecki2021approximation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reverse entropy covers and quotient volume prove the lower bound for every index in the original real Schatten conjecture.",
        H("Prochno–Strzelecki Conjecture 1.5"), Blocks(
            Describe.Lean(DescribeId.Create("prochnostrzeleckiconjecture-gauge"),
                DeclarationHandle.Create(Module + ".gauge"),
                H("Real Schatten gauge"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite positive exponent uses the unnormalized singular-value power sum and the reciprocal power. The infinite exponent uses the Euclidean operator norm and has reciprocal zero."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("prochnostrzeleckiconjecture-kolmogorovnumber"),
                DeclarationHandle.Create(Module + ".kolmogorovNumber"),
                H("Kolmogorov number of the real identity"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Take the infimum over all real linear subspaces of dimension strictly less than n. For each subspace, take the supremum over the source unit ball of the infimum of target-gauge errors over all points in the subspace."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("prochnostrzeleckiconjecture-prochno-strzelecki-lower-dyadic"),
                DeclarationHandle.Create(Module + ".prochno_strzelecki_lower_dyadic"),
                H("Quantitative lower bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Put m=N²−n+1 and let C be the explicit reverse-cover constant. For each eligible quotient, the projected source ball is compact with positive finite volume. A width bound a and a reverse cover at radius E give at most 2^(m−1) translates of its (aE)-dilate. Scaling volume in the quotient dimension gives aE≥2^(−(m−1)/m). The infimum over subspaces gives the stated quantitative bound."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("prochnostrzeleckiconjecture-conjecture-one-five"),
                DeclarationHandle.Create(Module + ".conjecture_one_five"),
                H("The original lower bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each 0<q≤1 and q≤p≤∞ there is a single positive constant depending only on p and q. It works for every real N by N matrix size and every 1≤n≤N². The paper states this lower bound in Conjecture 1.5. Its Proposition 4.1 and Section 2.2 supply the matching upper estimate through d_n≤a_n."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("prochno-strzelecki-2021-schatten-conjecture-1-5"), ResolutionKind.Proved)))));
}
