using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Probability.FrankCopula;

internal sealed class BarbieroNonInflationRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Probability/FrankCopula/BarbieroNonInflationRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/barbiero2026frank");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sixteen consecutive ordinal scores strictly increase the Pearson correlation of a Frank law.",
        H("Barbiero’s Frank copula non-inflation conjecture"),
        Blocks(
            Describe.Lean(DescribeId.Create("barbiero-frank-copula-magnitude-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("The universal magnitude bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Take any real Frank parameter and a probability measure on the coordinate plane with uniform marginals on [0,1] and the source Frank joint CDF. At parameter zero the CDF is the product. On each margin choose a nonempty finite set of indices with strictly increasing thresholds between zero and one. The score is one plus the number of thresholds strictly below the coordinate. This agrees almost surely with the source’s convention at equality.")),
                    Paragraph(Text("The conjecture compares absolute population Pearson correlations. Each denominator is the product of the standard deviations of the relevant scores or coordinates. The uniform latent coordinates have Pearson correlation equal to the copula’s Spearman rho."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("barbiero-frank-copula-magnitude-refutation"),
                DeclarationHandle.Create(Module + ".result"),
                H("A sixteen-category refutation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use T = 20 log 2 and fifteen thresholds on each coordinate. Their numerators over 20 are 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16 and 18. Integrating the positive mixed density over lower rectangles gives the Frank CDF, and the upper edges give uniform margins.")),
                    Paragraph(Text("The indicators of lower threshold events have covariance C(s,t) − st on opposite margins and min(s,t) − st on the same margin. Summing those covariances gives the ordinal covariance and the two variances 537/20. At the witness thresholds, the exponential values are dyadic. A twelve-term logarithm enclosure and rational rounding bound the ordinal correlation below by 9194/10000, strictly.")),
                    Paragraph(Text("Fubini identifies the latent covariance with the integral of the joint CDF minus one quarter. The uniform variance is one twelfth. The scaled CDF integral equals a combination of the first two Debye moments. Thirty-two exponential modes with explicit remainder bounds give a positive latent correlation strictly less than 919/1000. The registered gap against its absolute value is greater than 1/2500."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("barbiero-2026-frank-copula-non-inflation"),
                    ResolutionKind.Refuted)))));
}
