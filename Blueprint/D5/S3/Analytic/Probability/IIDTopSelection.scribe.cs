using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Probability;

internal sealed class IIDTopSelectionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Analytic/Probability/IIDTopSelection.";

    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/levycarmonduchisidford2020largescalemethods");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp expected weight of a budgeted selection from a finite independent sample with a common law.",
        H("Sharp quantile formula for finite IID selection"),
        Blocks(
            Describe.Lean(DescribeId.Create("iid-top-selection-rank-tail"),
                DeclarationHandle.Create(Owner + "rankTail"), H("Binomial rank probability"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a rank value u in the unit interval, the polynomial sums the binomial probabilities that fewer than k of n independent uniform competitors exceed u."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("iid-top-selection-sharp"),
                DeclarationHandle.Create(Owner + "sharp_selection"), H("Attained maximum under a fractional budget"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The sample has n+1 independent, integrable, almost surely nonnegative real coordinates with a common law. For a natural budget k at most n+1, any almost-everywhere measurable selector with coefficients in [0,1] and total at most k almost surely has expected selected weight per coordinate bounded by the integral of the common quantile against the rank probability. Measurable coefficients attain this bound and take values zero and one with total exactly k at every sample point. The endpoints include selecting no coordinate and selecting the whole sample.")),
                    Paragraph(Text("The finite weighted-sum bound applies wherever nonnegativity and selector feasibility hold, even when the selector depends on the entire sample. The attaining selector ranks a measurable version of the weight vector, breaking ties by index. It is binary with total exactly k at every point and agrees with ranking the supplied weights almost surely. On an independent uniform product space the common quantile preserves weak order. Selecting the largest uniform coordinates therefore gives the same optimum even on quantile plateaux.")),
                    Paragraph(Text("With one uniform coordinate held fixed, the count of larger competitors has the binomial law. Ties among the underlying uniforms have measure zero. Product integration yields the stated expectation. Integrability of the weights gives finite expectations for both the attaining selection and every feasible selector.")),
                    Paragraph(Text("Independence supplies the product law. For two identical Bernoulli coordinates with success probability one half, the expected top-one weight per coordinate is one quarter. Two independent coordinates with that marginal give three eighths. The common law supplies the single quantile in the formula. Independent constant weights zero and one have a zero quantile for the first coordinate and a positive top-one expectation. Nonnegativity allows an optimum to spend the entire budget. For constant negative weights a zero selector beats every exact positive-budget selector. The budget cap lets the selector choose k distinct coordinates.")),
                    Paragraph(Text("Levy, Carmon, Duchi and Sidford give the same quantile integral for bounded losses through the beta densities of the selected order statistics. The Lean theorem includes general integrable nonnegative laws and the zero budget."))),
                DescribeRole.Theorem)),
        []));
}
