using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergSixPartRunsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.";
    private static readonly LibraryNoteRef Prellberg =
        LibraryNoteRef.Create("D5/L/Combinatorics/prellberg2026positivity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Maximal fifth-cut runs and the endpoint condition for the six-part statistic.",
        H("Residual runs for six positive parts"),
        Blocks(
            Describe.Lean(DescribeId.Create("six-part-residual-runs"),
                DeclarationHandle.Create(Owner + "runVertices"),
                H("Maximal runs of complementary cuts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix the first four weak cuts and vary the fifth. A remaining cut begins "
                    + "a run if its predecessor in that row is unavailable. The run ends "
                    + "immediately before the first subsequent unavailable position, including "
                    + "the sentinel beyond the rectangle. The first cut labels the run in "
                    + "lexicographic order. Each available cut corresponds uniquely to its "
                    + "label and rank, and the run contains one cut at every rank from its "
                    + "inclusive start up to its exclusive end."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("six-part-residual-divisibility"),
                DeclarationHandle.Create(Owner + "residual_divisibility"),
                H("Integral divisibility of the residual census"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Prellberg),
                Blocks(Paragraph(Text(
                    "For total n at least nine with gcd(n,6)=3, the exact residual "
                    + "census is divisible by the six-term geometric sum over the integers. "
                    + "The Gaussian hook identity gives a product identity whose even factors "
                    + "cancel. The correction contributes the factor 1+q³. Reducing the "
                    + "remaining geometric sums modulo 1+q+q² supplies the second factor. "
                    + "The reduced denominator is coprime to the divisor over the rationals, "
                    + "and monic division transfers divisibility to the integers.")))),
            Describe.Lean(DescribeId.Create("six-part-residual-endpoint-prefix"),
                DeclarationHandle.Create(Owner + "quotient_coeff_eq_endpoint_prefix"),
                H("Quotient coefficients count endpoint differences"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If the complementary rank polynomial equals (1+q+⋯+q⁵)H, "
                    + "multiplication by 1−q turns each run into its start monomial minus "
                    + "its exclusive-end monomial. The product also equals (1−q⁶)H. "
                    + "Comparing coefficients and summing in steps of six shows that the "
                    + "coefficient of q^t in H counts starts minus ends through rank t "
                    + "in the residue class of t. Above both the degree and all endpoints, "
                    + "the same formula gives equality of the endpoint totals in each residue.")))),
            Describe.Lean(DescribeId.Create("six-part-endpoint-balance"),
                DeclarationHandle.Create(Owner + "endpointBalance"),
                H("Balance of the residual endpoints"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A coefficientwise nonnegative quotient implies that within each residue "
                    + "there are at least as many starts as ends through any rank. Together "
                    + "with equality of totals, this lets the rank-ordered pairing assign "
                    + "each start an end at or above its rank."))),
                DescribeRole.Theorem))));
}
