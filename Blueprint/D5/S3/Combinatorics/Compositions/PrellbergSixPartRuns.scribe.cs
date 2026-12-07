using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergSixPartRunsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.";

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
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For total n at least nine with gcd(n,6)=3, the exact residual "
                    + "census is divisible by the six-term geometric sum over the integers. "
                    + "The Gaussian hook identity gives a product identity whose even factors "
                    + "cancel. The correction contributes the factor 1+q³. Reducing the "
                    + "remaining geometric sums modulo 1+q+q² supplies the second factor. "
                    + "The reduced denominator is coprime to the divisor over the rationals, "
                    + "and monic division transfers divisibility to the integers.")))),
            Describe.Lean(DescribeId.Create("six-part-residual-first-differences"),
                DeclarationHandle.Create(Owner + "residual_positive_of_gaussian_first_differences"),
                H("Reduction to Gaussian first differences"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write a=n−6. The polynomial obtained by extending each correction "
                    + "chain to length 4a+1 is symmetric in degree 5a. Its difference "
                    + "from the prescribed correction is a multiple of the six-term "
                    + "geometric sum with a nonnegative quotient. In the lower half, "
                    + "first differences of the extended correction occur exactly at "
                    + "multiples of three through a. Increasing the last cut gives a "
                    + "rank injection through a, and the cut (0,0,s,s,s) at rank 3s "
                    + "is outside its image. It therefore suffices to prove nonnegative "
                    + "Gaussian first differences at ranks t with a<t and 2t≤5a−5. "
                    + "Division by the six-term sum accumulates these differences in "
                    + "steps of six, and reflection supplies the upper half.")))),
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
            Describe.Lean(DescribeId.Create("six-part-residual-statistic"),
                DeclarationHandle.Create(Owner + "statistic"),
                H("Statistic on positive compositions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The quotient certificate requires an integral polynomial H with "
                        + "nonnegative coefficients for the Gaussian rank census after "
                        + "subtracting the divisor-three contribution. Prellberg's Theorem 2 "
                        + "in arXiv:2610.26878v1 supplies this positivity in the paper.")),
                    Paragraph(Text(
                        "Match endpoints in each residue by rank and then by lexicographic "
                        + "label. At each rank, match the active source labels to the active "
                        + "matched labels in lexicographic order. The matched runs split into "
                        + "six-vertex packets. A correction vertex at offset j from anchor 3s "
                        + "has weight 3s+6j. A residual vertex at offset j in a packet based "
                        + "at rank b has weight b+(n+1)j. The transport uses the full sets of "
                        + "active labels at each rank, so consecutive packet ranks need "
                        + "not form cover steps in the cut lattice."))),
                DescribeRole.Definition))));
}
