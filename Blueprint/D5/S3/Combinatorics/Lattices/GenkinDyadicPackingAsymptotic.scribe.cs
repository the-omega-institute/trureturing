using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Lattices;

internal sealed class GenkinDyadicPackingAsymptoticDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/genkin2026unique");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In large dimension every dyadic-difference packing has at most a vanishing relative gain over 2ⁿ⁻¹.",
        H("Uniform upper bounds for Genkin’s dyadic packings"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-and-cardinality-bound"),
                DeclarationHandle.Create(Owner + "finite_and_ncard_le"),
                H("Finiteness and a quantitative upper bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "In every positive dimension n, a feasible set consists of zero-sum integer "
                    + "vectors whose ordered differences lie in the union of the nonnegative dyadic "
                    + "dilates of the one-sided difference set. Every such set is finite and its "
                    + "cardinality is at most 2ⁿ⁻¹ + 225n⁸(9999/5000)ⁿ. The finite proof uses primary "
                    + "and secondary parity classes, bounds on repeated labels, exterior-point "
                    + "concentration and a two-center midpoint bound. An infinite set would contain "
                    + "a finite subset exceeding the uniform finite cap in its dimension."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("eventual-uniform-cardinality-bound"),
                DeclarationHandle.Create(Owner + "eventually_ncard_set_lt_mul"),
                H("One threshold for every feasible set"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For each real ε > 0 one N ≥ 1 works for every n ≥ N and every feasible set P. "
                    + "Its cardinality is strictly below (1 + ε)2ⁿ⁻¹ because "
                    + "450n⁸(9999/10000)ⁿ tends to zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("no-uniform-dyadic-packing-gain"),
                DeclarationHandle.Create(Owner + "not_uniform_packing_gain"),
                H("Refutation of the uniform gain in Section 9"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Section 9 asks whether there is a single ε > 0 such that in each positive "
                    + "dimension some feasible set has size at least (1 + ε)2ⁿ⁻¹. "
                    + "For any proposed ε, its threshold dimension already contradicts the "
                    + "weak lower inequality. Finiteness and the uniform cap make the largest "
                    + "attainable cardinality well defined in every positive dimension."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("genkin-2026-uniform-dyadic-packing-gain"),
                    ResolutionKind.Refuted, [])))));
}
