using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Robin.Primorial;

internal sealed class SquareIndexPrimorialCriterionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Robin/Primorial/SquareIndexPrimorialCriterion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For either fixed sign, one eventual estimate on adjacent squarefree primorial scores at square-index primes is equivalent to the Riemann hypothesis.",
        H("A square-index primorial criterion for RH"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sampled-slope-bound"),
                DeclarationHandle.Create(Prefix + "SampledSlopeBound"),
                H("One-sided primorial slope bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The signed p² log(p) multiple of the literal slope is eventually bounded by a nonnegative constant times sqrt(p) log(p)² at primes of square index."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("slope-theta-equivalence"),
                DeclarationHandle.Create(Prefix + "sampledSlopeBound_iff_sampledThetaBound"),
                H("Equivalence with the signed sampled theta bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The positive coefficient in the slope comparison tends to one, and the O(log p) additive error is absorbed at the square-root logarithmic scale. This proves the implication in each direction for either fixed sign."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rh-square-index-slope"),
                DeclarationHandle.Create(Prefix + "riemannHypothesis_iff_sampledSlopeBound"),
                H("Riemann hypothesis and the sampled Robin slope"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Schoenfeld’s estimate gives the forward implication. Applying that implication to the repository’s frozen D5.S3.Zeros.GRH.riemannHypothesis gives the eventual bound for either sign. For the converse, the sampled theta control extends to real psi cutoffs and contradicts the corresponding signed power excursion from any zero strictly right of the critical line. The zeta functional equation reduces zero exclusion to that half of the strip."))),
                DescribeRole.Theorem))));
}
