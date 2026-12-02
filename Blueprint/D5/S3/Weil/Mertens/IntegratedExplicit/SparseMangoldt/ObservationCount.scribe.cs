using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt;

internal sealed class SparseMangoldtObservationCountDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/ObservationCount.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The source labels determine the exact dyadic count and the support of the logarithmic boxes.",
        H("Sparse Mangoldt Observation Counts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("slots-through-dyadic-count"),
                DeclarationHandle.Create(Prefix + "slotsThrough_dyadic_count"),
                H("Exact count through a power of two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The slot indexed by (k,i) uses block j = k+1 and the original "
                        + "cosine node i in Fin(j+1). Each of the j+1 real labels is strictly between "
                        + "2ʲ and 2ʲ⁺¹. For every J ≥ 0 the inclusive cutoff 2^(J+1) therefore "
                        + "contains the slots of blocks 1 through J, a total of J(J+3)/2. "
                        + "At the cutoff 2 this total is zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("slots-through-spec"),
                DeclarationHandle.Create(Prefix + "slotsThrough_spec"),
                H("Enumeration and the logarithm bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every real X, the finite enumeration contains a slot exactly "
                        + "when its real label is at most X. For X ≥ 2, its cardinality is at most "
                        + "2(log X/log 2)². A slot from block j can contribute only if 2ʲ ≤ floor(X). "
                        + "With L = log X/log 2 ≥ 1, counting all these candidate blocks gives the "
                        + "upper bound L(L+3)/2 ≤ 2L².")),
                    Paragraph(Text("Each slot specifies one finite Mangoldt observation. Slots are "
                        + "counted separately when their rounded arguments coincide."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("box-support"),
                DeclarationHandle.Create(Prefix + "box_support"),
                H("Local finiteness and two active blocks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a real label x the closed logarithmic box is "
                        + "[log x, log x + log 2]. Any box meeting the neighborhood (−∞, u+1) "
                        + "has x ≤ exp(u+1), so only finitely many boxes meet this neighborhood.")),
                    Paragraph(Text("The active slots at u have log x in the closed interval "
                        + "[u−log 2, u], including both endpoints. A label in block j has logarithm "
                        + "strictly between j log 2 and (j+1) log 2. Two blocks whose indices differ "
                        + "by at least two thus supply logarithms more than log 2 apart. The active "
                        + "slots come from at most two consecutive blocks. "
                        + "https://github.com/the-omega-institute/trureturing-requests/issues/961"))),
                DescribeRole.Theorem))));
}
