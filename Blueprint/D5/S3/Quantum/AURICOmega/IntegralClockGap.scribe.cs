using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class IntegralClockGapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact ratio separation for the nonzero integer mixed Gram clock discrepancy.",
        H("The integral logarithmic clock gap"),
        Blocks(
            Describe.Lean(DescribeId.Create("mixed-gram-ratio-gap"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/IntegralClockGap.mixed_gram_ratio_gap"),
                H("The sharp arithmetic separation of a product and a multiple of N"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let N=n+3, let Q=(N−1)², and let q=N(N−2)=Q−1. "
                        + "For natural overlaps u,v at most N−1 and a natural w, set p=uv and r=Nw. "
                        + "If p differs from r, either p<r and pQ≤rq, or r<p and rQ≤pq.")),
                    Paragraph(Text("When both products are positive, their larger-to-smaller ratio "
                        + "is at least Q/(Q−1). If the smaller product is at most q, a single integer increment suffices. "
                        + "In the exceptional case p=Q<r, the fact that r is a multiple of N gives at least a two-unit increment. "
                        + "This establishes the exact rational comparison used by the logarithmic clock."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mixed-gram-ratio-gap-equality"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/IntegralClockGap.mixed_gram_ratio_gap_eq_iff"),
                H("The exact arithmetic equality case"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the same bounds on u and v, equality in either oriented "
                    + "cross-multiplied comparison with unequal products holds exactly at p=Q and r=q. "
                    + "For p<r a one-unit equality would force r=Q, inconsistent with its divisibility by N, "
                    + "and a larger increment forces strict separation. For r<p, equality forces r=q "
                    + "and p=q+1. The arithmetic statement includes zero inputs."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mixed-gram-ratio-gap-overlaps"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/IntegralClockGap.mixed_gram_ratio_gap_eq_iff_overlaps"),
                H("The three overlaps on the equality shell"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Equality holds exactly when u=v=N−1 and w=N−2. "
                    + "The bounds on u and v force both to attain N−1 when their product equals Q. "
                    + "The positive factor N cancels from Nw=N(N−2)."))),
                DescribeRole.Theorem)),
        []));
}
