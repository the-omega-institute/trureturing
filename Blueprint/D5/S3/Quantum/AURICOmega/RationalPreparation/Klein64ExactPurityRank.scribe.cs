using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalPreparation;

internal sealed class Klein64ExactPurityRankDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The purity of a reachable two-sheet output determines its least rational preparation rank exactly at retentions zero and plus or minus one.",
        H("Least rational preparation rank at one output purity"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("klein64-purity-determines-least-rank"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64ExactPurityRank.purity_determines_least_rank_iff"),
                H("When purity determines the least preparation rank"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a rational retention r and a positive depth k+1. A target N is reachable when some rational "
                        + "positive semidefinite trace-one eight-by-eight matrix M has (step r)^(k+1) M = N. The least "
                        + "preparation rank of N is the least rank of such an M, and 0 when N is unreachable. The theorem "
                        + "states that any two reachable targets with equal purity tr(N²) have the same least preparation "
                        + "rank exactly when r is 0, 1 or −1. The answer does not depend on the depth.")),
                    Paragraph(Text(
                        "A reachable output with sheet coordinates (X,Z) has purity (1+X²+Z²)/8. A trace-one input is "
                        + "nonzero, so its rank is at least one, and every reachable target has a preparation of rank at most two. For "
                        + "nonzero r write m = r^(k+1). The proof shows that the least rank is one when 1 − (X/m)² − Z² is "
                        + "a sum of three rational squares, and two otherwise. When m² = 1 this deficit equals "
                        + "1 − X² − Z², a function of the purity. At r = 0 every reachable output lies on the segment "
                        + "X = 0 and has a rank-one preparation.")),
                    Paragraph(Text(
                        "For every other nonzero r the companion theorem below supplies two reachable outputs of equal purity "
                        + "with least ranks one and two. The physical channel uses 0 ≤ r ≤ 1, where the condition reads r = 0 or r = 1.")),
                    Paragraph(Text(
                        "Each reachability hypothesis is needed. At r = 1 the output with coordinates (0,0) is I/8; it is "
                        + "reachable, has purity 1/8 and least rank one. The diagonal matrix with entries 1/4, 1/4 and six "
                        + "zeros also has purity 1/8, but it is not an output, so it is unreachable and its least rank is 0. "
                        + "Taking these as the first and second target, the first is reachable, so dropping only the hypothesis "
                        + "on the second target already makes the left side fail at r = 1, while the right side holds; "
                        + "by symmetry the same holds for the first.")),
                    Paragraph(Text(
                        "At r = 1 or r = −1 the rule is explicit. Since 1 − X² − Z² = 2 − 8 tr(N²), a reachable target N "
                        + "has least rank one exactly when 2 − 8 tr(N²) is a sum of three rational squares, and least rank "
                        + "two otherwise. This is a hand consequence of the criterion above."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-opposite-axis-least-ranks"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64ExactPurityRank.opposite_axis_least_ranks"),
                H("Equal purity with different least ranks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let r be nonzero with (r^(k+1))² ≠ 1. There is a positive rational ρ such that the outputs (ρ,0) and (0,ρ) "
                        + "both lie strictly inside the reachable ellipse. They have the same purity, and one has least preparation "
                        + "rank one while the other has least rank two.")),
                    Paragraph(Text(
                        "Put μ = |m| when m² < 1 and μ = 1/|m| when m² > 1, and write μ = p/q with 0 < p < q. Let A = q² − p², "
                        + "let h = 1 when A has the form 4^e(8v+7) and h = 7 otherwise, and put L = 16A²h and t = (L−1)/(L+1). "
                        + "The pulled-back deficit of (t,0) is h times a rational square. That of (0,μt) is AU times a rational square, "
                        + "where U = (L+1)² + 64p²Ah is congruent to one modulo eight. A multiplier congruent to one "
                        + "modulo eight preserves the Legendre class 4^e(8v+7), so exactly one of the two deficits is a sum of three "
                        + "rational squares. Take ρ = μt in the first case and ρ = t in the second.")),
                    Paragraph(Text(
                        "For example, at r = 1/2 and depth one the outputs (1/4,0) and (0,1/4) both have purity 17/128. The first "
                        + "has deficit 3/4 = (1/2)² + (1/2)² + (1/2)² and least rank one. The second has deficit 15/16, and 15 is "
                        + "of the form 8v+7, so its least rank is two. This example is a hand computation from the criteria above.")),
                    Paragraph(Text(
                        "Both hypotheses are needed. At r = 0 every reachable output has first coordinate 0, so for every "
                        + "positive ρ the output (ρ,0) is unreachable and has least rank 0; neither alternative of the "
                        + "conclusion can hold. When m² = 1, for instance at r = 1, purity determines the least rank on "
                        + "reachable targets by the theorem above, so two reachable outputs of equal purity cannot have "
                        + "least ranks one and two."))),
                DescribeRole.Theorem))));
}
