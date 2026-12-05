using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalPreparation;

internal sealed class Klein64ExactPurityRankDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The purity of a reachable two-sheet output determines its least rational preparation rank exactly at retentions zero and plus or minus one.",
        H("Least rational preparation rank at one output purity"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("klein64-preparation-ranks-nonempty"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64ExactPurityRank.preparationRanks_nonempty_iff"),
                H("Reachable targets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The preparation ranks of a target N at retention r and depth k+1 are the ranks of the rational positive semidefinite trace-one eight-by-eight inputs M with (step r)^(k+1) M = N. This set is nonempty exactly when N is reachable, that is, when some such input exists."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-least-preparation-rank-isleast"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64ExactPurityRank.isLeast_preparationRanks_iff"),
                H("The least preparation rank"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The least preparation rank is the infimum of the preparation ranks in the natural numbers. A natural number j is the least element of the preparation ranks exactly when the set is nonempty and j is that infimum."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-least-preparation-rank-one-or-two"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64ExactPurityRank.leastPreparationRank_one_or_two"),
                H("Least rank one or two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Every reachable target has least preparation rank one or two, at every rational retention including zero. A trace-one input is nonzero, so its rank is at least one. A rank-two input reaches every reachable target."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-least-preparation-rank-zero"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64ExactPurityRank.leastPreparationRank_eq_zero_iff"),
                H("Unreachable targets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The least preparation rank is zero exactly when the target has no rational preparation. For example, at r = 0 the output with coordinates (1/2, 0) is unreachable, since every reachable output then has first coordinate zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-least-preparation-rank-one"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64ExactPurityRank.leastPreparationRank_eq_one_iff"),
                H("Least rank one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For nonzero r write m = r^(k+1). The output with sheet coordinates (X,Z) has least preparation rank one exactly when 1 - (X/m)^2 - Z^2 is a sum of three rational squares. The condition already forces (X/m)^2 + Z^2 ≤ 1, so no reachability hypothesis is needed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-least-preparation-rank-two"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64ExactPurityRank.leastPreparationRank_eq_two_iff"),
                H("Least rank two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For nonzero r the output (X,Z) has least preparation rank two exactly when (X/m)^2 + Z^2 ≤ 1 and 1 - (X/m)^2 - Z^2 is not a sum of three rational squares. For example, at r = 3/4 and depth one the output (9/16, 0) pulls back to (3/4, 0), whose deficit 7/16 is not a sum of three rational squares."))),
                DescribeRole.Theorem),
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
                        + "preparation rank of N is the least rank of such an M. The theorem states that any two reachable "
                        + "targets with equal purity tr(N²) have the same least preparation rank exactly when r is 0, 1 or −1. "
                        + "The answer does not depend on the depth.")),
                    Paragraph(Text(
                        "A reachable output with sheet coordinates (X,Z) has purity (1+X²+Z²)/8. For nonzero r write m = r^(k+1). "
                        + "Its least rank is one when 1 − (X/m)² − Z² is a sum of three rational squares, and two otherwise. "
                        + "When m² = 1 this deficit equals 1 − X² − Z², a function of the purity. At r = 0 every reachable output "
                        + "lies on the segment X = 0 and has a rank-one preparation.")),
                    Paragraph(Text(
                        "For every other nonzero r the companion theorem below supplies two reachable outputs of equal purity "
                        + "with least ranks one and two. The physical channel uses 0 ≤ r ≤ 1, where the condition reads r = 0 or r = 1."))),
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
                        + "of the form 8v+7, so its least rank is two. This example is a hand computation from the criteria above."))),
                DescribeRole.Theorem))));
}
