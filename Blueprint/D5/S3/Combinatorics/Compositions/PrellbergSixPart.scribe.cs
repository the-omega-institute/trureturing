using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergSixPartDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergSixPart.";
    private static readonly LibraryNoteRef Prellberg =
        LibraryNoteRef.Create("D5/L/Algebra/prellberg2026positivity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The rank-packet statistic for six ordered positive parts when the total has gcd three with six.",
        H("Prellberg’s Gaussian quotient for six-part compositions"),
        Blocks(
            Describe.Lean(DescribeId.Create("six-part-statistic"),
                DeclarationHandle.Create(Owner + "statistic"),
                H("The exponent on each composition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let n≥9 with gcd(n,6)=3 and put C=n+1. Replace the first five "
                        + "partial sums by their values minus their positions. The five weak "
                        + "cuts have rank equal to their sum. A vertex on the correction "
                        + "chain starting at rank 3s receives exponent 3s+6j at offset j.")),
                    Paragraph(Text("The residual cuts form maximal fifth-cut runs. "),
                        Ref("D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.runVertices"),
                        Text(" labels each run by its first cut tuple. Within each residue "
                        + "class modulo six, pair the starts and exclusive ends by rank, "
                        + "breaking ties by the lexicographic order of the labels. At each "
                        + "rank, send the active source labels to the active labels of the "
                        + "re-paired runs in lexicographic order.")),
                    Paragraph(Text(
                        "Split each re-paired run into six-vertex packets. A vertex at offset "
                        + "j in a packet based at rank b receives exponent b+Cj. The rule uses "
                        + "the active labels of the whole rank, so successive ranks in a "
                        + "packet can come from different rows and can include non-cover steps."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("six-part-generating-identity"),
                DeclarationHandle.Create(Owner + "composition_identity"),
                H("The generating polynomial and its Gaussian quotient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Prellberg),
                Blocks(
                    Paragraph(Text(
                        "For every n≥9 with gcd(n,6)=3, write S(r,d) for the sum of q^(jd) "
                        + "over 0≤j<r and G for the Gaussian binomial with top n−1 and "
                        + "bottom 5. Let A be the Gaussian binomial with top n/3−1 and "
                        + "bottom 1 evaluated at q³. With C=n+1, there is a coefficientwise "
                        + "nonnegative integer polynomial H such that G=A S(C,1)+H S(6,1). "
                        + "The polynomial P summing q to the statistic over all ordered positive "
                        + "six-part compositions of n is A S(C,6)+H S(6,C).")),
                    Paragraph(Text("The nonnegative quotient in "),
                        Ref("D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.residual_quotient_positive"),
                        Text(" guarantees endpoint balance. The rank-preserving transport in "),
                        Ref("D5/S3/Combinatorics/Compositions/PrellbergRankPackets.packetEquiv_rank"),
                        Text(" gives the original rank census using the actual packet bases. "
                        + "Cancellation of S(6,1), whose constant term is one, identifies "
                        + "that base census with H.")),
                    Paragraph(Text(
                        "The theorem gives S(6,1)P=G S(6,C), so P is the defining quotient "
                        + "R_(n,6) in Prellberg's paper. In equation (2), three is the only "
                        + "nontrivial divisor of the gcd and its Möbius value is −1, so A is "
                        + "the paper's correction. Theorem 2 proves positivity of H in this "
                        + "domain, and equation (3) gives the polynomial decomposition. "
                        + "The rule above realizes the generating identity requested by "
                        + "Problem 2 in §5 on this gcd-three six-part domain."))),
                DescribeRole.Theorem))));
}
