using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Orthostochastic;
internal sealed class OrthostochasticBalancedWitnessesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "OrthostochasticBalancedWitnesses", H("Exact positive four-term witness classification"), Blocks(
            Describe.Lean(DescribeId.Create("two-distinct-normalized-balances-pair"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses.two_distinct_normalized_balances_pair"),
                H("Two distinct normalized balances force equal pairs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A strictly positive four-coordinate product profile with two distinct signs normalized at coordinate zero must have equality in one of the three actual complementary pairings. The signed inner products are literal finite sums."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-balances-paired01-iff"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses.normalized_balances_paired01_iff"),
                H("Exact sign choices on a paired profile"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For equal products within pairs (0,1) and (2,3), the two normalized opposite-within-pair patterns are always valid. The only additional normalized pattern is available precisely when both pair magnitudes are equal. This classifies the two and three witness cases after relabeling any equality pairing."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalize-signed-balance"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses.normalize_signed_balance"),
                H("Normalize an actual finite signed zero sum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An arbitrary signed balance has a normalized choice with sign +1 at coordinate zero, by global sign reversal. The magnitude profile and actual finite signed zero sum are unchanged."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("paired-profile-two-normalized-balances"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses.paired_profile_two_normalized_balances"),
                H("Every complementary equal-pair profile supplies two witnesses"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any of the three literal equal-pair conditions the proof constructs two distinct normalized sign vectors and verifies their finite zero sums. Together with the first theorem this establishes the exact equivalence between multiple positive local witnesses and paired radical products."))), DescribeRole.Theorem)
        )));
}
